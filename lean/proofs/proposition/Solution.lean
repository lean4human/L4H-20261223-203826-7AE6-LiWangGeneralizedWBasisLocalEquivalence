import Target

private lemma liwang_gate_unitary {n : ℕ} (x : LiWangW_Label n) (j : Fin n) (a b : Bool) :
    (∑ s : Bool, star (LiWangW_gate x j s a) * LiWangW_gate x j s b) =
      if a = b then (1 : ℂ) else 0 := by
  have hsign : ((-1 : ℂ) ^ LiWangW_prefix j x) * (-1 : ℂ) ^ LiWangW_prefix j x = 1 := by
    rw [← mul_pow]
    norm_num
  cases hxj : x j <;> cases a <;> cases b <;>
    simp [LiWangW_gate, hxj] <;> exact hsign

private lemma liwang_prod_gate_eq {n : ℕ} (x y a : LiWangW_Label n) :
    (∏ j : Fin n, LiWangW_gate x j (y j) (a j)) =
      if a = (fun j => if x j then !(y j) else y j) then
        ∏ j : Fin n, if y j then (-1 : ℂ) ^ LiWangW_prefix j x else 1
      else 0 := by
  by_cases ha : a = (fun j => if x j then !(y j) else y j)
  · simp only [ha, ↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hxj : x j <;> cases y j <;> simp [LiWangW_gate, hxj]
  · simp only [ha, ↓reduceIte]
    have hex : ∃ j : Fin n, a j ≠ (if x j then !(y j) else y j) := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have hneq : y j ≠ (if x j then !(a j) else a j) := by
      cases hxj : x j <;> cases hyj : y j <;> cases haj : a j <;> simp_all
    simp [LiWangW_gate, hneq]

private lemma liwang_flip_equiv {n : ℕ} (x y : LiWangW_Label n) (k : Fin n) :
    ((fun j => if x j then !(y j) else y j) = LiWangW_flip k x) ↔
      (y = LiWangW_flip k (fun _ => false)) := by
  constructor <;> intro h <;> ext j <;> have hj := congrFun h j
  · dsimp [LiWangW_flip] at hj ⊢
    by_cases hjk : j = k
    · subst hjk
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · simp only [hjk, ↓reduceIte] at hj ⊢
      cases hxj : x j <;> cases hyj : y j <;> simp_all
  · dsimp [LiWangW_flip] at hj ⊢
    by_cases hjk : j = k
    · subst hjk
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · simp only [hjk, ↓reduceIte] at hj ⊢
      cases hxj : x j <;> cases hyj : y j <;> simp_all

private lemma liwang_prefix_false {n : ℕ} (k : Fin n) :
    LiWangW_prefix k (fun _ => false) = 0 := by
  simp [LiWangW_prefix]

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ x
  refine ⟨fun j a b => liwang_gate_unitary x j a b, fun y => ?_⟩
  let a0 : LiWangW_Label n := fun j => if x j then !(y j) else y j
  have hsum :
      (∑ a : LiWangW_Label n, (∏ j : Fin n, LiWangW_gate x j (y j) (a j)) * LiWangW_column x a) =
        (∏ j : Fin n, if y j then (-1 : ℂ) ^ LiWangW_prefix j x else 1) * LiWangW_column x a0 := by
    calc
      (∑ a : LiWangW_Label n, (∏ j : Fin n, LiWangW_gate x j (y j) (a j)) * LiWangW_column x a)
          = ∑ a : LiWangW_Label n,
              (if a = a0 then (∏ j : Fin n, if y j then (-1 : ℂ) ^ LiWangW_prefix j x else 1) * LiWangW_column x a else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [liwang_prod_gate_eq x y a]
            split_ifs <;> simp
      _ = (∏ j : Fin n, if y j then (-1 : ℂ) ^ LiWangW_prefix j x else 1) * LiWangW_column x a0 := by
            simp
  rw [hsum]
  dsimp [LiWangW_column]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : (a0 = LiWangW_flip k x) ↔ (y = LiWangW_flip k (fun _ => false)) :=
    liwang_flip_equiv x y k
  by_cases hy : y = LiWangW_flip k (fun _ => false)
  · have ha0 : a0 = LiWangW_flip k x := heq.mpr hy
    simp only [ha0, hy, ↓reduceIte, liwang_prefix_false, pow_zero]
    have hprod :
        (∏ j : Fin n, if LiWangW_flip k (fun _ => false) j then (-1 : ℂ) ^ LiWangW_prefix j x else 1) =
          (-1 : ℂ) ^ LiWangW_prefix k x := by
      have hterm : ∀ j : Fin n,
          (if LiWangW_flip k (fun _ => false) j then (-1 : ℂ) ^ LiWangW_prefix j x else 1) =
            if j = k then (-1 : ℂ) ^ LiWangW_prefix k x else 1 := by
        intro j
        dsimp [LiWangW_flip]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      simp_rw [hterm]
      simp
    rw [hprod, ← mul_pow]
    norm_num
  · have ha0 : a0 ≠ LiWangW_flip k x := fun h => hy (heq.mp h)
    simp [ha0, hy]
