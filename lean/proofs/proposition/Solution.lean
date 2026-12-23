import Target

theorem LW.sq (k : ℕ) : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

theorem LW.term {n : ℕ} (x y : LiWangW_Label n) (i : Fin n) :
    (∏ j, LiWangW_gate x j (y j) (LiWangW_flip i x j)) *
      (-1 : ℂ)^LiWangW_prefix i x =
    if y = LiWangW_flip i (fun _ => false) then 1 else 0 := by
  split
  next h =>
    subst y
    rw [Finset.prod_eq_single i]
    · cases hx : x i <;> simp [LiWangW_flip, LiWangW_gate, hx, LW.sq]
    · intro j _ hj
      cases hx : x j <;> simp [LiWangW_flip, LiWangW_gate, hx, hj]
    · simp
  next h =>
    obtain ⟨j, hj⟩ := not_forall.mp (fun g => h (funext g))
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    by_cases e : j = i <;> cases hx : x j <;> cases hy : y j <;>
      simp [LiWangW_flip, LiWangW_gate, hx, hy, e] at hj ⊢ <;> grind

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ x
  constructor
  · intro j a b
    cases a <;> cases b <;> cases hx : x j <;>
      simp [LiWangW_gate, hx, LW.sq]
  · intro y
    unfold LiWangW_column
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [LW.term]
    simp [LiWangW_prefix]
