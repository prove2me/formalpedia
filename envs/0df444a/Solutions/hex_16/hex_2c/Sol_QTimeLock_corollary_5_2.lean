-- Prove2me | solution 1 for QTimeLock.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:31.250721+00:00
-- url     : https://prove2.me/submissions/4cdf0487-6855-4c87-b19f-ba19f5d56216

import Mathlib

set_option autoImplicit false

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (m : ℕ) (hm : 1 ≤ m) (ψ : Fin m → E) (hψ : ∀ i, ‖ψ i‖ = 1) (ε : ℝ)
    (hε : ∀ i j, i ≠ j → ‖inner ℂ (ψ i) (ψ j)‖ ≤ ε) :
    ‖∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i)‖ ≤ 1 + ((m : ℝ) - 1) * ε := by
  set T : E →L[ℂ] E := ∑ i, InnerProductSpace.rankOne ℂ (ψ i) (ψ i) with hTdef
  have hT : ∀ x, T x = ∑ i, inner ℂ (ψ i) x • ψ i := by
    intro x
    simp [hTdef, InnerProductSpace.rankOne_apply]
  -- K ≥ 0
  have hK : 0 ≤ 1 + ((m : ℝ) - 1) * ε := by
    rcases Nat.lt_or_ge 1 m with h | h
    · have h0 : 0 ≤ ε := (norm_nonneg _).trans
        (hε ⟨0, by omega⟩ ⟨1, h⟩ (by simp [Fin.ext_iff]))
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have := mul_nonneg (sub_nonneg.2 this) h0
      linarith
    · have : m = 1 := le_antisymm h hm
      subst this; simp
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  set a : Fin m → ℝ := fun i => ‖inner ℂ (ψ i) x‖ with ha
  set S : ℝ := ∑ i, a i ^ 2 with hS
  have ha0 : ∀ i, 0 ≤ a i := fun i => norm_nonneg _
  -- S ≤ ‖x‖ ‖T x‖
  have h1 : S ≤ ‖x‖ * ‖T x‖ := by
    have e : inner ℂ x (T x) = ((S : ℝ) : ℂ) := by
      rw [hT, inner_sum, hS]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right, ← inner_conj_symm x (ψ i), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have := norm_inner_le_norm (𝕜 := ℂ) x (T x)
    rw [e, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (a i))] at this
    exact this
  -- ‖T x‖² ≤ K S
  have h2 : ‖T x‖ ^ 2 ≤ (1 + ((m : ℝ) - 1) * ε) * S := by
    have e : ‖T x‖ ^ 2 = ‖inner ℂ (T x) (T x)‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have e2 : inner ℂ (T x) (T x) = ∑ i, ∑ j,
        (starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j)) := by
      rw [hT, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_smul_left, inner_smul_right]
    have hterm : ∀ i j : Fin m,
        ‖(starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j))‖ ≤
          ε * (a i ^ 2 + a j ^ 2) / 2 + (if i = j then a i ^ 2 - ε * a i ^ 2 else 0) := by
      intro i j
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      show a i * (a j * ‖inner ℂ (ψ i) (ψ j)‖) ≤ _
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hψ]
        simp only [RCLike.ofReal_one, one_pow, norm_one, mul_one]
        apply le_of_eq; ring
      · rw [if_neg h, add_zero]
        have hg := hε i j h
        have hg0 := norm_nonneg (inner ℂ (ψ i) (ψ j))
        have hε0 : 0 ≤ ε := hg0.trans hg
        have h3 : a i * (a j * ‖inner ℂ (ψ i) (ψ j)‖) ≤ a i * a j * ε := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hg (mul_nonneg (ha0 i) (ha0 j))
        have h4 : a i * a j ≤ (a i ^ 2 + a j ^ 2) / 2 := by nlinarith [sq_nonneg (a i - a j)]
        have h5 := mul_le_mul_of_nonneg_left h4 hε0
        linarith
    rw [e, e2]
    calc ‖∑ i, ∑ j,
          (starRingEnd ℂ) (inner ℂ (ψ i) x) * (inner ℂ (ψ j) x * inner ℂ (ψ i) (ψ j))‖
        ≤ ∑ i, ∑ j, (ε * (a i ^ 2 + a j ^ 2) / 2 +
            (if i = j then a i ^ 2 - ε * a i ^ 2 else 0)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j))
      _ = (1 + ((m : ℝ) - 1) * ε) * S := by
          have e3 : ∀ i : Fin m, ∑ j, (ε * (a i ^ 2 + a j ^ 2) / 2 +
              (if i = j then a i ^ 2 - ε * a i ^ 2 else 0)) =
              ε * (m * a i ^ 2 + S) / 2 + (a i ^ 2 - ε * a i ^ 2) := by
            intro i
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
              ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Finset.sum_congr rfl fun i _ => e3 i, Finset.sum_add_distrib, ← Finset.sum_div,
            ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          ring
  -- conclude
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | h0
  · rw [← h0]; exact mul_nonneg hK (norm_nonneg _)
  · have h3 : ‖T x‖ * ‖T x‖ ≤ (1 + ((m : ℝ) - 1) * ε) * ‖x‖ * ‖T x‖ := by
      have := mul_le_mul_of_nonneg_left h1 hK
      nlinarith
    exact le_of_mul_le_mul_right h3 h0
