-- Prove2me | solution 1 for OptCorrEqEFG.poly_min_norm_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:43:24.124598+00:00
-- url     : https://prove2.me/submissions/c6ff945c-dede-4424-80d1-dc8e80c8382d

import Mathlib

theorem solution (k : ℕ) (Q : MvPolynomial (Fin k) ℤ)
    (h : ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0) :
    ∃ x : Fin k → ℝ, MvPolynomial.aeval x Q = 0 ∧
      ∀ y : Fin k → ℝ, MvPolynomial.aeval y Q = 0 → ∑ i, x i ^ 2 ≤ ∑ i, y i ^ 2 := by
  obtain ⟨x0, hx0⟩ := h
  let f : (Fin k → ℝ) → ℝ := fun y => ∑ i, y i ^ 2
  have hf : Continuous f := by fun_prop
  have hQ : Continuous (fun y : Fin k → ℝ => MvPolynomial.aeval y Q) := by
    have : (fun y : Fin k → ℝ => MvPolynomial.aeval y Q) =
        fun y => MvPolynomial.eval y (Q.map (Int.castRingHom ℝ)) := by
      funext y; rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]; rfl
    rw [this]; exact MvPolynomial.continuous_eval _
  let K : Set (Fin k → ℝ) := {y | MvPolynomial.aeval y Q = 0} ∩ {y | f y ≤ f x0}
  have hKc : IsClosed K :=
    (isClosed_eq hQ continuous_const).inter (isClosed_le hf continuous_const)
  have hKb : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (f x0), fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have h1 : y i ^ 2 ≤ f y := Finset.single_le_sum (f := fun j => y j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans hy.2
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc hKb
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn ⟨x0, hx0, (le_refl (f x0) : f x0 ≤ f x0)⟩ hf.continuousOn
  refine ⟨x, hxK.1, fun y hy => ?_⟩
  by_cases hle : f y ≤ f x0
  · exact hmin ⟨hy, hle⟩
  · exact (hxK.2.trans (le_of_not_ge hle))
