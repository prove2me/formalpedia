-- Prove2me | solution 1 for NullConeGravity.finite_covariance_backreaction
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:41:23.552267+00:00
-- url     : https://prove2.me/submissions/ab1ac0c8-39b3-4ee6-ac5a-30210b657c2b

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open scoped TensorProduct

theorem solution {ι M E : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℝ M] [AddCommGroup E] [Module ℝ E]
    (L : M →ₗ[ℝ] E) (Q : M ⊗[ℝ] M →ₗ[ℝ] E)
    (dg : ι → M) (ddg : ι → ι → M) (covariance : ι → ι → ℝ)
    (secondVariation : ∀ i j, L (ddg i j) = -(2 : ℝ) • Q (dg i ⊗ₜ[ℝ] dg j)) :
    let shift := ∑ i, ∑ j, (covariance i j / 2) • ddg i j
    let twoPoint := ∑ i, ∑ j, covariance i j • (dg i ⊗ₜ[ℝ] dg j)
    L shift + Q twoPoint = 0 := by
  classical
  intro shift twoPoint
  change L (∑ i, ∑ j, (covariance i j / 2) • ddg i j) +
    Q (∑ i, ∑ j, covariance i j • (dg i ⊗ₜ[ℝ] dg j)) = 0
  simp only [map_sum, map_smul, secondVariation]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [smul_smul, mul_neg, div_mul_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num),
    neg_smul, neg_add_cancel]
