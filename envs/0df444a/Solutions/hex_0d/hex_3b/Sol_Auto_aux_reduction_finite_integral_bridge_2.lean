-- Prove2me | solution 2 for Auto.aux_reduction_finite_integral_bridge
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:45:38.048858+00:00
-- url     : https://prove2.me/submissions/3bb1d0dc-51c8-40be-90f7-1b736768f0d4

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{α : Type*} (Q : Finset α)
    (C : ℝ) (rho H : ℝ → ℝ) (B : α → ℝ → ℝ)
    (_hC : 0 ≤ C) (hrho : ∀ p, 0 ≤ rho p) (hH : ∀ p, 0 ≤ H p)
    (hbound : ∀ p, H p ≤ C * ∑ q ∈ Q, B q p)
    (hint : ∀ q ∈ Q, Integrable (fun p : ℝ => rho p * B q p)) :
    (∫ p : ℝ, rho p * H p) ≤
      C * ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p := by
  have hint2 : Integrable (fun p : ℝ => rho p * (C * ∑ q ∈ Q, B q p)) := by
    have : (fun p : ℝ => rho p * (C * ∑ q ∈ Q, B q p)) = fun p => C * ∑ q ∈ Q, rho p * B q p := by
      funext p; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; funext q; ring
    rw [this]
    exact (integrable_finset_sum Q hint).const_mul C
  calc (∫ p : ℝ, rho p * H p) ≤ ∫ p : ℝ, rho p * (C * ∑ q ∈ Q, B q p) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_) hint2
          (Filter.Eventually.of_forall fun p => ?_)
        · exact mul_nonneg (hrho p) (hH p)
        · exact mul_le_mul_of_nonneg_left (hbound p) (hrho p)
    _ = C * ∑ q ∈ Q, ∫ p : ℝ, rho p * B q p := by
        have : (fun p : ℝ => rho p * (C * ∑ q ∈ Q, B q p)) = fun p => C * ∑ q ∈ Q, rho p * B q p := by
          funext p; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; funext q; ring
        rw [this, integral_const_mul, integral_finset_sum Q hint]
