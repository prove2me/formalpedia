-- Prove2me | solution 1 for Auto.aux_jumpBoundRhsRewrite
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:22:20.941295+00:00
-- url     : https://prove2.me/submissions/c25bcbad-f133-4b6c-b72e-bef973d2ae5b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (C G : ℝ) (hC : 0 ≤ C)
    (f : Fin n → X → ℂ)
    (hf : ∀ i, MemLp (f i) (2 * n : ℝ≥0∞) μ) :
    ENNReal.ofReal C * ENNReal.ofReal G *
        ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal
          (C * (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal) ^ 2) *
        ENNReal.ofReal G := by
  have h459 : ∏ i, eLpNorm (f i) (2 * n : ℝ≥0∞) μ ^ 2 =
      ENNReal.ofReal (∏ i, (eLpNorm (f i) (2 * n : ℝ≥0∞) μ).toReal ^ 2) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
    congr 1; funext i
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hf i).eLpNorm_ne_top]
  rw [h459, ENNReal.ofReal_mul hC, ← Finset.prod_pow]
  ring
