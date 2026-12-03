-- Prove2me | solution 1 for RoughSurfaceScattering.itp_small_domain_l2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T06:46:01.01947+00:00
-- url     : https://prove2.me/submissions/65fa7bf7-3780-4366-8d53-6db51c3d8559
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_10.hex_37.Thm_RoughSurfaceScattering_itp_small_domain_l2_local

open MeasureTheory
open RoughSurfaceScattering



theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (lam : ℝ) (hlam : 0 < lam ∧ lam ≤ 1)
    (hf' : IsC2Lambda lam f) (s0 k1 k2 : ℝ) (hk1 : 0 < k1) (hk2 : 0 < k2) (hk : k1 ≠ k2) :
    ∃ δ1 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ1 →
      ∃ D0 : Set R2, IsC2LambdaDomain lam D0 ∧
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 ∧ D0 ⊆ Dminus f ∧
        ∃ C : ℝ, ∀ (V W : R2 → ℂ) (DV DW : R2 → (R2 →L[ℝ] ℂ)),
          ContDiffOn ℝ 2 V D0 → ContDiffOn ℝ 2 W D0 →
          IsHelmholtzOn D0 k1 V → IsHelmholtzOn D0 k2 W →
          IsC1On (closure D0 ∩ Metric.ball (gpt f s0) (2 * δ)) V DV →
          IsC1On (closure D0 ∩ Metric.ball (gpt f s0) (2 * δ)) W DW →
          (∀ s, gpt f s ∈ Metric.ball (gpt f s0) (2 * δ) → V (gpt f s) = W (gpt f s) ∧
            DV (gpt f s) (normal f s) = DW (gpt f s) (normal f s)) →
          l2Norm D0 V + l2Norm D0 W ≤ ENNReal.ofReal C *
            (h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2)) V +
              h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2)) W) := by
  obtain ⟨δ1, hδ1, h⟩ := itp_small_domain_l2_local f hf lam hlam hf' s0 k1 k2 hk1 hk2 hk
  refine ⟨δ1, hδ1, fun δ hδ hδ' => ?_⟩
  obtain ⟨D0, a, b, c, -, e⟩ := h δ hδ hδ'
  exact ⟨D0, a, b, c, e⟩
