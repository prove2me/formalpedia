-- Prove2me | solution 1 for RoughSurfaceScattering.vCorr_away_h1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:34:39.361521+00:00
-- url     : https://prove2.me/submissions/f6cef062-9e61-4558-8267-a942e62297d4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_b0.hex_08.Thm_RoughSurfaceScattering_vCorr_c1_bound_away

open MeasureTheory
open RoughSurfaceScattering

/-- A function whose value and gradient are bounded by `b` on a set `E` of finite measure has
`H¹(E)` norm at most `√(3|E|) b`. -/
lemma vah_h1_of_bound (E : Set R2) (hE : volume E ≠ ⊤) (P : R2 → ℂ) (b : ℝ) (hb0 : 0 ≤ b)
    (h1 : ∀ x ∈ E, ‖P x‖ ≤ b) (h2 : ∀ x ∈ E, ‖fderiv ℝ P x‖ ≤ b) :
    h1Norm E P ≤ ENNReal.ofReal (Real.sqrt (3 * (volume E).toReal) * b) := by
  set V := (volume E).toReal
  have hpt : ∀ x ∈ E, ‖P x‖ₑ ^ 2 + ‖fderiv ℝ P x (EuclideanSpace.single 0 1)‖ₑ ^ 2 +
      ‖fderiv ℝ P x (EuclideanSpace.single 1 1)‖ₑ ^ 2 ≤ 3 * ENNReal.ofReal b ^ 2 := by
    intro x hx
    have e1 : ‖P x‖ₑ ≤ ENNReal.ofReal b := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h1 x hx)
    have e2 : ∀ i : Fin 2, ‖fderiv ℝ P x (EuclideanSpace.single i 1)‖ₑ ≤ ENNReal.ofReal b := by
      intro i
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_trans (ContinuousLinearMap.le_opNorm _ _) ?_)
      rw [EuclideanSpace.norm_single, norm_one, mul_one]
      exact h2 x hx
    calc _ ≤ ENNReal.ofReal b ^ 2 + ENNReal.ofReal b ^ 2 + ENNReal.ofReal b ^ 2 := by
          gcongr
          · exact e2 0
          · exact e2 1
      _ = 3 * ENNReal.ofReal b ^ 2 := by ring
  have hint : ∫⁻ x in E, (‖P x‖ₑ ^ 2 + ‖fderiv ℝ P x (EuclideanSpace.single 0 1)‖ₑ ^ 2 +
      ‖fderiv ℝ P x (EuclideanSpace.single 1 1)‖ₑ ^ 2) ≤ 3 * ENNReal.ofReal b ^ 2 * volume E := by
    calc _ ≤ ∫⁻ x in E, 3 * ENNReal.ofReal b ^ 2 := setLIntegral_mono measurable_const hpt
      _ = _ := setLIntegral_const _ _
  have hrw : 3 * ENNReal.ofReal b ^ 2 * volume E = ENNReal.ofReal (3 * b ^ 2 * V) := by
    have e1 : ENNReal.ofReal (3 * b ^ 2 * V) = ENNReal.ofReal (3 * b ^ 2) * ENNReal.ofReal V :=
      ENNReal.ofReal_mul (by positivity)
    have e2 : ENNReal.ofReal (3 * b ^ 2) = ENNReal.ofReal 3 * ENNReal.ofReal (b ^ 2) :=
      ENNReal.ofReal_mul (by norm_num)
    rw [e1, e2, ENNReal.ofReal_toReal hE, ENNReal.ofReal_pow hb0]
    norm_num
  unfold h1Norm
  calc _ ≤ ENNReal.ofReal (3 * b ^ 2 * V) ^ (1 / 2 : ℝ) := by
        rw [← hrw]; exact ENNReal.rpow_le_rpow hint (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (3 * b ^ 2 * V)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow]
    _ = ENNReal.ofReal (Real.sqrt (3 * V) * b) := by
        congr 1
        have : 3 * b ^ 2 * V = b ^ 2 * (3 * V) := by ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb0]
        ring

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2))
              (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by
  obtain ⟨δ0, hδ0, H⟩ := vCorr_c1_bound_away f hf lam hlam0 hlam1 hf2 μ s0
  refine ⟨δ0, hδ0, fun δ hδ hδ' D0 hD0 hb hs => ?_⟩
  obtain ⟨C, hC⟩ := H δ hδ hδ' D0 hD0 hb hs
  set E := D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2)
  have hE : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.diff_subset) hD0.2.2.1.measure_lt_top).ne
  refine ⟨Real.sqrt (3 * (volume E).toReal) * max C 0, fun j hj => ?_⟩
  exact vah_h1_of_bound E hE _ (max C 0) (le_max_right _ _)
    (fun x hx => le_trans (hC j hj x hx).1 (le_max_left _ _))
    (fun x hx => le_trans (hC j hj x hx).2 (le_max_left _ _))
