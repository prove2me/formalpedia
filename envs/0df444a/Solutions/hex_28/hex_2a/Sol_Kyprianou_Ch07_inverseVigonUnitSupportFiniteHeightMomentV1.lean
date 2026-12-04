-- Prove2me | solution 1 for Kyprianou.Ch07.inverseVigonUnitSupportFiniteHeightMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T16:23:54.004776+00:00
-- url     : https://prove2.me/submissions/4da5d0da-c3fa-4989-9b4f-25cfda18b91a

import Mathlib
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The inverse Vigon identity carries a unit upper bound on jumps to the ladder jump measure,
    and hence the latter has a finite first moment on the positive half-line. -/
theorem solution
    (Pi ν W : Measure ℝ) (η d : ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hSupport : Pi (Ioi (1:ℝ)) = 0)
    (hV : ∀ y : ℝ, 0 < y → ν (Ioi y) =
      ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) :
    ν (Ioi 1) = 0 ∧ (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ := by
  have hν : ν (Ioi 1) = 0 := by
    rw [hV 1 zero_lt_one]
    have hzero : ∀ᵐ z ∂W.restrict (Ici 0), Pi (Ioi (1+z)) = 0 := by
      filter_upwards [ae_restrict_mem (μ := W) (measurableSet_Ici : MeasurableSet (Ici (0:ℝ)))] with z hz
      apply le_antisymm _ bot_le
      calc
        Pi (Ioi (1+z)) ≤ Pi (Ioi 1) := measure_mono (by
          intro x hx
          exact lt_of_le_of_lt (by change (1:ℝ) ≤ 1+z; linarith [show 0 ≤ z from hz]) hx)
        _ = 0 := hSupport
    rw [lintegral_congr_ae hzero,lintegral_zero]
  refine ⟨hν,?_⟩
  have ha : ∀ᵐ x ∂ν, x ∉ Ioi (1:ℝ) := by
    rw [ae_iff]
    simp only [not_not]; exact hν
  have hb : ∀ᵐ x ∂ν.restrict (Ioi 0), ENNReal.ofReal x = ENNReal.ofReal (min 1 x) := by
    filter_upwards [ae_restrict_of_ae ha] with x hx
    have hx' : x ≤ 1 := le_of_not_gt hx
    rw [min_eq_right hx']
  rw [lintegral_congr_ae hb]
  exact hT.2.2.2.1
