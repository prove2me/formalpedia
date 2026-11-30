-- Prove2me | solution 1 for Kyprianou.Ch05.finiteNonnegativeSumMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:05:47.065799+00:00
-- url     : https://prove2.me/submissions/f4f29b97-c122-4ec7-9d62-125c7d397922


import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Finite real sum mean identifies nonnegative jump moment -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (J : Omega → ENNReal) (d : Real) (hd : 0 ≤ d)
    (hfin : ∀ᵐ w ∂P, J w ≠ ⊤)
    (hint : Integrable (fun w => d + (J w).toReal) P) :
    ENNReal.ofReal (∫ w, (d + (J w).toReal) ∂P) =
      ENNReal.ofReal d + ∫⁻ w, J w ∂P := by
  have hn : 0 ≤ᵐ[P] (fun w => d + (J w).toReal) :=
    Filter.Eventually.of_forall fun w => add_nonneg hd ENNReal.toReal_nonneg
  rw [ofReal_integral_eq_lintegral_ofReal hint hn]
  have he : (fun w => ENNReal.ofReal (d + (J w).toReal)) =ᵐ[P]
      (fun w => ENNReal.ofReal d + J w) := by
    filter_upwards [hfin] with w hw
    rw [ENNReal.ofReal_add hd ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw]
  rw [lintegral_congr_ae he]
  have hj : AEMeasurable J P := by
    have h := ENNReal.measurable_ofReal.comp_aemeasurable
      (hint.sub (integrable_const d)).aemeasurable
    apply h.congr
    filter_upwards [hfin] with w hw
    simp [ENNReal.ofReal_toReal hw]
  rw [lintegral_add_left measurable_const]
  simp
