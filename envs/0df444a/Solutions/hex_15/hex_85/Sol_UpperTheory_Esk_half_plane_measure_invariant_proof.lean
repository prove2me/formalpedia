-- Prove2me | solution 1 for UpperTheory.Esk.half_plane_measure_invariant_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:24:36.605191+00:00
-- url     : https://prove2.me/submissions/f12f0a8a-92cb-4032-850c-54bd370afbc4

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
import Theorems.hex_9c.hex_f0.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_openEmb
import Theorems.hex_90.hex_8d.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_measEmb
import Theorems.hex_98.hex_31.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_key
import Theorems.hex_6c.hex_b5.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_vol_def
import Theorems.hex_8b.hex_79.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_vol_eq
import Theorems.hex_45.hex_79.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_image_pre
import Theorems.hex_de.hex_86.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_cont
import Theorems.hex_b2.hex_23.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_meas_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk
open HalfPlaneMeasureLemmas
namespace UpperTheory.Esk
theorem _root_.solution : B1a := by
  have : LocallyCompactSpace P := openEmb.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts (Measure.comap val volume) := .comap' _ openEmb.continuous measEmb
  have : SigmaFinite (Measure.comap val volume) := inferInstance
  refine ⟨?_, ?_, fun g => ⟨cont g, ?_⟩⟩
  · rw [vol_def]
    exact SigmaFinite.withDensity_ofReal _
  · have : (Measure.comap val volume).IsOpenPosMeasure := Measure.IsOpenPosMeasure.comap _ openEmb
    refine ⟨fun A hA hne => ?_⟩
    rw [vol_def, Ne, withDensity_apply_eq_zero meas_rho]
    have : {x : P | rho (val x) ≠ 0} ∩ A = A := by
      refine Set.inter_eq_right.2 (fun x _ => ?_)
      have := x.2
      simp only [Set.mem_ofPred_eq, rho, val, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    rw [this]
    exact hA.measure_ne_zero _ hne
  · refine ⟨(cont g).measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply (cont g).measurable hs, vol_eq _ ((cont g).measurable hs), vol_eq _ hs,
      image_pre, key _ (measEmb.measurableSet_image.2 hs)]
    rintro _ ⟨p, -, rfl⟩
    exact p.2
end UpperTheory.Esk
