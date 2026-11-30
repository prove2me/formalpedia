-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.VolumeFunction.map_count_equiv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:32.741585+00:00
-- url     : https://prove2.me/submissions/403f855c-203d-46b0-a848-bb9e88013dd1

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_fb.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_QuotIntegralMulRight
import Mathlib.Tactic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
set_option maxHeartbeats 1000000

section
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.VolumeFunction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4

theorem aux_map {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [Countable H]
    (e : H ≃ H) : Measure.map e (Measure.count : Measure H) = Measure.count := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (measurable_of_countable _) hs]
  have : (e : H → H) ⁻¹' s = e.symm '' s := (e.image_symm_eq_preimage s).symm
  rw [this, Measure.count_injective_image e.symm.injective]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.VolumeFunction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
theorem _root_.solution {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H] [Countable H]
    (e : H ≃ H) : Measure.map e (Measure.count : Measure H) = Measure.count  := by
  exact aux_map e

