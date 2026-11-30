-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.VolumeFunction.count_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:53:34.256164+00:00
-- url     : https://prove2.me/submissions/4d53cd56-6cad-42d3-ae14-8d7622d2219a

import Definitions.hex_d4.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_OneVanish
import Definitions.hex_fb.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_QuotIntegralMulRight
import Mathlib.Tactic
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
theorem _root_.solution {H : Type*} [Group H] [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H]
    [MeasurableSingletonClass H] [Countable H] : (Measure.count : Measure H).IsHaarMeasure  := by
  haveI : (Measure.count : Measure H).IsMulLeftInvariant := ⟨fun g => aux_map (Equiv.mulLeft g)⟩
  haveI : IsFiniteMeasureOnCompacts (Measure.count : Measure H) :=
    ⟨fun K hK => by
      have : K.Finite := hK.finite_of_discrete
      exact Measure.count_apply_lt_top.mpr this⟩
  haveI : (Measure.count : Measure H).IsOpenPosMeasure := by
    refine ⟨fun U _ hU => ?_⟩
    obtain ⟨x, hx⟩ := hU
    intro h
    have : U = ∅ := Measure.count_eq_zero_iff.mp h
    rw [this] at hx
    exact hx
  exact {}

