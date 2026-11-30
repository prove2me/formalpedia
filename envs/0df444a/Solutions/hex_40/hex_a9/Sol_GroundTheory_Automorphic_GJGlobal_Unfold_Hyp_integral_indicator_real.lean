-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.integral_indicator_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:18.954711+00:00
-- url     : https://prove2.me/submissions/2c1988c0-021d-40fd-8107-670d843d1b9e

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) (g : G) :
    ∫ X in D, E.indicator (1 : G → ℝ) (u (-X) * g) ∂ν = (weight ν u D E g).toReal := by
  have hm : Measurable (fun X : V => E.indicator (1 : G → ℝ) (u (-X) * g)) :=
    (measurable_one.indicator h.measurableSet_E).comp
      ((h.measurable.comp measurable_neg).mul_const g)
  refine (integral_eq_lintegral_of_nonneg_ae (f := fun X => E.indicator (1 : G → ℝ) (u (-X) * g))
    (Filter.Eventually.of_forall fun X => indicator_nonneg (fun _ _ => zero_le_one) _)
    hm.aestronglyMeasurable).trans ?_
  congr 1
  refine lintegral_congr fun X => ?_
  by_cases hX : u (-X) * g ∈ E <;> simp [hX]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
