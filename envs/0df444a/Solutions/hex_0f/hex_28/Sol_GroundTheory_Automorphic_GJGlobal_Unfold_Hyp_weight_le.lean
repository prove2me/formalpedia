-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:33.616197+00:00
-- url     : https://prove2.me/submissions/d22a2462-5c11-40f4-8e41-f2daf7feda5e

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
omit [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V] [ν.IsAddLeftInvariant]
  [ν.IsNegInvariant] [SFinite ν] [Countable Λ] [Countable L]
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (g : G) : weight ν u D E g ≤ ν D := by
  calc weight ν u D E g ≤ ∫⁻ _ in D, 1 ∂ν :=
        lintegral_mono fun X => indicator_le_self' (fun _ _ => zero_le_one) _
    _ = ν D := by simp
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
