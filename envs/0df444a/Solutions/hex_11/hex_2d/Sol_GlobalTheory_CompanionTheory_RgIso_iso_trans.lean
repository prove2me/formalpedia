-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgIso.iso_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:40:32.625685+00:00
-- url     : https://prove2.me/submissions/1c8e5bfe-6e02-4046-ac6c-7be965373d1d

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgIso
open CompanionTheory.RgExh
open Formalism.REAL (GlRel qdet qminor Tm KHighest IsWeight)
open CompanionTheory.D.LK (LocFin IsMin)
open CompanionTheory.D.DSIC (KStab)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgIso
theorem _root_.solution {X Y Z : GMod n} : Iso X Y → Iso Y Z → Iso X Z := by
  rintro ⟨e, he⟩ ⟨f, hf⟩
  exact ⟨e.trans f, fun a b x => by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, hf]⟩
end GlobalTheory.CompanionTheory.RgIso
