-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgIso.iso_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:42:28.739373+00:00
-- url     : https://prove2.me/submissions/78ac0bc6-ee1b-43fc-acac-4ac4ec7ee9de

import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_2d.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IsWeightOfIntertwine
import Theorems.hex_f7.hex_0f.Thm_GlobalTheory_CompanionTheory_RgIso_intertwine_symm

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
theorem _root_.solution {X Y : GMod n} : Iso X Y → Iso Y X := by
  rintro ⟨e, he⟩
  exact ⟨e.symm, intertwine_symm e he⟩
end GlobalTheory.CompanionTheory.RgIso
