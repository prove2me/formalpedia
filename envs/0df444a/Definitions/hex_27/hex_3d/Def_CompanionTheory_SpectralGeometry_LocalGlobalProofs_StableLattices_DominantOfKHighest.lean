-- Prove2me | Definitions.hex_27.hex_3d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DominantOfKHighest
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DominantOfKHighest
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:58.719178+00:00
-- url     : https://prove2.me/theorems/273ddbd3-93ab-561d-a965-5bef209fbc5c
-- title:
--   Dominant Of KHighest
-- statement:
--   Definitions and structural lemmas for Dominant Of KHighest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DominantOfKHighest.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_9c.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPowEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.RgExhFarReg
open Finset
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (LocFin)
open PI.UpqRep (vNormSq rhoC nsq)
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RgExhFarReg


