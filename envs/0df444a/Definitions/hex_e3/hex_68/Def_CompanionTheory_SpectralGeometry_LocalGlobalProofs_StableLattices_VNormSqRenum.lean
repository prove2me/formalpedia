-- Prove2me | Definitions.hex_e3.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VNormSqRenum
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VNormSqRenum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:52:48.543731+00:00
-- url     : https://prove2.me/theorems/e36839d1-f092-55c7-9c04-f2a34602d7d1
-- title:
--   VNorm Sq Renum
-- statement:
--   Definitions and structural lemmas for VNorm Sq Renum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VNormSqRenum.lean

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.RgFarRen
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight qdet qminor Tm sgn)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (LocFin)
open PI.UpqRep (vNormSq rhoC nsq)
variable {n : ℕ}
end GlobalTheory.CompanionTheory.RgFarRen


