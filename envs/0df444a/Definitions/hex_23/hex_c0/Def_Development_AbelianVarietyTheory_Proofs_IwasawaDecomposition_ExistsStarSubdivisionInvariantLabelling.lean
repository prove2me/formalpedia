-- Prove2me | Definitions.hex_23.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantLabelling
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantLabelling
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:07.895736+00:00
-- url     : https://prove2.me/theorems/23c03033-52ec-5f50-b6ae-b1c5b1a301a2
-- title:
--   Exists Star Subdivision Invariant Labelling
-- statement:
--   Definitions and structural lemmas for Exists Star Subdivision Invariant Labelling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionInvariantLabelling.lean

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_04.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarLabEvalZOfEqOne
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcell
import Definitions.hex_f7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan.StarLab
end GlobalTheory.PolFan.StarLab


