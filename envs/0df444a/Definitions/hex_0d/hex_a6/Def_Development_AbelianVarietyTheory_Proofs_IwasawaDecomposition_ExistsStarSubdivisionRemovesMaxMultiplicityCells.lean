-- Prove2me | Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCells
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCells
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:15:07.957802+00:00
-- url     : https://prove2.me/theorems/0da69518-ab39-5ccf-ac37-ca490ff30521
-- title:
--   Exists Star Subdivision Removes Max Multiplicity Cells
-- statement:
--   Definitions and structural lemmas for Exists Star Subdivision Removes Max Multiplicity Cells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionRemovesMaxMultiplicityCells.lean

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFanStatement
import Definitions.hex_81.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantOrbitCentreMarkingPolyFanStatement
import Definitions.hex_d1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantLabellingStatement
import Definitions.hex_44.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionNoNewCellOfMaximalMultiplicityFanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan
end GlobalTheory.PolFan


