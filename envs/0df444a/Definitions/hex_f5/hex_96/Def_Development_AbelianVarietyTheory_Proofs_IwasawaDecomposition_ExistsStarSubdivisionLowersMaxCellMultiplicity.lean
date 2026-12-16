-- Prove2me | Definitions.hex_f5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicity
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionLowersMaxCellMultiplicity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:17:49.893691+00:00
-- url     : https://prove2.me/theorems/f596f577-4b1e-5051-9db3-66570a682312
-- title:
--   Exists Star Subdivision Lowers Max Cell Multiplicity
-- statement:
--   Definitions and structural lemmas for Exists Star Subdivision Lowers Max Cell Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionLowersMaxCellMultiplicity.lean

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_af.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFanStatement
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCellsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.PolFan
section Main
variable {O : Type} [CommRing O] {bar : O → O}
end Main
end GlobalTheory.PolFan


