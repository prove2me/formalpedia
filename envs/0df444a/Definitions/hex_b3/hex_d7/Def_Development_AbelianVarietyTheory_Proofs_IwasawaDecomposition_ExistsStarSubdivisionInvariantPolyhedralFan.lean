-- Prove2me | Definitions.hex_b3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:18:34.903338+00:00
-- url     : https://prove2.me/theorems/b3d725ea-fd23-5926-b9d2-07bac3a0ca4d
-- title:
--   Exists Star Subdivision Invariant Polyhedral Fan
-- statement:
--   Definitions and structural lemmas for Exists Star Subdivision Invariant Polyhedral Fan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionInvariantPolyhedralFan.lean

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_f1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionDepthHostFixingAutInvariantStatement
import Definitions.hex_78.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionFunctionIntegralStrictlyConStatement
import Definitions.hex_4e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionFunctionLinearOnCellsStatement
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellMemStarConeOrCentrelessStatement
import Definitions.hex_c7.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyFanOfStarSubdivisionCellsStatement
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionSubordinateToFanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
namespace GlobalTheory.PolFan
end GlobalTheory.PolFan


