-- Prove2me | Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMarkedFormPiecesRaysOfSimplicialCells
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMarkedFormPiecesRaysOfSimplicialCells
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:34.700979+00:00
-- url     : https://prove2.me/theorems/e0a38dab-db06-574c-82e2-997828f45ff0
-- title:
--   Exists Marked Form Pieces Rays Of Simplicial Cells
-- statement:
--   Definitions and structural lemmas for Exists Marked Form Pieces Rays Of Simplicial Cells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMarkedFormPiecesRaysOfSimplicialCells.lean

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_ad.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemilinearPullbackOfMarkedOrbitIndicatorStatement
import Definitions.hex_20.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDescendedRaysMarkedFormPiecesStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormPiecesInEveryCellConeStatement
import Definitions.hex_75.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellRayInConeOfMarkedFormPiecesStatement
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysAfterDroppingZeroCoordsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
namespace GlobalTheory.PolFan.OrbMark
end GlobalTheory.PolFan.OrbMark


