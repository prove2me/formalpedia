-- Prove2me | Definitions.hex_06.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyRefinedFanPullback
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyRefinedFanPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:28:11.713269+00:00
-- url     : https://prove2.me/theorems/06693a75-6c11-58e2-b4df-e09b7acce34c
-- title:
--   Siegel Family Refined Fan Pullback
-- statement:
--   Definitions and structural lemmas for Siegel Family Refined Fan Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyRefinedFanPullback.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTamePolyhedralFan
import Definitions.hex_66.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfCoordinateSquaresStatement
import Definitions.hex_a8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryDivisorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
namespace GlobalTheory.SiegLoc
end GlobalTheory.SiegLoc


