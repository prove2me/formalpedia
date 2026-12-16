-- Prove2me | Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryPullback
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:20:45.731307+00:00
-- url     : https://prove2.me/theorems/49f44ec7-4276-51d6-a87a-78b41f926a70
-- title:
--   Siegel Family Boundary Pullback
-- statement:
--   Definitions and structural lemmas for Siegel Family Boundary Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelFamilyBoundaryPullback.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicMapLocalizationStatement
import Definitions.hex_c9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBaseChangeModelStatement
import Definitions.hex_13.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelFiniteStatement
import Definitions.hex_4c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalModelProjectiveFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
namespace GlobalTheory.SiegLoc
end GlobalTheory.SiegLoc


