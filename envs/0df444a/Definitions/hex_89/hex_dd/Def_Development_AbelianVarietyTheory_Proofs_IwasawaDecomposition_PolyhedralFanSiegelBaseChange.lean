-- Prove2me | Definitions.hex_89.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralFanSiegelBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyhedralFanSiegelBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:58.867587+00:00
-- url     : https://prove2.me/theorems/89dd3224-78d5-5962-a75e-bdacca8632c0
-- title:
--   Polyhedral Fan Siegel Base Change
-- statement:
--   Definitions and structural lemmas for Polyhedral Fan Siegel Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolyhedralFanSiegelBaseChange.lean

import Mathlib
import Definitions.hex_82.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelAtOfKnownTheorem
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_e7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryPullbackStatement
import Definitions.hex_ce.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyRefinedFanPullbackStatement
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyPolarizationAmpleStatement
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


