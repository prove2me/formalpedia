-- Prove2me | Definitions.hex_7f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsForFan
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsForFan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:35:18.851292+00:00
-- url     : https://prove2.me/theorems/7fa134ac-27a2-5165-9a66-823ce8ffa99e
-- title:
--   Siegel Integral Toroidal Of Polarised Charts For Fan
-- statement:
--   Definitions and structural lemmas for Siegel Integral Toroidal Of Polarised Charts For Fan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelIntegralToroidalOfPolarisedChartsForFan.lean

import Mathlib
import Definitions.hex_d3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsStatement
import Definitions.hex_4c.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantSmoothProjFanNoSelfIntersectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


