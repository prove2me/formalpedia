-- Prove2me | Definitions.hex_8d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalIntegralHolds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalIntegralHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T05:58:16.910718+00:00
-- url     : https://prove2.me/theorems/8d28a9da-1e1a-5662-860f-a3b344909c5a
-- title:
--   Siegel Toroidal Integral Holds
-- statement:
--   Definitions and structural lemmas for Siegel Toroidal Integral Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalIntegralHolds.lean

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_4d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelIntegralToroidalOfPolarisedChartsForFanStatement
import Definitions.hex_3a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedChartsStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


