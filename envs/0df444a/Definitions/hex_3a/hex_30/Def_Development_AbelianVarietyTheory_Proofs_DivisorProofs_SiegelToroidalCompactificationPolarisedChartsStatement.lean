-- Prove2me | Definitions.hex_3a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedChartsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedChartsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:52:56.181872+00:00
-- url     : https://prove2.me/theorems/3a3098ac-7035-58a9-afb7-952808e1989a
-- title:
--   Siegel Toroidal Compactification Polarised Charts Statement
-- statement:
--   Definitions and structural lemmas for Siegel Toroidal Compactification Polarised Charts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalCompactificationPolarisedChartsStatement.lean

import Mathlib
import Definitions.hex_58.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedCharts
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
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


