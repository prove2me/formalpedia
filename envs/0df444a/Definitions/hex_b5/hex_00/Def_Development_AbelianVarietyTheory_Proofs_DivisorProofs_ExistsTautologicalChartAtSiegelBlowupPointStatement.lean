-- Prove2me | Definitions.hex_b5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartAtSiegelBlowupPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartAtSiegelBlowupPointStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T05:35:32.965084+00:00
-- url     : https://prove2.me/theorems/b500dc04-f4c5-5fd5-97bf-4fbab32dee1e
-- title:
--   Exists Tautological Chart At Siegel Blowup Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Tautological Chart At Siegel Blowup Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTautologicalChartAtSiegelBlowupPointStatement.lean

import Mathlib
import Definitions.hex_44.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartAtSiegelBlowupPoint
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


