-- Prove2me | Definitions.hex_b3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointLiftsToLowerBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointLiftsToLowerBaseStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:37:46.282319+00:00
-- url     : https://prove2.me/theorems/b3315575-6582-5fbc-bdad-4148f7d2b782
-- title:
--   Siegel Fibre Power Point Lifts To Lower Base Statement
-- statement:
--   Definitions and structural lemmas for Siegel Fibre Power Point Lifts To Lower Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFibrePowerPointLiftsToLowerBaseStatement.lean

import Mathlib
import Definitions.hex_82.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointLiftsToLowerBase
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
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


