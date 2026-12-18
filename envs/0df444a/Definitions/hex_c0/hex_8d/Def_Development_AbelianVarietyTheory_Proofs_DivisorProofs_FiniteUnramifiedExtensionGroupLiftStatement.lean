-- Prove2me | Definitions.hex_c0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLiftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:53:18.600542+00:00
-- url     : https://prove2.me/theorems/c08d1eb2-02db-5fae-b1e4-dbae5903dfa6
-- title:
--   Finite Unramified Extension Group Lift Statement
-- statement:
--   Definitions and structural lemmas for Finite Unramified Extension Group Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnramifiedExtensionGroupLiftStatement.lean

import Mathlib
import Definitions.hex_a4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnramifiedExtensionGroupLift
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


