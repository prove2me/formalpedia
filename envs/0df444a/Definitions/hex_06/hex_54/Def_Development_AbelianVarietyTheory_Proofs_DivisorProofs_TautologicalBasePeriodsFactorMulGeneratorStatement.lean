-- Prove2me | Definitions.hex_06.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalBasePeriodsFactorMulGeneratorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalBasePeriodsFactorMulGeneratorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:43:27.626927+00:00
-- url     : https://prove2.me/theorems/06540b39-dabc-5f49-a5aa-e0f2266745ec
-- title:
--   Tautological Base Periods Factor Mul Generator Statement
-- statement:
--   Definitions and structural lemmas for Tautological Base Periods Factor Mul Generator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TautologicalBasePeriodsFactorMulGeneratorStatement.lean

import Mathlib
import Definitions.hex_5e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalBasePeriodsFactorMulGenerator
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


