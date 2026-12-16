-- Prove2me | Definitions.hex_e5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApproxStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApproxStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:43:00.235952+00:00
-- url     : https://prove2.me/theorems/e5cad7bd-c5d0-58d8-b25c-112c8cfa7054
-- title:
--   Exists Ideal Sheaf Pullback Eq Divisor Of Approx Statement
-- statement:
--   Definitions and structural lemmas for Exists Ideal Sheaf Pullback Eq Divisor Of Approx Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafPullbackEqDivisorOfApproxStatement.lean

import Mathlib
import Definitions.hex_e9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafPullbackEqDivisorOfApprox
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor


