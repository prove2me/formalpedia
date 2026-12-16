-- Prove2me | Definitions.hex_b4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointEqOfMatchingLowerData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFibrePowerPointEqOfMatchingLowerData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:06:37.12595+00:00
-- url     : https://prove2.me/theorems/b4cb2ce9-2fc3-5ef5-996f-0a9dc84fd74f
-- title:
--   Siegel Fibre Power Point Eq Of Matching Lower Data
-- statement:
--   Definitions and structural lemmas for Siegel Fibre Power Point Eq Of Matching Lower Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFibrePowerPointEqOfMatchingLowerData.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTorusPartEqOfEquivSameLatticeStatement
import Definitions.hex_16.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPresentationsSamePolarisationLevelStatement
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj


