-- Prove2me | Definitions.hex_96.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CommutantEqRangeActOnAndInjective
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CommutantEqRangeActOnAndInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:55.478245+00:00
-- url     : https://prove2.me/theorems/965d8ff9-3f47-54a8-bd68-151f24340b63
-- title:
--   Commutant Eq Range Act On And Injective
-- statement:
--   Definitions and structural lemmas for Commutant Eq Range Act On And Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CommutantEqRangeActOnAndInjective.lean

import Mathlib
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Definitions.hex_93.hex_ba.Def_Development_AutomorphicArithmetic_RealSpanData_RealData
import Definitions.hex_26.hex_59.Def_Development_AutomorphicArithmetic_RealSpanData_JSpan
import Definitions.hex_92.hex_03.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSumBaseChangeOfCommuteBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField Matrix
open IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct Classical ComplexOrder
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.DiscreteGroups.LocalClassField
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKCx GlobalTheory.PELU
attribute [local instance] Over.cartesianMonoidalCategory
open UpperTheory.ComplexUniformization


