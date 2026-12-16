-- Prove2me | Definitions.hex_68.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_HermitianCongruentAndPositiveEigenvectorOfSignat
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_HermitianCongruentAndPositiveEigenvectorOfSignat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:21:34.999259+00:00
-- url     : https://prove2.me/theorems/6833061c-1ea7-518c-9413-55ba82dda9b3
-- title:
--   Hermitian Congruent And Positive Eigenvector Of Signat
-- statement:
--   Definitions and structural lemmas for Hermitian Congruent And Positive Eigenvector Of Signat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/HermitianCongruentAndPositiveEigenvectorOfSignat.lean

import Mathlib
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ComplexUniformizationSigOne
import Definitions.hex_93.hex_ba.Def_Development_AutomorphicArithmetic_RealSpanData_RealData
import Definitions.hex_26.hex_59.Def_Development_AutomorphicArithmetic_RealSpanData_JSpan
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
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


