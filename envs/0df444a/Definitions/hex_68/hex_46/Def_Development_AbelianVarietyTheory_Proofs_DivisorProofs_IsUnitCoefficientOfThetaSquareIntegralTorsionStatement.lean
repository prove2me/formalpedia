-- Prove2me | Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitCoefficientOfThetaSquareIntegralTorsionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitCoefficientOfThetaSquareIntegralTorsionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:43:19.798867+00:00
-- url     : https://prove2.me/theorems/6846c876-65ec-5f5b-9294-0a6a03afa18d
-- title:
--   Is Unit Coefficient Of Theta Square Integral Torsion Statement
-- statement:
--   Definitions and structural lemmas for Is Unit Coefficient Of Theta Square Integral Torsion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitCoefficientOfThetaSquareIntegralTorsionStatement.lean

import Mathlib
import Definitions.hex_cf.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitCoefficientOfThetaSquareIntegralTorsion
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.Poinc.Sep.Frames GlobalTheory.UT.CoefBasic


