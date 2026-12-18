-- Prove2me | Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfield
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfield
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:37:43.974748+00:00
-- url     : https://prove2.me/theorems/1553e1a7-255a-573d-b5fa-bfea94b37976
-- title:
--   Theta Term Coefficient Sq Eq Monomial Subfield
-- statement:
--   Definitions and structural lemmas for Theta Term Coefficient Sq Eq Monomial Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermCoefficientSqEqMonomialSubfield.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSquaredThetaTermsTorusCoordinatesStatement
import Definitions.hex_cc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralExpressionValuesAtDescendedPointStatement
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
namespace GlobalTheory.USep.Coef
end GlobalTheory.USep.Coef


