-- Prove2me | Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_QuadraticEquationOfDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_QuadraticEquationOfDerivative
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:57:33.277369+00:00
-- url     : https://prove2.me/theorems/b0ea8232-05aa-4135-995a-926316cb7503
-- title:
--   Quadratic Equation Of Derivative
-- statement:
--   Definitions and structural lemmas for Quadratic Equation Of Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/QuadraticEquationOfDerivative.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_86.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CurveHomExtOfDerivativeLieBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory.LieMultiple
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
end GlobalTheory.LieMultiple


