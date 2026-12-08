-- Prove2me | Definitions.hex_fe.hex_0b.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraBaseCarrierFunctionField
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraBaseCarrierFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:47.822792+00:00
-- url     : https://prove2.me/theorems/fe0b74b1-7e72-59d2-b7b7-f2e4b7716ddd
-- title:
--   Algebra structure on the function field
-- statement:
--   The instance making the function field of $X$ an algebra over the generic stalk of the base.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:493

import Mathlib
import Definitions.hex_05.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instCommRingBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra


