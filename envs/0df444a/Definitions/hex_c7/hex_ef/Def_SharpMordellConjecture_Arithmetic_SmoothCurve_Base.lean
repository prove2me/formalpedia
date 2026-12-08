-- Prove2me | Definitions.hex_c7.hex_ef.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Base
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Base
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:56.282137+00:00
-- url     : https://prove2.me/theorems/c7ef7c3f-93e3-5170-b6be-089bca44f5a4
-- title:
--   Generic stalk of the base
-- statement:
--   The type of the stalk of the base scheme at the image of the generic point of $X$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:489

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))


