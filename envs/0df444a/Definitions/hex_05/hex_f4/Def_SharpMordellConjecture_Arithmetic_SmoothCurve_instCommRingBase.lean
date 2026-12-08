-- Prove2me | Definitions.hex_05.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instCommRingBase
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_instCommRingBase
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:41.92198+00:00
-- url     : https://prove2.me/theorems/05f48d0c-b3ab-5e23-a8c8-52ae2f9c804c
-- title:
--   Commutative ring on the generic stalk
-- statement:
--   The instance giving the generic stalk of the base the structure of a commutative ring.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:491

import Mathlib
import Definitions.hex_c7.hex_ef.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Base

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))


