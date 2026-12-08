-- Prove2me | Definitions.hex_31.hex_9e.Def_EffectiveMordell_HasModel
-- name    : EffectiveMordell_HasModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:20.963483+00:00
-- url     : https://prove2.me/theorems/319e1cde-6e2f-5a3e-81b5-9f68b8832854
-- title:
--   Plane model of a smooth curve
-- statement:
--   A predicate on a polynomial: it is irreducible and defines, with two generators, the function field of a smooth curve of genus at least 2.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:109

import Mathlib
import Definitions.hex_c8.hex_02.Def_EffectiveMordell_Arithmetic_SmoothCurve_PlaneGenus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell

open Arithmetic MvPolynomial IntermediateField in
def HasModel (G : MvPolynomial (Fin 2) Common.Arithmetic.PlaneModel.AlgebraicNumbers) : Prop := Irreducible G ∧
  ∃ (C : SmoothCurve Common.Arithmetic.PlaneModel.AlgebraicNumbers) (x y : C.field), Transcendental Common.Arithmetic.PlaneModel.AlgebraicNumbers x ∧ Common.Arithmetic.PlaneModel.AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus


