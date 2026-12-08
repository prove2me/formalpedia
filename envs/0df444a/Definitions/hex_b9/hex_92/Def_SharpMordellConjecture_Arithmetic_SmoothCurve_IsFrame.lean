-- Prove2me | Definitions.hex_b9.hex_92.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsFrame
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsFrame
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:45.46973+00:00
-- url     : https://prove2.me/theorems/b9921865-97be-54d9-8b73-4ef437304a30
-- title:
--   Frame of functions at a point
-- statement:
--   A predicate that $u$ times each function is regular at a point and $u$ times some function is a unit there.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:480

import Mathlib
import Definitions.hex_33.hex_6c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsUnitAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsFrame {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ Common.Arithmetic.SmoothCurve.localRing y) ∧ ∃ i, IsUnitAt y (u * s i)


