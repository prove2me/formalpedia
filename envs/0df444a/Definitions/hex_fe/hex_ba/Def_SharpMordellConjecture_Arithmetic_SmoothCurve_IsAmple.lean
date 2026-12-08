-- Prove2me | Definitions.hex_fe.hex_ba.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:00.781123+00:00
-- url     : https://prove2.me/theorems/feba04d9-ab1a-5158-bebc-f925fffd9078
-- title:
--   Ample function on a family
-- statement:
--   A predicate that a function-valued assignment $c$ is ample, so that local powers of $c$ separate points and open sets.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:529

import Mathlib
import Definitions.hex_33.hex_6c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsUnitAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def IsAmple {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ IsUnitAt y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ Common.Arithmetic.SmoothCurve.localRing z ∧ (IsUnitAt z (s / c z ^ m) → z ∈ O)


