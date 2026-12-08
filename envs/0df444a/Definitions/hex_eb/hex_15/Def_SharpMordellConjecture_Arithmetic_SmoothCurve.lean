-- Prove2me | Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:11.590635+00:00
-- url     : https://prove2.me/theorems/eb151aba-3b2f-51a1-9343-ef58b42c8ae6
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:251

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.smooth _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.proper _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.integral


