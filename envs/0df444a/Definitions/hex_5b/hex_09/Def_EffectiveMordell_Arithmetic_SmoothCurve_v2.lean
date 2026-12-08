-- Prove2me | Definitions.hex_5b.hex_09.Def_EffectiveMordell_Arithmetic_SmoothCurve_v2
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:13.335531+00:00
-- url     : https://prove2.me/theorems/5b09e5bf-f362-5667-90b8-7437e1203dca
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:72

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.EffectiveMordell.Arithmetic.SmoothCurve.smooth _root_.EffectiveMordell.Arithmetic.SmoothCurve.proper _root_.EffectiveMordell.Arithmetic.SmoothCurve.integral


