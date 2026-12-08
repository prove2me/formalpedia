-- Prove2me | Definitions.hex_6f.hex_88.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_v2
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:15.345543+00:00
-- url     : https://prove2.me/theorems/6f881b3e-bff4-5f7e-8b2e-dd8b9f560217
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:52

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.EffectiveShafarevich.Arithmetic.SmoothCurve.smooth _root_.EffectiveShafarevich.Arithmetic.SmoothCurve.proper _root_.EffectiveShafarevich.Arithmetic.SmoothCurve.integral


