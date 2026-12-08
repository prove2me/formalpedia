-- Prove2me | Definitions.hex_29.hex_38.Def_UniformMordellCount_Arithmetic_SmoothCurve_v2
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:16.901589+00:00
-- url     : https://prove2.me/theorems/29381ecf-0589-5f6d-8b48-85dd0967e719
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:37

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.UniformMordellCount.Arithmetic.SmoothCurve.smooth _root_.UniformMordellCount.Arithmetic.SmoothCurve.proper _root_.UniformMordellCount.Arithmetic.SmoothCurve.integral


