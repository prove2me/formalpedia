-- Prove2me | Definitions.hex_90.hex_3b.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_v2
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:14.728871+00:00
-- url     : https://prove2.me/theorems/903b6ecc-2cf2-597f-99aa-b5c8deaf7c03
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:65

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.UniformMordellCountSharp.Arithmetic.SmoothCurve.smooth _root_.UniformMordellCountSharp.Arithmetic.SmoothCurve.proper _root_.UniformMordellCountSharp.Arithmetic.SmoothCurve.integral


