-- Prove2me | Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:09.382337+00:00
-- url     : https://prove2.me/theorems/bc8d1f32-e853-5818-9e97-62e43e989e30
-- title:
--   Smooth projective curve over a field
-- statement:
--   A curve over a field $F$: a scheme with a morphism to $\operatorname{Spec} F$ that is smooth of relative dimension 1, proper and geometrically integral.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:25

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
attribute [instance] _root_.BogomolovMiyaokaYau.Arithmetic.SmoothCurve.smooth _root_.BogomolovMiyaokaYau.Arithmetic.SmoothCurve.proper _root_.BogomolovMiyaokaYau.Arithmetic.SmoothCurve.integral


