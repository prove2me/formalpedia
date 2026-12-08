-- Prove2me | Definitions.hex_d4.hex_33.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:56.317258+00:00
-- url     : https://prove2.me/theorems/d433c269-7b4c-5691-b97f-42242c9b7148
-- title:
--   Pointed family of curves
-- statement:
--   A structure extending a nodal family with an etale closed subscheme and a function-valued assignment that locally generates its ideal.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:533

import Mathlib
import Definitions.hex_23.hex_67.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_NodalFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

structure PointedFamily : Type 1 extends NodalFamily where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  equation : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, IsUnitAt w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)
attribute [instance] _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.closed _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.etale


