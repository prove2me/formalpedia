-- Prove2me | Definitions.hex_6e.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasEtaleReduction
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_HasEtaleReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.608184+00:00
-- url     : https://prove2.me/theorems/6e85c534-631d-5ee9-b051-e814ebf6cf64
-- title:
--   Curve has etale reduction
-- statement:
--   A predicate that a curve over $F$ extends to a smooth proper scheme over a valuation ring so that the given set of points reduces to an etale closed subscheme.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:326

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries
variable {F : Type} [Field F]

def HasEtaleReduction (C : SmoothCurve F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T


