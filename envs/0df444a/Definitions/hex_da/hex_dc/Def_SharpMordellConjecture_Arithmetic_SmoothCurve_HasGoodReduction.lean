-- Prove2me | Definitions.hex_da.hex_dc.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HasGoodReduction
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_HasGoodReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:52.146482+00:00
-- url     : https://prove2.me/theorems/dadc66e9-b907-593e-ae2e-a29cd2f7ab02
-- title:
--   Curve has good reduction at a valuation ring
-- statement:
--   A predicate saying a curve has a smooth proper model over a valuation subring $O$ whose generic fibre is the curve.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:276

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def HasGoodReduction (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))


