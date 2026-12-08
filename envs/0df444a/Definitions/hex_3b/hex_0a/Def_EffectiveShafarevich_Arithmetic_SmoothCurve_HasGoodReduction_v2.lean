-- Prove2me | Definitions.hex_3b.hex_0a.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_HasGoodReduction_v2
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_HasGoodReduction_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:57.119498+00:00
-- url     : https://prove2.me/theorems/3b0a9ebd-21cf-555e-b005-6bcbf41d48d4
-- title:
--   Curve has good reduction at a valuation ring
-- statement:
--   A predicate saying a curve has a smooth proper model over a valuation subring $O$ whose generic fibre is the curve.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:75

import Mathlib
import Definitions.hex_6f.hex_88.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)

def HasGoodReduction (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))


