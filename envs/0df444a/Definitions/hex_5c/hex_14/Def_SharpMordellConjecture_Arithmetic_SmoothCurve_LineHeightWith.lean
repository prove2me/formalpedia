-- Prove2me | Definitions.hex_5c.hex_14.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_LineHeightWith
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_LineHeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:16.070001+00:00
-- url     : https://prove2.me/theorems/5c1424b0-a862-5bf7-8e85-1d6f9d014228
-- title:
--   Line height bound
-- statement:
--   A statement bounding the difference height of the roots of the divisor polynomial, per degree, by an expression in $a$, $b$, $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:391

import Mathlib
import Definitions.hex_52.hex_6b.Def_SharpMordellConjecture_Arithmetic_MilnorWood_diffHeight
import Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
import Definitions.hex_49.hex_f8.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsPolynomial
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

def LineHeightWith (n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) u f (α : Fin n → E) S, finrank ℚ F ≤ r → P.IsPolynomial u f →
  f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i)) → P.IsGoodOutside S → diffHeight α / finrank F E ≤ bound S a b B


