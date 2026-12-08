-- Prove2me | Definitions.hex_85.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_DiscLe
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_DiscLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:20.291355+00:00
-- url     : https://prove2.me/theorems/8539aa9b-518b-53f9-923e-dfdfa455988c
-- title:
--   Discriminant height bound for a pair
-- statement:
--   A predicate that a real number $h$ bounds the difference heights of roots of divisor polynomials and the divisor heights of ideals attached to a pair.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:638

import Mathlib
import Definitions.hex_43.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightLe
import Definitions.hex_52.hex_6b.Def_SharpMordellConjecture_Arithmetic_MilnorWood_diffHeight
import Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
import Definitions.hex_49.hex_f8.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsPolynomial
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField Polynomial

def Pair.DiscLe {F : Type} [Field F] [NumberField F] (P : Pair F) (h : ℝ) : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] u f (n : ℕ) (α : Fin n → E), P.IsPolynomial u f →
    f.map (algebraMap F E) = ∏ i, (Polynomial.X - Polynomial.C (α i)) →
      diffHeight α ≤ finrank ℚ E * h) ∧
  ∀ j I, 0 < P.C.genus → IsExpansion P.x j → P.IsIdeal j I → DivisorHeightLe P.C.genus I (finrank ℚ F * h)


