-- Prove2me | Definitions.hex_a6.hex_b5.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PoleHeightAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PoleHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:17.491051+00:00
-- url     : https://prove2.me/theorems/a6b5e10a-e380-5369-82d8-e7487d9cbba0
-- title:
--   Pole height bound
-- statement:
--   A statement that points of a pair can be moved to an extension where polar forms satisfy a height bound with constants $1+\epsilon$ and $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:385

import Mathlib
import Definitions.hex_cc.hex_36.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PolarFormsLe
import Definitions.hex_a1.hex_a7.Def_SharpMordellConjecture_Arithmetic_MilnorWood_SamePoints
import Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
import Definitions.hex_38.hex_a4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsValue
import Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
import Definitions.hex_40.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsIdeal
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain Polynomial
open scoped LaurentSeries

def PoleHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (P : Pair F) j (y : Fin n → P.C.Point) (χ : Fin n → regularOff j →ₐ[F] F) S, finrank ℚ F ≤ r →
  P.C.genus = g → IsExpansion P.x j → Function.Injective y → (P.Δ : Set P.C.X) = .range (fun i => (y i).centre) →
  (∀ i, IsValue j (y i) (χ i)) → P.IsGoodOutside S → ∃ χ' : Fin n → extend (regularOff j) E →ₐ[E] E, SamePoints χ χ' ∧
    ∀ m : ℕ, 0 < m → PolarFormsLe m χ' (m * finrank F E * bound S (1 + ε) (1 + ε) B)


