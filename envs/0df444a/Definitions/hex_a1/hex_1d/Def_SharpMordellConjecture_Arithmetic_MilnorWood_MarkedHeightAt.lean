-- Prove2me | Definitions.hex_a1.hex_1d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightAt
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:41.8423+00:00
-- url     : https://prove2.me/theorems/a11db211-2934-59bf-b34c-b8d7150f49c2
-- title:
--   Marked height bound at given parameters
-- statement:
--   A predicate on genus, number of marked points, degree, $\varepsilon$ and $B$: marked curves over number fields of bounded degree with good marked reduction outside $S$ satisfy the height bound.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:160

import Mathlib
import Definitions.hex_92.hex_c0.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightLe
import Definitions.hex_17.hex_1c.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedReduction
import Definitions.hex_7b.hex_93.Def_SharpMordellConjecture_Arithmetic_MilnorWood_primeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def MarkedHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)), IsPointedCurve g A →
    Function.Injective χ → (∀ w ∉ S, MarkedReduction g χ w.1) →
      MarkedHeightLe g χ ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)


