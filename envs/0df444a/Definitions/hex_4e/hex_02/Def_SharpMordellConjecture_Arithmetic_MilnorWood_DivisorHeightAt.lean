-- Prove2me | Definitions.hex_4e.hex_02.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightAt
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:15.877794+00:00
-- url     : https://prove2.me/theorems/4e02c582-1644-508f-9449-ddf8abc3fb4a
-- title:
--   Divisor height bound at given parameters
-- statement:
--   A predicate on genus, divisor degree, field degree, $\varepsilon$ and $B$: radical nonzero divisors with good reduction outside $S$ satisfy the height bound.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:195

import Mathlib
import Definitions.hex_43.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightLe
import Definitions.hex_82.hex_56.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorReduction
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

def DivisorHeightAt (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (I : Ideal A) (S : Finset (FinitePlace F)), IsPointedCurve g A → I ≠ ⊥ → I.IsRadical →
    finrank F (A ⧸ I) = n → (∀ w ∉ S, DivisorReduction g I w.1) →
      DivisorHeightLe g I ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)


