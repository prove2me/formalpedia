-- Prove2me | Definitions.hex_4b.hex_2a.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightAt
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:24.237752+00:00
-- url     : https://prove2.me/theorems/4b2aae9a-8da7-5f2e-804c-8d4f75bc4692
-- title:
--   Height bound at given parameters
-- statement:
--   A predicate on genus $g$, degree $r$, $\varepsilon$ and $B$: every pointed curve over a number field of degree at most $r$ with good reduction outside $S$ has height at most $(1+\varepsilon)$ times the log conductor term plus $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:62

import Mathlib
import Definitions.hex_2b.hex_e4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_GoodReduction
import Definitions.hex_c2.hex_f0.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HeightLe
import Definitions.hex_7b.hex_93.Def_SharpMordellConjecture_Arithmetic_MilnorWood_primeSum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def PointHeightAt (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve g A → (∀ w ∉ S, GoodReduction g A w.1) →
    HeightLe g A ((1 + ε) * (primeSum (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)


