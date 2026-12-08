-- Prove2me | Definitions.hex_2b.hex_e4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_GoodReduction
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_GoodReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:45.230264+00:00
-- url     : https://prove2.me/theorems/2be4f7bd-acfb-57fe-8180-f0f5b730a8cf
-- title:
--   Good reduction of a pointed curve at a place
-- statement:
--   A predicate that at a place the curve algebra has a smooth integral model, a disc embedding, and a unit-bounded sub-algebra spanning it.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:52

import Mathlib
import Definitions.hex_c1.hex_51.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsDisc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def GoodReduction (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ n, w ((ι f).coeff n) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B


