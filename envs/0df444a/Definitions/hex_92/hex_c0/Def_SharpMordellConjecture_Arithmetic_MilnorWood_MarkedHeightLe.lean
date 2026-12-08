-- Prove2me | Definitions.hex_92.hex_c0.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightLe
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:47.358358+00:00
-- url     : https://prove2.me/theorems/92c09eb3-0631-54a7-94df-fb6cd8d44a40
-- title:
--   Height bound for a marked curve
-- statement:
--   A predicate that a marked curve admits disc conditions at all places over some extension, with scalings that are units for all but finitely many places, and total log scale bounded by the degree times $h$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:154

import Mathlib
import Definitions.hex_0e.hex_e9.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsMarkedDisc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def MarkedHeightLe (g : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h


