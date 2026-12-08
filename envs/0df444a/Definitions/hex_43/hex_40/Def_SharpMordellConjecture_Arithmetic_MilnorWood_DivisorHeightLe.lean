-- Prove2me | Definitions.hex_43.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightLe
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:03.937311+00:00
-- url     : https://prove2.me/theorems/43404dae-7af3-58f4-abaf-d9f5df6ec9f3
-- title:
--   Height bound for a divisor
-- statement:
--   A predicate that for an ideal of the curve algebra with finite quotient, there are an extension and distinct points, disc conditions everywhere, and total log scale at most the degree times $h$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:188

import Mathlib
import Definitions.hex_28.hex_bf.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsDivisorDisc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def DivisorHeightLe (g : ℕ) (I : Ideal A) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (χ : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDivisorDisc g χ v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h


