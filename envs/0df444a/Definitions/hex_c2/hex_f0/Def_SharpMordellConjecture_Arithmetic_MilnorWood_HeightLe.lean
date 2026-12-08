-- Prove2me | Definitions.hex_c2.hex_f0.Def_SharpMordellConjecture_Arithmetic_MilnorWood_HeightLe
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_HeightLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:49.507537+00:00
-- url     : https://prove2.me/theorems/c2f0d97a-7d9b-55a6-9f45-6d0572735a18
-- title:
--   Height at most a bound for a pointed curve
-- statement:
--   A predicate that over some number field extension, disc embeddings exist at every place with scalings that are units for all but finitely many places, and the sum of the log scalings is at most the degree times $h$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:56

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

def HeightLe (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, IsDisc g v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h


