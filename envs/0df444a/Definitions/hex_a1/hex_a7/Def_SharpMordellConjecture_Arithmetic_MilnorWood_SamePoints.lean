-- Prove2me | Definitions.hex_a1.hex_a7.Def_SharpMordellConjecture_Arithmetic_MilnorWood_SamePoints
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_SamePoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:47.278371+00:00
-- url     : https://prove2.me/theorems/a1a78a5f-cf8f-5d24-ba73-80186e4b8d0c
-- title:
--   Same points after base change
-- statement:
--   A predicate saying that points of an algebra over $F$ and points of its extension to $E$ agree, via the coefficientwise map $F \to E$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:230

import Mathlib
import Definitions.hex_21.hex_d2.Def_SharpMordellConjecture_Arithmetic_MilnorWood_extend

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def SamePoints (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → extend A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : extend A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)


