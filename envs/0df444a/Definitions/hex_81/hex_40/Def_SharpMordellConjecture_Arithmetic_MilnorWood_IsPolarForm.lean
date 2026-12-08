-- Prove2me | Definitions.hex_81.hex_40.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPolarForm
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsPolarForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.944569+00:00
-- url     : https://prove2.me/theorems/81409fec-0526-566a-bb83-d13862eb1b7c
-- title:
--   Polar form of a Laurent series
-- statement:
--   A predicate on a Laurent series $\eta$ saying it has no negative powers and, up to a power of any function vanishing at the chosen points, lies in the span of products of derivatives of elements of the algebra.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:218

import Mathlib
import Definitions.hex_f3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def IsPolarForm (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)


