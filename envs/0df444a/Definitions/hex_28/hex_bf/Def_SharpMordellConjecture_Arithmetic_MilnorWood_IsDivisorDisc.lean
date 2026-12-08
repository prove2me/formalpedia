-- Prove2me | Definitions.hex_28.hex_bf.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsDivisorDisc
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsDivisorDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.705333+00:00
-- url     : https://prove2.me/theorems/28bfefb1-d550-5884-9546-bdfc29fdb99f
-- title:
--   Disc condition for a divisor
-- statement:
--   A disc condition for embeddings into a larger field where the marked values are given by algebra maps to the field, requiring a combination of the pole-order elements with bounded values at the maps.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:178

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

def IsDivisorDisc (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1


