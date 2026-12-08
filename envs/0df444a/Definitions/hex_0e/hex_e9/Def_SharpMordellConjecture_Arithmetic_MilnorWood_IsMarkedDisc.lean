-- Prove2me | Definitions.hex_0e.hex_e9.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsMarkedDisc
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsMarkedDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:23.743703+00:00
-- url     : https://prove2.me/theorems/0ee9c956-0148-5e9b-b562-4d76adee000d
-- title:
--   Disc condition for a marked curve
-- statement:
--   A disc condition as for pointed curves, with the added requirement that the pole-order elements can be taken in a combination whose values at given marked points are bounded.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:144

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

def IsMarkedDisc (g : ℕ) (χ : Fin n → A →ₐ[F] F) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : E⸨X⸩), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧
    f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * algebraMap F E (χ i a)) ≤ 1


