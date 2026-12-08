-- Prove2me | Definitions.hex_c1.hex_51.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsDisc
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsDisc
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:24.402687+00:00
-- url     : https://prove2.me/theorems/c151dda4-25d8-5c96-a2e1-da68823d6915
-- title:
--   Disc condition for an embedding
-- statement:
--   A predicate that an embedding of a curve algebra into Laurent series over a larger field, with scaling $\mu$, preserves orders and leading coefficients up to scaling, and contains elements of each pole order from $2g$ to $4g$ with leading coefficient 1 and bounded coefficients.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:47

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
variable {F E : Type} [Field F] [Field E] [Algebra F E]

def IsDisc (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1


