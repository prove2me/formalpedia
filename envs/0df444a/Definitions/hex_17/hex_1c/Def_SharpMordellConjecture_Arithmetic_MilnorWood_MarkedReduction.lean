-- Prove2me | Definitions.hex_17.hex_1c.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedReduction
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_MarkedReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:28.401486+00:00
-- url     : https://prove2.me/theorems/171cb0e9-e3fb-56f1-a848-acaa276a0d44
-- title:
--   Good reduction with marked points
-- statement:
--   A predicate that a pointed curve has good reduction with a disc embedding and the marked points remain distinct and integral modulo the place.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:149

import Mathlib
import Definitions.hex_2b.hex_e4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_GoodReduction

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def MarkedReduction (g : ℕ) (χ : Fin n → A →ₐ[F] F) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    ∀ i, (∀ f ∈ B, w (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, w (χ i f - χ j f) = 1


