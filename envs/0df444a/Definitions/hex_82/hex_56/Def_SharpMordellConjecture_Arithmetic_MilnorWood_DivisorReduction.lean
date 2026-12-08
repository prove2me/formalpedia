-- Prove2me | Definitions.hex_82.hex_56.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorReduction
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_DivisorReduction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:25.24241+00:00
-- url     : https://prove2.me/theorems/82568f63-17a5-5258-b876-5bc9942f3b92
-- title:
--   Good reduction of a divisor
-- statement:
--   A predicate that a curve has good reduction at a place and the quotient of the integral model by the pulled back ideal is finite and formally unramified.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:183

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

def DivisorReduction (g : ℕ) (I : Ideal A) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B ∧
    Module.Finite O (B ⧸ I.comap B.val) ∧ Algebra.FormallyUnramified O (B ⧸ I.comap B.val)


