-- Prove2me | Definitions.hex_a4.hex_ca.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPluriform
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_IsPluriform
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:23.835082+00:00
-- url     : https://prove2.me/theorems/a4ca34d0-1df8-50a5-8bec-0436df0b426f
-- title:
--   Pluriform on a curve
-- statement:
--   A predicate that a Laurent series has no negative terms and lies in the span over the curve algebra of products of $m$ derivatives of elements.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:88

import Mathlib
import Definitions.hex_f3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module MeasureTheory
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F : Type} [Field F]

def IsPluriform (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧
  η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)


