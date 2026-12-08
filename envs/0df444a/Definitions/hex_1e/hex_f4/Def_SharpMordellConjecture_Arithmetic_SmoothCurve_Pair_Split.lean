-- Prove2me | Definitions.hex_1e.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_Split
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_Split
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:04.300493+00:00
-- url     : https://prove2.me/theorems/1ef41f36-71a5-52f9-9a1a-e0f9f7c03628
-- title:
--   Split pointed pair
-- statement:
--   A structure recording a base change of a pointed pair to a field $E$ with a lifted marked point and $n$ distinct points above the divisor.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:542

import Mathlib
import Definitions.hex_91.hex_56.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsBaseChange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

structure Pair.Split {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : SmoothCurve E
  p : C.X ⟶ P.C.X
  x : C.Point
  y : Fin n → C.Point
  change : IsBaseChange p
  point : p x.centre = P.x.centre
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).centre


