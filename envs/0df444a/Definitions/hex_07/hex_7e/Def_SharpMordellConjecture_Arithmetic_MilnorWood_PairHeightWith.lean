-- Prove2me | Definitions.hex_07.hex_7e.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightWith
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:16.596848+00:00
-- url     : https://prove2.me/theorems/077e4493-4eb4-5b29-b8dc-5532b31787a3
-- title:
--   Pair height bound with a bound function
-- statement:
--   A predicate on a function $G$: for all $s$, genus $g > 0$ and $n$ with $g + n \le s$, both the marked height bound and the divisor height bound hold with $\varepsilon = 1/(s+1)$ and bound $G(s)$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:200

import Mathlib
import Definitions.hex_4e.hex_02.Def_SharpMordellConjecture_Arithmetic_MilnorWood_DivisorHeightAt
import Definitions.hex_a1.hex_1d.Def_SharpMordellConjecture_Arithmetic_MilnorWood_MarkedHeightAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def PairHeightWith (G : ℕ → ℕ) : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  MarkedHeightAt g n s (1 / (s + 1)) (G s) ∧ DivisorHeightAt g n s (1 / (s + 1)) (G s)


