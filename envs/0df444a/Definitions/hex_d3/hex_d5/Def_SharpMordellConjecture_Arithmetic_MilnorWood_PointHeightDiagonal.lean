-- Prove2me | Definitions.hex_d3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightDiagonal
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightDiagonal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:26.462471+00:00
-- url     : https://prove2.me/theorems/d3d500fa-3a39-5849-8b06-1f4ef1836cd4
-- title:
--   Diagonal height bound
-- statement:
--   The statement that an iterated bound function is computable and that the height bound holds for all genera $g$ with $0 < g \le s$ at degree $s$ and $\varepsilon = 1/(s+1)$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:74

import Mathlib
import Definitions.hex_4b.hex_2a.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PointHeightAt
import Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.MilnorWood

def PointHeightDiagonal : Prop := Computable (nestedBound 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (nestedBound 22 s)


