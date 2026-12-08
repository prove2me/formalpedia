-- Prove2me | Definitions.hex_2a.hex_38.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:59:13.891799+00:00
-- url     : https://prove2.me/theorems/2a385187-e761-5bf3-9413-1cbd1178bd22
-- title:
--   Divisor forms statement
-- statement:
--   A statement that the divisor forms bound holds in genus 0 and positive genus, with the constant given by a nested bound and $\epsilon = 1/(s+1)$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:592

import Mathlib
import Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound
import Definitions.hex_87.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorFormsAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.SmoothCurve
open Module NumberField Height

def DivisorForms : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (MilnorWood.nestedBound 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (MilnorWood.nestedBound 23 s + 4 * s)


