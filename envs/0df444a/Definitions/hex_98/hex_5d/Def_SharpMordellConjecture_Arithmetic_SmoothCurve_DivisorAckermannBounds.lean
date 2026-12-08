-- Prove2me | Definitions.hex_98.hex_5d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorAckermannBounds
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorAckermannBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:43.633573+00:00
-- url     : https://prove2.me/theorems/985d2c9e-3cc4-5fc3-94ed-3aedb420423b
-- title:
--   Ackermann bounds for divisor forms
-- statement:
--   A statement that divisor forms bounds hold with constants given by Ackermann function values.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:676

import Mathlib
import Definitions.hex_2a.hex_38.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.SmoothCurve
open MilnorWood

def DivisorAckermannBounds : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → DivisorFormsAt 0 n s (1 / (s + 1)) (ack 16 (s + 5) + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → DivisorFormsAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)


