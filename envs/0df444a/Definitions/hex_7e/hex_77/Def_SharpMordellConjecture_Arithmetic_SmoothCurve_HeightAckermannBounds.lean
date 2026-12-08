-- Prove2me | Definitions.hex_7e.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HeightAckermannBounds
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_HeightAckermannBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:20.369766+00:00
-- url     : https://prove2.me/theorems/7e771cad-e0d7-5204-a59c-43607e2590a6
-- title:
--   Ackermann bounds for heights
-- statement:
--   A statement packaging height bounds for lines, discriminants, pairs and poles whose constants are given by Ackermann function values.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:667

import Mathlib
import Definitions.hex_c9.hex_5c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscHeightAt
import Definitions.hex_2a.hex_38.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms
import Definitions.hex_4a.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HeightWith
import Definitions.hex_5c.hex_14.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_LineHeightWith
import Definitions.hex_eb.hex_95.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairHeightAt
import Definitions.hex_a6.hex_b5.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PoleHeightAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.SmoothCurve
open MilnorWood

def HeightAckermannBounds : Prop := ∀ s : ℕ,
  (∀ n ≤ s, LineHeightWith n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 16 (s + 5))) ∧ ∀ g, 0 < g →
    (g ≤ s → DiscHeightAt g s (1 / (s + 1)) (ack 19 (s + 5)) ∧
      HeightWith g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)) ∧ ∀ n, g + n ≤ s →
    PairHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5)) ∧ PoleHeightAt g n s (1 / (s + 1)) (ack 19 (s + 5) + 4 * s)


