-- Prove2me | Definitions.hex_8e.hex_21.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalAckermannBounds
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalAckermannBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:01:59.716135+00:00
-- url     : https://prove2.me/theorems/8e2169c0-1142-5b43-92ad-0fd1a378cce3
-- title:
--   Ackermann bounds for canonical forms
-- statement:
--   A statement that the canonical height bound holds with constants given by an Ackermann function value.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:673

import Mathlib
import Definitions.hex_e9.hex_70.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalHeightWith
import Definitions.hex_2a.hex_38.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
namespace Arithmetic.SmoothCurve
open MilnorWood

def CanonicalAckermannBounds : Prop := ∀ s g n : ℕ, 0 < g → g + n ≤ s →
  CanonicalHeightWith g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (ack 19 (s + 5) + 4 * s)


