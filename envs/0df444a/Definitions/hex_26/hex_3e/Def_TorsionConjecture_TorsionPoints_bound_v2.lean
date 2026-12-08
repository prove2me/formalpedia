-- Prove2me | Definitions.hex_26.hex_3e.Def_TorsionConjecture_TorsionPoints_bound_v2
-- name    : TorsionConjecture_TorsionPoints_bound_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:22.419559+00:00
-- url     : https://prove2.me/theorems/263ee02e-2eef-52ac-aaab-2a00919c81f7
-- title:
--   Torsion bound function
-- statement:
--   An explicit bound $(A(6,g+9)\,d)^{A(6,g+9)}$ in the genus-like parameter $g$ and degree $d$, where $A$ is the Ackermann function.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:43

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open Module Matrix

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)


