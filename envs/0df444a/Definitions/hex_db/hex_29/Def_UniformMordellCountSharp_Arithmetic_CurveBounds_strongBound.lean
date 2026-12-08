-- Prove2me | Definitions.hex_db.hex_29.Def_UniformMordellCountSharp_Arithmetic_CurveBounds_strongBound
-- name    : UniformMordellCountSharp_Arithmetic_CurveBounds_strongBound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:14.227486+00:00
-- url     : https://prove2.me/theorems/db29141c-b743-5f63-ab42-6995faa3854f
-- title:
--   Strong bound function
-- statement:
--   The explicit function $g\mapsto A(18,g+5)$, with $A$ the Ackermann function.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:47

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
namespace Arithmetic.CurveBounds

def strongBound (g : ℕ) : ℕ := ack 18 (g + 5)


