-- Prove2me | Definitions.hex_57.hex_6f.Def_Common_Arithmetic_BoundConstants_constantH
-- name    : Common_Arithmetic_BoundConstants_constantH
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.098832+00:00
-- url     : https://prove2.me/theorems/576f57d6-3c55-5293-ace3-000700ba3e2d
-- title:
--   Constant H from F
-- statement:
--   Given a function $F$, returns $(10^4k^8(F(1000k^8)+1))^2$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:347 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def constantH (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2


