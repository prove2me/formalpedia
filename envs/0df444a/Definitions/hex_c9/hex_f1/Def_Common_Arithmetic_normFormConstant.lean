-- Prove2me | Definitions.hex_c9.hex_f1.Def_Common_Arithmetic_normFormConstant
-- name    : Common_Arithmetic_normFormConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:15.227576+00:00
-- url     : https://prove2.me/theorems/c9f178a1-4b3f-569b-96a2-66988d70d747
-- title:
--   Norm form constant
-- statement:
--   The function $d\mapsto 16(d+2)^5$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:363 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic

def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5


