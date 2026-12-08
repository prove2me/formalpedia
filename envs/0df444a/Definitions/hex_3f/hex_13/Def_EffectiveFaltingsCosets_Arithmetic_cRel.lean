-- Prove2me | Definitions.hex_3f.hex_13.Def_EffectiveFaltingsCosets_Arithmetic_cRel
-- name    : EffectiveFaltingsCosets_Arithmetic_cRel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.062035+00:00
-- url     : https://prove2.me/theorems/3f13ae41-6c30-5f64-bd18-51301fb2499a
-- title:
--   Relation constant
-- statement:
--   The function $(d,k)\mapsto 128(k+2)^2(d+2)^5$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:365

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace Arithmetic

def cRel (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5


