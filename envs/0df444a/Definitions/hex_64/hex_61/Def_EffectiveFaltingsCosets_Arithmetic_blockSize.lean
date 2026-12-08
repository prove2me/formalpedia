-- Prove2me | Definitions.hex_64.hex_61.Def_EffectiveFaltingsCosets_Arithmetic_blockSize
-- name    : EffectiveFaltingsCosets_Arithmetic_blockSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:32.06449+00:00
-- url     : https://prove2.me/theorems/64614646-8f8c-5b35-a0e6-2c9895acd31c
-- title:
--   Block size
-- statement:
--   The function $k\mapsto 32(k+1)^2$ times the sum of the relation, norm form and primitive element constants at $k$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:367

import Mathlib
import Definitions.hex_c9.hex_f1.Def_Common_Arithmetic_normFormConstant
import Definitions.hex_85.hex_eb.Def_Common_Arithmetic_primitiveElementConstant
import Definitions.hex_3f.hex_13.Def_EffectiveFaltingsCosets_Arithmetic_cRel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace Arithmetic

def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (cRel k k + Common.Arithmetic.normFormConstant k + Common.Arithmetic.primitiveElementConstant k)


