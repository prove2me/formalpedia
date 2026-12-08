-- Prove2me | Definitions.hex_1a.hex_61.Def_Common_Arithmetic_ConstantTuple_constantSizeC
-- name    : Common_Arithmetic_ConstantTuple_constantSizeC
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.441219+00:00
-- url     : https://prove2.me/theorems/1a616a19-0908-59b3-8868-b0310bb16baf
-- title:
--   Constant size function
-- statement:
--   The function $k\mapsto 2^{2^{2^{k+4}}}$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:322 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.ConstantTuple

def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)


