-- Prove2me | Definitions.hex_71.hex_35.Def_Common_Arithmetic_BoundConstants_auxiliaryConstant
-- name    : Common_Arithmetic_BoundConstants_auxiliaryConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.016481+00:00
-- url     : https://prove2.me/theorems/71359bf6-1c6c-5522-8280-0eaf8ef98541
-- title:
--   Auxiliary constant
-- statement:
--   The function $m\mapsto 2^{2^{100000m+100000}}$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:341 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def auxiliaryConstant (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)


