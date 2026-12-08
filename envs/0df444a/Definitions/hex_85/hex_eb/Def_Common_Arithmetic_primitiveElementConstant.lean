-- Prove2me | Definitions.hex_85.hex_eb.Def_Common_Arithmetic_primitiveElementConstant
-- name    : Common_Arithmetic_primitiveElementConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.759848+00:00
-- url     : https://prove2.me/theorems/85eb4884-c3b0-5f5b-aeb9-a42d0ee1b87a
-- title:
--   Primitive element constant
-- statement:
--   The function $d\mapsto 16(d+1)^3$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:361 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic

def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3


