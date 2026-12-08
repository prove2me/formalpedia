-- Prove2me | Definitions.hex_66.hex_32.Def_Common_Arithmetic_BoundConstants_constantC
-- name    : Common_Arithmetic_BoundConstants_constantC
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:26.784945+00:00
-- url     : https://prove2.me/theorems/663286eb-4db3-54de-9b2a-2727c07316d0
-- title:
--   Constant C from F
-- statement:
--   Given a function $F$, returns $(F(c)+1)c$ with $c$ the constant size value at $k$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:345 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib
import Definitions.hex_1a.hex_61.Def_Common_Arithmetic_ConstantTuple_constantSizeC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def constantC (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (ConstantTuple.constantSizeC k) + 1) * ConstantTuple.constantSizeC k


