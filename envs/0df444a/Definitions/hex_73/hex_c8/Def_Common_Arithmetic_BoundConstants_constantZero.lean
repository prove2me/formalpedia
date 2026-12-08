-- Prove2me | Definitions.hex_73.hex_c8.Def_Common_Arithmetic_BoundConstants_constantZero
-- name    : Common_Arithmetic_BoundConstants_constantZero
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:01.316749+00:00
-- url     : https://prove2.me/theorems/73c8b71e-e002-58b4-bf25-dede892056ee
-- title:
--   Constant zero bound
-- statement:
--   The derivative constant instantiated with the diagonal comparison constant and the auxiliary constant.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:355 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib
import Definitions.hex_0c.hex_8d.Def_Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstantDiagonal
import Definitions.hex_71.hex_35.Def_Common_Arithmetic_BoundConstants_auxiliaryConstant
import Definitions.hex_c1.hex_36.Def_Common_Arithmetic_BoundConstants_derivativeConstant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant


