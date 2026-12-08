-- Prove2me | Definitions.hex_f2.hex_ec.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_fiveExponentialsConstant
-- name    : ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_fiveExponentialsConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.9683+00:00
-- url     : https://prove2.me/theorems/f2ecb062-2d36-5907-b15a-b373665b8c10
-- title:
--   Five-exponential tower constant
-- statement:
--   The function of $d$ and $g$ given by a tower of height 5 applied to $2^{7(d+4)^4}(g+1)^6$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:129

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

def fiveExponentialsConstant (d g : ℕ) : ℕ := Common.AbcStatement.tower 5 (2 ^ (7 * (d + 4) ^ 4) * (g + 1) ^ 6)


