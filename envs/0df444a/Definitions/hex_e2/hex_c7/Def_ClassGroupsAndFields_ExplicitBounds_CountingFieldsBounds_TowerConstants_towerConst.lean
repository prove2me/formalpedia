-- Prove2me | Definitions.hex_e2.hex_c7.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_towerConst
-- name    : ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_towerConst
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:10.103484+00:00
-- url     : https://prove2.me/theorems/e2c7fe73-1290-52fc-84ad-f20d67c9c03e
-- title:
--   Tower constant with six exponentials
-- statement:
--   The function $g\mapsto$ a tower of height 6 of the number $(g+2)^{27}$.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:90

import Mathlib
import Definitions.hex_d7.hex_65.Def_Common_AbcStatement_tower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

def towerConst (g : ℕ) : ℕ := Common.AbcStatement.tower 6 ((g + 2) ^ 27)


