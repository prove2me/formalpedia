-- Prove2me | Definitions.hex_ec.hex_72.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_countsSixExponentials
-- name    : ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_countsSixExponentials
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:39.045479+00:00
-- url     : https://prove2.me/theorems/ec7279a7-a601-5366-8985-a030a748a642
-- title:
--   Counting bounds hold with the six-exponential constant
-- statement:
--   States that all five field counting bounds hold with the tower constant of height 6.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:96

import Mathlib
import Definitions.hex_ee.hex_7f.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_AllCountsWith
import Definitions.hex_e2.hex_c7.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_towerConst

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants

def countsSixExponentials : Prop := CountingFieldsBounds.AllCountsWith towerConst


