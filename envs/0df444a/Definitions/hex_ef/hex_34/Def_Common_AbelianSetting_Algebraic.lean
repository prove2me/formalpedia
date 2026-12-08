-- Prove2me | Definitions.hex_ef.hex_34.Def_Common_AbelianSetting_Algebraic
-- name    : Common_AbelianSetting_Algebraic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:01.870024+00:00
-- url     : https://prove2.me/theorems/ef348252-e3f8-503a-bd05-922dd586007d
-- title:
--   Algebraic closure of Q
-- statement:
--   An abbreviation for the algebraic closure of the rationals.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:14 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean, TorsionConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ


