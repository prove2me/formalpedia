-- Prove2me | Definitions.hex_4e.hex_2e.Def_Common_AbelianSetting_Ground
-- name    : Common_AbelianSetting_Ground
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:25.095117+00:00
-- url     : https://prove2.me/theorems/4e2efddc-fc1a-53c3-9cdc-d34649d348a3
-- title:
--   Ground fields
-- statement:
--   An abbreviation for the type of intermediate fields between $\mathbb{Q}$ and the algebraic closure of $\mathbb{Q}$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:16 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean, TorsionConjecture.lean)

import Mathlib
import Definitions.hex_ef.hex_34.Def_Common_AbelianSetting_Algebraic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Ground := IntermediateField ℚ Algebraic


