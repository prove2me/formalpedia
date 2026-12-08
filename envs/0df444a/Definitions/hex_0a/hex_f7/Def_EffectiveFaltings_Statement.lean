-- Prove2me | Definitions.hex_0a.hex_f7.Def_EffectiveFaltings_Statement
-- name    : EffectiveFaltings_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:11.023649+00:00
-- url     : https://prove2.me/theorems/0af791f1-5c75-54be-9602-050f51a1f425
-- title:
--   Effective Faltings statement
-- statement:
--   The combined claim: some function $a$ satisfies the effective statement, and addition laws exist.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:119

import Mathlib
import Definitions.hex_48.hex_a6.Def_EffectiveFaltings_AbelianSetting_AdditionLawsExist
import Definitions.hex_31.hex_bc.Def_EffectiveFaltings_StatementWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings

def Statement : Prop :=
  (∃ a : ℕ → ℕ, StatementWith a) ∧ AbelianSetting.AdditionLawsExist


