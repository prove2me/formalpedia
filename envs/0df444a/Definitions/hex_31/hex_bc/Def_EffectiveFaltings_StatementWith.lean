-- Prove2me | Definitions.hex_31.hex_bc.Def_EffectiveFaltings_StatementWith
-- name    : EffectiveFaltings_StatementWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:47.807312+00:00
-- url     : https://prove2.me/theorems/31bc2980-c6b5-5e8c-aead-a4d60adb011a
-- title:
--   Effective Faltings statement with parameter a
-- statement:
--   A Prop on a function $a$: it is computable, satisfies an off-cosets statement, and is bounded by an Ackermann function value.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:116

import Mathlib
import Definitions.hex_ed.hex_ee.Def_EffectiveFaltings_AbelianSetting_OffCosetsWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings

def StatementWith (a : ℕ → ℕ) : Prop :=
  Computable a ∧ (AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ∧ ∀ b, a b ≤ ack 17 (b + 5)


