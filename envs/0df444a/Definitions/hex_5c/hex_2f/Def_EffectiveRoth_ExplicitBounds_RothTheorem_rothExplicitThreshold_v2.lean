-- Prove2me | Definitions.hex_5c.hex_2f.Def_EffectiveRoth_ExplicitBounds_RothTheorem_rothExplicitThreshold_v2
-- name    : EffectiveRoth_ExplicitBounds_RothTheorem_rothExplicitThreshold_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:18.819483+00:00
-- url     : https://prove2.me/theorems/5c2f18b6-3ad0-5e69-b359-1325e7748272
-- title:
--   Explicit Roth threshold
-- statement:
--   An explicit natural number, a power of two depending on $e$ and $n$, used as the height threshold in the effective Roth statement.
-- source:
--   alpo.ge/statements_only, EffectiveRoth.lean:12

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRoth
namespace ExplicitBounds.RothTheorem

def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)


