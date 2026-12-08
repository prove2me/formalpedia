-- Prove2me | Definitions.hex_4e.hex_a6.Def_EffectiveRidout_Arithmetic_Roth_ridoutExplicit_v2
-- name    : EffectiveRidout_Arithmetic_Roth_ridoutExplicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.186489+00:00
-- url     : https://prove2.me/theorems/4ea6c09f-625c-51b0-86f4-a976b58812b8
-- title:
--   Explicit Ridout constant
-- statement:
--   An explicit natural number given by a nested power of two in $d$ and $t$.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:44

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
namespace Arithmetic.Roth

def ridoutExplicit (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000


