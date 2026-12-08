-- Prove2me | Definitions.hex_09.hex_34.Def_EffectiveRidout_Arithmetic_Roth_RidoutWith_v2
-- name    : EffectiveRidout_Arithmetic_Roth_RidoutWith_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:20.816894+00:00
-- url     : https://prove2.me/theorems/09340f69-5ce0-5e71-8f6c-d6367e78bb82
-- title:
--   Ridout bound with constant function
-- statement:
--   A predicate saying that, for all degrees $d\ge2$ and $t$, the Ridout bound holds with exponent gap $1/(t+1)$ and a constant given by a function $C(d,t)$.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:36

import Mathlib
import Definitions.hex_95.hex_8b.Def_EffectiveRidout_Arithmetic_Roth_RidoutBound_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def RidoutWith (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)


