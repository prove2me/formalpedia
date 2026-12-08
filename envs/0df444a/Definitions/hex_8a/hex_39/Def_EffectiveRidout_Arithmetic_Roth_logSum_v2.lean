-- Prove2me | Definitions.hex_8a.hex_39.Def_EffectiveRidout_Arithmetic_Roth_logSum_v2
-- name    : EffectiveRidout_Arithmetic_Roth_logSum_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:19.515303+00:00
-- url     : https://prove2.me/theorems/8a39fdf3-76af-521d-bedb-73f4cdc10fad
-- title:
--   Sum of logs over a set of naturals
-- statement:
--   The sum of the real logarithms of the elements of a finite set of natural numbers.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:28

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

def logSum (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l


