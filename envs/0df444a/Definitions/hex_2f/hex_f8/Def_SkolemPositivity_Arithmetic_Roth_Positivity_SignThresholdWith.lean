-- Prove2me | Definitions.hex_2f.hex_f8.Def_SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdWith
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_SignThresholdWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:42.063149+00:00
-- url     : https://prove2.me/theorems/2ff86a92-41f5-5b99-b1ab-b8757776d1dd
-- title:
--   Sign threshold with a bound
-- statement:
--   A predicate that beyond $N(k,H)$ the sign of the subsequence agrees with the sign of the dominant part.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:125

import Mathlib
import Definitions.hex_2a.hex_cc.Def_Common_Arithmetic_Roth_Subspace_skolemPeriod
import Definitions.hex_15.hex_fd.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsClassForm_v2
import Definitions.hex_a2.hex_0f.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecurrence_v2
import Definitions.hex_97.hex_e7.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantPart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def SignThresholdWith (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < Common.Arithmetic.Roth.Subspace.skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (Common.Arithmetic.Roth.Subspace.skolemPeriod k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (Common.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) : ℝ) * dominantPart β Q m m


