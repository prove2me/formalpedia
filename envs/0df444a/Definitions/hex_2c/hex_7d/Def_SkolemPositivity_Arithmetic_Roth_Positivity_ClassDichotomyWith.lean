-- Prove2me | Definitions.hex_2c.hex_7d.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyWith
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ClassDichotomyWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:22.948204+00:00
-- url     : https://prove2.me/theorems/2c7d9c9f-8551-5180-99f1-86251361e43c
-- title:
--   Class dichotomy with bounds
-- statement:
--   A predicate that for classes with property $P$, either the subsequence is nonnegative beyond $N$, or it is negative somewhere between $N$ and $N'$ and infinitely often.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:133

import Mathlib
import Definitions.hex_2a.hex_cc.Def_Common_Arithmetic_Roth_Subspace_skolemPeriod
import Definitions.hex_15.hex_fd.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsClassForm_v2
import Definitions.hex_a2.hex_0f.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsRecurrence_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def ClassDichotomyWith (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < Common.Arithmetic.Roth.Subspace.skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (Common.Arithmetic.Roth.Subspace.skolemPeriod k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (Common.Arithmetic.Roth.Subspace.skolemPeriod k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (Common.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (Common.Arithmetic.Roth.Subspace.skolemPeriod k * m + r) < 0)


