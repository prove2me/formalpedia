-- Prove2me | Definitions.hex_16.hex_03.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormCount
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:40.17019+00:00
-- url     : https://prove2.me/theorems/1603f6a9-efa8-507f-889f-c0d95707e0d6
-- title:
--   Class form size bound
-- statement:
--   A statement that in any class form of a bounded recurrence, the total of polynomial degrees plus one is at most the order $k$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:120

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

def ClassFormCount : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < Common.Arithmetic.Roth.Subspace.skolemPeriod k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (Common.Arithmetic.Roth.Subspace.skolemPeriod k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k


