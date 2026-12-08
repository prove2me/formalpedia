-- Prove2me | Definitions.hex_83.hex_b5.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormExists
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ClassFormExists
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:25.774221+00:00
-- url     : https://prove2.me/theorems/83b5635c-34fc-543d-a207-62e42265ae32
-- title:
--   Class forms exist
-- statement:
--   A statement that every bounded integer recurrence has a class form for each residue modulo the Skolem period.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:116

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

def ClassFormExists : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence k H a u → ∀ r < Common.Arithmetic.Roth.Subspace.skolemPeriod k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm u (Common.Arithmetic.Roth.Subspace.skolemPeriod k) r β Q


