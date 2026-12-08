-- Prove2me | Definitions.hex_24.hex_5b.Def_SkolemPositivity_Arithmetic_Roth_Positivity_ClassesSatisfy
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_ClassesSatisfy
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:24.574484+00:00
-- url     : https://prove2.me/theorems/245b769e-1b96-5414-b39d-c9e32e914aaf
-- title:
--   Classes satisfy a property
-- statement:
--   A predicate that every class form of a recurrence along residues modulo the Skolem period satisfies the given property.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:111

import Mathlib
import Definitions.hex_2a.hex_cc.Def_Common_Arithmetic_Roth_Subspace_skolemPeriod
import Definitions.hex_15.hex_fd.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsClassForm_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Arithmetic.Roth.Subspace Polynomial

def ClassesSatisfy (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < Common.Arithmetic.Roth.Subspace.skolemPeriod k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm u (Common.Arithmetic.Roth.Subspace.skolemPeriod k) r β Q → 0 < s → P s β Q


