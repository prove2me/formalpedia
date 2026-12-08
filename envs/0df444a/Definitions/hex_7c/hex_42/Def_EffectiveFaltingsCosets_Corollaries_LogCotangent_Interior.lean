-- Prove2me | Definitions.hex_7c.hex_42.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_Interior
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_Interior
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:04.786455+00:00
-- url     : https://prove2.me/theorems/7c426823-0669-5132-b8f0-0406707b1a53
-- title:
--   Interior points of a log chart
-- statement:
--   A predicate saying a point has some coordinate index with empty boundary set and a nonzero coordinate there.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:110

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def Interior (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0


