-- Prove2me | Definitions.hex_c3.hex_df.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Has
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_Has
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:30.174211+00:00
-- url     : https://prove2.me/theorems/c3df0048-da3c-5d71-85fa-18bba147d3ee
-- title:
--   A point has a given representative
-- statement:
--   A predicate saying a vector $x$ is nonzero and represents the given projective point.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:155

import Mathlib
import Definitions.hex_1f.hex_06.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial IsDedekindDomain Arithmetic.AmpleCotangent
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}
namespace LogForms
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)

def Point.Has {ω : LogForms ρ} {L : Type} [Field L] [Algebra k L] (P : ω.Point L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1


