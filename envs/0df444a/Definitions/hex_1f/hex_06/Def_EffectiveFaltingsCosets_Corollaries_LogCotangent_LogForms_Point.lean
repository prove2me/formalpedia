-- Prove2me | Definitions.hex_1f.hex_06.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:28.423345+00:00
-- url     : https://prove2.me/theorems/1f0625ec-e17b-5659-a322-a33500fecb4c
-- title:
--   Points of a log-forms variety
-- statement:
--   The type of projective points over a field $L$ satisfying the defining equations and lying in the interior of the boundary data.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:152

import Mathlib
import Definitions.hex_d3.hex_80.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms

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

def Point (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ Interior ω.Λ P.rep}


