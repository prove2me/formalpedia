-- Prove2me | Definitions.hex_ea.hex_c8.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_value
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_value
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:19.107354+00:00
-- url     : https://prove2.me/theorems/eac8b08a-6c93-522b-a751-f1fc8f9f5af9
-- title:
--   Pairing of a log form with a derivation
-- statement:
--   Evaluates a logarithmic form at a point against a derivation, as a sum of coefficients times derivative values.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:136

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

def value (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)


