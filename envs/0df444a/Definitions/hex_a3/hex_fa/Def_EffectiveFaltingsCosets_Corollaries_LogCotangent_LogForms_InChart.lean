-- Prove2me | Definitions.hex_a3.hex_fa.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_InChart
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_InChart
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:18.721639+00:00
-- url     : https://prove2.me/theorems/a3fa5b8f-8347-5a97-92cc-89bdc737ec43
-- title:
--   Point lies in a chart
-- statement:
--   A predicate that a point has empty boundary at a coordinate, equals 1 there, and satisfies the defining polynomials.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:133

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

def InChart (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0


