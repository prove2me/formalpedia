-- Prove2me | Definitions.hex_a1.hex_4f.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_On
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_On
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:30.485989+00:00
-- url     : https://prove2.me/theorems/a14f7c24-731c-5853-9e6d-e50e31c814e4
-- title:
--   A point lies on further equations
-- statement:
--   A predicate saying the point satisfies every polynomial in a given family.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:158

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

def Point.On {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.Point L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0


