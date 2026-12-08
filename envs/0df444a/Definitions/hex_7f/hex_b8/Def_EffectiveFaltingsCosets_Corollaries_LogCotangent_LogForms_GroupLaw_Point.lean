-- Prove2me | Definitions.hex_7f.hex_b8.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_Point
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:31.446934+00:00
-- url     : https://prove2.me/theorems/7fb80495-7502-5d24-a06a-be58b4dea5b4
-- title:
--   Points of a group law
-- statement:
--   The type of points over a field $L$ of the variety carrying a given group law.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:174

import Mathlib
import Definitions.hex_a3.hex_fc.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw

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

def GroupLaw.Point {ω : LogForms ρ} (_ : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : Type := ω.Point L


