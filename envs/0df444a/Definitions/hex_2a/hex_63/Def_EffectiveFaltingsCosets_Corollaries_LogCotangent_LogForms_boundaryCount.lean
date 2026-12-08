-- Prove2me | Definitions.hex_2a.hex_63.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_boundaryCount
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_boundaryCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:22.87359+00:00
-- url     : https://prove2.me/theorems/2a631d30-fc1e-5390-9715-ef5dba57e7c1
-- title:
--   Boundary count of a point
-- statement:
--   A real number given by a finite sum, over places where the point lies in the boundary, of the logarithm of the norm of the place.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:148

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

def boundaryCount {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)


