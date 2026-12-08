-- Prove2me | Definitions.hex_14.hex_c9.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Closed
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Closed
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:25.837722+00:00
-- url     : https://prove2.me/theorems/14c9ac2b-b854-5fa2-b639-632d11eaca3f
-- title:
--   Logarithmic forms are closed
-- statement:
--   States that the forms satisfy a closedness identity under the Lie bracket of derivations, at every chart point.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:143

import Mathlib
import Definitions.hex_a3.hex_fa.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_InChart
import Definitions.hex_ea.hex_c8.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_value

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

def Closed : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.value a o x D') - D' (ω.value a o x D) = ω.value a o x (⁅D, D'⁆ : Derivation k L L)


