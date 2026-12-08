-- Prove2me | Definitions.hex_bd.hex_fe.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Spanning
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Spanning
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:25.831459+00:00
-- url     : https://prove2.me/theorems/bdfee976-bbb9-5d78-a024-ba77393be0d6
-- title:
--   Logarithmic forms span the cotangent space
-- statement:
--   States that every derivation killed by all the log forms at a chart point vanishes on the coordinates.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:139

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

def Spanning : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.InChart o x →
    ∀ D : Derivation k L L, (∀ a, ω.value a o x D = 0) → ∀ l, D (x l) = 0


