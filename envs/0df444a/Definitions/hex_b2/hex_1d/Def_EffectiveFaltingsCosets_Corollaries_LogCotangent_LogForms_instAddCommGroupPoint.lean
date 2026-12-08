-- Prove2me | Definitions.hex_b2.hex_1d.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_instAddCommGroupPoint
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_instAddCommGroupPoint
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:58.649844+00:00
-- url     : https://prove2.me/theorems/b21d9ce2-a723-5c6e-bef8-2a537750add1
-- title:
--   Additive group instance on group law points
-- statement:
--   Provides the additive commutative group structure on the points of a group law, taken from the law's own structure.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:176

import Mathlib
import Definitions.hex_7f.hex_b8.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_Point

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

instance {ω : LogForms ρ} (G : ω.GroupLaw) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.Point L) :=
  G.group L


