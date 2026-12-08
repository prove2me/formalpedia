-- Prove2me | Definitions.hex_26.hex_24.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_LawsOfSize
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_LawsOfSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:29.332478+00:00
-- url     : https://prove2.me/theorems/26240836-4c78-5a7a-9c4f-8b04111c16a4
-- title:
--   Group law of bounded size
-- statement:
--   A predicate saying every coefficient polynomial of the group law is the specialisation of an integer polynomial of size at most $g$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:243

import Mathlib
import Definitions.hex_25.hex_b7.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Bounded
import Definitions.hex_a3.hex_fc.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.LawsOfSize {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Common.Arithmetic.VojtaInequality.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l


