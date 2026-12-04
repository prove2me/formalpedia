-- Prove2me | Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:16.349938+00:00
-- url     : https://prove2.me/theorems/4ef43e66-9caa-50f7-a616-8074880b202c
-- title:
--   Conj Sep
-- statement:
--   Definitions and structural lemmas for Conj Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/ConjSep.lean

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
namespace UpperTheory.V.Af
section Sep
variable {G H V V' V'' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V'']
def Sep (σ : ℂ ≃+* ℂ) (ρ : Representation ℂ G V) (ρ' : Representation ℂ G V') : Prop :=
  ∀ x : V, x ≠ 0 → ∃ p : V →+ V', (∀ (c : ℂ) v, p (c • v) = σ c • p v) ∧ (∀ g v, p (ρ g v) = ρ' g (p v)) ∧ p x ≠ 0
variable {σ σ' : ℂ ≃+* ℂ} {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'} {ρ'' : Representation ℂ G V''}
end Sep
section Sat
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {ρ' : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V'}
end Sat
section Fin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end Fin
end UpperTheory.V.Af


