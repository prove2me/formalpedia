-- Prove2me | Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:34.654837+00:00
-- url     : https://prove2.me/theorems/2a591dbb-d5f0-40bc-9325-b50eb1880c10
-- title:
--   Parts Sign
-- statement:
--   Definitions and structural lemmas for Parts Sign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PartsSign.lean

import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
namespace UpperTheory.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime]
def IsConjOm (σ : Ω ≃+* Ω) : Prop := ∃ j : Ω →+* ℂ, ∀ x, j (σ x) = starRingEnd ℂ (j x)
variable [IsCMField E]
theorem IsConjOm.isLift {σ : Ω ≃+* Ω} (h : IsConjOm σ) : IsLift (cE E) σ := by
  obtain ⟨j, hj⟩ := h
  intro x
  apply j.injective
  rw [hj]
  exact (IsCMField.complexEmbedding_complexConj E (j.comp (algebraMap E Ω)) x).symm
end UpperTheory.V
end


