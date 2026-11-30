-- Prove2me | Definitions.hex_52.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_ConjKQ
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_ConjKQ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:40:01.238948+00:00
-- url     : https://prove2.me/theorems/521da122-6e34-5554-8878-d28efb9fb66b
-- title:
--   Conj KQ
-- statement:
--   Definitions and structural lemmas for Conj KQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/ConjugateSets/ConjKQ.lean

import Mathlib
import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (jL)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction
def jI (d : ℕ) (𝔞 : Ideal (𝓞 (KQ d))) : ℂ := jL (latI (algebraMap (KQ d) ℂ) 𝔞 1)
def JSet (d : ℕ) : Set ℂ := {y | ∃ 𝔟 : Ideal (𝓞 (KQ d)), 𝔟 ≠ ⊥ ∧ y = jI d 𝔟}
def ConjKQ (d : ℕ) : Prop :=
  ∀ cc : Ideal (𝓞 (KQ d)), cc ≠ ⊥ → ∀ (M : IntermediateField ℚ ℂ) [NumberField M] (h : jI d cc ∈ M),
    (∀ ρ : M →ₐ[ℚ] ℂ, ∃ 𝔟 : Ideal (𝓞 (KQ d)), 𝔟 ≠ ⊥ ∧ ρ ⟨jI d cc, h⟩ = jI d 𝔟) ∧
    ∀ 𝔟 : Ideal (𝓞 (KQ d)), 𝔟 ≠ ⊥ →
      ((Finset.univ.filter fun ρ : M →ₐ[ℚ] ℂ => ρ ⟨jI d cc, h⟩ = jI d 𝔟).card : ℝ) *
        (Fintype.card (ClassGroup (𝓞 (KQ d))) : ℝ) = (Module.finrank ℚ M : ℝ)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction
end


