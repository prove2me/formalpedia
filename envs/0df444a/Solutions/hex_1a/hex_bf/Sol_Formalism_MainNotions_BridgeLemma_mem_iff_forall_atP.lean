-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.mem_iff_forall_atP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:43:42.866108+00:00
-- url     : https://prove2.me/submissions/86a6242a-1a4d-42db-b1d6-3d272ff5ed8e

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_83.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_int_smul_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (I : FractionalIdeal (𝓞 E)⁰ E) (t : E) :
    t ∈ I ↔ ∀ p : HeightOneSpectrum (𝓞 F), atP p I t := by
  constructor
  · intro h p
    refine ⟨1, fun h1 => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1), ?_⟩
    rw [show ((1 : 𝓞 F) : F) = 1 from rfl, map_one, one_mul]
    exact h
  · intro h
    let J : Ideal (𝓞 F) :=
      { carrier := {a | algebraMap F E (a : F) * t ∈ I}
        add_mem' := fun {a b} ha hb => by
          have ha' : algebraMap F E (a : F) * t ∈ I := ha
          have hb' : algebraMap F E (b : F) * t ∈ I := hb
          change algebraMap F E ((a : F) + (b : F)) * t ∈ I
          rw [map_add, add_mul]
          exact Submodule.add_mem (I : Submodule (𝓞 E) E) ha' hb'
        zero_mem' := by
          change algebraMap F E (0 : F) * t ∈ I
          rw [map_zero, zero_mul]
          exact Submodule.zero_mem (I : Submodule (𝓞 E) E)
        smul_mem' := fun c a ha => by
          have ha' : algebraMap F E (a : F) * t ∈ I := ha
          change algebraMap F E ((c : F) * (a : F)) * t ∈ I
          rw [map_mul, mul_assoc]
          exact int_smul_mem I c _ ha' }
    by_contra hne
    have hJ : J ≠ ⊤ := by
      intro hJ
      have h1 : (1 : 𝓞 F) ∈ J := by rw [hJ]; exact Submodule.mem_top
      have h1' : algebraMap F E ((1 : 𝓞 F) : F) * t ∈ I := h1
      rw [show ((1 : 𝓞 F) : F) = 1 from rfl, map_one, one_mul] at h1'
      exact hne h1'
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
    have hM0 : M ≠ ⊥ := by
      first
      | exact Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField F)
      | (intro h0; subst h0; exact NumberField.RingOfIntegers.not_isField F (Ring.isField_iff_maximal_bot.2 hM))
    obtain ⟨a, ha, hat⟩ := h ⟨M, hM.isPrime, hM0⟩
    exact ha (hJM hat)
end Formalism.MainNotions.BridgeLemma
