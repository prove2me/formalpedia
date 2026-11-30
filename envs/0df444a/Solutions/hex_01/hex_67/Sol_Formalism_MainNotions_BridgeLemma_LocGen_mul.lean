-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.LocGen.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:53:35.304591+00:00
-- url     : https://prove2.me/submissions/52a3ac0e-3e22-4bc3-a216-698db3e36c31

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Theorems.hex_fd.hex_fd.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_mem
import Theorems.hex_ab.hex_ca.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_add
import Theorems.hex_28.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_mul
import Theorems.hex_24.hex_56.Thm_Formalism_MainNotions_BridgeLemma_memLocalization_of_smul
import Theorems.hex_1e.hex_71.Thm_Formalism_MainNotions_BridgeLemma_LocGen_self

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
  {p : HeightOneSpectrum (𝓞 F)}
namespace Formalism.MainNotions.BridgeLemma
namespace LocGen
theorem _root_.solution {I J : FractionalIdeal (𝓞 E)⁰ E} {c c' : E} (h : LocGen p I c) (h' : LocGen p J c') :
    LocGen p (I * J) (c * c') := by
  have hs := h.self
  have hs' := h'.self
  obtain ⟨hc, hI⟩ := h
  obtain ⟨hc', hJ⟩ := h'
  refine ⟨mul_ne_zero hc hc', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨a, ha, hax⟩ := hx
    apply memLocalization_of_smul ha
    have key : ∀ w ∈ I * J, atP p 1 (w / (c * c')) := by
      intro w hw
      exact FractionalIdeal.mul_induction_on (C := fun w => atP p 1 (w / (c * c'))) hw
        (fun i hi j hj => by
          have h3 := memLocalization_mul ((hI i).1 (memLocalization_of_mem hi)) ((hJ j).1 (memLocalization_of_mem hj))
          rw [one_mul] at h3
          show atP p 1 (i * j / (c * c'))
          rw [← div_mul_div_comm]
          exact h3)
        (fun y z hy hz => by
          have hy' : atP p 1 (y / (c * c')) := hy
          have hz' : atP p 1 (z / (c * c')) := hz
          show atP p 1 ((y + z) / (c * c'))
          rw [add_div]
          exact memLocalization_add hy' hz')
    have h4 := key _ hax
    rwa [mul_div_assoc] at h4
  · have h3 := memLocalization_mul (memLocalization_mul hs hs') hx
    rw [mul_one] at h3
    have e : c * c' * (x / (c * c')) = x := by
      field_simp
    rwa [e] at h3
end LocGen
end Formalism.MainNotions.BridgeLemma
