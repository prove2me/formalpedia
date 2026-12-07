-- Prove2me | solution 1 for UpperTheory.V.TR.SS.cuspSemisimple_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:55:05.864734+00:00
-- url     : https://prove2.me/submissions/94dbff43-e4b2-465a-b27d-72cdc2bf410d

import Mathlib
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Theorems.hex_b9.hex_c4.Thm_UpperTheory_V_TR_SS_exists_twist_zero
import Theorems.hex_df.hex_24.Thm_UpperTheory_V_TR_SS_mem_iSup_of_zero
import Theorems.hex_1f.hex_3f.Thm_UpperTheory_V_TR_SS_mulChi_mem_iSup
import Theorems.hex_3e.hex_22.Thm_GlobalTheory_CuspRep_mulChi_mul
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_CuspRep_mulChi_one
import Theorems.hex_5f.hex_ef.Thm_UpperTheory_V_TR_mulChi_mul
import Theorems.hex_d5.hex_23.Thm_UpperTheory_V_TR_mulChi_one
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.Mem.Chr.CharModel
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.SS
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
namespace UpperTheory.V.TR.SS
theorem _root_.solution (h : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ), ZeroCompl F a) :
    UpperTheory.V.Published.CuspSemisimpleReal := by
  rintro F _ _ _ a φ hφ ⟨s, hs⟩
  rcases eq_or_ne a 0 with rfl | ha
  · refine le_iSup (fun π : CuspSub F 0 => π.V) (CuspSub.triv F zero_le_one) ?_
    exact Submodule.mem_span_singleton.2 ⟨φ.1 1, Subtype.ext (funext fun g => by
      rw [Subsingleton.elim g 1]; exact mul_one _)⟩
  · obtain ⟨χ, hχ⟩ := exists_twist_zero ha hs
    have h1 := mulChi_mem_iSup χ⁻¹ (mem_iSup_of_zero (h F a) (hφ.mulChi χ) hχ)
    rwa [← mulChi_mul, mul_inv_cancel, mulChi_one] at h1
end UpperTheory.V.TR.SS
