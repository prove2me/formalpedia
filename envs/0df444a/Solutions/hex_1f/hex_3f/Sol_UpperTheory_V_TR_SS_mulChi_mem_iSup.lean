-- Prove2me | solution 1 for UpperTheory.V.TR.SS.mulChi_mem_iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:17:46.41648+00:00
-- url     : https://prove2.me/submissions/44124f76-6e4d-4f79-8280-9b85ad5f5180

import Mathlib
import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_05.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalTwists_Reduce
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist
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
theorem _root_.solution (χ : HChar F) {φ : Sm F a} (h : φ ∈ ⨆ π : CuspSub F a, π.V) :
    mulChi a χ φ ∈ ⨆ π : CuspSub F a, π.V := by
  have : (⨆ π : CuspSub F a, π.V).map (mulChi a χ).toLinearMap ≤ ⨆ π : CuspSub F a, π.V := by
    rw [Submodule.map_iSup]
    exact iSup_le fun π => le_iSup (fun π : CuspSub F a => π.V) (π.twist χ)
  exact this ⟨φ, h, rfl⟩
end UpperTheory.V.TR.SS
