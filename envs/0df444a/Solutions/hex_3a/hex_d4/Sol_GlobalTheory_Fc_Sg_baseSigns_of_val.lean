-- Prove2me | solution 1 for GlobalTheory.Fc.Sg.baseSigns_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:48:35.313485+00:00
-- url     : https://prove2.me/submissions/92eb880e-316e-4bb4-974a-2f16f1f23ab3

import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_4a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BaseSignsOfVal
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_d8.hex_c3.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_uLast_le
import Theorems.hex_56.hex_16.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_uLast_nonpos
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_LvT_WtSign_mem_tops
import Theorems.hex_51.hex_1a.Thm_GlobalTheory_LvT_WtSign_uLast_le
import Theorems.hex_27.hex_e3.Thm_GlobalTheory_Mem_Base_mem_wts_tops
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Sg
open GlobalTheory.LvT.WtSign Formalism.MainNotions.product_first_zeroth_parts
namespace GlobalTheory.Fc.Sg
theorem _root_.solution (X : Stages) (L : SizeData₂ X.toD7) {C : FC} {cD ch : ℝ} (h : Val C cD ch L) :
    GlobalTheory.LvT.WtSign.BaseSigns X.B := by
  have hS : SignLaw X.toD7.hc (· ∈ tops X.toD7) := by
    refine ⟨uLast_le L, fun τ => ?_⟩
    by_cases hτ : τ ∈ tops X.toD7
    · exact eFirst_ge_of_uLast_le _ (uLast_le L τ hτ)
    · apply eFirst_ge_of_uLast_nonpos
      have hk : 0 < X.toD7.R.k := lt_of_lt_of_le (m_pos X.toD7.R) (by have := X.toD7.R.m_add_three_le_k; omega)
      have h1 := (h.hc.2.1 τ hk (fun h' => hτ ((mem_tops τ).2 h'))).2
      unfold uLast
      rw [h1]
      norm_num
  have e : ∀ τ, τ ∈ tops X.toD7 ↔ τ ∈ X.B.wts.tops := fun τ =>
    (mem_tops (D := assemble X.B X.C X.W X.V X.S X.N X.G) τ).trans (X.B.mem_wts_tops τ).symm
  exact ⟨fun τ hτ => hS.1 τ ((e τ).2 hτ), hS.2⟩
end GlobalTheory.Fc.Sg
