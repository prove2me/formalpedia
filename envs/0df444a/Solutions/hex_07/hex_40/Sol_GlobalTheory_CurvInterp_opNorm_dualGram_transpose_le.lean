-- Prove2me | solution 1 for GlobalTheory.CurvInterp.opNorm_dualGram_transpose_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:53.000551+00:00
-- url     : https://prove2.me/submissions/99e2b4a5-bd26-40ba-b623-f3f248356353

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_4e.hex_88.Thm_GlobalTheory_CurvInterp_form_dualGram_star
import Theorems.hex_bd.hex_aa.Thm_GlobalTheory_CurvInterp_star_mulVec_dualGram
import Theorems.hex_43.hex_f4.Thm_GlobalTheory_CurvInterp_gnorm_dualGram_star
import Theorems.hex_ec.hex_27.Thm_GlobalTheory_CurvInterp_posDef_dualGram
import Theorems.hex_9c.hex_7e.Thm_GlobalTheory_CurvInterp_le_of_sq_le_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_c8.hex_e0.Thm_GlobalTheory_HermFrame_gnorm_sq
import Theorems.hex_1e.hex_4f.Thm_GlobalTheory_HermFrame_norm_form_le
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CurvInterp
theorem _root_.solution {M : Matrix n n ℂ} (hM : M.PosDef) (T : Matrix n n ℂ) :
    opNorm (dualGram M) (dualGram M) Tᵀ ≤ opNorm M M T := by
  have hu : IsUnit M.det := (isUnit_iff_isUnit_det _).1 hM.isUnit
  have hK := posDef_dualGram hM
  refine opNorm_le_of_bound (opNorm_nonneg _ _ _) fun u => ?_
  have hx : star (Mᵀ *ᵥ (dualGram M *ᵥ star (Tᵀ *ᵥ u))) = Tᵀ *ᵥ u := star_mulVec_dualGram hu _
  set x := Tᵀ *ᵥ u with hxdef
  set w := dualGram M *ᵥ star x
  have e : form (dualGram M) x x = form (dualGram M) u (star (Mᵀ *ᵥ (T *ᵥ w))) := by
    calc form (dualGram M) x x = form (dualGram M) x (star (Mᵀ *ᵥ w)) := by rw [hx]
      _ = x ⬝ᵥ w := form_dualGram_star hu x w
      _ = u ⬝ᵥ T *ᵥ w := by
          show (Tᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ T *ᵥ w
          rw [mulVec_transpose, ← dotProduct_mulVec]
      _ = _ := (form_dualGram_star hu u _).symm
  have hw : gnorm M w = gnorm (dualGram M) x := by rw [← gnorm_dualGram_star hM.isHermitian hu, hx]
  have h1 : gnorm (dualGram M) x ^ 2 ≤ gnorm (dualGram M) u * opNorm M M T * gnorm (dualGram M) x := by
    calc gnorm (dualGram M) x ^ 2 = (form (dualGram M) x x).re := gnorm_sq hK.posSemidef x
      _ ≤ ‖form (dualGram M) x x‖ := Complex.re_le_norm _
      _ = ‖form (dualGram M) u (star (Mᵀ *ᵥ (T *ᵥ w)))‖ := by rw [e]
      _ ≤ gnorm (dualGram M) u * gnorm (dualGram M) (star (Mᵀ *ᵥ (T *ᵥ w))) :=
          norm_form_le hK.posSemidef _ _
      _ = gnorm (dualGram M) u * gnorm M (T *ᵥ w) := by
          rw [gnorm_dualGram_star hM.isHermitian hu]
      _ ≤ gnorm (dualGram M) u * (opNorm M M T * gnorm M w) :=
          mul_le_mul_of_nonneg_left (gnorm_mulVec_le hM hM.posSemidef T w) (gnorm_nonneg _ _)
      _ = _ := by rw [hw]; ring
  rw [mul_comm]
  exact le_of_sq_le_mul (gnorm_nonneg _ _)
    (mul_nonneg (gnorm_nonneg _ _) (opNorm_nonneg _ _ _)) h1
end GlobalTheory.CurvInterp
