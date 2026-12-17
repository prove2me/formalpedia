-- Prove2me | solution 1 for GlobalTheory.UpperGrowth.qsum_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:17.203486+00:00
-- url     : https://prove2.me/submissions/9499d9a4-0314-4f4c-b81e-31fc6c20b84e

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex
namespace GlobalTheory.UpperGrowth
theorem _root_.solution {d : ℕ} (A : Fin d → Fin d → ℂ) (u : Fin d → ℝ) (hu : ‖u‖ ≤ 1) :
    ‖∑ i, ∑ j, (u i : ℂ) * A i j * (u j : ℂ)‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  have hi : ‖(u i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact (norm_le_pi_norm u i).trans hu
  have hj : ‖(u j : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real]; exact (norm_le_pi_norm u j).trans hu
  rw [norm_mul, norm_mul]
  calc ‖(u i : ℂ)‖ * ‖A i j‖ * ‖(u j : ℂ)‖ ≤ 1 * ‖A i j‖ * 1 := by gcongr
    _ = ‖A i j‖ := by ring
end GlobalTheory.UpperGrowth
