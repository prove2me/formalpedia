-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_chartMon_45daf455ba86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:28:23.991274+00:00
-- url     : https://prove2.me/submissions/aa968a92-3074-46d0-9d56-8f47e94b3fa7

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Theorems.hex_b7.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_pow_e5e479977a36
import Theorems.hex_af.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_isMultiHomog_prod_e5b2ff989c93
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_20.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_isMultiHomog_X_a46f864d89cf
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution (c : ∀ k, ι k) (e : K → ℕ) : IsMultiHomog (chartMon (S := S) c e) e := by
  classical
  have h := isMultiHomog_prod (S := S) Finset.univ (fun k => (X ⟨k, c k⟩ : MRingOver S ι) ^ e k)
    (fun k => e k • fun l => if l = k then 1 else 0)
    (fun k _ => isMultiHomog_pow (GenSESStep.isMultiHomog_X k (c k)) (e k))
  have he : (∑ k, e k • fun l : K => if l = k then (1 : ℕ) else 0) = e := by
    funext l
    simp [Finset.sum_apply]
  rw [he] at h
  exact h
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
