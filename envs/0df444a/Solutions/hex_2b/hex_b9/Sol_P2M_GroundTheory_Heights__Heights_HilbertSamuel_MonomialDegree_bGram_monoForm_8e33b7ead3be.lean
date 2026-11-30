-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bGram_monoForm_8e33b7ead3be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:22.988889+00:00
-- url     : https://prove2.me/submissions/a6306e5d-1972-4f4b-8cf7-770d2568801f

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_e4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb
import Theorems.hex_76.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_gaussMeasure_eq_1a7bc834dc20
import Theorems.hex_55.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
import Theorems.hex_de.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e
import Theorems.hex_15.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integral_gaussC_mono_dec6041b0f7f
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_ba.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_adtEnum_injective
import Theorems.hex_a2.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_adtEnum_sum
import Theorems.hex_ac.hex_9b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_supSt_gram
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution (D n : ℕ) :
    bGram (gaussMeasure (Ix (Fin (D + 1)))) (fun k => secFun (monoForm D n k))
        (wgt (fsMetric (Ix (Fin (D + 1)))) n) =
      Matrix.diagonal fun k => ((monoNormSq (adtEnum D n k) : ℝ) : ℂ) := by
  ext i j
  rw [bGram, Matrix.of_apply, gaussMeasure_eq, integral_map_equiv]
  simp only [secFun_monoForm, comp_ptEquiv, wgt, fs_rho_ptEquiv]
  rw [integral_gaussC_mono D n (adtEnum_sum D n i) (adtEnum_sum D n j), supSt_gram, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, (adtEnum_injective D n).ne hij]
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
