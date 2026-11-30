-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NMPointZero_isBoundedH_one_3fb02014d979
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:52:12.345505+00:00
-- url     : https://prove2.me/submissions/0a07abee-02b7-4216-a067-a115d8c61cce

import Mathlib
import Definitions.hex_05.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMSmallSection
import Definitions.hex_1d.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StArithNMLift
import Definitions.hex_bc.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StAmpleOnModelRestrict
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b8.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_form_eq_zero_of_unitPoint_13babd4cbc4a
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.NMPointZero
namespace GroundTheory.Heights₂.Heights.Targets.NMPointZero
theorem _root_.solution :
    IsBoundedH (Geo.mCoordIdeal (ι := blockIdx fun _ : Unit ↦ 0) unitPoint) unitPoint
      (GroundTheory.Heights₂.Heights.Inter.hermZpow line ((1 : ℕ) : ℤ)) 1 (1 / 2) 1 := by
  intro dg dh g h z hg hh hd he _
  have hdd : dg = dh := by
    funext k
    have h1 := hd k
    simp [GroundTheory.Heights₂.Heights.Inter.hermZpow, line] at h1
    exact_mod_cast h1
  subst hdd
  have hgh : g - h = 0 := by
    refine form_eq_zero_of_unitPoint (δ := dg) ?_ ?_
    · exact ((geoMultiHomog_iff g dg).mp hg).sub ((geoMultiHomog_iff h dg).mp hh)
    · rw [map_sub, he, one_mul, sub_self]
  rw [sub_eq_zero.mp hgh]
  simp [GroundTheory.Heights₂.Heights.Inter.hermZpow, line]
  linarith [norm_nonneg (eval z (map (Int.castRingHom ℂ) h))]
end GroundTheory.Heights₂.Heights.Targets.NMPointZero
