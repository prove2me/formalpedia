-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbMonomial_proof_ea1e073887b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:06.141542+00:00
-- url     : https://prove2.me/submissions/0e93ad3b-dd0b-491d-a24b-df6c92cd36ef

import Mathlib
import Definitions.hex_51.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbMonomial
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_90.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallGenTwist
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbMonomial
import Theorems.hex_cb.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbedMonomialBound_smallGen_of_monomialsBounded_c428b81afe92
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FsLineLevi_proof_536c23856f50
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_28.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbSemipos_proof_97a0ed3a5d4c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_d0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_proof_67bb824a797b
import Theorems.hex_d7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_fsH_a_259554df0230
import Theorems.hex_35.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_proof_b4e742aa279f
import Theorems.hex_d4.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenTwist_smallGen_zcomb_2c2575cb523a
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBoundedMul SmallGenTwist
noncomputable section
open PerturbedMonomialBound
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PerturbMonomial
theorem _root_.solution (hDeg : GenDegAmple.Statement) : PerturbMonomial.Statement := by
  intro K _ ι _ Ω _ y D a A P0 q _ hV _ ha hP0 hsemi hmono _
  have hBa : (HermLine.zcomb A (fsH ι) q 1).a = fun k => (q : ℤ) * a k + 1 := by
    funext k
    simp [HermLine.zcomb, ha, fsH_a]
  refine ⟨hP0, ?_, ?_, ?_⟩
  · exact PerturbSemipos.proof K ι P0 (mCoordIdeal y) A q 1 hsemi (by positivity) zero_le_one
  · rw [hBa]
    refine hDeg K ι Ω y D _ hV fun k => ?_
    have : (0 : ℤ) ≤ (q : ℤ) * a k := by positivity
    omega
  · have h := smallGen_zcomb y A (smallGen_of_monomialsBounded y A a ha hmono) q 1
    rw [Nat.cast_one] at h
    exact h
end PerturbMonomial
end GroundTheory.Heights₂.Heights.HilbertSamuel
