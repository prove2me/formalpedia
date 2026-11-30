-- Prove2me | solution 1 for GlobalTheory.RationalCount.separated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:58:31.645638+00:00
-- url     : https://prove2.me/submissions/526b3a99-350b-408c-8314-6586c8fcb67b

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Theorems.hex_18.hex_75.Thm_GlobalTheory_RationalCount_comap_bijective
import Theorems.hex_51.hex_ff.Thm_GlobalTheory_RationalCount_opNormAt_eq
import Theorems.hex_7b.hex_94.Thm_GlobalTheory_RationalCount_uMat_eq
import Theorems.hex_11.hex_1e.Thm_GlobalTheory_RationalCount_mulVec_mem
import Theorems.hex_3b.hex_a5.Thm_GlobalTheory_RationalCount_truncatedLeastLatticeSize_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a5.hex_fe.Thm_Formalism_HN_sizeIneq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_Count_FrameMajorant_comap_bijective
import Theorems.hex_8f.hex_83.Thm_GlobalTheory_NearLowerCompare_frm_isUnit
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_NearLowerCompare_lamX_isLattice
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_T_orthogonal_canonicalFiltration_steps_autPoint
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.RationalCount
variable (I : AutInst)
namespace GlobalTheory.RationalCount
theorem _root_.solution (hn : 1 ≤ I.n) (x y a b : I.GA) (ha : a ∈ I.GFset) (hb : b ∈ I.GFset)
    (haK : (x⁻¹ * a * y).2 ∈ I.Kset) (hbK : (x⁻¹ * b * y).2 ∈ I.Kset) (hab : a ≠ b) :
    tau1 I x * tau1 I y ≤ (∏ v, ‖op (uMat ((x⁻¹ * a * y).1 v)) - op (uMat ((x⁻¹ * b * y).1 v))‖) ^
      ((1 : ℝ) / Fintype.card (InfinitePlace I.F)) := by
  have : IsTotallyComplex I.E := I.cm.cmUnram.1
  obtain ⟨γ, -, hγ1, hγ2⟩ := ha
  obtain ⟨η, -, hη1, hη2⟩ := hb
  have hne : (γ : Matrix (Fin I.n) (Fin I.n) I.E) - η ≠ 0 := by
    intro h
    have h' : (γ : Matrix (Fin I.n) (Fin I.n) I.E) = η := sub_eq_zero.1 h
    refine hab (Prod.ext (funext fun v => Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_)))
    · exact (hγ1 v).trans (h' ▸ (hη1 v).symm)
    · exact hγ2.trans (h' ▸ hη2.symm)
  have hx := GlobalTheory.NearLowerCompare.lamX_isLattice I x
  have hy := GlobalTheory.NearLowerCompare.lamX_isLattice I y
  have h := sizeIneq I.E _ _ _ _ (bas I) (frm I y) (bas I) (frm I x)
    (GlobalTheory.NearLowerCompare.frm_isUnit I y) (GlobalTheory.NearLowerCompare.frm_isUnit I x)
    (Matrix.toLin' ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - η)) (lamX I y) (lamX I x) hy.fg hx.fg
    (by
      rintro _ ⟨z, hz, rfl⟩
      have := sub_mem (mulVec_mem I x y a γ hγ2 haK z hz) (mulVec_mem I x y b η hη2 hbK z hz)
      simpa [Matrix.sub_mulVec] using this)
    (by
      intro h0
      apply hne
      apply Matrix.toLin'.injective
      rw [map_zero]
      refine LinearMap.ext_on hy.span_eq_top fun z hz => ?_
      exact (Submodule.eq_bot_iff _).1 h0 _ ⟨z, hz, rfl⟩)
  rw [(GlobalTheory.T.orthogonal_canonicalFiltration_steps_autPoint I y).2.1 hn, div_inv_eq_mul] at h
  have e1 : (nPl I.E : ℝ) = Fintype.card (InfinitePlace I.F) := by
    rw [nPl, Fintype.card_of_bijective (comap_bijective I)]
  have e2 : ∏ w, opNormAt (bas I) (frm I y) (bas I) (frm I x) w
      (Matrix.toLin' ((γ : Matrix (Fin I.n) (Fin I.n) I.E) - η)) =
      ∏ v, ‖op (uMat ((x⁻¹ * a * y).1 v)) - op (uMat ((x⁻¹ * b * y).1 v))‖ := by
    refine Fintype.prod_bijective _ (comap_bijective I) _ _ fun w => ?_
    rw [opNormAt_eq, uMat_eq I x y a γ _ (hγ1 _), uMat_eq I x y b η _ (hη1 _), op, op, op, ← map_sub, ← map_sub,
      Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]
  rw [e1, e2] at h
  refine le_trans ?_ h
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (truncatedLeastLatticeSize_pos I hn y).le
    ((truncatedLeastLatticeSize_pos I hn x).le.trans (min_le_right _ _))
end GlobalTheory.RationalCount
