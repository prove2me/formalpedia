-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.ker_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:56:34.827698+00:00
-- url     : https://prove2.me/submissions/b0b9f982-e47d-4344-85b7-2fa228aef949

import Definitions.hex_b1.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LeadingMinorSecondProj
import Definitions.hex_a6.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientEqZeroIff
import Theorems.hex_4a.hex_26.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_llMap_of_last
import Theorems.hex_4c.hex_da.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstQuotient_eq_zero_iff
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_64.hex_7f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_cornerRatio_firstProj
import Theorems.hex_45.hex_8f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_cornerRatio_secondProj
import Theorems.hex_a9.hex_c7.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_apply
import Theorems.hex_8e.hex_7e.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_isUnit_iff_ph
import Theorems.hex_94.hex_98.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laG_llMap
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_52.hex_14.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_secondProj_apply
import Theorems.hex_ec.hex_9f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_trO_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) (T T' : F) (TT : M.R) (hTT : g.e (TT : E) = (T, T'))
    (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (Z : M.Mat (r + 1))
    (hZ : Z.Z.map M.R.subtype = HermSp.ZZplusOf M Zh T T') (hu : IsUnit Zh.det)
    (hG : IsUnit (Zh.det * M.L.cj Zh.det - algebraMap F E (T * T') *
      ((Zh.submatrix Fin.castSucc Fin.castSucc).det * M.L.cj (Zh.submatrix Fin.castSucc Fin.castSucc).det)))
    (l : Fin (r + 1) → M.R) (h1 : mk1 hs Z TT l = 0) (h2 : laG (ZZm g Zh T T') l = 0) :
    l ∈ headCols Z.Z := by
  obtain ⟨m, rfl⟩ := (firstQuotient_eq_zero_iff hs Z TT l).1 h1
  rw [laG_llMap hs Zh T T' Z hZ hu] at h2
  have hq := q_ne g
  have hd1 := ((isUnit_iff_ph (g := g) _).1 hu).1
  have hd2 := ((isUnit_iff_ph (g := g) _).1 hu).2
  have hG1 := ((isUnit_iff_ph (g := g) _).1 hG).1
  have ecj : ∀ x : E, ph1 g (M.L.cj x) = ph2 g x := fun x => by
    rw [firstProj_apply, secondProj_apply, g.e_cj]; rfl
  have eal1 : ∀ c : F, ph1 g (algebraMap F E c) = c := fun c => by rw [firstProj_apply, AlgEquiv.commutes]; rfl
  have eal2 : ∀ c : F, ph2 g (algebraMap F E c) = c := fun c => by rw [secondProj_apply, AlgEquiv.commutes]; rfl
  have et1 : ph1 g (tau0 g T T') = -T / (g.q : F) := by simp [firstProj_apply]
  have et2 : ph2 g (tau0 g T T') = T' / (g.q : F) := by simp [secondProj_apply]
  have eT1 : ph1 g (TT : E) = T := by rw [firstProj_apply, hTT]
  have eT2 : ph2 g (TT : E) = T' := by rw [secondProj_apply, hTT]
  set a := ph1 g ((m (Fin.last r) : M.R) : E) with ha
  set b := ph2 g ((m (Fin.last r) : M.R) : E) with hb
  have etr : ((trO hs (m (Fin.last r)) : 𝒪[F]) : F) = (a - b) / (g.q : F) := by rw [trO_coe]; rfl
  have H1 := congrArg (ph1 g) h2
  have H2 := congrArg (ph2 g) h2
  simp only [map_sub, map_mul, map_one, map_zero, eal1, eal2, et1, et2, eT1, eT2, etr,
    cornerRatio_firstProj hs Zh T T' hu, cornerRatio_secondProj hs Zh T T' hu] at H1 H2
  rw [← ha] at H1
  rw [← hb] at H2
  have E1 : a * ph1 g Zh.det + T * ph1 g (Zh.submatrix Fin.castSucc Fin.castSucc).det * b = 0 := by
    field_simp [hd1, hq] at H1
    linear_combination H1
  have E2 : b * ph2 g Zh.det + T' * ph2 g (Zh.submatrix Fin.castSucc Fin.castSucc).det * a = 0 := by
    field_simp [hd2, hq] at H2
    linear_combination H2
  have hG1' : ph1 g Zh.det * ph2 g Zh.det - T * T' * (ph1 g (Zh.submatrix Fin.castSucc Fin.castSucc).det *
      ph2 g (Zh.submatrix Fin.castSucc Fin.castSucc).det) ≠ 0 := by
    simpa [map_sub, map_mul, ecj, eal1] using hG1
  have ha0 : a = 0 := by
    have : a * (ph1 g Zh.det * ph2 g Zh.det - T * T' * (ph1 g (Zh.submatrix Fin.castSucc Fin.castSucc).det *
        ph2 g (Zh.submatrix Fin.castSucc Fin.castSucc).det)) = 0 := by
      linear_combination ph2 g Zh.det * E1 - T * ph1 g (Zh.submatrix Fin.castSucc Fin.castSucc).det * E2
    exact (mul_eq_zero.1 this).resolve_right hG1'
  have hb0 : b = 0 := by
    rw [ha0, mul_zero, add_zero] at E2
    exact (mul_eq_zero.1 E2).resolve_right hd2
  have hm : m (Fin.last r) = 0 := by
    apply Subtype.ext
    apply g.e.injective
    rw [ZeroMemClass.coe_zero, map_zero]
    exact Prod.ext ha0 hb0
  rw [llMap_of_last hs Z TT m hm]
  exact mulVec_mem_headCols _ _ hm
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
