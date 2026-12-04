-- Prove2me | solution 1 for GlobalTheory.LatHalfInt.frMap_int_of_mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:54:15.823999+00:00
-- url     : https://prove2.me/submissions/36b3f981-10a2-4a10-9570-ac0829d1e762

import Mathlib
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictHalfApply
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_78.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDenNotMemOfCountEqZero
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatricesIntegralOfMemCompletedLattice
import Theorems.hex_f3.hex_40.Thm_GlobalTheory_LatHalfInt_idem_mul_mem
import Theorems.hex_b2.hex_e2.Thm_GlobalTheory_LatHalfInt_row_frame_mem
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_LatHalfInt_sandwich_apply
import Theorems.hex_5b.hex_b9.Thm_GlobalTheory_LatHalfInt_cF_eToEAf
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_db.hex_70.Thm_GlobalTheory_DualPairCheck_gram_star
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_78.hex_e5.Thm_GlobalTheory_LatVac_finTens_add
import Theorems.hex_0d.hex_ea.Thm_GlobalTheory_LatVac_finTens_neg
import Theorems.hex_f5.hex_1a.Thm_GlobalTheory_LatVac_finTens_zero
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LatVac_gram_star
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cc.hex_37.Thm_GlobalTheory_PlaceDatum_tmul_mem_int
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_PlaceVec_cF_mem_int
import Theorems.hex_40.hex_b5.Thm_GlobalTheory_PlaceVec_frMapAdj_add
import Theorems.hex_07.hex_24.Thm_GlobalTheory_PlaceVec_frMapAdj_eq
import Theorems.hex_32.hex_77.Thm_GlobalTheory_PlaceVec_tmul_mem_int
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
open Classical
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LatHalfInt
variable {D : D7}
namespace GlobalTheory.LatHalfInt
theorem _root_.solution : ∀ {D : D7} {S T : HSp D} {F : Frame S T}, F.Good → ∀ {R : Finset (Pl D.host.E)},
    PlacesOK ∅ R → ∀ {x : WO S T}, IsHalf (idem R) x → x ∈ F.lat →
      IsIntM (frMapO S T F.βS F.βT x) ∧ IsIntM (frMapAdj S T F.βS F.βT x) := by
  intro D S T F hF R hR x hx hlat
  let fO : WO S T →+ Matrix (Fin T.rank) (Fin S.rank) (EAf D) :=
    AddMonoidHom.mk' (frMapO S T F.βS F.βT) (fun x y => by unfold frMapO; rw [Matrix.map_add _ (map_add (toEAf D)), Matrix.mul_add, Matrix.add_mul])
  let fA : WO S T →+ Matrix (Fin S.rank) (Fin T.rank) (EAf D) :=
    AddMonoidHom.mk' (frMapAdj S T F.βS F.βT) (GlobalTheory.PlaceVec.frMapAdj_add S T F.βS F.βT)
  let mR : WO S T →+ WO S T :=
    AddMonoidHom.mk' (fun u => Matrix.of fun i j => idem R * u i j) (fun u v => by ext i j; simp [mul_add])
  let p : WO S T → Prop := fun u => IsIntM (fO (mR u)) ∧ IsIntM (fA (mR u))
  have hadd : ∀ u v, p u → p v → p (u + v) := by
    intro u v hu hv
    simp only [p, map_add]
    exact ⟨fun i j => add_mem (hu.1 i j) (hv.1 i j), fun i j => add_mem (hu.2 i j) (hv.2 i j)⟩
  have hneg : ∀ u, p u → p (-u) := by
    intro u hu
    simp only [p, map_neg]
    exact ⟨fun i j => neg_mem (hu.1 i j), fun i j => neg_mem (hu.2 i j)⟩
  have hzero : p 0 := by
    simp only [p, map_zero]
    exact ⟨fun i j => zero_mem _, fun i j => zero_mem _⟩
  have hgen : ∀ α ∈ intAf D.host.F, ∀ a ∈ D.host.AA, ∀ s ∈ F.ΛS, ∀ t ∈ F.ΛT,
      p (GlobalTheory.LatVac.finTens α (GlobalTheory.LatVac.genMap S T a s t)) := by
    intro α hα a ha s hs t ht
    set z : EAf D := toEAf D (idem R) * eToEAf D a * ((1 : D.host.E) ⊗ₜ[D.host.F] α) with hzdef
    set col : Fin T.rank → EAf D := fun i => eToEAf D (t i) with hcol
    set row : Fin S.rank → EAf D := fun j => eToEAf D (∑ k, star (s k) * S.gram k j) with hrow
    have hz : z ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
      mul_mem (idem_mul_mem hR ha) (GlobalTheory.PlaceDatum.tmul_mem_int (one_mem _) hα)
    have hm : ∀ m : D.host.E, (m ⊗ₜ[D.host.F] α : EAf D) = eToEAf D m * ((1 : D.host.E) ⊗ₜ[D.host.F] α) := by
      intro m
      change _ = (m ⊗ₜ[D.host.F] (1 : Af D.host.F)) * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hY : (mR (GlobalTheory.LatVac.finTens α (GlobalTheory.LatVac.genMap S T a s t))).map (toEAf D) =
        Matrix.of fun i j => z * col i * row j := by
      ext i j
      simp only [mR, AddMonoidHom.mk'_apply, Matrix.map_apply, Matrix.of_apply, GlobalTheory.LatVac.finTens,
        GlobalTheory.LatVac.genMap]
      rw [map_mul]
      change toEAf D (idem R) * ((a * t i * ∑ k, star (s k) * S.gram k j) ⊗ₜ[D.host.F] α) = _
      rw [hm, map_mul, map_mul]
      simp only [hzdef, hcol, hrow]
      ring
    have hcolI : ∀ i, ((F.βT⁻¹).val *ᵥ col) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
      (hF.frT col).1 (Submodule.subset_span ⟨t, ht, rfl⟩)
    have hrowI : ∀ j, (row ᵥ* F.βS.val) j ∈ Formalism.L2.Herm.intAf D.host.F D.host.E :=
      fun j => row_frame_mem hF.sdS hF.frS hs j
    constructor
    · intro i j
      have e1 : fO (mR (GlobalTheory.LatVac.finTens α (GlobalTheory.LatVac.genMap S T a s t))) =
          (F.βT⁻¹).val * Matrix.of (fun i j => z * col i * row j) * F.βS.val := by
        change frMapO S T F.βS F.βT _ = _
        unfold frMapO
        rw [hY]
      rw [e1, sandwich_apply]
      exact mul_mem (mul_mem hz (hcolI i)) (hrowI j)
    · intro i j
      have eT : ((Matrix.of fun i j => z * col i * row j).map (GlobalTheory.AdelicLatMove.cF D))ᵀ =
          Matrix.of fun a b => GlobalTheory.AdelicLatMove.cF D z * GlobalTheory.AdelicLatMove.cF D (row a) *
            GlobalTheory.AdelicLatMove.cF D (col b) := by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply, map_mul]
        ring
      have e1 : fA (mR (GlobalTheory.LatVac.finTens α (GlobalTheory.LatVac.genMap S T a s t))) =
          ((F.βS⁻¹).val * (S.gram⁻¹).map (eToEAf D)) *
            Matrix.of (fun a b => GlobalTheory.AdelicLatMove.cF D z * GlobalTheory.AdelicLatMove.cF D (row a) *
              GlobalTheory.AdelicLatMove.cF D (col b)) * (T.gram.map (eToEAf D) * F.βT.val) := by
        change frMapAdj S T F.βS F.βT _ = _
        rw [GlobalTheory.PlaceVec.frMapAdj_eq, hY, eT]
      have hr : (fun a => GlobalTheory.AdelicLatMove.cF D (row a)) = fun a => eToEAf D ((S.gram *ᵥ s) a) := by
        funext a
        simp only [hrow, cF_eToEAf, star_sum, star_mul', star_star, GlobalTheory.LatVac.gram_star, Matrix.mulVec, dotProduct]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hc : (fun b => GlobalTheory.AdelicLatMove.cF D (col b)) = fun b => eToEAf D (star (t b)) := by
        funext b
        simp only [hcol, cF_eToEAf]
      have hv1 : ((F.βS⁻¹).val * (S.gram⁻¹).map (eToEAf D)) *ᵥ (fun a => GlobalTheory.AdelicLatMove.cF D (row a)) =
          (F.βS⁻¹).val *ᵥ fun a => eToEAf D (s a) := by
        rw [← Matrix.mulVec_mulVec, hr]
        congr 1
        funext a
        rw [show (fun a => eToEAf D ((S.gram *ᵥ s) a)) = (eToEAf D) ∘ (S.gram *ᵥ s) from rfl,
          ← RingHom.map_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (GlobalTheory.LatVac.gram_det_isUnit S),
          Matrix.one_mulVec]
      have hv2 : (fun b => GlobalTheory.AdelicLatMove.cF D (col b)) ᵥ* (T.gram.map (eToEAf D) * F.βT.val) =
          (fun k => eToEAf D (∑ i, star (t i) * T.gram i k)) ᵥ* F.βT.val := by
        rw [← Matrix.vecMul_vecMul, hc]
        congr 1
        funext k
        rw [show (fun b => eToEAf D (star (t b))) = (eToEAf D) ∘ (star t) from rfl, ← RingHom.map_vecMul]
        simp only [Matrix.vecMul, dotProduct, Pi.star_apply]
      rw [e1, sandwich_apply, hv1, hv2]
      refine mul_mem (mul_mem (GlobalTheory.PlaceVec.cF_mem_int hz) ?_) (row_frame_mem hF.sdT hF.frT ht j)
      exact (hF.frS _).1 (Submodule.subset_span ⟨s, hs, rfl⟩) i
  have hmem : ∀ α ∈ intAf D.host.F, ∀ M ∈ GlobalTheory.LatVac.latRat S T (F.ΛS : Set (Fin S.rank → D.host.E))
      (F.ΛT : Set (Fin T.rank → D.host.E)), p (GlobalTheory.LatVac.finTens α M) := by
    intro α hα M hM
    induction hM using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, s, hs, t, ht, rfl⟩ := hw
      exact hgen α hα a ha s hs t ht
    | zero => rw [GlobalTheory.LatVac.finTens_zero]; exact hzero
    | add x y _ _ hx hy => rw [GlobalTheory.LatVac.finTens_add]; exact hadd _ _ hx hy
    | neg x _ hx => rw [GlobalTheory.LatVac.finTens_neg]; exact hneg _ hx
  have hp : p x := GlobalTheory.LatVac.latO_induction hmem hzero hadd hneg hlat
  have e : mR x = x := Matrix.ext fun i j => hx i j
  change IsIntM (frMapO S T F.βS F.βT (mR x)) ∧ IsIntM (frMapAdj S T F.βS F.βT (mR x)) at hp
  rwa [e] at hp
end GlobalTheory.LatHalfInt
