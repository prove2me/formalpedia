-- Prove2me | solution 1 for GlobalTheory.BKTwist.exists_twisted_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:02:46.230745+00:00
-- url     : https://prove2.me/submissions/bb43df0e-5e73-4507-a466-842d574adfa0

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsModificationOfFiltration
import Definitions.hex_30.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFacts
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_c8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_33.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwistedModificationAtE
import Theorems.hex_69.hex_5b.Thm_GlobalTheory_BKTwist_isUnit_det_of_approx
import Theorems.hex_82.hex_d3.Thm_P2M_GlobalTheory_BKTwist_isUnit_aDp_zA__21a360fba22e
import Theorems.hex_b6.hex_f0.Thm_P2M_GlobalTheory_BKTwist_oD_int__c39b6f70171a
import Theorems.hex_fd.hex_50.Thm_GlobalTheory_BKTwist_mul_mem_ideal
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0d.hex_b3.Thm_GlobalTheory_BKModif_exists_modification_of_filtration
import Theorems.hex_01.hex_03.Thm_GlobalTheory_BKModif_l_ne_zero
import Theorems.hex_ab.hex_5e.Thm_GlobalTheory_BKModif_map_smul_ringHom
import Theorems.hex_f8.hex_47.Thm_GlobalTheory_BKModif_mulFil
import Theorems.hex_4d.hex_fe.Thm_GlobalTheory_BKModif_mul_comm_of_scalar
import Theorems.hex_90.hex_aa.Thm_GlobalTheory_BSP_LocalizedLatticeBasis_l_ne_zero
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_8d.hex_31.Thm_GlobalTheory_MemLoc_ker_localizedTheta_eq_span_of_dvd
import Theorems.hex_4f.hex_f0.Thm_GlobalTheory_MemLoc_seed_fil
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_ab.hex_73.Thm_GlobalTheory_RingIface_isUnit_of_generator
import Theorems.hex_a8.hex_b1.Thm_GlobalTheory_RingIface_pD_eq_alg
import Theorems.hex_db.hex_38.Thm_GlobalTheory_RingIface_zD_alg
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_27.hex_e8.Thm_IsUnitOfGenerator_Bridge_isUnit_of_generator
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKTwist
set_option maxHeartbeats 2000000
namespace GlobalTheory.BKTwist
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (C : Core l), C.InvdR → ∀ (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) (ℤ_[l])) (H : Hodge C (bk.ev bk.E) (fun g => (ρ g).map (zOm l)) K) (U U' : Matrix (Fin d) (Fin d) (Per.BdR l)) (Λ₀ : Matrix (Fin d) (Fin d) (Per.BdRp l)), U * U' = 1 → (∀ g : ↥(GK K), (ρ g).map (Per.zD l) * (U * Λ₀.map (algebraMap (Per.BdRp l) (Per.BdR l))).map (Per.σD (g : GQ l)) = U * Λ₀.map (algebraMap (Per.BdRp l) (Per.BdR l))) → (∀ m : ℕ, ∃ (k : ℕ) (Λ Λ' : Matrix (Fin d) (Fin d) (bk.S)), Λ * Λ' = (l : bk.S) ^ (2 * k) • (1 : Matrix (Fin d) (Fin d) (bk.S)) ∧ ∀ i j, (Λ.map ((aDp l).comp bk.ev) - (l : Per.BdRp l) ^ k • Λ₀) i j ∈ Per.FilP l m) → ∀ N₀ : ℕ, ∃ (N c₂ : ℕ) (X X' : Matrix (Fin d) (Fin d) (bk.S)), N₀ ≤ N ∧ X * X' = ((l : bk.S) ^ c₂ * bk.E ^ (2 * N)) • (1 : Matrix (Fin d) (Fin d) (bk.S)) ∧ (∀ i j, (U * X.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev))) i j ∈ Per.FilD l N) ∧ ∀ i j, (X'.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) * U') i j ∈ Per.FilD l N := by
  intro l _ K bk C hI d ρ H U U' Λ₀ hUU' hinv happ N₀
  obtain ⟨hFilP, hmul, hanti, hP, hbd, hxi, -⟩ := GlobalTheory.MemLoc.seed_fil l C (bk.ev bk.E) bk.span_ev
  have hmap0 : ∀ z : Per.BdRp l, algebraMap (Per.BdRp l) (Per.BdR l) z ∈ Per.FilD l 0 := by
    intro z
    have := (hP 0 z).2 (by rw [hFilP 0, pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top)
    simpa using this

  obtain ⟨k1, Λ1, Λ1', h1, hD1⟩ := happ 1
  have hdet : IsUnit Λ₀.det := by
    refine isUnit_det_of_approx Λ₀ (Λ1.map ((aDp l).comp bk.ev)) (Λ1'.map ((aDp l).comp bk.ev)) k1 ?_ hD1
    rw [← Matrix.map_mul, h1, GlobalTheory.BKModif.map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  have hΛ : Λ₀ * Λ₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet

  obtain ⟨Q₀, hQ₀⟩ : ∃ Q : Matrix (Fin d) (Fin d) (Per.BdR l), Q = U * Λ₀.map (algebraMap (Per.BdRp l) (Per.BdR l)) := ⟨_, rfl⟩
  obtain ⟨Q₀', hQ₀'⟩ : ∃ Q : Matrix (Fin d) (Fin d) (Per.BdR l), Q = Λ₀⁻¹.map (algebraMap (Per.BdRp l) (Per.BdR l)) * U' := ⟨_, rfl⟩
  have hQQ : Q₀ * Q₀' = 1 := by
    rw [hQ₀, hQ₀', Matrix.mul_assoc, ← Matrix.mul_assoc (Λ₀.map _), ← Matrix.map_mul, hΛ,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hUU']
  have hQQ' : Q₀' * Q₀ = 1 := mul_eq_one_comm.1 hQQ
  have hinvQ₀ : ∀ g : ↥(GK K), (ρ g).map (Per.zD l) * Q₀.map (Per.σD (g : GQ l)) = Q₀ := fun g => by
    rw [hQ₀]; exact hinv g
  have hρ : ∀ g : ↥(GK K), ((ρ g).map (zOm l)).map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp C.o) =
      (ρ g).map (Per.zD l) := by
    intro g; ext i j; simp [zOm, GlobalTheory.RingIface.zD_alg, C.o_sec.z, aDp]
  have hinvQ : ∀ g : ↥(GK K), (ρ g).map (Per.zD l) * H.Q.map (Per.σD (g : GQ l)) = H.Q := fun g => by
    rw [← hρ g]; exact H.inv g g.2

  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin d) (Fin d) (Per.BdR l), c = Q₀' * H.Q := ⟨_, rfl⟩
  have hcσ : ∀ g : ↥(GK K), c.map (Per.σD (g : GQ l)) = c := by
    intro g
    have hσ1 : Q₀.map (Per.σD (g : GQ l)) * Q₀'.map (Per.σD (g : GQ l)) = 1 := by
      rw [← Matrix.map_mul, hQQ, Matrix.map_one _ (map_zero _) (map_one _)]
    have key : Q₀ * c.map (Per.σD (g : GQ l)) = H.Q := by
      calc Q₀ * c.map (Per.σD (g : GQ l)) = ((ρ g).map (Per.zD l) * Q₀.map (Per.σD (g : GQ l))) *
            (Q₀'.map (Per.σD (g : GQ l)) * H.Q.map (Per.σD (g : GQ l))) := by rw [hinvQ₀ g, hc, Matrix.map_mul]
        _ = (ρ g).map (Per.zD l) * (Q₀.map (Per.σD (g : GQ l)) * Q₀'.map (Per.σD (g : GQ l))) *
            H.Q.map (Per.σD (g : GQ l)) := by simp only [Matrix.mul_assoc]
        _ = H.Q := by rw [hσ1, Matrix.mul_one, hinvQ g]
    calc c.map (Per.σD (g : GQ l)) = (Q₀' * Q₀) * c.map (Per.σD (g : GQ l)) := by rw [hQQ', Matrix.one_mul]
      _ = Q₀' * (Q₀ * c.map (Per.σD (g : GQ l))) := Matrix.mul_assoc _ _ _
      _ = c := by rw [key, hc]

  have hx : ∀ i j, ∃ x ∈ K.1, C.oD x = c i j := fun i j => hI K (c i j) (fun g hg => by
    have := congrFun (congrFun (hcσ ⟨g, hg⟩) i) j
    simpa using this)
  choose x hxK hxc using hx
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  classical
  obtain ⟨y, hy0, hint⟩ := exists_integral_multiples ℤ_[l] ℚ_[l]
    (Finset.univ.image fun p : Fin d × Fin d => (⟨x p.1 p.2, hxK p.1 p.2⟩ : ↥K.1))
  obtain ⟨z, hz⟩ : ∃ z : Matrix (Fin d) (Fin d) ↥(OL K), ∀ i j,
      z.map (C.oD.comp (K.1.val.toRingHom.comp (OL K).val.toRingHom)) i j =
        algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (Per.zA l y)) * c i j := by
    refine ⟨fun i j => ⟨y • ⟨x i j, hxK i j⟩, hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))⟩,
      fun i j => ?_⟩
    change C.oD (K.1.val.toRingHom ((OL K).val.toRingHom _)) = _
    rw [← hxc, ← oD_int']
    congr 1
    change ((y • (⟨x i j, hxK i j⟩ : ↥K.1) : ↥K.1) : Om l) = _
    rw [← algebraMap_smul ℚ_[l] y, Algebra.smul_def]
    simp
  have hu := isUnit_aDp_zA' hy0
  obtain ⟨w, hw⟩ := hu.exists_right_inv

  have hξ : IsUnit (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E))) := by
    have hk : Per.kerP l = Ideal.span {algebraMap (Per.Ainf l) (Per.AinfP l) (bk.ev bk.E)} :=
      ker_localizedTheta_eq_span_of_dvd l (bk.ev bk.E) fun a => by
        rw [← RingHom.mem_ker, ← bk.span_ev, Ideal.mem_span_singleton]
    have hun := GlobalTheory.RingIface.isUnit_of_generator l hk
    rw [GlobalTheory.RingIface.pD_eq_alg] at hun
    simpa only [aDp, RingHom.comp_apply] using hun
  obtain ⟨ξi, hξi⟩ := hξ.exists_right_inv

  have hQform : H.Q = H.V.map (algebraMap (Per.BdRp l) (Per.BdR l)) *
      Matrix.diagonal (fun j => ξi ^ H.q * algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.p j) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.map_apply]
    have := H.Q_eq i j
    calc H.Q i j = (ξi ^ H.q * algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q) * H.Q i j := by
          rw [← mul_pow, mul_comm ξi, hξi, one_pow, one_mul]
      _ = ξi ^ H.q * (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q * H.Q i j) := by ring
      _ = _ := by rw [this, map_mul, map_pow]; ring
  have hVdet : IsUnit H.V.det := (Matrix.isUnit_iff_isUnit_det H.V).1 H.unit
  obtain ⟨Qi, hQi⟩ : ∃ Qi : Matrix (Fin d) (Fin d) (Per.BdR l), Qi =
      Matrix.diagonal (fun i => algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q * ξi ^ H.p i) *
        H.V⁻¹.map (algebraMap (Per.BdRp l) (Per.BdR l)) := ⟨_, rfl⟩
  have hQQi : H.Q * Qi = 1 := by
    rw [hQform, hQi, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have : (fun j => ξi ^ H.q * algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.p j *
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q * ξi ^ H.p j)) = fun _ => 1 := by
      funext j
      rw [show ξi ^ H.q * algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.p j *
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q * ξi ^ H.p j) =
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) * ξi) ^ H.q *
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) * ξi) ^ H.p j by ring, hξi, one_pow, one_pow, mul_one]
    rw [this, Matrix.diagonal_one, Matrix.one_mul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hVdet,
      Matrix.map_one _ (map_zero _) (map_one _)]

  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin d) (Fin d) (Per.BdR l), β = algebraMap (Per.BdRp l) (Per.BdR l) w • Qi := ⟨_, rfl⟩
  obtain ⟨kk, hkk⟩ : ∃ kk : Fin d → ℤ, kk = fun i => (H.p i : ℤ) - H.q := ⟨_, rfl⟩
  have hcmap : z.map (C.oD.comp (K.1.val.toRingHom.comp (OL K).val.toRingHom)) =
      algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (Per.zA l y)) • c := by
    ext i j; rw [hz, Matrix.smul_apply, smul_eq_mul]
  have hQ₀c : Q₀ * z.map (C.oD.comp (K.1.val.toRingHom.comp (OL K).val.toRingHom)) =
      algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (Per.zA l y)) • H.Q := by
    rw [hcmap, Matrix.mul_smul, hc, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  have hprod : Q₀ * z.map (C.oD.comp (K.1.val.toRingHom.comp (OL K).val.toRingHom)) * β = 1 := by
    rw [hQ₀c, hβ, Matrix.smul_mul, Matrix.mul_smul, hQQi, smul_smul, ← map_mul, hw, map_one, one_smul]
  have hQmem : ∀ r i, H.Q r i ∈ Per.FilD l (kk i) := by
    intro r i
    refine (hxi (kk i) H.q (H.Q r i)).1 ?_
    rw [H.Q_eq r i, show kk i + (H.q : ℤ) = ((H.p i : ℕ) : ℤ) by rw [hkk]; ring]
    refine (hP _ _).2 ?_
    rw [hFilP]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hQ₀cmem : ∀ r i, (Q₀ * z.map (C.oD.comp (K.1.val.toRingHom.comp (OL K).val.toRingHom))) r i ∈
      Per.FilD l (kk i) := by
    intro r i
    rw [hQ₀c, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hQmem r i)
  have hβmem : ∀ i j, β i j ∈ Per.FilD l (-kk i) := by
    intro i j
    rw [hβ, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ((hxi (-kk i) (H.p i) (Qi i j)).1 ?_)
    have e : algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.p i * Qi i j =
        algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E) ^ H.q * H.V⁻¹ i j) := by
      rw [hQi, Matrix.diagonal_mul, Matrix.map_apply, map_mul, map_pow]
      rw [show algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.p i *
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q * ξi ^ H.p i *
          algebraMap (Per.BdRp l) (Per.BdR l) (H.V⁻¹ i j)) =
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) * ξi) ^ H.p i *
        (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (bk.ev bk.E)) ^ H.q *
          algebraMap (Per.BdRp l) (Per.BdR l) (H.V⁻¹ i j)) by ring, hξi, one_pow, one_mul]
    rw [e, show -kk i + (H.p i : ℤ) = ((H.q : ℕ) : ℤ) by rw [hkk]; ring]
    refine (hP _ _).2 ?_
    rw [hFilP]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

  choose nb hnb using hbd
  obtain ⟨M, hMU, hMU'⟩ : ∃ M : ℕ, (∀ r s, nb (U r s) ≤ M) ∧ ∀ r s, nb (U' r s) ≤ M :=
    ⟨Finset.univ.sup (fun q : Fin d × Fin d => max (nb (U q.1 q.2)) (nb (U' q.1 q.2))),
      fun r s => le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun q : Fin d × Fin d => max (nb (U q.1 q.2)) (nb (U' q.1 q.2))) (Finset.mem_univ (r, s))),
      fun r s => le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun q : Fin d × Fin d => max (nb (U q.1 q.2)) (nb (U' q.1 q.2))) (Finset.mem_univ (r, s)))⟩
  have hU : ∀ r s, U r s ∈ Per.FilD l (-(M : ℤ)) := fun r s =>
    hanti _ _ (by have := hMU r s; omega) (hnb _)
  have hU' : ∀ r s, U' r s ∈ Per.FilD l (-(M : ℤ)) := fun r s =>
    hanti _ _ (by have := hMU' r s; omega) (hnb _)
  obtain ⟨N, hN₀, hNk, hNQ⟩ : ∃ N : ℕ, N₀ ≤ N ∧ (∀ i, (kk i).natAbs ≤ N) ∧ ∀ r s, nb (Q₀ r s) ≤ N :=
    ⟨max N₀ (max (Finset.univ.sup fun i => (kk i).natAbs) (Finset.univ.sup fun q : Fin d × Fin d => nb (Q₀ q.1 q.2))),
      le_max_left _ _,
      fun i => le_trans (Finset.le_sup (f := fun i => (kk i).natAbs) (Finset.mem_univ i))
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      fun r s => le_trans (Finset.le_sup (f := fun q : Fin d × Fin d => nb (Q₀ q.1 q.2)) (Finset.mem_univ (r, s)))
        (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  have hk : ∀ i, |kk i| ≤ N := fun i => by rw [Int.abs_eq_natAbs]; exact_mod_cast hNk i
  have hQ₀N : ∀ r s, Q₀ r s ∈ Per.FilD l (-(N : ℤ)) := fun r s =>
    hanti _ _ (by have := hNQ r s; omega) (hnb _)
  obtain ⟨c₂, X₀, X₀', hX₀, -, hQX, hXQ⟩ := GlobalTheory.BKModif.exists_modification_of_filtration l K bk C d Q₀ Q₀' hQQ
    N d kk z β hk hQ₀N hQ₀cmem hβmem hprod

  obtain ⟨k, Λ, Λ', hΛΛ, hΛD⟩ := happ (N + M)
  have hφψ : ∀ A : Matrix (Fin d) (Fin d) bk.S, A.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) =
      (A.map ((aDp l).comp bk.ev)).map (algebraMap (Per.BdRp l) (Per.BdR l)) := fun A => by ext; rfl
  have hφ0 : ∀ s : bk.S, ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) s ∈ Per.FilD l 0 :=
    fun s => hmap0 _
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin d) (Fin d) (Per.BdRp l),
      D = Λ.map ((aDp l).comp bk.ev) - (l : Per.BdRp l) ^ k • Λ₀ := ⟨_, rfl⟩
  have hDm : ∀ i j, (D.map (algebraMap (Per.BdRp l) (Per.BdR l))) i j ∈ Per.FilD l ((N + M : ℕ) : ℤ) :=
    fun i j => (hP _ _).2 (by rw [hD]; exact hΛD i j)
  have hΛsplit : Λ.map ((aDp l).comp bk.ev) = (l : Per.BdRp l) ^ k • Λ₀ + D := by rw [hD]; abel
  refine ⟨N, c₂ + 2 * k, Λ * X₀, X₀' * Λ', hN₀, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc X₀, hX₀, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hΛΛ,
      smul_smul]
    congr 1
    ring
  · have e : U * (Λ * X₀).map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) =
        algebraMap (Per.BdRp l) (Per.BdR l) ((l : Per.BdRp l) ^ k) •
          (Q₀ * X₀.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev))) +
        U * D.map (algebraMap (Per.BdRp l) (Per.BdR l)) *
          X₀.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) := by
      rw [Matrix.map_mul, hφψ Λ, hΛsplit, Matrix.map_add _ (map_add _), GlobalTheory.BKModif.map_smul_ringHom, hQ₀]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    intro r j
    rw [e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    refine add_mem (Submodule.smul_mem _ _ (hQX r j)) ?_
    have h1 : ∀ r t, (U * D.map (algebraMap (Per.BdRp l) (Per.BdR l))) r t ∈ Per.FilD l N :=
      fun r t => GlobalTheory.BKModif.mulFil hmul hanti U _ (fun _ _ => -(M : ℤ)) (fun _ _ => ((N + M : ℕ) : ℤ))
        (fun _ _ => (N : ℤ)) hU hDm (fun _ _ _ => by push_cast; omega) r t
    exact GlobalTheory.BKModif.mulFil hmul hanti _ _ (fun _ _ => (N : ℤ)) (fun _ _ => 0) (fun _ _ => (N : ℤ)) h1
      (fun _ _ => hφ0 _) (fun _ _ _ => by simp) r j
  · have hl0 := GlobalTheory.BKModif.l_ne_zero bk
    have hΛ'Λ : Λ' * Λ = ((l : bk.S) ^ (2 * k)) • (1 : Matrix (Fin d) (Fin d) bk.S) :=
      GlobalTheory.BKModif.mul_comm_of_scalar Λ Λ' _ (pow_ne_zero _ hl0) hΛΛ
    have hA'A : Λ'.map ((aDp l).comp bk.ev) * Λ.map ((aDp l).comp bk.ev) =
        ((l : Per.BdRp l) ^ (2 * k)) • (1 : Matrix (Fin d) (Fin d) (Per.BdRp l)) := by
      rw [← Matrix.map_mul, hΛ'Λ, GlobalTheory.BKModif.map_smul_ringHom, Matrix.map_one _ (map_zero _) (map_one _)]
      simp
    have key : (l : Per.BdRp l) ^ k • Λ'.map ((aDp l).comp bk.ev) =
        (l : Per.BdRp l) ^ (2 * k) • Λ₀⁻¹ - Λ'.map ((aDp l).comp bk.ev) * D * Λ₀⁻¹ := by
      rw [hD, Matrix.mul_sub, Matrix.mul_smul, hA'A, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_assoc (Λ'.map _) Λ₀, hΛ, Matrix.mul_one]
      abel
    have hE : ∀ i j, (Λ'.map ((aDp l).comp bk.ev) * D * Λ₀⁻¹) i j ∈ Per.FilP l (N + M) :=
      mul_mem_ideal _ _ _ _ (fun i j => by rw [hD]; exact hΛD i j)
    have hEm : ∀ i j, ((Λ'.map ((aDp l).comp bk.ev) * D * Λ₀⁻¹).map (algebraMap (Per.BdRp l) (Per.BdR l))) i j ∈
        Per.FilD l ((N + M : ℕ) : ℤ) := fun i j => (hP _ _).2 (hE i j)
    have e : algebraMap (Per.BdRp l) (Per.BdR l) ((l : Per.BdRp l) ^ k) •
        ((X₀' * Λ').map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) * U') =
        algebraMap (Per.BdRp l) (Per.BdR l) ((l : Per.BdRp l) ^ (2 * k)) •
          (X₀'.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) * Q₀') -
        X₀'.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) *
          (Λ'.map ((aDp l).comp bk.ev) * D * Λ₀⁻¹).map (algebraMap (Per.BdRp l) (Per.BdR l)) * U' := by
      rw [Matrix.map_mul, hφψ Λ', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul,
        ← GlobalTheory.BKModif.map_smul_ringHom, key, Matrix.map_sub _ (map_sub _), GlobalTheory.BKModif.map_smul_ringHom, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hQ₀']
    intro r j
    have hfin : algebraMap (Per.BdRp l) (Per.BdR l) ((l : Per.BdRp l) ^ k) *
        ((X₀' * Λ').map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) * U') r j ∈ Per.FilD l N := by
      have := congrFun (congrFun e r) j
      rw [Matrix.smul_apply, smul_eq_mul] at this
      rw [this, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
      refine sub_mem (Submodule.smul_mem _ _ (hXQ r j)) ?_
      have h1 : ∀ r t, (X₀'.map ((algebraMap (Per.BdRp l) (Per.BdR l)).comp ((aDp l).comp bk.ev)) *
          (Λ'.map ((aDp l).comp bk.ev) * D * Λ₀⁻¹).map (algebraMap (Per.BdRp l) (Per.BdR l))) r t ∈
            Per.FilD l ((N + M : ℕ) : ℤ) :=
        fun r t => GlobalTheory.BKModif.mulFil hmul hanti _ _ (fun _ _ => 0) (fun _ _ => ((N + M : ℕ) : ℤ))
          (fun _ _ => ((N + M : ℕ) : ℤ)) (fun _ _ => hφ0 _) hEm (fun _ _ _ => by simp) r t
      exact GlobalTheory.BKModif.mulFil hmul hanti _ _ (fun _ _ => ((N + M : ℕ) : ℤ)) (fun _ _ => -(M : ℤ))
        (fun _ _ => (N : ℤ)) h1 hU' (fun _ _ _ => by push_cast; omega) r j
    obtain ⟨v, hv⟩ := ((isUnit_l_BdRp l).pow k).exists_left_inv
    have key2 := Submodule.smul_mem _ v hfin
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, hv, map_one, one_mul] at key2
    exact key2
end GlobalTheory.BKTwist
