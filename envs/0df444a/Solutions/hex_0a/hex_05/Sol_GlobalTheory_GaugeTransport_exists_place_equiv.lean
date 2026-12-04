-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.exists_place_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:07:03.714491+00:00
-- url     : https://prove2.me/submissions/3277f4b2-904f-4272-8da3-39f9335bb3f1

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_93.hex_fb.Thm_GlobalTheory_GaugeTransport_exists_real_equiv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
namespace GlobalTheory.GaugeTransport
theorem _root_.solution (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E)
    (A' : Matrix (Fin I'.n) (Fin I.n) I.E) (hn : I'.n = I.n)
    (h1 : A * A' = 1) (h2 : A' * A = 1) (hA : Aᴴ * I.J * A = I'.J.map e) (v : InfinitePlace I.F) :
    ∃ T : Formalism.REAL.UJ (I'.ε (placeEquiv I I' e v)) ≃ₜ* Formalism.REAL.UJ (I.ε v),
      (∀ g (γ : Matrix (Fin I'.n) (Fin I'.n) I'.E),
        uMat g = (I'.P (placeEquiv I I' e v))⁻¹ * γ.map (I'.φ (placeEquiv I I' e v)) *
            I'.P (placeEquiv I I' e v) ↔
          uMat (T g) = (I.P v)⁻¹ * (A * γ.map e * A').map (I.φ v) * I.P v) ∧
      ∀ c c' : ℝ, IsGauge (I.ε v) c → IsGauge (I'.ε (placeEquiv I I' e v)) c' →
        (ENNReal.ofReal c' • Formalism.REAL.muG (I'.ε (placeEquiv I I' e v))).map T =
          ENNReal.ofReal c • Formalism.REAL.muG (I.ε v) := by
  obtain ⟨κ, hκ, h⟩ := exists_kappa I' ((I.φ v).comp e.toRingHom)
  replace h : ∀ x, I.φ v (e x) = κ (I'.φ (placeEquiv I I' e v) x) := h
  generalize placeEquiv I I' e v = v' at h ⊢
  have m1 : ∀ γ : Matrix (Fin I'.n) (Fin I'.n) I'.E, (γ.map e).map (I.φ v) = (γ.map (I'.φ v')).map κ :=
    fun γ => by ext i j; exact h _
  have m2 : ∀ X Y : Matrix (Fin I'.n) (Fin I'.n) ℂ, (X * Y).map κ = X.map κ * Y.map κ :=
    fun X Y => Matrix.map_mul (f := κ.toRingHom)
  have m3 : (1 : Matrix (Fin I'.n) (Fin I'.n) ℂ).map κ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have m4 : ((I'.P v').map κ)ᴴ = (I'.P v')ᴴ.map κ := by
    ext i j
    rcases hκ with h | h <;> simp [h]
  have m5 : (Formalism.REAL.Jm (I'.ε v')).map κ = Formalism.REAL.Jm (I'.ε v') := by
    ext i j
    simp only [Formalism.REAL.Jm, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have m6 : (A.map (I.φ v))ᴴ = Aᴴ.map (I.φ v) := by
    ext i j
    exact (I.cm.cmUnram.2.1 _ _).symm
  have a1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v))
  have a2 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v))
  have b1 : (I'.P v').map κ * (I'.P v')⁻¹.map κ = 1 := by
    rw [← m2, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (I'.P_unit v')), m3]
  have b2 := mul_eq_one_comm.1 b1
  have k1 : A.map (I.φ v) * A'.map (I.φ v) = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have k2 : A'.map (I.φ v) * A.map (I.φ v) = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
  have q1 : (I.P v)⁻¹ * A.map (I.φ v) * (I'.P v').map κ * ((I'.P v')⁻¹.map κ * A'.map (I.φ v) * I.P v) = 1 := by
    calc _ = (I.P v)⁻¹ * (A.map (I.φ v) * ((I'.P v').map κ * (I'.P v')⁻¹.map κ) * A'.map (I.φ v)) * I.P v := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [b1, Matrix.mul_one, k1, Matrix.mul_one, a2]
  have q2 : (I'.P v')⁻¹.map κ * A'.map (I.φ v) * I.P v * ((I.P v)⁻¹ * A.map (I.φ v) * (I'.P v').map κ) = 1 := by
    calc _ = (I'.P v')⁻¹.map κ * (A'.map (I.φ v) * (I.P v * (I.P v)⁻¹) * A.map (I.φ v)) * (I'.P v').map κ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [a1, Matrix.mul_one, k2, Matrix.mul_one, b2]
  obtain ⟨T, hT, hm⟩ := exists_real_equiv hn (I.ε v) (I'.ε v') κ hκ _ _ q1 q2 (by
    rw [← I.P_spec v, ← m5, ← I'.P_spec v', m2, m2, ← m1, ← hA, Matrix.map_mul, Matrix.map_mul, ← m6, ← m4]
    calc _ = ((I'.P v').map κ)ᴴ * ((A.map (I.φ v))ᴴ * ((I.P v * (I.P v)⁻¹)ᴴ * I.J.map (I.φ v) *
            (I.P v * (I.P v)⁻¹)) * A.map (I.φ v)) * (I'.P v').map κ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [a1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])
  refine ⟨T, fun g γ => ?_, hm⟩
  rw [hT, ← (conjMat κ _ _ q1 q2).injective.eq_iff]
  refine Eq.congr_right ?_
  change (I.P v)⁻¹ * A.map (I.φ v) * (I'.P v').map κ *
    ((I'.P v')⁻¹ * γ.map (I'.φ v') * I'.P v').map κ * ((I'.P v')⁻¹.map κ * A'.map (I.φ v) * I.P v) = _
  rw [m2, m2, Matrix.map_mul, Matrix.map_mul, m1]
  calc _ = (I.P v)⁻¹ * (A.map (I.φ v) * ((I'.P v').map κ * (I'.P v')⁻¹.map κ) * (γ.map (I'.φ v')).map κ *
          ((I'.P v').map κ * (I'.P v')⁻¹.map κ) * A'.map (I.φ v)) * I.P v := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [b1, Matrix.mul_one, Matrix.mul_one]
end GlobalTheory.GaugeTransport
