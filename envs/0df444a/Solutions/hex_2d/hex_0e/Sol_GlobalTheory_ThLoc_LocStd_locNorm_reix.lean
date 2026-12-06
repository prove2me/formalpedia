-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocStd.locNorm_reix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:18:01.810912+00:00
-- url     : https://prove2.me/submissions/20efbe62-07bf-43c8-beee-6c67015fc491

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_70.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_Th0CharMulOpUTh0HalfPeriodEq
import Definitions.hex_02.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationIntertwinerPrimeIndexStatement
import Definitions.hex_9d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveIdealBaseThetaVectorNormalisedEveryPlaceStatement
import Definitions.hex_39.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalisationTensorPowersStatement
import Definitions.hex_e9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalNormalizationIntegralScalarStatement
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrime
import Theorems.hex_32.hex_48.Thm_GlobalTheory_ThLoc_LocStd_matH_reix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_29.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_betaSemi
import Theorems.hex_6a.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_betaStd
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3d.hex_a3.Thm_Formalism_L2_Ker_KS_inter_pb
import Theorems.hex_f0.hex_51.Thm_Formalism_L2_Ker_KS_relIdx_pb
import Theorems.hex_da.hex_6e.Thm_Formalism_L2_Ker_conj_conj
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_fc.hex_43.Thm_Formalism_L2_Th1_H_product_theta_mem
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_Th1_H_stdDataCm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_FourthRootStd_betaSemi
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_FourthRootStd_betaStd
import Theorems.hex_29.hex_d4.Thm_GlobalTheory_FourthRootStd_half
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_b0.hex_07.Thm_PI_KLW_Pair_half
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
noncomputable section
open scoped BigOperators ComplexConjugate
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (σ : n' ≃ n)
namespace GlobalTheory.ThLoc.LocStd
theorem _root_.solution (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hcm : CmOK a₀ b₀ c₀ dK) (h : Matrix n n ℂ) (h' : Matrix n' n' ℂ) (hh : ∀ i j, h' i j = h (σ i) (σ j))
    (Λ : AddSubgroup (n → ℂ)) (hSD : IsSelfDual (matH h) Λ) (hSt : ∀ x ∈ Λ, cmTheta b₀ dK • x ∈ Λ)
    (θ : (n → ℂ) → ℂ) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
    (H : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι) :
    LocNorm a₀ b₀ dK ha hdK lam hlam h' (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom) (fun z => θ (reixE σ z)) p ι := by
  obtain ⟨g₁, ε, hiso, hnd, hidx, hε, hker⟩ := H
  set σ₄ : Fin 4 × n' ≃ Fin 4 × n := Equiv.prodCongr (Equiv.refl _) σ with hσ₄
  set E4 := reixE σ₄ with hE4
  set L₀ := cmL a₀ b₀ dK ha hdK lam hlam with hL₀
  have hblk : ∀ w w', blk4 h' w w' = blk4 h (σ₄ w) (σ₄ w') := by
    intro w w'
    simp only [blk4, hσ₄, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id, hh]
  have hstd : ∀ w w' : Fin 4 × n', (((Formalism.L2.Th1.F.area L₀ : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 4 × n') (Fin 4 × n') ℂ)) w w' =
      (((Formalism.L2.Th1.F.area L₀ : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℂ)) (σ₄ w) (σ₄ w') := by
    intro w w'
    simp only [Matrix.smul_apply, Matrix.one_apply, σ₄.injective.eq_iff]
  have hHs : ∀ x y, Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n') x y = Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n) (E4 x) (E4 y) :=
    matH_reix σ₄ _ _ hstd
  have hHb : ∀ x y, matH (blk4 h') x y = matH (blk4 h) (E4 x) (E4 y) := matH_reix σ₄ _ _ hblk
  let g₁' : (Fin 4 × n' → ℂ) ≃ₗ[ℂ] (Fin 4 × n' → ℂ) := E4.trans (g₁.trans E4.symm)
  have hg : ∀ z, E4 (g₁' z) = g₁ (E4 z) := fun z => by simp [g₁']
  have hP : pow4 (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom) = (pow4 Λ).comap E4.toLinearMap.toAddMonoidHom := by
    ext z
    exact Iff.rfl
  have hS : Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n') =
      (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n)).comap E4.toLinearMap.toAddMonoidHom := by
    ext z
    simp only [Formalism.L2.Th1.H.stdLat, AddSubgroup.mem_comap, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hz w
      exact hz _
    · intro hz w
      have h1 := hz (σ₄ w)
      have e : (E4.toLinearMap.toAddMonoidHom z) (σ₄ w) = z w := by
        show z (σ₄.symm (σ₄ w)) = z w
        rw [σ₄.symm_apply_apply]
      rwa [e] at h1
  have hI : imgLat (g₁' : (Fin 4 × n' → ℂ) →ₗ[ℂ] (Fin 4 × n' → ℂ)) (pow4 (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom)) =
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)).comap E4.toLinearMap.toAddMonoidHom := by
    rw [hP]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E4 x, hx, (hg x).symm⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨E4.symm y, ?_, ?_⟩
      · show E4 (E4.symm y) ∈ pow4 Λ
        rw [LinearEquiv.apply_symm_apply]
        exact hy
      · show g₁' (E4.symm y) = z
        apply E4.injective
        rw [hg, LinearEquiv.apply_symm_apply]
        exact hyz
  have hnz : Formalism.L2.Th1.H.relIdx (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
  have SD := Formalism.L2.Th1.H.stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hcm.1 hcm.2.1 hcm.2.2.1 n h Λ g₁ hiso hSD hSt hnz hidx
  have hF := (Formalism.L2.Th1.H.product_theta_mem L₀ (lam * a₀) (Fin 4 × n) SD.per SD.half _ SD.betaStd).1.2
  have hF0 : Formalism.L2.Th1.H.F0 L₀ (lam * a₀) (Fin 4 × n') = fun v => Formalism.L2.Th1.H.F0 L₀ (lam * a₀) (Fin 4 × n) (E4 v) := by
    funext v
    exact (Equiv.prod_comp σ₄.symm (fun w' => Formalism.L2.Th1.F.th0 L₀ (lam * a₀ / 2) (v w'))).symm
  have hHerm : IsHerm (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n)) := by
    intro x y
    show (∑ i, ∑ j, y i * _ * conj (x j)) = conj (∑ i, ∑ j, x i * _ * conj (y j))
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, map_sum, map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hα : ∀ x, alphaQ (Real.sqrt dK / 2) (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n')) x =
      alphaQ (Real.sqrt dK / 2) (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n)) (E4 x) := by
    intro x
    simp only [alphaQ, Formalism.L2.Th1.H.qOf, hHs]
  have e1 := Formalism.L2.Ker.KS.inter_pb E4 _ _ hHs hHerm (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n))
    (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) _ _ (fun x _ => hα x) (fun x _ => hα x) SD.betaSemi hnz _ hF
  refine ⟨g₁', ε, ?_, ?_, ?_, hε, ?_⟩
  · intro x y
    show Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n') (g₁' x) (g₁' y) = matH (blk4 h') x y
    rw [hHs, hg, hg, hHb]
    exact hiso (E4 x) (E4 y)
  · rw [hS, hI, Formalism.L2.Ker.KS.relIdx_pb]
    exact hnd
  · rw [hS, hI, Formalism.L2.Ker.KS.relIdx_pb]
    exact hidx
  · funext z
    have t1 : Formalism.L2.Th1.H.tens4 (fun z => θ (reixE σ z)) z = Formalism.L2.Th1.H.tens4 θ (E4 z) := rfl
    rw [t1, hker]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    unfold Formalism.L2.Th1.H.kernel4
    rw [hS, hI, hF0]
    have e2 := congrFun e1 (g₁' z)
    rw [hg] at e2
    exact e2.symm
end GlobalTheory.ThLoc.LocStd
