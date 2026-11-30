-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.core_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:22:57.879057+00:00
-- url     : https://prove2.me/submissions/cb3a5396-57d4-4c4f-b17e-2be9d78df39e

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
import Theorems.hex_c7.hex_f2.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_exists_schwartz_coord
import Theorems.hex_9d.hex_84.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_integral_eq_coord
import Theorems.hex_20.hex_49.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_norm_diag_le_polar
import Theorems.hex_87.hex_e4.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_lintegral_prod_le
import Theorems.hex_ef.hex_28.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_phase_polar
import Theorems.hex_6e.hex_98.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_continuous_phase
import Theorems.hex_18.hex_f7.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_detW_transpose
import Theorems.hex_73.hex_b3.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_detW_pos
import Theorems.hex_4b.hex_b1.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_weight_le
import Theorems.hex_f4.hex_a2.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_sq_prod_rpow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_16.hex_47.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_mixOp_apply
import Theorems.hex_da.hex_10.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Vol_volume_bound
import Theorems.hex_6c.hex_6e.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Vol_weight_le
import Theorems.hex_e6.hex_3c.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_mem_hermC
import Theorems.hex_f6.hex_ed.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Weyl_weyl_differencing
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.mixOp_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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


section
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
private theorem coreC_comp_eq_integral_tupCoord_phase {W : Type} [Fintype W] {n M N : ℕ} (J : W → Matrix (Fin M) (Fin M) ℂ)
    (μ : Measure (W → Fin n → Fin M → ℂ)) (e : (W → Fin n → Fin M → ℂ) ≃+ (Fin N → ℝ))
    (f : SchwartzMap (Fin N → ℝ) ℂ) (g : SchwartzMap (TupV W n M) ℂ)
    (hg : ∀ x, g x = f (e (tupCoord x))) (c : ℝ)
    (hc : ∀ F : (W → Fin n → Fin M → ℂ) → ℂ, ∫ X, F X ∂μ = (c : ℂ) * ∫ x : TupV W n M, F (tupCoord x))
    (b : W → hermC n) :
    coreC J μ (fun X => f (e X)) b = (c : ℂ) * ∫ x, g x * Complex.exp (2 * Real.pi * Complex.I *
      ((phaseM J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) (tupCoord x) : ℝ) : ℂ)) := by
  unfold coreC
  rw [hc]
  simp only [hg]
end GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
end
end

set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
theorem _root_.solution : ∀ (W : Type) [Fintype W] (n M : ℕ) (J : W → Matrix (Fin M) (Fin M) ℂ), (∀ w, (J w).IsHermitian) → (∀ w, (J w).det ≠ 0) →
  ∀ (N : ℕ) (e : (W → Fin n → Fin M → ℂ) ≃+ (Fin N → ℝ)), Continuous e → Continuous e.symm →
  ∀ (f : SchwartzMap (Fin N → ℝ) ℂ) (μ : Measure (W → Fin n → Fin M → ℂ)), μ.IsAddHaarMeasure →
  ∃ C : ℝ, ∀ b : W → hermC n, ‖coreC J μ (fun X => f (e X)) b‖ ≤
    C * ∏ w, detW (b w : Matrix (Fin n) (Fin n) ℂ) ^ (-(M : ℝ) / 2) := by
  intro W _ n M J hJ hJd N e he he' f μ hμ
  obtain ⟨c, hc0, hc⟩ := integral_eq_coord W n M μ hμ
  obtain ⟨g, hg⟩ := exists_schwartz_coord W n M N e he he' f
  obtain ⟨C2, hC2, hdiag⟩ := norm_diag_le_polar W n M J hJd
  obtain ⟨C3, hC3, hprod⟩ := lintegral_prod_le W n M
  obtain ⟨C1, hC1, hweyl⟩ :=
    Weyl.weyl_differencing (TupV W n M) g (Fintype.card (W × Fin M) * (3 * n))
  obtain ⟨C4, hC4, hvol⟩ :=
    Vol.volume_bound n (3 * n) le_rfl (volume : Measure (EuclideanSpace ℂ (Fin n))) inferInstance
  have hA0 : 0 ≤ (C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) :=
    pow_nonneg (pow_nonneg (by linarith) _) _
  have hK0 : 0 ≤ C1 * (C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) * C3 * C4 ^ Fintype.card (W × Fin M) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC1 hA0) hC3) (pow_nonneg hC4 _)
  refine ⟨c * Real.sqrt (C1 * (C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) * C3 *
    C4 ^ Fintype.card (W × Fin M)), fun b => ?_⟩
  have hB : ∀ w, (b w : Matrix (Fin n) (Fin n) ℂ).IsHermitian := fun w => mem_hermC.mp (b w).2
  have hd : ∀ w, 0 < detW (b w : Matrix (Fin n) (Fin n) ℂ) := fun w => detW_pos (hB w)
  have hcore := coreC_comp_eq_integral_tupCoord_phase J μ e f g hg c hc b
  have hhm : ∀ k : W × Fin M, Measurable fun z : EuclideanSpace ℂ (Fin n) =>
      ENNReal.ofReal (((1 + ‖z‖) ^ (3 * n))⁻¹ *
        ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose z‖) ^ (3 * n))⁻¹) := by
    intro k
    have hlin : Continuous (Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose) :=
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hpt : ∀ y : TupV W n M,
      ENNReal.ofReal (((1 + ‖y‖) ^ (Fintype.card (W × Fin M) * (3 * n)))⁻¹ *
        ((1 + ‖polarOp J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) y‖) ^
          (Fintype.card (W × Fin M) * (3 * n)))⁻¹) ≤
      ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M)) *
        ∏ k, ENNReal.ofReal (((1 + ‖y k‖) ^ (3 * n))⁻¹ *
          ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose (y k)‖) ^
            (3 * n))⁻¹) := by
    intro y
    have hwl := weight_le (W × Fin M) (3 * n) C2 ‖y‖
      ‖polarOp J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) y‖ (fun k => ‖y k‖)
      (fun k => ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose (y k)‖) hC2
      (norm_nonneg _) (norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun k => PiLp.norm_apply_le y k) (fun k => hdiag (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) y k)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => by positivity), ← ENNReal.ofReal_mul hA0]
    exact ENNReal.ofReal_le_ofReal hwl
  have hkv : ∀ k : W × Fin M, ∫⁻ z : EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (((1 + ‖z‖) ^ (3 * n))⁻¹ *
        ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose z‖) ^ (3 * n))⁻¹) ≤
      ENNReal.ofReal (C4 * (detW (b k.1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) := by
    intro k
    have h := hvol _ (hB k.1).transpose
    rwa [detW_transpose] at h
  have hP0 : ∀ k : W × Fin M, 0 ≤ C4 * (detW (b k.1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ :=
    fun k => mul_nonneg hC4 (inv_nonneg.mpr (hd k.1).le)
  have hint : ∫⁻ y : TupV W n M,
      ENNReal.ofReal (((1 + ‖y‖) ^ (Fintype.card (W × Fin M) * (3 * n)))⁻¹ *
        ((1 + ‖polarOp J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) y‖) ^
          (Fintype.card (W × Fin M) * (3 * n)))⁻¹) ≤
      ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) *
        (C3 * ∏ k : W × Fin M, (C4 * (detW (b k.1 : Matrix (Fin n) (Fin n) ℂ))⁻¹))) := by
    calc _ ≤ ∫⁻ y : TupV W n M, ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M)) *
            ∏ k, ENNReal.ofReal (((1 + ‖y k‖) ^ (3 * n))⁻¹ *
              ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose (y k)‖) ^
                (3 * n))⁻¹) := lintegral_mono hpt
      _ = ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M)) *
            ∫⁻ y : TupV W n M, ∏ k, ENNReal.ofReal (((1 + ‖y k‖) ^ (3 * n))⁻¹ *
              ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose (y k)‖) ^
                (3 * n))⁻¹) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M)) *
            (ENNReal.ofReal C3 * ∏ k : W × Fin M, ∫⁻ z : EuclideanSpace ℂ (Fin n),
              ENNReal.ofReal (((1 + ‖z‖) ^ (3 * n))⁻¹ *
                ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose z‖) ^
                  (3 * n))⁻¹)) := by
          gcongr
          exact hprod (fun k z => ENNReal.ofReal (((1 + ‖z‖) ^ (3 * n))⁻¹ *
            ((1 + ‖Matrix.toEuclideanLin (b k.1 : Matrix (Fin n) (Fin n) ℂ).transpose z‖) ^
              (3 * n))⁻¹)) hhm
      _ ≤ ENNReal.ofReal ((C2 ^ (3 * n)) ^ Fintype.card (W × Fin M)) *
            (ENNReal.ofReal C3 * ∏ k : W × Fin M,
              ENNReal.ofReal (C4 * (detW (b k.1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) := by
          gcongr with k
          exact hkv k
      _ = _ := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ => hP0 k), ← ENNReal.ofReal_mul hC3,
            ← ENNReal.ofReal_mul hA0]
  have hP : ∏ k : W × Fin M, (C4 * (detW (b k.1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) =
      C4 ^ Fintype.card (W × Fin M) *
        (∏ w, detW (b w : Matrix (Fin n) (Fin n) ℂ) ^ (-(M : ℝ) / 2)) ^ 2 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      sq_prod_rpow M (fun w => detW (b w : Matrix (Fin n) (Fin n) ℂ)) hd, Fintype.prod_prod_type]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hQ : 0 ≤ ∏ w, detW (b w : Matrix (Fin n) (Fin n) ℂ) ^ (-(M : ℝ) / 2) :=
    Finset.prod_nonneg fun w _ => Real.rpow_nonneg (hd w).le _
  have hw := hweyl (fun x => phaseM J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) (tupCoord x))
    (polarOp J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)))
    (continuous_phase J _) (phase_polar W n M J hJ _ hB)
  have hsqE := hw.trans (mul_le_mul' le_rfl hint)
  rw [← ENNReal.ofReal_mul hC1, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC1 (mul_nonneg hA0
    (mul_nonneg hC3 (Finset.prod_nonneg fun k _ => hP0 k)))), hP] at hsqE
  have hsq : ‖∫ x, g x * Complex.exp (2 * Real.pi * Complex.I *
        ((phaseM J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) (tupCoord x) : ℝ) : ℂ))‖ ^ 2 ≤
      (C1 * (C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) * C3 * C4 ^ Fintype.card (W × Fin M)) *
        (∏ w, detW (b w : Matrix (Fin n) (Fin n) ℂ) ^ (-(M : ℝ) / 2)) ^ 2 := by
    refine hsqE.trans (le_of_eq ?_)
    ring
  rw [hcore, norm_mul, Complex.norm_of_nonneg hc0, mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  calc _ = |‖∫ x, g x * Complex.exp (2 * Real.pi * Complex.I *
        ((phaseM J (fun w => (b w : Matrix (Fin n) (Fin n) ℂ)) (tupCoord x) : ℝ) : ℂ))‖| :=
        (abs_norm _).symm
    _ ≤ Real.sqrt ((C1 * (C2 ^ (3 * n)) ^ Fintype.card (W × Fin M) * C3 *
          C4 ^ Fintype.card (W × Fin M)) *
        (∏ w, detW (b w : Matrix (Fin n) (Fin n) ℂ) ^ (-(M : ℝ) / 2)) ^ 2) := Real.abs_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul hK0, Real.sqrt_sq hQ]
end GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
