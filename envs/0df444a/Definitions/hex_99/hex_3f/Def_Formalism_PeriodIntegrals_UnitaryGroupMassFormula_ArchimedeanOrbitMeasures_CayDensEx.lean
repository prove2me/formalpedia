-- Prove2me | Definitions.hex_99.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:41:09.925588+00:00
-- url     : https://prove2.me/theorems/993fdcb0-f9e6-5da3-b0a6-0bdee1b2f03b
-- title:
--   Cay Dens Ex
-- statement:
--   Definitions and structural lemmas for Cay Dens Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/CayDensEx.lean

import Mathlib
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8c.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_CayDensExHaar
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_db.Thm_Formalism_UG_P_mem_Upq_iff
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
import Theorems.hex_de.hex_80.Thm_P2M_HcInf_mat_mul__4c88a4bc6af6
import Theorems.hex_cd.hex_2c.Thm_PI_AprimeInfW_lieSkew_holds
import Theorems.hex_cb.hex_02.Thm_PI_AprimeInfW_re_unr
import Theorems.hex_76.hex_94.Thm_PI_AprimeInfW_skewLie_holds
import Theorems.hex_ea.hex_93.Thm_PI_AprimeInfW_unr_re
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
namespace PI.AprimeInfW
open MeasureTheory Topology Metric Matrix Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped ENNReal
namespace CDX
section Perm
variable {n : ℕ} (ε : Fin n → Bool)
abbrev pP : ℕ := Fintype.card {i : Fin n // ε i = true}
abbrev pQ : ℕ := Fintype.card {i : Fin n // ¬ ε i = true}
def eS : Fin n ≃ Fin (pP ε) ⊕ Fin (pQ ε) :=
  (Equiv.sumCompl (fun i : Fin n => ε i = true)).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
theorem eS_symm_inl (a : Fin (pP ε)) : ε ((eS ε).symm (Sum.inl a)) = true := by
  unfold eS
  first
    | (simp; done)
    | (simp; exact ((Fintype.equivFin _).symm a).2)
    | exact ((Fintype.equivFin _).symm a).2
theorem eS_symm_inr (b : Fin (pQ ε)) : ε ((eS ε).symm (Sum.inr b)) = false := by
  unfold eS
  first
    | (simp; done)
    | (simpa using ((Fintype.equivFin _).symm b).2)
    | (simp; simpa using ((Fintype.equivFin _).symm b).2)
abbrev rA : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Matrix (Fin (pP ε) ⊕ Fin (pQ ε)) (Fin (pP ε) ⊕ Fin (pQ ε)) ℂ :=
  reindexAlgEquiv ℂ ℂ (eS ε)
theorem rA_conj (M : Matrix (Fin n) (Fin n) ℂ) : (rA ε M)ᴴ = rA ε Mᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]
theorem rA_Jm : rA ε (Formalism.REAL.Jm ε) = HcS.UG.Jpq (pP ε) (pQ ε) := by
  ext i j
  simp only [rA, reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Formalism.REAL.Jm, HcS.UG.Jpq,
    Matrix.diagonal_apply, (eS ε).symm.injective.eq_iff]
  rcases i with a | a <;> rcases j with b | b
  · by_cases h : a = b <;> simp [h, eS_symm_inl, Matrix.one_apply]
  · simp
  · simp
  · by_cases h : a = b <;> simp [h, eS_symm_inr, Matrix.one_apply]
theorem rA_mem_iff (M : Matrix (Fin n) (Fin n) ℂ) :
    (rA ε M)ᴴ * HcS.UG.Jpq (pP ε) (pQ ε) * rA ε M = HcS.UG.Jpq (pP ε) (pQ ε) ↔ Formalism.REAL.inUJ ε M := by
  rw [rA_conj, ← rA_Jm, ← map_mul, ← map_mul, (rA ε).injective.eq_iff]
  rfl
theorem rA_skew_iff (M : Matrix (Fin n) (Fin n) ℂ) :
    (rA ε M)ᴴ * HcS.UG.Jpq (pP ε) (pQ ε) + HcS.UG.Jpq (pP ε) (pQ ε) * rA ε M = 0 ↔
      Mᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * M = 0 := by
  rw [rA_conj, ← rA_Jm, ← map_mul, ← map_mul, ← map_add, ← map_zero (rA ε), (rA ε).injective.eq_iff]
theorem continuous_rA : Continuous (rA ε) := by
  exact LinearMap.continuous_of_finiteDimensional (rA ε).toLinearMap
theorem continuous_rA_symm : Continuous (rA ε).symm := by
  exact LinearMap.continuous_of_finiteDimensional (rA ε).symm.toLinearMap
def rM : Matrix (Fin n) (Fin n) ℂ →* Matrix (Fin (pP ε) ⊕ Fin (pQ ε)) (Fin (pP ε) ⊕ Fin (pQ ε)) ℂ where
  toFun := rA ε
  map_one' := map_one _
  map_mul' := map_mul _
def rMs : Matrix (Fin (pP ε) ⊕ Fin (pQ ε)) (Fin (pP ε) ⊕ Fin (pQ ε)) ℂ →* Matrix (Fin n) (Fin n) ℂ where
  toFun := (rA ε).symm
  map_one' := map_one _
  map_mul' := map_mul _
def phiF (g : Formalism.REAL.UJ ε) : HcS.BasicNotions.UpqT (pP ε) (pQ ε) :=
  ((⟨Units.map (rM ε) g.1, by
      rw [HcInf.mem_Upq_iff]; exact (rA_mem_iff ε _).2 g.2⟩ : HcS.UG.Upq (pP ε) (pQ ε)) :
        HcS.BasicNotions.UpqT (pP ε) (pQ ε))
theorem phiB_mem (h : HcS.BasicNotions.UpqT (pP ε) (pQ ε)) :
    Formalism.REAL.inUJ ε ((rA ε).symm (HcS.BasicNotions.UpqT.mat h)) := by
  rw [← rA_mem_iff, AlgEquiv.apply_symm_apply]
  exact (HcInf.mem_Upq_iff _ _ _).1 (h : HcS.UG.Upq (pP ε) (pQ ε)).2
def phiB (h : HcS.BasicNotions.UpqT (pP ε) (pQ ε)) : Formalism.REAL.UJ ε :=
  ⟨Units.map (rMs ε) (HcInf.toS _ _ h).1, phiB_mem ε h⟩
theorem phiF_mat (g : Formalism.REAL.UJ ε) :
    HcS.BasicNotions.UpqT.mat (phiF ε g) = rA ε (((g : (Matrix (Fin n) (Fin n) ℂ)ˣ)) : Matrix (Fin n) (Fin n) ℂ) := rfl
theorem phiB_val (h : HcS.BasicNotions.UpqT (pP ε) (pQ ε)) :
    (((phiB ε h : Formalism.REAL.UJ ε) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      (rA ε).symm (HcS.BasicNotions.UpqT.mat h) := rfl
theorem mat_mul' (a b : HcS.BasicNotions.UpqT (pP ε) (pQ ε)) :
    HcS.BasicNotions.UpqT.mat (a * b) = HcS.BasicNotions.UpqT.mat a * HcS.BasicNotions.UpqT.mat b := rfl
def phiU : Formalism.REAL.UJ ε ≃* HcS.BasicNotions.UpqT (pP ε) (pQ ε) where
  toFun := phiF ε
  invFun := phiB ε
  left_inv g := by
    apply Subtype.ext; apply Units.ext
    rw [phiB_val, phiF_mat]
    exact (rA ε).symm_apply_apply _
  right_inv h := by
    apply (HcInf.isClosedEmbedding_mat _ _).injective
    rw [phiF_mat, phiB_val]
    exact (rA ε).apply_symm_apply _
  map_mul' a b := by
    apply (HcInf.isClosedEmbedding_mat _ _).injective
    rw [mat_mul', phiF_mat, phiF_mat, phiF_mat, Subgroup.coe_mul, Units.val_mul]
    exact map_mul (rA ε) _ _
theorem continuous_phiF : Continuous (phiF ε) := by
  first
  | exact (HcInf.isClosedEmbedding_mat _ _).isInducing.continuous_iff.mpr
      ((continuous_rA ε).comp (Units.continuous_val.comp continuous_subtype_val))
  | exact (HcInf.isClosedEmbedding_mat _ _).toIsInducing.continuous_iff.mpr
      ((continuous_rA ε).comp (Units.continuous_val.comp continuous_subtype_val))
theorem continuous_toS : Continuous fun h : HcS.BasicNotions.UpqT (pP ε) (pQ ε) =>
    ((HcInf.toS _ _ h : HcS.UG.Upq (pP ε) (pQ ε)) : GL (Fin (pP ε) ⊕ Fin (pQ ε)) ℂ) :=
  continuous_subtype_val
theorem continuous_phiB : Continuous (phiB ε) :=
  ((Continuous.units_map (rMs ε) (continuous_rA_symm ε)).comp (continuous_toS ε)).subtype_mk _
def phiC : Formalism.REAL.UJ ε ≃ₜ* HcS.BasicNotions.UpqT (pP ε) (pQ ε) where
  toMulEquiv := phiU ε
  continuous_toFun := continuous_phiF ε
  continuous_invFun := continuous_phiB ε
def psiL : gLie ε →ₗ[ℝ] HcS.BasicNotions.lieU (pP ε) (pQ ε) where
  toFun x := ⟨rA ε (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))), by
    show (rA ε _)ᴴ * HcS.UG.Jpq (pP ε) (pQ ε) + HcS.UG.Jpq (pP ε) (pQ ε) * rA ε _ = 0
    rw [rA_skew_iff]
    exact lieSkew_holds n ε _ x.2⟩
  map_add' x y := by
    apply Subtype.ext
    show rA ε (unrLin n ((x + y : gLie ε) : EuclideanSpace ℝ _)) = rA ε (unrLin n x) + rA ε (unrLin n y)
    rw [Submodule.coe_add, map_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    apply Complex.ext <;> simp [unrealify]
theorem psiL_val (x : gLie ε) :
    (psiL ε x).1 =
      rA ε (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) := rfl
theorem psiL_bij : Function.Bijective (psiL ε) := by
  constructor
  · intro x y hxy
    have h1 : rA ε (unrealify (x : EuclideanSpace ℝ (Fin n × Fin n × Bool))) =
        rA ε (unrealify (y : EuclideanSpace ℝ (Fin n × Fin n × Bool))) := by
      rw [← psiL_val, ← psiL_val, hxy]
    have h2 := (rA ε).injective h1
    apply Subtype.ext
    rw [← re_unr n (x : EuclideanSpace ℝ _), ← re_unr n (y : EuclideanSpace ℝ _)]
    exact congrArg (reLin n) h2
  · intro Y
    set X := (rA ε).symm Y.1 with hX
    have hY : Y.1ᴴ * HcS.UG.Jpq (pP ε) (pQ ε) + HcS.UG.Jpq (pP ε) (pQ ε) * Y.1 = 0 :=
      Y.2
    have hsk : Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0 := by
      rw [← rA_skew_iff, hX, AlgEquiv.apply_symm_apply]; exact hY
    refine ⟨⟨(WithLp.equiv 2 _).symm (realifyFun X), skewLie_holds n ε X hsk⟩, ?_⟩
    apply Subtype.ext
    rw [psiL_val]
    show rA ε (unrealify ((WithLp.equiv 2 _).symm (realifyFun X))) = _
    rw [unr_re, hX, AlgEquiv.apply_symm_apply]
def psiC : gLie ε ≃L[ℝ] HcS.BasicNotions.lieU (pP ε) (pQ ε) :=
  (LinearEquiv.ofBijective (psiL ε) (psiL_bij ε)).toContinuousLinearEquiv
end Perm
end CDX
end PI.AprimeInfW


