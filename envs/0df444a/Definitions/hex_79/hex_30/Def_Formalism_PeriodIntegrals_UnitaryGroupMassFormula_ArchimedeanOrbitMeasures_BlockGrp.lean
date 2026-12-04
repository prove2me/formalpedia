-- Prove2me | Definitions.hex_79.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockGrp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:46:30.210486+00:00
-- url     : https://prove2.me/theorems/7930092d-4e33-52e9-a913-7aa04111bbeb
-- title:
--   Block Grp
-- statement:
--   Definitions and structural lemmas for Block Grp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/BlockGrp.lean

import Mathlib
import Definitions.hex_57.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEmb
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_8d.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GaugeVolU
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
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
import Theorems.hex_24.hex_d3.Thm_PI_AprimeInfG_embed_conjTranspose
import Theorems.hex_08.hex_82.Thm_PI_AprimeInfG_embed_mul
import Theorems.hex_1c.hex_ad.Thm_PI_AprimeInfW_jm_true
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
open MeasureTheory Topology Filter Metric Set PI.AprimeInfG
open scoped Matrix
variable {n k : ℕ} {S : Finset (Fin n)}
theorem jm_mul_embed (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) :
    Formalism.REAL.Jm ε * emb0 e X = emb0 e X := by
  funext i j
  rw [Formalism.REAL.Jm, Matrix.diagonal_mul]
  by_cases hi : i ∈ S
  · simp [hε i hi]
  · simp [emb0, hi]
theorem embed_mul_jm (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) :
    emb0 e X * Formalism.REAL.Jm ε = emb0 e X := by
  funext i j
  rw [Formalism.REAL.Jm, Matrix.mul_diagonal]
  by_cases hj : j ∈ S
  · simp [hε j hj]
  · simp [emb0, hj]
theorem embed_mul_complement (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) : emb0 e X * (1 - emb0 e 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← embed_mul, Matrix.mul_one, sub_self]
theorem complement_mul_embed (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) : (1 - emb0 e 1) * emb0 e X = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, ← embed_mul, Matrix.one_mul, sub_self]
theorem P_mul_P (e : Fin k ≃ S) : (1 - emb0 e 1) * (1 - emb0 e 1 : Matrix (Fin n) (Fin n) ℂ) = 1 - emb0 e 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one, complement_mul_embed, sub_zero]
def blkM (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin n) (Fin n) ℂ := emb0 e X + (1 - emb0 e 1)
theorem blkM_mul (e : Fin k ≃ S) (X Y : Matrix (Fin k) (Fin k) ℂ) : blkM e X * blkM e Y = blkM e (X * Y) := by
  unfold blkM
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, embed_mul_complement, complement_mul_embed, P_mul_P, ← embed_mul]
  abel
theorem blkM_one (e : Fin k ≃ S) : blkM e (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  unfold blkM; abel
theorem blkM_conjTranspose_mul_jm_mul_blkM (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) :
    (blkM e X)ᴴ * Formalism.REAL.Jm ε * blkM e X = emb0 e (Xᴴ * X) + Formalism.REAL.Jm ε * (1 - emb0 e 1) := by
  have hPh : (1 - emb0 e 1 : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 - emb0 e 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ← embed_conjTranspose, Matrix.conjTranspose_one]
  have hJP : Formalism.REAL.Jm ε * (1 - emb0 e 1) = (1 - emb0 e 1) * Formalism.REAL.Jm ε := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, jm_mul_embed ε hε, embed_mul_jm ε hε]
  unfold blkM
  rw [Matrix.conjTranspose_add, hPh, ← embed_conjTranspose]
  have e1 : (emb0 e Xᴴ + (1 - emb0 e 1)) * Formalism.REAL.Jm ε * (emb0 e X + (1 - emb0 e 1)) =
      emb0 e Xᴴ * Formalism.REAL.Jm ε * emb0 e X + emb0 e Xᴴ * (Formalism.REAL.Jm ε * (1 - emb0 e 1)) +
        (1 - emb0 e 1) * Formalism.REAL.Jm ε * emb0 e X + (1 - emb0 e 1) * (Formalism.REAL.Jm ε * (1 - emb0 e 1)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e1, embed_mul_jm ε hε, hJP, ← Matrix.mul_assoc (emb0 e Xᴴ), embed_mul_complement, Matrix.zero_mul,
    Matrix.mul_assoc (1 - emb0 e 1), jm_mul_embed ε hε, complement_mul_embed, ← Matrix.mul_assoc, P_mul_P, ← embed_mul, ← hJP]
  abel
theorem blkM_col (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ) (i : Fin n) (hi : i ∉ S) (j : Fin n) :
    blkM e X j i = if j = i then 1 else 0 := by
  simp [blkM, emb0, hi, Matrix.one_apply]
theorem inUJ_blkM (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) (X : Matrix (Fin k) (Fin k) ℂ)
    (hX : Xᴴ * X = 1) : Formalism.REAL.inUJ ε (blkM e X) := by
  unfold Formalism.REAL.inUJ
  rw [blkM_conjTranspose_mul_jm_mul_blkM ε hε, hX, Matrix.mul_sub, Matrix.mul_one, jm_mul_embed ε hε]
  abel
def embHom (ε : Fin n → Bool) (hε : ∀ i ∈ S, ε i = true) (e : Fin k ≃ S) :
    Formalism.REAL.UJ (fun _ : Fin k => true) →* UstdSub ε S where
  toFun g :=
    ⟨⟨⟨blkM e ((g : (Matrix (Fin k) (Fin k) ℂ)ˣ) : Matrix (Fin k) (Fin k) ℂ),
        blkM e (((g : (Matrix (Fin k) (Fin k) ℂ)ˣ)⁻¹ : (Matrix (Fin k) (Fin k) ℂ)ˣ) : Matrix (Fin k) (Fin k) ℂ),
        by rw [blkM_mul, Units.mul_inv, blkM_one], by rw [blkM_mul, Units.inv_mul, blkM_one]⟩,
      inUJ_blkM ε hε e _ (by
        have h := g.2
        change ((g : (Matrix (Fin k) (Fin k) ℂ)ˣ) : Matrix (Fin k) (Fin k) ℂ)ᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) *
          ((g : (Matrix (Fin k) (Fin k) ℂ)ˣ) : Matrix (Fin k) (Fin k) ℂ) = Formalism.REAL.Jm (fun _ : Fin k => true) at h
        rwa [jm_true, Matrix.mul_one] at h)⟩,
      fun i hi j => blkM_col e _ i hi j⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    exact blkM_one e
  map_mul' g h := by
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    exact (blkM_mul e _ _).symm
def blockEmbeddingLinearMap (e : Fin k ≃ S) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun := emb0 e
  map_add' := (blockEmbeddingAddHom e).map_add
  map_smul' c X := by
    funext i j
    simp only [emb0, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
def resBLin (e : Fin k ≃ S) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ where
  toFun := resB e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def UkChart : Prop := ∀ k : ℕ, Formalism.MainNotions.S.Gauge.GaugeDens (fun _ : Fin k => true) →
    ∃ (α : Type) (_ : Fintype α) (L₀ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
      (P₀ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] EuclideanSpace ℝ α) (r : ℝ) (D : EuclideanSpace ℝ α → ℝ),
      (∀ z, P₀ (L₀ z) = z) ∧
      (∀ M, Mᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) + Formalism.REAL.Jm (fun _ : Fin k => true) * M = 0 → L₀ (P₀ M) = M) ∧
      (∀ z, (L₀ z)ᴴ * Formalism.REAL.Jm (fun _ : Fin k => true) + Formalism.REAL.Jm (fun _ : Fin k => true) * L₀ z = 0) ∧
      (∀ z, frob (L₀ z) = ‖z‖ ^ 2) ∧ 0 < r ∧ ContinuousAt D 0 ∧
      D 0 = Formalism.MainNotions.S.Gauge.gaugeU (fun _ : Fin k => true) ∧ Measurable D ∧ (∀ z, 0 ≤ D z) ∧
      Set.InjOn (fun z => expU (fun _ : Fin k => true) (L₀ z)) (ball 0 r) ∧
      ∀ A ⊆ ball (0 : EuclideanSpace ℝ α) r, MeasurableSet A →
        Formalism.REAL.muG (fun _ : Fin k => true) ((fun z => expU (fun _ : Fin k => true) (L₀ z)) '' A) =
          ∫⁻ z in A, ENNReal.ofReal (D z)
def GaugeVolUD : Prop := ∀ k : ℕ, Formalism.MainNotions.S.Gauge.GaugeDens (fun _ : Fin k => true) ∧
    Formalism.MainNotions.S.Gauge.muGauge (fun _ : Fin k => true) Set.univ = ENNReal.ofReal (Formalism.MainNotions.S.UnitaryVolumeMass.volU k)
end PI.AprimeInfW


