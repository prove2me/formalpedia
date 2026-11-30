-- Prove2me | Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:20:28.410816+00:00
-- url     : https://prove2.me/theorems/eb8a3fcf-647e-44df-b131-81cec5242b1b
-- title:
--   Exists Compact Lie Action
-- statement:
--   Definitions and structural lemmas for Exists Compact Lie Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactLieAction.lean

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_35.hex_b4.Thm_Formalism_FourierDecayAlt_P_GroupGeneratedByExp_group_eq_exp
import Theorems.hex_9b.hex_a7.Thm_Formalism_FourierDecayAlt_P_GroupGeneratedByExp_trotter
import Theorems.hex_5f.hex_e8.Thm_Formalism_FourierDecayAlt_P_GroupGeneratedByExp_trotterMx
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_11.hex_cb.Thm_Formalism_FourierDecayAlt_P_one_parameter_differentiable
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
abbrev Mn (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ
abbrev Un (n : ℕ) : Type := Matrix.unitaryGroup (Fin n) ℂ
def skw (Z : (Mn n)) : (Mn n) := (1 / 2 : ℂ) • (Z - Zᴴ)
theorem skw_skew (Z : (Mn n)) : (skw Z)ᴴ = -skw Z := by
  simp only [skw, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  rw [← smul_neg, neg_sub]
  simp
theorem skw_add (Z W : (Mn n)) : skw (Z + W) = skw Z + skw W := by
  simp only [skw, conjTranspose_add]
  module
theorem skw_real (s : ℝ) (Z : (Mn n)) : skw (s • Z) = (s : ℂ) • skw Z := by
  have e : s • Z = (s : ℂ) • Z := (Complex.coe_smul s Z).symm
  simp only [skw, e, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  module
theorem real_skew {X : (Mn n)} (hX : Xᴴ = -X) (s : ℝ) : ((s : ℂ) • X)ᴴ = -((s : ℂ) • X) := by
  rw [conjTranspose_smul, hX, Complex.star_def, Complex.conj_ofReal, smul_neg]
theorem add_skew {X Y : (Mn n)} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) : (X + Y)ᴴ = -(X + Y) := by
  rw [conjTranspose_add, hX, hY, neg_add]
theorem exp_mem {X : (Mn n)} (hX : Xᴴ = -X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose, real_skew hX,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl ((t : ℂ) • X)).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]
def eU (X : (Mn n)) (hX : Xᴴ = -X) (t : ℝ) : (Un n) := ⟨NormedSpace.exp ((t : ℂ) • X), exp_mem hX t⟩
theorem eU_zero (X : (Mn n)) (hX : Xᴴ = -X) : eU X hX 0 = 1 :=
  Subtype.ext (by simp [eU, NormedSpace.exp_zero])
theorem eU_add (X : (Mn n)) (hX : Xᴴ = -X) (s t : ℝ) : eU X hX (s + t) = eU X hX s * eU X hX t := by
  apply Subtype.ext
  show NormedSpace.exp (((s + t : ℝ) : ℂ) • X) = NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp ((t : ℂ) • X)
  rw [Complex.ofReal_add, add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl X).smul_left _).smul_right _
theorem eU_continuous (X : (Mn n)) (hX : Xᴴ = -X) : Continuous (eU X hX) := by
  refine Continuous.subtype_mk ?_ _
  let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (R := ℝ) (n := Fin n) (α := ℂ)
  have hc : CompleteSpace (Mn n) := FiniteDimensional.complete ℝ _
  simp only [Complex.coe_smul]
  exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt
section Rep
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
def dA (X : (Mn n)) (hX : Xᴴ = -X) : H →L[ℂ] H := deriv (fun t : ℝ => ρ (eU X hX t)) 0
theorem dA_congr {X Y : (Mn n)} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (h : X = Y) : dA ρ X hX = dA ρ Y hY := by
  subst h
  rfl
variable {ρ}
theorem rho_exp (hρ : Continuous ρ) (X : (Mn n)) (hX : Xᴴ = -X) (t : ℝ) :
    ρ (eU X hX t) = NormedSpace.exp (t • dA ρ X hX) := by
  have h0 : (fun t : ℝ => ρ (eU X hX t)) 0 = 1 := by simp [eU_zero]
  obtain ⟨A, hA⟩ := Formalism.FourierDecayAlt.P.one_parameter_differentiable H (fun t : ℝ => ρ (eU X hX t)) h0
    (fun s t => by
      show ρ (eU X hX (s + t)) = _
      rw [eU_add, map_mul]
      rfl) (hρ.comp (eU_continuous X hX))
  have hAd : dA ρ X hX = A := by
    have h := (hA 0).deriv
    have h0' : ρ (eU X hX 0) = 1 := h0
    rw [h0'] at h
    exact h.trans (ContinuousLinearMap.id_comp A)
  rw [hAd]
  exact Formalism.FourierDecayAlt.P.GroupGeneratedByExp.group_eq_exp _ A h0 hA t
theorem dA_eq_of {X : (Mn n)} {hX : Xᴴ = -X} {B : H →L[ℂ] H}
    (h : ∀ t : ℝ, ρ (eU X hX t) = NormedSpace.exp (t • B)) : dA ρ X hX = B := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  unfold dA
  rw [funext h]
  exact hd.deriv
theorem dA_smul (hρ : Continuous ρ) {X : (Mn n)} (hX : Xᴴ = -X) (s : ℝ) (h : ((s : ℂ) • X)ᴴ = -((s : ℂ) • X)) :
    dA ρ ((s : ℂ) • X) h = s • dA ρ X hX := by
  refine dA_eq_of fun t => ?_
  have e : eU ((s : ℂ) • X) h t = eU X hX (t * s) :=
    Subtype.ext (by simp only [eU, smul_smul, Complex.ofReal_mul])
  rw [e, rho_exp hρ, mul_smul]
theorem dA_add (hρ : Continuous ρ) {X Y : (Mn n)} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (h : (X + Y)ᴴ = -(X + Y)) :
    dA ρ (X + Y) h = dA ρ X hX + dA ρ Y hY := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  refine dA_eq_of fun t => ?_
  let u : ℕ → (Un n) := fun k => (eU X hX (((k : ℝ)⁻¹) * t) * eU Y hY (((k : ℝ)⁻¹) * t)) ^ k
  have hu : Tendsto u atTop (𝓝 (eU (X + Y) h t)) := by
    rw [tendsto_subtype_rng]
    have h1 := Formalism.FourierDecayAlt.P.GroupGeneratedByExp.trotterMx n ((t : ℂ) • X) ((t : ℂ) • Y)
    rw [← smul_add] at h1
    refine h1.congr fun k => ?_
    simp only [u, eU, smul_smul, Complex.ofReal_mul]
    rfl
  have h2 := (hρ.tendsto _).comp hu
  have h3 := Formalism.FourierDecayAlt.P.GroupGeneratedByExp.trotter (t • dA ρ X hX) (t • dA ρ Y hY)
  rw [← smul_add] at h3
  refine tendsto_nhds_unique h2 (h3.congr fun k => ?_)
  simp only [Function.comp, u, map_pow, map_mul, rho_exp hρ, smul_smul]
def dB (hρ : Continuous ρ) : (Mn n) →ₗ[ℝ] (H →L[ℂ] H) where
  toFun Z := dA ρ (skw Z) (skw_skew Z)
  map_add' Z W := by
    rw [← dA_add hρ (skw_skew Z) (skw_skew W) (add_skew (skw_skew Z) (skw_skew W))]
    exact dA_congr ρ _ _ (skw_add Z W)
  map_smul' s Z := by
    simp only [RingHom.id_apply]
    rw [← dA_smul hρ (skw_skew Z) s (real_skew (skw_skew Z) s)]
    exact dA_congr ρ _ _ (skw_real s Z)
def gL (hρ : Continuous ρ) : (Mn n) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun Z := dB hρ Z - Complex.I • dB hρ (Complex.I • Z)
  map_add' Z W := by
    simp only [smul_add, map_add]
    abel
  map_smul' c Z := by
    obtain ⟨r, s, rfl⟩ : ∃ r s : ℝ, c = r + s * Complex.I := ⟨c.re, c.im, (Complex.re_add_im c).symm⟩
    have e1 : ((r : ℂ) + s * Complex.I) • Z = r • Z + s • (Complex.I • Z) := by
      rw [← Complex.coe_smul r, ← Complex.coe_smul s]
      module
    have e2 : Complex.I • (((r : ℂ) + s * Complex.I) • Z) = r • (Complex.I • Z) + (-s) • Z := by
      rw [← Complex.coe_smul r, ← Complex.coe_smul (-s), smul_smul, smul_smul]
      have : Complex.I * ((r : ℂ) + s * Complex.I) = (r : ℂ) * Complex.I + ((-s : ℝ) : ℂ) := by
        push_cast
        linear_combination (s : ℂ) * Complex.I_sq
      rw [this, add_smul]
    simp only [RingHom.id_apply]
    rw [e2, e1]
    simp only [map_add, map_smul]
    simp only [← Complex.coe_smul]
    push_cast
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
end Rep
section Inner
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {ρ : (Un n) →* (H →L[ℂ] H)}
end Inner
end GlobalTheory.CompanionTheory.RealCount.DerivRep


