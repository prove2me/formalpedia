-- Prove2me | Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:17:38.202101+00:00
-- url     : https://prove2.me/theorems/772add5d-b2b2-5f3b-b579-e7d9bd1b904e
-- title:
--   Differentiable At Orbit
-- statement:
--   Definitions and structural lemmas for Differentiable At Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DifferentiableAtOrbit.lean

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_39.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DRepAddAndBracket
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_93.hex_0a.Thm_GlobalTheory_DerivedAction_abstract
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.GKLie
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem Jm_mul_self (ε : Fin n → Bool) : Jm ε * Jm ε = 1 := by
  unfold Jm
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  split_ifs <;> norm_num
theorem Jm_conjTranspose (ε : Fin n → Bool) : (Jm ε)ᴴ = Jm ε := by
  unfold Jm
  rw [diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : ε a = true <;> simp [h]
theorem isUnit_Jm_det (ε : Fin n → Bool) : IsUnit (Jm ε).det :=
  isUnit_det_of_left_inverse (Jm_mul_self ε)
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in

theorem dRep_add_bracket {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) {v : H} (hv : SmoothVec (lieSet ε) ρ v)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) (hY : Y ∈ lieSet ε) :
    dRep ρ (X + Y) v = dRep ρ X v + dRep ρ Y v ∧
      dRep ρ (X * Y - Y * X) v = dRep ρ X (dRep ρ Y v) - dRep ρ Y (dRep ρ X v) := by
  set J := Jm ε with hJdef
  have hd : IsUnit J.det := isUnit_Jm_det ε
  have hJ : Jᴴ = J := Jm_conjTranspose ε
  let σ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X => J⁻¹ * Xᴴ * J
      map_add' := fun X Y => by rw [conjTranspose_add, mul_add, add_mul]
      map_smul' := fun c X => by
        rw [conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc]; rfl }
  have hσ : ∀ Z, σ Z = J⁻¹ * Zᴴ * J := fun _ => rfl
  have hskew : ∀ Z, σ Z = -Z ↔ Zᴴ * J + J * Z = 0 := fun Z => by
    rw [hσ]
    constructor
    · intro h1
      rw [← mul_nonsing_inv_cancel_left _ (Zᴴ * J) hd, ← mul_assoc J⁻¹, h1, mul_neg, neg_add_cancel]
    · intro h1
      rw [mul_assoc, eq_neg_of_add_eq_zero_left h1, mul_neg, nonsing_inv_mul_cancel_left _ _ hd]
  have hun : ∀ u, σ u * u = 1 → u ∈ UJset ε := fun u h1 => by
    change uᴴ * J * u = J
    have := congrArg (J * ·) h1
    simpa only [hσ, ← mul_assoc, mul_nonsing_inv _ hd, one_mul, mul_one] using this
  refine GlobalTheory.DerivedAction.abstract σ (fun a b => ?_) ?_ (fun a => ?_) ρ hρ.1
    (fun a b ha hb => hρ.2 _ (hun a ha) _ (hun b hb)) v
    (fun k Xs h => hv k Xs fun i => (hskew _).1 (h i)) X ((hskew _).2 hX) Y ((hskew _).2 hY)
  · simp only [hσ, conjTranspose_mul, mul_assoc]
    rw [mul_nonsing_inv_cancel_left _ _ hd]
  · rw [hσ, conjTranspose_one, mul_one, nonsing_inv_mul _ hd]
  · rw [hσ, hσ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hJ]
    simp only [mul_assoc]
    rw [nonsing_inv_mul_cancel_left _ _ hd, nonsing_inv_mul _ hd, mul_one]
theorem dRep_smul (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    dRep ρ (r • X) v = r • dRep ρ X v := by
  unfold dRep
  have : (fun t : ℝ => ρ (NormedSpace.exp (t • r • X)) v) =
      fun t : ℝ => (fun s : ℝ => ρ (NormedSpace.exp (s • X)) v) (r * t) := by
    funext t; rw [smul_smul, mul_comm]
  rw [this]
  have h := deriv_comp_mul_left r (fun s : ℝ => ρ (NormedSpace.exp (s • X)) v) 0
  simpa using h
theorem dsig_eq_dRep (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (X : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    PI.PhMeasCore.dsig ρ X v = dRep ρ X v := by
  unfold PI.PhMeasCore.dsig dRep
  congr 1
  try (funext t; rw [Complex.coe_smul])
theorem differentiableAt_orbit {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
    (hv : SmoothVec (lieSet ε) ρ v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieSet ε) :
    DifferentiableAt ℝ (fun t : ℝ => ρ (NormedSpace.exp (t • X)) v) 0 := by
  have h := (hv 1 (fun _ => X) fun _ => hX).comp
    (contDiff_pi.2 fun _ => contDiff_id : ContDiff ℝ ∞ fun (t : ℝ) (_ : Fin 1) => t)
  have := (h.differentiable (by simp)).differentiableAt (x := 0)
  simpa [Function.comp_def] using this
theorem dRep_add_vec {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v w : H}
    (hv : SmoothVec (lieSet ε) ρ v) (hw : SmoothVec (lieSet ε) ρ w) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieSet ε) : dRep ρ X (v + w) = dRep ρ X v + dRep ρ X w := by
  unfold dRep
  simp_rw [map_add]
  exact deriv_add (differentiableAt_orbit hv hX) (differentiableAt_orbit hw hX)
theorem dRep_smul_vec {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {v : H}
    (hv : SmoothVec (lieSet ε) ρ v) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ lieSet ε) (c : ℂ) : dRep ρ X (c • v) = c • dRep ρ X v := by
  unfold dRep
  simp_rw [map_smul]
  exact deriv_const_smul c (differentiableAt_orbit hv hX)
section Theta
local notation "θ" => PI.DSInfCharCap.thetaJ ε
theorem theta_add (Y Z : Matrix (Fin n) (Fin n) ℂ) : θ (Y + Z) = θ Y + θ Z := by
  simp only [PI.DSInfCharCap.thetaJ, conjTranspose_add, mul_add, add_mul, neg_add]
theorem theta_smul (c : ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) : θ (c • Y) = star c • θ Y := by
  simp only [PI.DSInfCharCap.thetaJ, conjTranspose_smul, mul_smul_comm, smul_mul_assoc, smul_neg]
theorem theta_neg (Y : Matrix (Fin n) (Fin n) ℂ) : θ (-Y) = -θ Y := by
  simp [PI.DSInfCharCap.thetaJ]
theorem theta_sub (Y Z : Matrix (Fin n) (Fin n) ℂ) : θ (Y - Z) = θ Y - θ Z := by
  rw [sub_eq_add_neg, theta_add, theta_neg, ← sub_eq_add_neg]
theorem theta_theta (Y : Matrix (Fin n) (Fin n) ℂ) : θ (θ Y) = Y := by
  simp only [PI.DSInfCharCap.thetaJ, conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
    Jm_conjTranspose, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [Jm_mul_self, mul_one, ← mul_assoc, Jm_mul_self, one_mul]
theorem mem_lieSet_iff (X : Matrix (Fin n) (Fin n) ℂ) : X ∈ lieSet ε ↔ θ X = X := by
  change Xᴴ * Jm ε + Jm ε * X = 0 ↔ _
  unfold PI.DSInfCharCap.thetaJ
  constructor
  · intro h
    have h1 : Xᴴ * Jm ε = -(Jm ε * X) := eq_neg_of_add_eq_zero_left h
    rw [mul_assoc, h1, mul_neg, ← mul_assoc, Jm_mul_self, one_mul, neg_neg]
  · intro h
    have h2 : Jm ε * X = -(Xᴴ * Jm ε) := by
      calc Jm ε * X = Jm ε * (-(Jm ε * Xᴴ * Jm ε)) := by rw [h]
        _ = -(Xᴴ * Jm ε) := by rw [mul_neg, ← mul_assoc, ← mul_assoc, Jm_mul_self, one_mul]
    rw [h2, add_neg_cancel]
end Theta
def cre (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (Y + PI.DSInfCharCap.thetaJ ε Y)
def cim (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (2 * Complex.I)) • (Y - PI.DSInfCharCap.thetaJ ε Y)
theorem cre_mem (Y : Matrix (Fin n) (Fin n) ℂ) : cre ε Y ∈ lieSet ε := by
  rw [mem_lieSet_iff, cre, theta_smul, theta_add, theta_theta, add_comm (PI.DSInfCharCap.thetaJ ε Y)]
  congr 1
  simp
theorem cim_mem (Y : Matrix (Fin n) (Fin n) ℂ) : cim ε Y ∈ lieSet ε := by
  rw [mem_lieSet_iff, cim, theta_smul, theta_sub, theta_theta]
  have : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    simp [Complex.conj_I]
  rw [this, neg_smul, ← smul_neg, neg_sub]
theorem cre_add (Y Z : Matrix (Fin n) (Fin n) ℂ) : cre ε (Y + Z) = cre ε Y + cre ε Z := by
  unfold cre
  rw [theta_add]
  module
theorem cim_add (Y Z : Matrix (Fin n) (Fin n) ℂ) : cim ε (Y + Z) = cim ε Y + cim ε Z := by
  unfold cim
  rw [theta_add]
  module
theorem cre_ofReal (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) : cre ε ((r : ℂ) • Y) = (r : ℂ) • cre ε Y := by
  unfold cre
  rw [theta_smul, Complex.star_def, Complex.conj_ofReal]
  module
theorem cim_ofReal (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) : cim ε ((r : ℂ) • Y) = (r : ℂ) • cim ε Y := by
  unfold cim
  rw [theta_smul, Complex.star_def, Complex.conj_ofReal]
  module
theorem cre_I (Y : Matrix (Fin n) (Fin n) ℂ) : cre ε (Complex.I • Y) = -cim ε Y := by
  unfold cre cim
  rw [theta_smul, Complex.star_def, Complex.conj_I]
  have h : (1 / 2 : ℂ) * Complex.I = -(1 / (2 * Complex.I)) := by
    field_simp
    try rw [Complex.I_sq]
    try ring
  rw [smul_add, smul_smul, neg_smul, smul_neg, smul_smul, h, smul_sub]
  module
theorem cim_I (Y : Matrix (Fin n) (Fin n) ℂ) : cim ε (Complex.I • Y) = cre ε Y := by
  unfold cre cim
  rw [theta_smul, Complex.star_def, Complex.conj_I]
  have h : (1 / (2 * Complex.I)) * Complex.I = 1 / 2 := by
    field_simp
  rw [smul_sub, smul_smul, neg_smul, smul_neg, smul_smul, h, sub_neg_eq_add, smul_add]
theorem dsigC_eq (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Y : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    PI.DSInfCharCap.dsigC ε ρ Y v = dRep ρ (cre ε Y) v + Complex.I • dRep ρ (cim ε Y) v := by
  unfold PI.DSInfCharCap.dsigC
  rw [dsig_eq_dRep, dsig_eq_dRep]
  rfl
theorem dRep_neg (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (X : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    dRep ρ (-X) v = -dRep ρ X v := by
  rw [← neg_one_smul ℝ X, dRep_smul, neg_one_smul]
section Act
variable {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
theorem dsigC_add (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) {v : H} (hv : SmoothVec (lieSet ε) ρ v)
    (Y Z : Matrix (Fin n) (Fin n) ℂ) :
    PI.DSInfCharCap.dsigC ε ρ (Y + Z) v = PI.DSInfCharCap.dsigC ε ρ Y v + PI.DSInfCharCap.dsigC ε ρ Z v := by
  rw [dsigC_eq, dsigC_eq, dsigC_eq, cre_add, cim_add, (dRep_add_bracket hρ hv (cre_mem Y) (cre_mem Z)).1,
    (dRep_add_bracket hρ hv (cim_mem Y) (cim_mem Z)).1, smul_add]
  abel
theorem dsigC_ofReal (r : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    PI.DSInfCharCap.dsigC ε ρ ((r : ℂ) • Y) v = (r : ℂ) • PI.DSInfCharCap.dsigC ε ρ Y v := by
  rw [dsigC_eq, dsigC_eq, cre_ofReal, cim_ofReal, Complex.coe_smul, Complex.coe_smul, dRep_smul, dRep_smul,
    Complex.coe_smul, smul_add, smul_comm r Complex.I]
theorem dsigC_I (Y : Matrix (Fin n) (Fin n) ℂ) (v : H) :
    PI.DSInfCharCap.dsigC ε ρ (Complex.I • Y) v = Complex.I • PI.DSInfCharCap.dsigC ε ρ Y v := by
  rw [dsigC_eq, dsigC_eq, cre_I, cim_I, dRep_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel
theorem dsigC_smul (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) {v : H} (hv : SmoothVec (lieSet ε) ρ v)
    (c : ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    PI.DSInfCharCap.dsigC ε ρ (c • Y) v = c • PI.DSInfCharCap.dsigC ε ρ Y v := by
  have hc : c • Y = (c.re : ℂ) • Y + (c.im : ℂ) • (Complex.I • Y) := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [hc, dsigC_add hρ hv, dsigC_ofReal, dsigC_ofReal, dsigC_I, smul_smul, ← add_smul, Complex.re_add_im]
theorem dsigC_add_vec {v w : H} (hv : SmoothVec (lieSet ε) ρ v) (hw : SmoothVec (lieSet ε) ρ w)
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    PI.DSInfCharCap.dsigC ε ρ Y (v + w) = PI.DSInfCharCap.dsigC ε ρ Y v + PI.DSInfCharCap.dsigC ε ρ Y w := by
  rw [dsigC_eq, dsigC_eq, dsigC_eq, dRep_add_vec hv hw (cre_mem Y), dRep_add_vec hv hw (cim_mem Y), smul_add]
  abel
theorem dsigC_smul_vec {v : H} (hv : SmoothVec (lieSet ε) ρ v) (Y : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    PI.DSInfCharCap.dsigC ε ρ Y (c • v) = c • PI.DSInfCharCap.dsigC ε ρ Y v := by
  rw [dsigC_eq, dsigC_eq, dRep_smul_vec hv (cre_mem Y), dRep_smul_vec hv (cim_mem Y), smul_add,
    smul_comm c Complex.I]
theorem dsigC_mem (hV : IsGKSub ε ρ (kFinVec ε ρ)) (Y : Matrix (Fin n) (Fin n) ℂ) {v : H}
    (hv : v ∈ kFinVec ε ρ) : PI.DSInfCharCap.dsigC ε ρ Y v ∈ kFinVec ε ρ := by
  rw [dsigC_eq]
  exact add_mem (hV.lieStable _ (cre_mem Y) v hv) (Submodule.smul_mem _ _ (hV.lieStable _ (cim_mem Y) v hv))
def gAct (hρ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) ρ) (hV : IsGKSub ε ρ (kFinVec ε ρ)) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (kFinVec ε ρ) where
  toFun Y :=
    { toFun := fun v => ⟨PI.DSInfCharCap.dsigC ε ρ Y v, dsigC_mem hV Y v.2⟩
      map_add' := fun v w => Subtype.ext (dsigC_add_vec (hV.smooth v v.2) (hV.smooth w w.2) Y)
      map_smul' := fun c v => Subtype.ext (dsigC_smul_vec (hV.smooth v v.2) Y c) }
  map_add' Y Z := LinearMap.ext fun v => Subtype.ext (dsigC_add hρ (hV.smooth v v.2) Y Z)
  map_smul' c Y := LinearMap.ext fun v => Subtype.ext (dsigC_smul hρ (hV.smooth v v.2) c Y)
end Act
end GlobalTheory.GKLie


