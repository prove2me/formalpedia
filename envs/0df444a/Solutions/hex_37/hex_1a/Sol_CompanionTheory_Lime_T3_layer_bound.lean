-- Prove2me | solution 1 for CompanionTheory.Lime.T3.layer_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:49:55.66716+00:00
-- url     : https://prove2.me/submissions/da54d1b4-6e32-427f-8ac1-e915eabfc42d

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_64.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EquivSigLamOfIsDS
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Theorems.hex_32.hex_43.Thm_CompanionTheory_Lime_T3_sum_sq_eq
import Theorems.hex_fb.hex_38.Thm_CompanionTheory_Lime_T3_nsq_le
import Theorems.hex_bd.hex_15.Thm_P2M_CompanionTheory_Lime_T3_nsq_nonneg__4d9c20a7f9c2
import Theorems.hex_b0.hex_cd.Thm_P2M_CompanionTheory_Lime_T3_abs_rhoN_le__a1a84be65704
import Theorems.hex_48.hex_56.Thm_CompanionTheory_Lime_T3_abs_rho_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a4.hex_3e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_nsq_nonneg__b8329bf5ba4b
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_84.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_casimir_genSub
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_genSub
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_a7.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_casimirK_layer_le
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open scoped InnerProductSpace
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace CompanionTheory.Lime.T3
theorem _root_.solution {lam : Fin n → ℝ} {B : ℝ} (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M}
    (hV : IsKIrrHW ε E (lowK ε lam) V) (hc : ∀ v ∈ V, casimir E v = (casVal lam : ℂ) • v) (hn : 1 ≤ n)
    (hB : ∀ a, |lam a| ≤ B) (hnB : (n : ℝ) ≤ 4 * B) {k S : ℕ} (hk : k ≤ S) {x : M} (hx : x ∈ layer ε E V k) :
    ∑ a, ∑ b, ‖E b a x‖ ^ 2 ≤ (8 * Real.sqrt n * (B + S) * ‖x‖) ^ 2 := by
  have hxg : x ∈ genSub E V := layer_le_genSub k hx
  have hcas : casimir E x = (casVal lam : ℂ) • x := casimir_genSub hE hc x hxg
  have hK := re_inner_casimirK_layer_le hE hU hV k hx
  rw [sum_sq_eq hU x, hcas]
  have hre : RCLike.re (inner ℂ ((casVal lam : ℂ) • x) x) = casVal lam * ‖x‖ ^ 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp
    left
    have h := RCLike.ofReal_re (K := ℂ) (‖x‖ ^ 2)
    rw [RCLike.ofReal_pow] at h
    exact h
  rw [hre]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hB0 : 0 ≤ B := by linarith
  have hS : (k:ℝ) ≤ S := by exact_mod_cast hk
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    calc (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt hn1
  have hlk : ∀ a, |(lowK ε lam + rhoC ε) a| ≤ B + n / 2 := by
    intro a
    have e : (lowK ε lam + rhoC ε) a = lam a + rhoN ε a := by
      simp only [lowK, Pi.add_apply, Pi.sub_apply]
      ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hB a) (abs_rhoN_le' a))
  have hN := nsq_le hlk
  have hsN : Real.sqrt (nsq (lowK ε lam + rhoC ε)) ≤ s * (B + n / 2) := by
    calc Real.sqrt (nsq (lowK ε lam + rhoC ε)) ≤ Real.sqrt ((s * (B + n / 2)) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, hs2]; exact hN)
      _ = s * (B + n / 2) := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
  have hrho := nsq_le (fun a => abs_rho_le (n := n) a)
  have hl0 := nsq_nonneg' lam
  have hrc0 := nsq_nonneg' (rhoC ε)
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  set R := Real.sqrt (nsq (lowK ε lam + rhoC ε)) + Real.sqrt 2 * k with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hR : R ≤ 3 * s * (B + S) := by
    have h1 : s * (B + n / 2) ≤ s * (3 * B) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : Real.sqrt 2 * k ≤ 2 * S := mul_le_mul hsq2 hS hk0 (by norm_num)
    have h3 : 2 * (S:ℝ) ≤ 2 * s * S := by nlinarith
    nlinarith
  have hmain : 2 * (R ^ 2 - nsq (rhoC ε)) - casVal lam ≤ 64 * n * (B + S) ^ 2 := by
    have hcasv : casVal lam = nsq lam - nsq (rho n) := rfl
    rw [hcasv]
    have hR2 : R ^ 2 ≤ 9 * n * (B + S) ^ 2 := by
      have h6 := pow_le_pow_left₀ hR0 hR 2
      rw [mul_pow, mul_pow, hs2] at h6
      linarith
    have hrho' : nsq (rho n) ≤ 4 * n * (B + S) ^ 2 := by
      have h4 : (n:ℝ) / 2 ≤ 2 * (B + S) := by linarith
      have h5 : ((n:ℝ) / 2) ^ 2 ≤ (2 * (B + S)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      nlinarith
    nlinarith
  calc _ ≤ 2 * ((R ^ 2 - nsq (rhoC ε)) * ‖x‖ ^ 2) - casVal lam * ‖x‖ ^ 2 := by linarith
    _ = (2 * (R ^ 2 - nsq (rhoC ε)) - casVal lam) * ‖x‖ ^ 2 := by ring
    _ ≤ (64 * n * (B + S) ^ 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmain hx2
    _ = (8 * s * (B + S) * ‖x‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hs2]
      ring
end CompanionTheory.Lime.T3
