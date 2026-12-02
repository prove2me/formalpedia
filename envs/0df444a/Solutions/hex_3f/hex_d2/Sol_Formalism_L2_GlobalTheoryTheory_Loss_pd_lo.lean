-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pd_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:18:25.191143+00:00
-- url     : https://prove2.me/submissions/9ae2794a-e858-4ead-9fb8-41f0c506cb97

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_95.hex_c9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_a
import Theorems.hex_b4.hex_f5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_Xp
import Theorems.hex_c0.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_lx
import Theorems.hex_b3.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_Sk
import Theorems.hex_e1.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_Loss_first_loss_param_eq
import Theorems.hex_c4.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_second_loss_param_eq
import Theorems.hex_a8.hex_59.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_one_le_a
import Theorems.hex_0e.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_wpp_pos
import Theorems.hex_a5.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_prime
import Theorems.hex_9a.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pd_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_47.hex_59.Thm_Formalism_MainNotions_Lnk_sc_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.LErr
variable {D : D7} {L : SizeData₂ D} {X : G.Inst D L} {K : G.Consts} {Cr C bo : ℝ} {P : Par}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (tie : ParTie P L K C bo Cr) (hbo : 0 ≤ bo) (hLa : 0 ≤ L.LaG) (hp0 : L.sc.p0 D.R.k ≤ L.sc.X') :
    ∀ p ∈ PsAt L, (ldAt X K C bo).lo p ≤
      loF P.C P.Sk P.a P.Xp P.Q₁ P.Q₂ P.lx P.La P.k (ldAt X K C bo).L₁ P.p₀ p := by
  intro p hp
  have hpp := pd_prime hp
  have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
  have hp0' : (0 : ℝ) < (p : ℝ) := by linarith
  obtain ⟨hx, hb, ha, hX, hb'⟩ := Lnk.sc_pos L.sc
  have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  have hd1 : 0 < L.sc.delta1 := by unfold Scale.delta1; exact Real.rpow_pos_of_pos hx _
  have hw := pd_wpp_pos L
  have hSc := L.Sc_pos
  have hη := L.etaSz_pos
  have hC : C ≤ max C 0 := le_max_left _ _
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hk : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
  have hrG : (0 : ℝ) ≤ (Formalism.MainNotions.rG L.sc.eps : ℝ) := Nat.cast_nonneg _
  have hlog2 : 0 ≤ Real.logb p (2 * L.sc.a) := Real.logb_nonneg h1p (by have := pd_one_le_a L.sc; linarith)
  have hlt : ∀ q : ℕ, q < P.p₀ ↔ (q : ℝ) < L.sc.p0 D.R.k := by
    intro q; rw [tie.p₀]; exact Nat.lt_ceil

  set A1 : ℝ := (Formalism.MainNotions.rG L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x with hA1
  set A2 : ℝ := L.sc.b' / L.sc.x + L.etaSz + L.Sc + (L.sc.w'' D.R.n + D.R.t) * Real.log L.sc.x / L.sc.delta1 with hA2
  have hA1n : 0 ≤ A1 := by rw [hA1]; positivity
  have hA2n : 0 ≤ A2 := by rw [hA2]; positivity
  have hQ1 : P.Q₁ = max C 0 * A1 := by rw [first_loss_param_eq tie, hA1]; ring
  have hQ2 : P.Q₂ = max C 0 * A2 + bo := by rw [second_loss_param_eq tie]

  set B : ℝ := L.LaG * L.sc.a / ((p : ℝ) * D.R.k) +
    (if (p : ℝ) < L.sc.p0 D.R.k then L.sc.a * (p : ℝ) ^ (-(leastPowerExponent L p : ℝ)) else L.sc.a / (p : ℝ) ^ 2) with hB
  have hBn : 0 ≤ B := by
    rw [hB]
    apply add_nonneg (by positivity)
    split_ifs
    · exact mul_nonneg ha.le (Real.rpow_nonneg hp0'.le _)
    · positivity
  have hor : orF P.C P.lx P.La P.a P.k (ldAt X K C bo).L₁ P.p₀ p = max C 0 * Real.log L.sc.x * B := by
    unfold orF
    rw [tie.C, pd_lx tie, tie.La, pd_a tie, tie.k, hB]
    congr 2
    by_cases h : (p : ℝ) < L.sc.p0 D.R.k
    · rw [if_pos h, if_pos ((hlt p).2 h)]; rfl
    · rw [if_neg h, if_neg (fun h' => h ((hlt p).1 h'))]
  have hpr : prF P.p₀ P.Q₁ P.Q₂ p = if (p : ℝ) < L.sc.p0 D.R.k then max C 0 * A1 else max C 0 * A2 + bo := by
    unfold prF
    by_cases h : (p : ℝ) < L.sc.p0 D.R.k
    · rw [if_pos h, if_pos ((hlt p).2 h), hQ1]
    · rw [if_neg h, if_neg (fun h' => h ((hlt p).1 h')), hQ2]
  have hcp : C * (L.Sc + D.R.k + L.etaSz) * Real.logb p (2 * L.sc.a) ≤ cpF P.C P.Sk P.a p := by
    unfold cpF
    rw [tie.C, pd_Sk tie, pd_a tie]
    have := mul_le_mul_of_nonneg_right hC
      (show 0 ≤ (L.Sc + D.R.k + L.etaSz) * Real.logb p (2 * L.sc.a) by positivity)
    simpa [mul_assoc] using this
  have hCA1 : C * A1 ≤ max C 0 * A1 := mul_le_mul_of_nonneg_right hC hA1n
  have hCA2 : C * A2 ≤ max C 0 * A2 := mul_le_mul_of_nonneg_right hC hA2n
  have hCB : C * Real.log L.sc.x * B ≤ max C 0 * Real.log L.sc.x * B := by
    have := mul_le_mul_of_nonneg_right hC (mul_nonneg hlx hBn)
    simpa [mul_assoc] using this
  have hMB : 0 ≤ max C 0 * Real.log L.sc.x * B := by positivity
  have hMA1 : 0 ≤ max C 0 * A1 := by positivity
  have hMA2 : 0 ≤ max C 0 * A2 := by positivity
  show loG L C bo p ≤ _
  unfold loG loF
  rw [pd_Xp tie, hor, hpr]
  simp only []
  have key : (if D.host.cls p = PrimeClass.inertClass then
      (if (p : ℝ) < L.sc.p0 D.R.k then C * (Formalism.MainNotions.rG L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x
       else if (p : ℝ) < L.sc.X' then
         C * (L.sc.b' / L.sc.x + L.etaSz + L.Sc + (L.sc.w'' D.R.n + D.R.t) * Real.log L.sc.x / L.sc.delta1) + bo
       else 0) else 0) +
      (if D.host.cls p = PrimeClass.inertClass ∧ (p : ℝ) < L.sc.X' then
        C * Real.log L.sc.x * (L.LaG * L.sc.a / ((p : ℝ) * D.R.k) +
          (if (p : ℝ) < L.sc.p0 D.R.k then L.sc.a * (p : ℝ) ^ (-(leastPowerExponent L p : ℝ)) else L.sc.a / (p : ℝ) ^ 2))
        else 0) ≤
      (if (p : ℝ) < L.sc.X' then
        (if (p : ℝ) < L.sc.p0 D.R.k then max C 0 * A1 else max C 0 * A2 + bo) + max C 0 * Real.log L.sc.x * B
        else 0) := by
    have e1 : C * (Formalism.MainNotions.rG L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x ≤ max C 0 * A1 := by
      have : C * (Formalism.MainNotions.rG L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x = C * A1 := by rw [hA1]; ring
      rw [this]; exact hCA1
    exact pd_key _ _ _ (fun h => lt_of_lt_of_le h hp0) _ _ _ _ _ _ _ e1 hCA2 hCB hMA1 hMA2 hMB hbo
  linarith
end Formalism.L2.GlobalTheoryTheory.Loss
