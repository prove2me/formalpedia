-- Prove2me | solution 1 for GlobalTheory.Jet.Anal.pow_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:10:02.249154+00:00
-- url     : https://prove2.me/submissions/5453bdca-cfe0-48eb-951e-f713ba409c26

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_73.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalytic
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_bd.Thm_Formalism_REAL_growthIter
import Theorems.hex_11.hex_e6.Thm_Formalism_REAL_pfilFacts
import Theorems.hex_a4.hex_c8.Thm_GlobalTheory_FilGrowth_uGrowth
import Theorems.hex_7a.hex_84.Thm_GlobalTheory_Jet_Coef_act_apply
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Anal
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
omit [CompleteSpace H]
namespace GlobalTheory.Jet.Anal
theorem _root_.solution (hD : IsDer ε σ V E) {μ : Fin n → ℝ} {u : V} (hu : KHighest ε E μ u)
    (hf : FiniteDimensional ℂ (kSpan ε E u)) {c : ℝ} (hc : Cas E u = (c : ℂ) • u) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ w ∈ kSpan ε E u, ∀ k : ℕ,
      ‖(Coef.act E X ^ k) w‖ ≤ C ^ k * (B + k) ^ k * ‖w‖ := by
  obtain ⟨hGl, hU, -, -⟩ := hD
  have hpf := Formalism.REAL.pfilFacts V n ε E u hGl
  have hug := GlobalTheory.FilGrowth.uGrowth V n ε E μ c u hGl hU hu hc hf
  set S : ℝ := ∑ a, ∑ b, ‖X a b‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
  set s0 : ℝ := Real.sqrt (ckv ε μ) with hs0
  set q : ℝ := Real.sqrt (2 * (n : ℝ)) with hq
  set r0 : ℝ := Real.sqrt |c| with hr0
  have hs0' : 0 ≤ s0 := Real.sqrt_nonneg _
  have hq' : 0 ≤ q := Real.sqrt_nonneg _
  have hr0' : 0 ≤ r0 := Real.sqrt_nonneg _
  have hqq : q ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hrr : r0 ^ 2 = |c| := Real.sq_sqrt (abs_nonneg c)
  have hstep : ∀ (j : ℕ), ∀ x ∈ pfil ε E u j, Coef.act E X x ∈ pfil ε E u (j + 1) ∧
      ‖Coef.act E X x‖ ≤ S * (q + 1) * (s0 + n + r0 + j) * ‖x‖ := by
    intro j x hx
    constructor
    · rw [Coef.act_apply]
      exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (hpf.2.2.2.1 j a b x hx)
    · have hD2 := hug j x hx
      have hT : 0 ≤ s0 + j + n := by positivity
      have k1 : q * (s0 + j + n) + r0 ≤ (q + 1) * (s0 + n + r0 + j) := by nlinarith
      have k2 : 2 * (n : ℝ) * (s0 + j + n) ^ 2 + |c| ≤ ((q + 1) * (s0 + n + r0 + j)) ^ 2 := by
        rw [← hqq, ← hrr]
        have h0 : 0 ≤ q * (s0 + j + n) + r0 := by positivity
        nlinarith [mul_self_le_mul_self h0 k1, mul_nonneg (mul_nonneg hq' hT) hr0']
      have hsq : ∀ a b, ‖E a b x‖ ≤ (q + 1) * (s0 + n + r0 + j) * ‖x‖ := by
        intro a b
        have h1 : ‖E a b x‖ ^ 2 ≤ ∑ a, ∑ b, ‖E a b x‖ ^ 2 := by
          have ha := Finset.single_le_sum (f := fun a' => ∑ b, ‖E a' b x‖ ^ 2)
            (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
          have hb := Finset.single_le_sum (f := fun b' => ‖E a b' x‖ ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ b)
          exact hb.trans ha
        have h2 : (2 * (n : ℝ) * (s0 + j + n) ^ 2 + |c|) * ‖x‖ ^ 2 ≤
            ((q + 1) * (s0 + n + r0 + j) * ‖x‖) ^ 2 := by
          calc _ ≤ ((q + 1) * (s0 + n + r0 + j)) ^ 2 * ‖x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
            _ = _ := by ring
        calc ‖E a b x‖ = Real.sqrt (‖E a b x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (((q + 1) * (s0 + n + r0 + j) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt (h1.trans (hD2.trans h2))
          _ = (q + 1) * (s0 + n + r0 + j) * ‖x‖ := Real.sqrt_sq (by positivity)
      rw [Coef.act_apply]
      calc ‖∑ a, ∑ b, X a b • E a b x‖ ≤ ∑ a, ∑ b, ‖X a b • E a b x‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ ≤ ∑ a, ∑ b, ‖X a b‖ * ((q + 1) * (s0 + n + r0 + j) * ‖x‖) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_left (hsq a b) (norm_nonneg _)
        _ = S * (q + 1) * (s0 + n + r0 + j) * ‖x‖ := by
          rw [hS]
          simp only [← Finset.sum_mul]
          ring
  refine ⟨s0 + n + r0, S * (q + 1), by positivity, by positivity, ?_⟩
  intro w hw k
  have hw0 : w ∈ pfil ε E u 0 := by
    rw [hpf.1]
    exact hw
  have hg := Formalism.REAL.growthIter V (Coef.act E X) (pfil ε E u) (s0 + n + r0) (S * (q + 1)) (by positivity)
    (by positivity) hstep 0 k w hw0
  simpa only [Nat.cast_zero, add_zero] using hg
end GlobalTheory.Jet.Anal
