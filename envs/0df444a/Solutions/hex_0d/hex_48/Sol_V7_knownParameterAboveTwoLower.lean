-- Prove2me | solution 1 for V7.knownParameterAboveTwoLower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:17:18.103239+00:00
-- url     : https://prove2.me/submissions/4c8ff512-67b3-4b1a-8155-66af736c3f73

import Definitions.hex_74.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5F_RateAlgebra
import Definitions.hex_3d.hex_99.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LowerTheorem
import Theorems.hex_c8.hex_76.Thm_V7_Stage5AboveTwoLowerS5F_physical_query_gradient
import Theorems.hex_aa.hex_f6.Thm_V7_Stage5AboveTwoLowerS5F_physical_charged_run
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_85.hex_fe.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_assumptions
import Theorems.hex_3a.hex_81.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_pos
import Theorems.hex_e5.hex_86.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_universal_bound
import Theorems.hex_43.hex_d3.Thm_V7_Stage5AboveTwoLowerS5F_physicalOracle_convex
import Theorems.hex_63.hex_f5.Thm_V7_Stage5AboveTwoLowerS5F_physicalOracle_coordinateGradient
import Theorems.hex_7c.hex_c4.Thm_V7_Stage5AboveTwoLowerS5F_physicalOracle_smooth
import Theorems.hex_98.hex_28.Thm_V7_Stage5AboveTwoLowerS5F_physical_minimizerDistance
import Theorems.hex_98.hex_1e.Thm_V7_Stage5AboveTwoLowerS5F_physical_minimizerNonempty
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_f0.hex_89.Thm_V7_Stage5AboveTwoLowerS5F_rate_power_implication
import Theorems.hex_28.hex_08.Thm_V7_Stage5AboveTwoLowerS5F_unitObjectiveData_assumptions
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_86.hex_2d.Thm_V7_aboveLowerOptimizerRadius
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
namespace _root_.V7
theorem _root_.solution :
    KnownParameterAboveTwoLowerStatement := by
  let C : ℝ := 15 * Real.exp (2 / 3)
  refine ⟨C, by positivity, ?_⟩
  intro p hp d T hd hT hTd L R hL hR x0 algorithm
  let kernel := repairKernel p d
  have hkernel := repairKernel_assumptions hp hd
  obtain ⟨rT, hrTlower, hrTupper, hradiusAll⟩ :=
    V7.aboveLowerOptimizerRadius p hp d T hd hT hTd kernel hkernel
  have hrT : 0 < rT := by linarith
  let normAlg := normalizedAdversaryAlgorithm x0 L R rT algorithm
  let data := unitObjectiveData p d T normAlg hT hTd
  have hassum : LowerObjectiveAssumptions data :=
    unitObjectiveData_assumptions normAlg hp hd hT hTd
  have hradius : minimizerDistance p data.completedOracle 0 = rT := by
    symm
    exact hradiusAll data rfl hassum
  let barInst := unitPositiveInstance normAlg hp hd hT hTd
  have hbarOracle : barInst.oracle = data.completedOracle := rfl
  let inst : PositiveInstance p d x0 :=
    { oracle := physicalOracle x0 L R rT data.completedOracle
      L := L
      L_pos := hL
      coordinateGradient := physicalOracle_coordinateGradient (p := p) x0 hL hR hrT
        data.completedOracle hassum.2.2
      convex := physicalOracle_convex x0 hL hR hrT data.completedOracle hassum.2.1
      minimizerNonempty := physical_minimizerNonempty x0 hL hR hrT
        data.completedOracle barInst.minimizerNonempty
      smooth := physicalOracle_smooth hp x0 hL hR hrT data.completedOracle
        (unitCompleted_smooth normAlg hp hd hT hTd) }
  let trace := physicalTrace x0 L R rT (unitTrace p d T normAlg hT hTd)
  have hquery : ∀ t < T, ∃ obs : Observation d,
      (trace.drop t).head? = some obs ∧
      lpNorm (conjugateExponent p) (inst.oracle.gradient obs.point) ≥
        L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
    intro t ht
    let barObs := data.completedOracle.observe (data.queries t)
    let obs := physicalObservation x0 L R rT barObs
    refine ⟨obs, ?_, ?_⟩
    · rw [List.head?_drop]
      simp [trace, physicalTrace, unitTrace, obs, barObs, ht,
        data, unitObjectiveData]
    · have hpoint : obs.point = physicalForward x0 R rT (data.queries t) := by
        rfl
      rw [hpoint]
      exact physical_query_gradient algorithm hp hd hT hTd x0 hL hR hrT hrTupper ht
  have hnoSmall : ∀ eps : ℝ,
      eps < L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) →
      ¬ ∃ t < T, ∃ obs : Observation d,
        (trace.drop t).head? = some obs ∧
        lpNorm (conjugateExponent p) (inst.oracle.gradient obs.point) ≤ eps := by
    intro eps hepsSmall hsuccess
    rcases hsuccess with ⟨t, ht, obs, hhead, hsmall⟩
    obtain ⟨obs', hhead', hlower⟩ := hquery t ht
    have hobs : obs = obs' := Option.some.inj (hhead.symm.trans hhead')
    subst obs'
    linarith
  refine ⟨inst, trace, repairMpd p d, rfl, ?_, ?_, ?_,
    repairMpd_pos hp hd, ?_, repairMpd_universal_bound hp hd, ?_⟩
  · change minimizerDistance p (physicalOracle x0 L R rT data.completedOracle) x0 = R
    exact physical_minimizerDistance hp x0 hL hR hrT data.completedOracle hradius
  · exact physical_charged_run algorithm hp hd hT hTd x0 hR hrT
  · simp [trace, physicalTrace, unitTrace]
  · rfl
  · intro t ht
    obtain ⟨obs, hhead, hlower⟩ := hquery t ht
    refine ⟨obs, hhead, hlower, ?_, ?_, ?_⟩
    · intro eps heps hepsSmall hsuccess
      exact hnoSmall eps hepsSmall hsuccess
    · intro eps heps hpower hsuccess
      have hminPos : 0 < min p (Real.log d) := by
        have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast
          (lt_of_lt_of_le (by decide : 1 < 2) hd))
        exact lt_min_iff.mpr ⟨by linarith, hlog⟩
      have hK : 0 < 512 * C * min p (Real.log d) := by positivity
      have hpower' : (T : ℝ) <
          (L * R / ((512 * C * min p (Real.log d)) * eps)) ^ (p / (p + 2)) := by
        convert hpower using 1 <;> ring
      have hepsSmall := rate_power_implication hp (by positivity : (0 : ℝ) < T)
        (mul_pos hL hR) hK heps hpower'
      have hMbound : repairMpd p d ≤ C * min p (Real.log d) :=
        repairMpd_universal_bound hp hd
      have hdenT : 0 < (T : ℝ) ^ (1 + 2 / p) := by positivity
      have hthreshold : L * R /
          (512 * C * min p (Real.log d) * (T : ℝ) ^ (1 + 2 / p)) ≤
        L * R /
          (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
        have hm := mul_le_mul_of_nonneg_left hMbound (by norm_num : (0 : ℝ) ≤ 512)
        have hdenLe := mul_le_mul_of_nonneg_right hm hdenT.le
        have hdenLe' : 512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p) ≤
            512 * C * min p (Real.log d) * (T : ℝ) ^ (1 + 2 / p) := by
          calc
            _ ≤ 512 * (C * min p (Real.log d)) *
                (T : ℝ) ^ (1 + 2 / p) := hdenLe
            _ = _ := by ring
        exact div_le_div_of_nonneg_left (mul_nonneg hL.le hR.le)
          (mul_pos (mul_pos (by norm_num) (repairMpd_pos hp hd)) hdenT) hdenLe'
      exact hnoSmall eps (lt_of_lt_of_le hepsSmall hthreshold) hsuccess
    · intro hpLog eps heps hpower hsuccess
      have hK : 0 < 2560 * p := by positivity
      have hepsSmall := rate_power_implication hp (by positivity : (0 : ℝ) < T)
        (mul_pos hL hR) hK heps hpower
      have hMbound : repairMpd p d ≤ 5 * p := by
        unfold repairMpd
        rw [if_pos hpLog]
      have hdenT : 0 < (T : ℝ) ^ (1 + 2 / p) := by positivity
      have hthreshold : L * R / (2560 * p * (T : ℝ) ^ (1 + 2 / p)) ≤
        L * R / (512 * repairMpd p d * (T : ℝ) ^ (1 + 2 / p)) := by
        have hm := mul_le_mul_of_nonneg_left hMbound (by norm_num : (0 : ℝ) ≤ 512)
        have hm' : 512 * repairMpd p d ≤ 2560 * p := by
          calc
            _ ≤ 512 * (5 * p) := hm
            _ = 2560 * p := by ring
        have hdenLe := mul_le_mul_of_nonneg_right hm' hdenT.le
        exact div_le_div_of_nonneg_left (mul_nonneg hL.le hR.le)
          (mul_pos (mul_pos (by norm_num) (repairMpd_pos hp hd)) hdenT) hdenLe
      exact hnoSmall eps (lt_of_lt_of_le hepsSmall hthreshold) hsuccess
end _root_.V7
end V7.Stage5AboveTwoLowerS5F
