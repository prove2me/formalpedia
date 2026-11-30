-- Prove2me | Definitions.hex_37.hex_5b.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UnitInstance
-- name    : V7_Proofs_Stage5AboveTwoLowerS5F_UnitInstance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:55.012152+00:00
-- url     : https://prove2.me/theorems/375bd37f-acf6-5dbe-8da2-c6a4afb9656d
-- title:
--   Unit Instance
-- statement:
--   Definitions and structural lemmas for Unit Instance, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/UnitInstance.lean

import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
import Theorems.hex_3a.hex_81.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairMpd_pos
import Theorems.hex_8a.hex_f3.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedOracle_smooth
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_57.hex_b4.Thm_V7_Stage5AboveTwoLowerS5F_unitBeta_pos
import Theorems.hex_a5.hex_04.Thm_V7_Stage5AboveTwoLowerS5F_unitChi_pos
import Theorems.hex_28.hex_08.Thm_V7_Stage5AboveTwoLowerS5F_unitObjectiveData_assumptions
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_d6.hex_15.Thm_V7_aboveLowerQueryGap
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
namespace V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
theorem unitCompleted_smooth {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    IsLpSmooth p 1
      (unitObjectiveData p d T algorithm hT hTd).completedOracle := by
  let P := unitParameters p d T algorithm hT hTd
  let data := unitObjectiveData p d T algorithm hT hTd
  have hassum := unitObjectiveData_assumptions algorithm hp hd hT hTd
  rcases hassum.1 with ⟨-, -, -, -, -, -, -, -, -, -, -, hsteps,
    hcompletedValue, hcompletedGradient⟩
  let t0 := T - 1
  have ht0 : t0 < T := by dsimp [t0]; omega
  have hbasic : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data.toLowerCompletionData s := by
    intro s hs
    rcases hsteps s hs with ⟨-, -, -, hxi, -, hresist, -⟩
    exact ⟨hxi, hresist⟩
  have hH : ∀ x, data.partialH t0 x =
      max (data.partialG t0 x / 2) (lpNorm p x - 3 / 2) := by
    rcases hsteps t0 ht0 with ⟨-, -, -, -, -, -, hH, -⟩
    exact hH
  have hHcert := partialH_convex_oneLipschitz data.toLowerCompletionData
    (by linarith : 1 ≤ p) ht0 hbasic hH
  have hchi : 0 < P.chi := unitChi_pos hT
  have hbase := repairSelectedOracle_smooth hp hd hchi
    (data.partialH t0) hHcert.1 hHcert.2
  have hbeta : 0 < P.beta := unitBeta_pos hp hd hT
  have hq := O3.one_lt_conjugateExponent (by linarith : 1 < p)
  intro x y
  have hb := hbase x y
  have hgradEq : ∀ z, data.completedOracle.gradient z =
      P.beta • (repairSelectedOracle p d P.chi (data.partialH t0)).gradient z := by
    intro z
    rw [hcompletedGradient]
    rfl
  rw [hgradEq, hgradEq, ← smul_sub]
  change O3.lpNorm (conjugateExponent p)
      (P.beta • ((repairSelectedOracle p d P.chi (data.partialH t0)).gradient x -
        (repairSelectedOracle p d P.chi (data.partialH t0)).gradient y)) ≤
      1 * O3.lpNorm p (x - y)
  rw [O3.Stage2RouteC.lpNorm_smul hq.le, abs_of_pos hbeta, one_mul]
  calc
    P.beta * lpNorm (conjugateExponent p)
        ((repairSelectedOracle p d P.chi (data.partialH t0)).gradient x -
          (repairSelectedOracle p d P.chi (data.partialH t0)).gradient y) ≤
      P.beta * ((repairMpd p d / P.chi) * lpNorm p (x - y)) :=
        mul_le_mul_of_nonneg_left hb hbeta.le
    _ = lpNorm p (x - y) := by
      dsimp [P, unitParameters]
      field_simp [ne_of_gt (unitChi_pos hT), ne_of_gt (repairMpd_pos hp hd)]
noncomputable def unitPositiveInstance {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    PositiveInstance p d (0 : Point d) := by
  let data := unitObjectiveData p d T algorithm hT hTd
  have hassum := unitObjectiveData_assumptions algorithm hp hd hT hTd
  have hgap := V7.aboveLowerQueryGap p hp d T data hassum
  refine
    { oracle := data.completedOracle
      L := 1
      L_pos := by norm_num
      coordinateGradient := hassum.2.2
      convex := hassum.2.1
      minimizerNonempty := ?_
      smooth := unitCompleted_smooth algorithm hp hd hT hTd }
  rcases hgap.2 with ⟨xstar, hmin, -⟩
  exact ⟨xstar, hmin⟩
end V7.Stage5AboveTwoLowerS5F


