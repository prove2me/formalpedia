-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.unitObjectiveData_assumptions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:52:52.544709+00:00
-- url     : https://prove2.me/submissions/158bb226-f011-4262-93e1-d96e00536099

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Theorems.hex_a5.hex_04.Thm_V7_Stage5AboveTwoLowerS5F_unitChi_pos
import Theorems.hex_57.hex_b4.Thm_V7_Stage5AboveTwoLowerS5F_unitBeta_pos
import Theorems.hex_fd.hex_e9.Thm_V7_Stage5AboveTwoLowerS5F_unitCompletionData_assumptions
import Theorems.hex_08.hex_6d.Thm_V7_Stage5AboveTwoLowerS5F_convexObjective_of_global_support
import Theorems.hex_c6.hex_56.Thm_V7_Stage5AboveTwoLowerS5F_coordinateGradient_const_mul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_f5.hex_6f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_partialH_convex_oneLipschitz
import Theorems.hex_21.hex_d2.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedGradient_support
import Theorems.hex_13.hex_fc.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairSelectedOracle_coordinateGradient
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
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
theorem _root_.solution {p : ℝ} {d T : ℕ}
    (algorithm : DeterministicExactPairAlgorithm d)
    (hp : 2 < p) (hd : 2 ≤ d) (hT : 1 ≤ T) (hTd : T ≤ d) :
    LowerObjectiveAssumptions (unitObjectiveData p d T algorithm hT hTd) := by
  let P := unitParameters p d T algorithm hT hTd
  let data := unitCompletionData p d T algorithm hT hTd
  have hcompletion : LowerCompletionAssumptions data :=
    unitCompletionData_assumptions algorithm hp hd hT hTd
  rcases hcompletion with ⟨hp', hd', hT', hTd', hx0, hkernel, hDelta,
    hdelta, hchi, hbeta, hqueries, hsteps, hcompletedValue, hcompletedGradient⟩
  let t0 := T - 1
  have ht0 : t0 < T := by dsimp [t0]; omega
  have hbasic : ∀ s < T, (data.xi s = 1 ∨ data.xi s = -1) ∧
      ResistingMaximumAt data s := by
    intro s hs
    rcases hsteps s hs with ⟨-, -, -, hxi, -, hresist, -⟩
    exact ⟨hxi, hresist⟩
  have hH : ∀ x, data.partialH t0 x =
      max (data.partialG t0 x / 2) (lpNorm p x - 3 / 2) := by
    rcases hsteps t0 ht0 with ⟨-, -, -, -, -, -, hH, -⟩
    exact hH
  have hHcert := partialH_convex_oneLipschitz data (by linarith) ht0 hbasic hH
  have hchiPos : 0 < P.chi := unitChi_pos hT
  have hsupport : ∀ x y,
      (repairSelectedOracle p d P.chi (data.partialH t0)).value x +
        pairing ((repairSelectedOracle p d P.chi (data.partialH t0)).gradient x)
          (y - x) ≤
      (repairSelectedOracle p d P.chi (data.partialH t0)).value y := by
    intro x y
    exact repairSelectedGradient_support hp hd hchiPos (data.partialH t0)
      hHcert.1 hHcert.2 x y
  have hbaseConv := convexObjective_of_global_support _ _ hsupport
  have hbaseGrad := repairSelectedOracle_coordinateGradient hp hd hchiPos
    (data.partialH t0) hHcert.1 hHcert.2
  have hbetaNonneg : 0 ≤ P.beta := (unitBeta_pos hp hd hT).le
  refine ⟨?_, ?_, ?_⟩
  · exact unitCompletionData_assumptions algorithm hp hd hT hTd
  · unfold O3.IsConvexObjective at hbaseConv ⊢
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hc := hbaseConv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    change P.beta *
        (repairSelectedOracle p d P.chi (data.partialH t0)).value (a • x + b • y) ≤
      a * (P.beta * (repairSelectedOracle p d P.chi (data.partialH t0)).value x) +
        b * (P.beta * (repairSelectedOracle p d P.chi (data.partialH t0)).value y)
    have hmul := mul_le_mul_of_nonneg_left hc hbetaNonneg
    calc
      _ ≤ P.beta *
          (a * (repairSelectedOracle p d P.chi (data.partialH t0)).value x +
            b * (repairSelectedOracle p d P.chi (data.partialH t0)).value y) := by
        simpa [smul_eq_mul] using hmul
      _ = _ := by ring
  · change O3.IsCoordinateGradient data.completedOracle.value data.completedOracle.gradient
    have hscaled := coordinateGradient_const_mul
        (repairSelectedOracle p d P.chi (data.partialH t0)).value
        (repairSelectedOracle p d P.chi (data.partialH t0)).gradient P.beta hbaseGrad
    have hvalue : data.completedOracle.value = fun x =>
        P.beta * (repairSelectedOracle p d P.chi (data.partialH t0)).value x := by
      funext x
      rw [hcompletedValue]
      rfl
    have hgradient : data.completedOracle.gradient = fun x =>
        P.beta • (repairSelectedOracle p d P.chi (data.partialH t0)).gradient x := by
      funext x
      rw [hcompletedGradient]
      rfl
    rw [hvalue, hgradient]
    exact hscaled
end V7.Stage5AboveTwoLowerS5F
