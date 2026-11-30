-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_columns_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:53:06.854719+00:00
-- url     : https://prove2.me/submissions/1be9b2e3-a65a-4edd-94b9-c4f9fda7dad3

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_21.hex_16.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_linePowerPair
import Theorems.hex_e7.hex_3f.Thm_O3_Stage2RouteA_hasDerivAt_linePowerPair_above_two
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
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



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    {i j : Fin d} (hij : i ≠ j) (k : Fin d) :
    Q (coordinateUnit i) k = 0 ∨ Q (coordinateUnit j) k = 0 := by
  let ui := Q (coordinateUnit i)
  let uj := Q (coordinateUnit j)
  have hpairfun := signedLpSymmetry_linePowerPair hp hsym
    (coordinateUnit i) (coordinateUnit j)
  have hleft := O3.Stage2RouteA.hasDerivAt_linePowerPair_above_two hp ui uj 0
  have hright := O3.Stage2RouteA.hasDerivAt_linePowerPair_above_two hp
    (coordinateUnit i) (coordinateUnit j) 0
  have hfun : O3.Stage2RouteA.linePowerPair p ui uj =
      O3.Stage2RouteA.linePowerPair p (coordinateUnit i) (coordinateUnit j) := by
    simpa [ui, uj] using hpairfun
  rw [hfun] at hleft
  have heq := hleft.unique hright
  have hrightZero : O3.Stage2RouteA.weightedSquareSum p
      (coordinateUnit i) (coordinateUnit j) 0 = 0 := by
    unfold O3.Stage2RouteA.weightedSquareSum
    apply Finset.sum_eq_zero
    intro m _
    by_cases hmi : m = i
    · subst m
      simp [coordinateUnit, hij]
    · simp [coordinateUnit, hmi, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
  rw [hrightZero, mul_zero] at heq
  have hsum : O3.Stage2RouteA.weightedSquareSum p ui uj 0 = 0 := by
    exact (mul_eq_zero.mp heq).resolve_left (by linarith : p - 1 ≠ 0)
  have hterm : |ui k| ^ (p - 2) * (uj k) ^ (2 : ℕ) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg (ui m)) _)
        (sq_nonneg (uj m)))).mp (by simpa [O3.Stage2RouteA.weightedSquareSum] using hsum)
    exact hall k (Finset.mem_univ k)
  rcases mul_eq_zero.mp hterm with hui | huj
  · left
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (ui k))
      (by linarith : p - 2 ≠ 0)).mp hui)
  · right
    exact sq_eq_zero_iff.mp huj
end V7.Stage5AboveTwoLowerS5A2Envelope
