-- Prove2me | Definitions.hex_ac.hex_27.Def_LinearSetReconciliation327_Main_B65_16Support
-- name    : LinearSetReconciliation327_Main_B65_16Support
-- status  : Definition
-- author  : @djwj233
-- created : 2026-11-28T11:54:22.931829+00:00
-- url     : https://prove2.me/theorems/ac27f412-ced1-5c29-aad6-bd577f273f5f
-- title:
--   Theorem 6.5 supporting machine proof B65_16Support
-- statement:
--   Definitions and verified machine facts used in the row-column set reconciliation construction.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Sections 5, 6.2 and 9.2

import Definitions.hex_42.hex_b1.Def_LinearSetReconciliation327_Main_B65_16SupportChunk803e6fa4
set_option autoImplicit false

section S_HintRowCostExp20261120
set_option autoImplicit false
namespace LinearSetReconciliation327.Main

theorem hintRowCallCap_le_pow (U R : ℕ) (hR : R ≤ U) :
    hintRowCallCap U R ≤ 65536 * (U + 1) ^ (R + 5) := by
  let x := U + 1
  let p := x ^ R
  let Q := x ^ 3 * p
  let V := x ^ 5 * p
  have hx : 1 ≤ x := by omega
  have hxU : U ≤ x := by omega
  have hxR : R + 1 ≤ x := Nat.add_le_add_right hR 1
  have hx2 : x ≤ x ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left x hx
  have hx3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by decide)
  have hp : 1 ≤ p := one_le_pow₀ hx
  have hXQ : x ≤ Q := (hx2.trans hx3).trans (by
    change x ^ 3 ≤ x ^ 3 * p
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x ^ 3) hp)
  have hQV : Q ≤ V := Nat.mul_le_mul_right _ (pow_le_pow_right₀ hx (by decide))
  have hVV : x * (x * Q) = V := by
    unfold Q V
    ring
  have hXX : x * Q ≤ V := by
    rw [← hVV]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (x * Q) hx
  have hGauss : (U + U + 1) ^ 3 ≤ 8 * x ^ 3 := by
    calc
      _ ≤ (2 * x) ^ 3 := Nat.pow_le_pow_left (by omega : U + U + 1 ≤ 2 * x) 3
      _ = 8 * x ^ 3 := by ring
  have hUU : U * U ≤ x ^ 3 :=
    (by simpa only [pow_two] using Nat.mul_le_mul hxU hxU : U * U ≤ x ^ 2).trans hx3
  have hUX : U ≤ x ^ 3 := hxU.trans (hx2.trans hx3)
  have hUnit : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have hCross : (20 * U + 50) * U ≤ 70 * x ^ 3 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hScan : hintScanCostCap U + 2 ≤ 5000 * x ^ 3 := by
    unfold hintScanCostCap
    rw [Nat.mul_assoc 11 U U]
    omega
  have hExp : (hintScanCostCap U + 2) * p ≤ 5000 * Q := by
    simpa only [Q, Nat.mul_assoc] using Nat.mul_le_mul_right p hScan
  have hIter : hintRowIterationCap U R ≤ 10250 * Q := by
    change 50 * U + 200 + 2 * ((hintScanCostCap U + 2) * p) ≤ _
    omega
  let B := (R + 1) * hintRowIterationCap U R
  have hB : B ≤ 10250 * (x * Q) := by
    calc
      B ≤ x * (10250 * Q) := Nat.mul_le_mul hxR hIter
      _ = _ := by ring
  have hIterated : (B + 2) * (R + 1) ≤ 10250 * V + 2 * x := by
    calc
      _ ≤ (10250 * (x * Q) + 2) * x := Nat.mul_le_mul (Nat.add_le_add_right hB _) hxR
      _ = 10250 * (x * (x * Q)) + 2 * x := by ring
      _ = _ := by rw [hVV]
  have hxV : x ≤ V := hXQ.trans hQV
  have hBV : B ≤ 10250 * V := hB.trans (Nat.mul_le_mul_left _ hXX)
  have hGoal : hintRowCallCap U R ≤ 65536 * V := by
    change (B + 2) * (R + 1) + B + 64 * U + 8 * R + 470 ≤ _
    omega
  simpa only [V, p, x, pow_add, Nat.mul_comm ((U + 1) ^ 5) ((U + 1) ^ R)] using hGoal

theorem hintRowCallCap_le_exp (U R : ℕ) (hR : R ≤ U) (L a b : ℝ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : Real.log ((U : ℝ) + 1) ≤ a * (Real.log L + 1))
    (hRlog : (R : ℝ) + 5 ≤ b * (Real.log L + 1)) :
    (hintRowCallCap U R : ℝ) ≤ 65536 * Real.exp (2 * a * b) *
      Real.exp (2 * a * b * (Real.log L) ^ 2) := by
  have hq : 0 ≤ Real.log L := Real.log_nonneg hL
  have hx : 0 < (U : ℝ) + 1 := by positivity
  have hLog : 0 ≤ Real.log ((U : ℝ) + 1) := Real.log_nonneg (by have hu : 0 ≤ (U : ℝ) := Nat.cast_nonneg _; linarith)
  have hProd := mul_le_mul hRlog hU hLog (mul_nonneg hb (by linarith : 0 ≤ Real.log L + 1))
  have hExponent : ((R : ℝ) + 5) * Real.log ((U : ℝ) + 1) ≤
      2 * a * b + 2 * a * b * (Real.log L) ^ 2 := by
    refine hProd.trans ?_
    have hSquare : (Real.log L + 1) ^ 2 ≤ 2 * (1 + (Real.log L) ^ 2) := by
      nlinarith only [sq_nonneg (Real.log L - 1)]
    calc
      _ = (a * b) * (Real.log L + 1) ^ 2 := by ring
      _ ≤ (a * b) * (2 * (1 + (Real.log L) ^ 2)) := mul_le_mul_of_nonneg_left hSquare (mul_nonneg ha hb)
      _ = _ := by ring
  have hNat := hintRowCallCap_le_pow U R hR
  have hCast : (hintRowCallCap U R : ℝ) ≤ 65536 * ((U : ℝ) + 1) ^ (R + 5) := by
    exact_mod_cast hNat
  calc
    _ ≤ 65536 * ((U : ℝ) + 1) ^ (R + 5) := hCast
    _ = 65536 * Real.exp (((R : ℝ) + 5) * Real.log ((U : ℝ) + 1)) := by
      rw [show (R : ℝ) + 5 = ((R + 5 : ℕ) : ℝ) from by push_cast; rfl, Real.exp_nat_mul, Real.exp_log hx]
    _ ≤ 65536 * Real.exp (2 * a * b + 2 * a * b * (Real.log L) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExponent) (by norm_num)
    _ = _ := by rw [Real.exp_add]; exact (mul_assoc _ _ _).symm

end LinearSetReconciliation327.Main
#print axioms LinearSetReconciliation327.Main.hintRowCallCap_le_exp
end S_HintRowCostExp20261120


