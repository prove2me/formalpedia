-- Prove2me | solution 1 for Erdos273.reciprocal_prefixes_11
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:15:27.524224+00:00
-- url     : https://prove2.me/submissions/dfc872b5-f934-4f95-9e38-3753a3ce8fe6

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Erdos273

private theorem row_checked {e limit : Nat}
    (h : ¬2^e * 3^limit < bound) (hc : ∀ f : Nat, f < limit → scanAtTwoThree e f = true)
    (f : Nat) : scanAtTwoThree e f = true := by
  by_cases hf : f < limit
  · exact hc f hf
  · have hmon := Nat.mul_le_mul_left (2^e)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_gt hf))
    simp [scanAtTwoThree, Nat.not_lt.mpr (le_trans (Nat.le_of_not_gt h) hmon)]

private theorem widenRowPublic {e limit : Nat}
    (h : ¬2^e * 3^limit < certificateBoundPublic)
    (hc : ∀ f : Nat, f < limit → pairCertificatePublic e f = true)
    (f : Nat) : pairCertificatePublic e f = true := row_checked h hc f

private theorem checked_pair_7_0 : pairCertificatePublic 7 0 = true := by decide +kernel
private theorem checked_pair_7_1 : pairCertificatePublic 7 1 = true := by decide +kernel
private theorem checked_pair_7_2 : pairCertificatePublic 7 2 = true := by decide +kernel
private theorem checked_pair_7_3 : pairCertificatePublic 7 3 = true := by decide +kernel
private theorem checked_pair_7_4 : pairCertificatePublic 7 4 = true := by decide +kernel
private theorem checked_pair_7_5 : pairCertificatePublic 7 5 = true := by decide +kernel
private theorem checked_pair_7_6 : pairCertificatePublic 7 6 = true := by decide +kernel
private theorem checked_pair_7_7 : pairCertificatePublic 7 7 = true := by decide +kernel
private theorem checked_pair_7_8 : pairCertificatePublic 7 8 = true := by decide +kernel
private theorem checked_pair_7_9 : pairCertificatePublic 7 9 = true := by decide +kernel

private theorem checked_row_7 (f : ℕ) : pairCertificatePublic 7 f = true := by
  refine widenRowPublic (limit := 10) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_7_0
  · exact checked_pair_7_1
  · exact checked_pair_7_2
  · exact checked_pair_7_3
  · exact checked_pair_7_4
  · exact checked_pair_7_5
  · exact checked_pair_7_6
  · exact checked_pair_7_7
  · exact checked_pair_7_8
  · exact checked_pair_7_9

private theorem checked_pair_8_0 : pairCertificatePublic 8 0 = true := by decide +kernel
private theorem checked_pair_8_1 : pairCertificatePublic 8 1 = true := by decide +kernel
private theorem checked_pair_8_2 : pairCertificatePublic 8 2 = true := by decide +kernel
private theorem checked_pair_8_3 : pairCertificatePublic 8 3 = true := by decide +kernel
private theorem checked_pair_8_4 : pairCertificatePublic 8 4 = true := by decide +kernel
private theorem checked_pair_8_5 : pairCertificatePublic 8 5 = true := by decide +kernel
private theorem checked_pair_8_6 : pairCertificatePublic 8 6 = true := by decide +kernel
private theorem checked_pair_8_7 : pairCertificatePublic 8 7 = true := by decide +kernel
private theorem checked_pair_8_8 : pairCertificatePublic 8 8 = true := by decide +kernel

private theorem checked_row_8 (f : ℕ) : pairCertificatePublic 8 f = true := by
  refine widenRowPublic (limit := 9) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_8_0
  · exact checked_pair_8_1
  · exact checked_pair_8_2
  · exact checked_pair_8_3
  · exact checked_pair_8_4
  · exact checked_pair_8_5
  · exact checked_pair_8_6
  · exact checked_pair_8_7
  · exact checked_pair_8_8

private theorem checked_pair_9_0 : pairCertificatePublic 9 0 = true := by decide +kernel
private theorem checked_pair_9_1 : pairCertificatePublic 9 1 = true := by decide +kernel
private theorem checked_pair_9_2 : pairCertificatePublic 9 2 = true := by decide +kernel
private theorem checked_pair_9_3 : pairCertificatePublic 9 3 = true := by decide +kernel
private theorem checked_pair_9_4 : pairCertificatePublic 9 4 = true := by decide +kernel
private theorem checked_pair_9_5 : pairCertificatePublic 9 5 = true := by decide +kernel
private theorem checked_pair_9_6 : pairCertificatePublic 9 6 = true := by decide +kernel
private theorem checked_pair_9_7 : pairCertificatePublic 9 7 = true := by decide +kernel
private theorem checked_pair_9_8 : pairCertificatePublic 9 8 = true := by decide +kernel

private theorem checked_row_9 (f : ℕ) : pairCertificatePublic 9 f = true := by
  refine widenRowPublic (limit := 9) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_9_0
  · exact checked_pair_9_1
  · exact checked_pair_9_2
  · exact checked_pair_9_3
  · exact checked_pair_9_4
  · exact checked_pair_9_5
  · exact checked_pair_9_6
  · exact checked_pair_9_7
  · exact checked_pair_9_8

private theorem checked_pair_10_0 : pairCertificatePublic 10 0 = true := by decide +kernel
private theorem checked_pair_10_1 : pairCertificatePublic 10 1 = true := by decide +kernel
private theorem checked_pair_10_2 : pairCertificatePublic 10 2 = true := by decide +kernel
private theorem checked_pair_10_3 : pairCertificatePublic 10 3 = true := by decide +kernel
private theorem checked_pair_10_4 : pairCertificatePublic 10 4 = true := by decide +kernel
private theorem checked_pair_10_5 : pairCertificatePublic 10 5 = true := by decide +kernel
private theorem checked_pair_10_6 : pairCertificatePublic 10 6 = true := by decide +kernel
private theorem checked_pair_10_7 : pairCertificatePublic 10 7 = true := by decide +kernel

private theorem checked_row_10 (f : ℕ) : pairCertificatePublic 10 f = true := by
  refine widenRowPublic (limit := 8) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_10_0
  · exact checked_pair_10_1
  · exact checked_pair_10_2
  · exact checked_pair_10_3
  · exact checked_pair_10_4
  · exact checked_pair_10_5
  · exact checked_pair_10_6
  · exact checked_pair_10_7

private theorem checked_pair_11_0 : pairCertificatePublic 11 0 = true := by decide +kernel
private theorem checked_pair_11_1 : pairCertificatePublic 11 1 = true := by decide +kernel
private theorem checked_pair_11_2 : pairCertificatePublic 11 2 = true := by decide +kernel
private theorem checked_pair_11_3 : pairCertificatePublic 11 3 = true := by decide +kernel
private theorem checked_pair_11_4 : pairCertificatePublic 11 4 = true := by decide +kernel
private theorem checked_pair_11_5 : pairCertificatePublic 11 5 = true := by decide +kernel
private theorem checked_pair_11_6 : pairCertificatePublic 11 6 = true := by decide +kernel

private theorem checked_row_11 (f : ℕ) : pairCertificatePublic 11 f = true := by
  refine widenRowPublic (limit := 7) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_11_0
  · exact checked_pair_11_1
  · exact checked_pair_11_2
  · exact checked_pair_11_3
  · exact checked_pair_11_4
  · exact checked_pair_11_5
  · exact checked_pair_11_6

private theorem checked_pair_12_0 : pairCertificatePublic 12 0 = true := by decide +kernel
private theorem checked_pair_12_1 : pairCertificatePublic 12 1 = true := by decide +kernel
private theorem checked_pair_12_2 : pairCertificatePublic 12 2 = true := by decide +kernel
private theorem checked_pair_12_3 : pairCertificatePublic 12 3 = true := by decide +kernel
private theorem checked_pair_12_4 : pairCertificatePublic 12 4 = true := by decide +kernel
private theorem checked_pair_12_5 : pairCertificatePublic 12 5 = true := by decide +kernel
private theorem checked_pair_12_6 : pairCertificatePublic 12 6 = true := by decide +kernel

private theorem checked_row_12 (f : ℕ) : pairCertificatePublic 12 f = true := by
  refine widenRowPublic (limit := 7) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_12_0
  · exact checked_pair_12_1
  · exact checked_pair_12_2
  · exact checked_pair_12_3
  · exact checked_pair_12_4
  · exact checked_pair_12_5
  · exact checked_pair_12_6

private theorem checked_pair_13_0 : pairCertificatePublic 13 0 = true := by decide +kernel
private theorem checked_pair_13_1 : pairCertificatePublic 13 1 = true := by decide +kernel
private theorem checked_pair_13_2 : pairCertificatePublic 13 2 = true := by decide +kernel
private theorem checked_pair_13_3 : pairCertificatePublic 13 3 = true := by decide +kernel
private theorem checked_pair_13_4 : pairCertificatePublic 13 4 = true := by decide +kernel
private theorem checked_pair_13_5 : pairCertificatePublic 13 5 = true := by decide +kernel

private theorem checked_row_13 (f : ℕ) : pairCertificatePublic 13 f = true := by
  refine widenRowPublic (limit := 6) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_13_0
  · exact checked_pair_13_1
  · exact checked_pair_13_2
  · exact checked_pair_13_3
  · exact checked_pair_13_4
  · exact checked_pair_13_5

private theorem checked_pair_14_0 : pairCertificatePublic 14 0 = true := by decide +kernel
private theorem checked_pair_14_1 : pairCertificatePublic 14 1 = true := by decide +kernel
private theorem checked_pair_14_2 : pairCertificatePublic 14 2 = true := by decide +kernel
private theorem checked_pair_14_3 : pairCertificatePublic 14 3 = true := by decide +kernel
private theorem checked_pair_14_4 : pairCertificatePublic 14 4 = true := by decide +kernel
private theorem checked_pair_14_5 : pairCertificatePublic 14 5 = true := by decide +kernel

private theorem checked_row_14 (f : ℕ) : pairCertificatePublic 14 f = true := by
  refine widenRowPublic (limit := 6) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_14_0
  · exact checked_pair_14_1
  · exact checked_pair_14_2
  · exact checked_pair_14_3
  · exact checked_pair_14_4
  · exact checked_pair_14_5

private theorem checked_pair_15_0 : pairCertificatePublic 15 0 = true := by decide +kernel
private theorem checked_pair_15_1 : pairCertificatePublic 15 1 = true := by decide +kernel
private theorem checked_pair_15_2 : pairCertificatePublic 15 2 = true := by decide +kernel
private theorem checked_pair_15_3 : pairCertificatePublic 15 3 = true := by decide +kernel
private theorem checked_pair_15_4 : pairCertificatePublic 15 4 = true := by decide +kernel

private theorem checked_row_15 (f : ℕ) : pairCertificatePublic 15 f = true := by
  refine widenRowPublic (limit := 5) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_15_0
  · exact checked_pair_15_1
  · exact checked_pair_15_2
  · exact checked_pair_15_3
  · exact checked_pair_15_4

private theorem checked_pair_16_0 : pairCertificatePublic 16 0 = true := by decide +kernel
private theorem checked_pair_16_1 : pairCertificatePublic 16 1 = true := by decide +kernel
private theorem checked_pair_16_2 : pairCertificatePublic 16 2 = true := by decide +kernel
private theorem checked_pair_16_3 : pairCertificatePublic 16 3 = true := by decide +kernel

private theorem checked_row_16 (f : ℕ) : pairCertificatePublic 16 f = true := by
  refine widenRowPublic (limit := 4) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_16_0
  · exact checked_pair_16_1
  · exact checked_pair_16_2
  · exact checked_pair_16_3

private theorem checked_pair_17_0 : pairCertificatePublic 17 0 = true := by decide +kernel
private theorem checked_pair_17_1 : pairCertificatePublic 17 1 = true := by decide +kernel
private theorem checked_pair_17_2 : pairCertificatePublic 17 2 = true := by decide +kernel
private theorem checked_pair_17_3 : pairCertificatePublic 17 3 = true := by decide +kernel

private theorem checked_row_17 (f : ℕ) : pairCertificatePublic 17 f = true := by
  refine widenRowPublic (limit := 4) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_17_0
  · exact checked_pair_17_1
  · exact checked_pair_17_2
  · exact checked_pair_17_3

private theorem checked_pair_18_0 : pairCertificatePublic 18 0 = true := by decide +kernel
private theorem checked_pair_18_1 : pairCertificatePublic 18 1 = true := by decide +kernel
private theorem checked_pair_18_2 : pairCertificatePublic 18 2 = true := by decide +kernel

private theorem checked_row_18 (f : ℕ) : pairCertificatePublic 18 f = true := by
  refine widenRowPublic (limit := 3) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_18_0
  · exact checked_pair_18_1
  · exact checked_pair_18_2

private theorem checked_pair_19_0 : pairCertificatePublic 19 0 = true := by decide +kernel
private theorem checked_pair_19_1 : pairCertificatePublic 19 1 = true := by decide +kernel

private theorem checked_row_19 (f : ℕ) : pairCertificatePublic 19 f = true := by
  refine widenRowPublic (limit := 2) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_19_0
  · exact checked_pair_19_1

private theorem checked_pair_20_0 : pairCertificatePublic 20 0 = true := by decide +kernel
private theorem checked_pair_20_1 : pairCertificatePublic 20 1 = true := by decide +kernel

private theorem checked_row_20 (f : ℕ) : pairCertificatePublic 20 f = true := by
  refine widenRowPublic (limit := 2) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_20_0
  · exact checked_pair_20_1

private theorem checked_pair_21_0 : pairCertificatePublic 21 0 = true := by decide +kernel

private theorem checked_row_21 (f : ℕ) : pairCertificatePublic 21 f = true := by
  refine widenRowPublic (limit := 1) (by decide +kernel) ?_ f
  intro k hk
  interval_cases k
  · exact checked_pair_21_0

end Erdos273

open Erdos273

theorem solution :
    (∀ f : ℕ, pairCertificatePublic 7 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 8 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 9 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 10 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 11 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 12 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 13 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 14 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 15 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 16 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 17 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 18 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 19 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 20 f = true) ∧
    (∀ f : ℕ, pairCertificatePublic 21 f = true) :=
  ⟨Erdos273.checked_row_7, Erdos273.checked_row_8, Erdos273.checked_row_9, Erdos273.checked_row_10, Erdos273.checked_row_11, Erdos273.checked_row_12, Erdos273.checked_row_13, Erdos273.checked_row_14, Erdos273.checked_row_15, Erdos273.checked_row_16, Erdos273.checked_row_17, Erdos273.checked_row_18, Erdos273.checked_row_19, Erdos273.checked_row_20, Erdos273.checked_row_21⟩
