-- Prove2me | Definitions.hex_a4.hex_08.Def_CVQC_StatePreparation_ac00df6c60
-- name    : CVQC_StatePreparation_ac00df6c60
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:34:53.890715+00:00
-- url     : https://prove2.me/theorems/a4087890-0bcb-5a4f-9165-a5c5aa189c93
-- title:
--   Exact rational coin laws for remote state preparation
-- statement:
--   - **RSP Rational Coin.** One digit and the next remainder in the binary expansion of u / d.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPRationalCoin](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRationalCoin.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRationalCoin.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610



set_option autoImplicit false

namespace QSampVerif

open QAlgorithms

/-- One digit and the next remainder in the binary expansion of u / d. -/
def rationalCoinDigit (d u : ℕ) : Bool := decide (d ≤ 2 * u)

def rationalCoinRemainder (d u : ℕ) : ℕ :=
  if rationalCoinDigit d u then 2 * u - d else 2 * u

theorem rationalCoinRemainder_lt (d u : ℕ) (h : u < d) : rationalCoinRemainder d u < d := by
  unfold rationalCoinRemainder rationalCoinDigit
  by_cases hd : d ≤ 2 * u
  · simp only [hd, decide_true, if_true]
    omega
  · simp only [hd, decide_false, Bool.false_eq_true, if_false]
    omega

private theorem rationalCoinDigit_split (d u : ℕ) :
    2 * u = (rationalCoinDigit d u).toNat * d + rationalCoinRemainder d u := by
  unfold rationalCoinRemainder rationalCoinDigit
  by_cases h : d ≤ 2 * u
  · simp only [h, decide_true, if_true]
    change 2 * u = 1 * d + (2 * u - d)
    omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    simp

/-- Compare the input bits, most significant first, to the prefix of a
rational binary expansion. The remainder stays below the denominator. -/
def rationalCoinCompare (d : ℕ) : (n : ℕ) → Qubits n → ℕ → Bool
  | 0, _, _ => false
  | n + 1, coin, u =>
    if coin 0 = rationalCoinDigit d u then
      rationalCoinCompare d n (Fin.tail coin) (rationalCoinRemainder d u)
    else !(coin 0)

theorem bitsToNat_cons (n : ℕ) (x : Qubits (n + 1)) :
    bitsToNat x = (x 0).toNat * 2^n + bitsToNat (Fin.tail x) := by
  unfold bitsToNat
  rw [Fin.sum_univ_succ]
  simp only [Nat.add_sub_cancel, Fin.val_zero, Nat.sub_zero, Fin.tail]
  congr 1
  · cases x 0 <;> simp [Bool.toNat]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ, Nat.sub_add_eq, Nat.sub_right_comm]
    rfl

theorem rationalCoinCompare_correct (d n : ℕ) (coin : Qubits n) (u : ℕ) (h : u < d) :
    rationalCoinCompare d n coin u = decide (bitsToNat coin < 2 ^ n * u / d) := by
  induction n generalizing u with
  | zero =>
    have hd : 0 < d := Nat.zero_lt_of_lt h
    have hSmall := Nat.div_eq_of_lt h
    simp [rationalCoinCompare, bitsToNat, hSmall]
  | succ n ih =>
    let v := rationalCoinRemainder d u
    let b := rationalCoinDigit d u
    let x := bitsToNat (Fin.tail coin)
    let z := 2 ^ n * v / d
    have hv : v < d := rationalCoinRemainder_lt d u h
    have hd : 0 < d := Nat.zero_lt_of_lt h
    have hX : x < 2 ^ n := by
      change bitsToNat (Fin.tail coin) < 2 ^ n
      rw [← bitsEquivFin_apply]
      exact (bitsEquivFin n (Fin.tail coin)).isLt
    have hZ : z < 2 ^ n := (Nat.div_lt_iff_lt_mul hd).2
      (Nat.mul_lt_mul_of_pos_left hv (Nat.two_pow_pos n))
    have hSplit : 2^(n+1) * u / d = b.toNat * 2^n + z := by
      have hn : 2^(n+1) * u = 2^n * v + d * (b.toNat * 2^n) := by
        rw [pow_succ, mul_assoc, rationalCoinDigit_split d u]
        change 2^n * (b.toNat * d + v) = _
        ring
      rw [hn, Nat.add_mul_div_left _ _ hd]
      exact Nat.add_comm _ _
    rw [rationalCoinCompare, bitsToNat_cons, hSplit]
    change (if coin 0 = b then rationalCoinCompare d n (Fin.tail coin) v else !(coin 0)) =
      decide ((coin 0).toNat * 2^n + x < b.toNat * 2^n + z)
    rw [ih (Fin.tail coin) v hv]
    cases hCoin : coin 0 <;> cases hB : b
    · simp only [if_true, Bool.toNat_false, zero_mul, zero_add]
      rfl
    · rw [if_neg (by decide : false ≠ true)]
      change true = decide (0 * 2^n + x < 1 * 2^n + z)
      simp only [zero_mul, zero_add, one_mul]
      exact (decide_eq_true (hX.trans_le (Nat.le_add_right _ _))).symm
    · rw [if_neg (by decide : true ≠ false)]
      change false = decide (1 * 2^n + x < 0 * 2^n + z)
      simp only [zero_mul, zero_add, one_mul]
      exact (decide_eq_false (not_lt_of_ge (hZ.le.trans (Nat.le_add_right _ _)))).symm
    · simp only [if_true, Bool.toNat_true, one_mul, Nat.add_lt_add_iff_left]
      rfl

/-- The streaming comparison computes the same preparation decision as
the finite fair-coin threshold, without constructing the scaled numerator. -/
def rspChoosePreparationStreaming (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits) : Bool :=
  let max := rspKeepDenominator C₀ K d
  let numerator := rspKeepNumerator K d
  if max = 0 then false else if max ≤ numerator then true else rationalCoinCompare max bits coin numerator

theorem rspChoosePreparationStreaming_eq (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits)
    (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    rspChoosePreparationStreaming C₀ K d coin = rspChoosePreparation C₀ K d coin := by
  let D := rspKeepDenominator C₀ K d
  let u := rspKeepNumerator K d
  have hD : 0 < D := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  have hBound : u ≤ D := rspKeepNumerator_le_denominator C₀ K d hC₀ hdK
  unfold rspChoosePreparationStreaming rspChoosePreparation rspKeepThreshold
  change (if D = 0 then false else if D ≤ u then true else rationalCoinCompare D bits coin u) =
    decide (bitsToNat coin < 2^bits * u / D)
  rw [if_neg hD.ne']
  by_cases h : D ≤ u
  · rw [if_pos h, le_antisymm hBound h, Nat.mul_div_cancel _ hD]
    exact (decide_eq_true ((bitsEquivFin_apply coin) ▸ (bitsEquivFin bits coin).isLt)).symm
  · rw [if_neg h]
    exact rationalCoinCompare_correct D bits coin u (Nat.lt_of_not_ge h)

end QSampVerif


