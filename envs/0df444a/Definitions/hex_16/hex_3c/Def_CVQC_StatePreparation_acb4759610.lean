-- Prove2me | Definitions.hex_16.hex_3c.Def_CVQC_StatePreparation_acb4759610
-- name    : CVQC_StatePreparation_acb4759610
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:23:42.762005+00:00
-- url     : https://prove2.me/theorems/163cb8fc-cf27-5530-a32a-2cbd0c5278f1
-- title:
--   Remote state preparation attempts and ideal CHSH scoring
-- statement:
--   - **RSP Attempt Parameters.** The numerator of the published RSP calibration L₀ over 2Kd.
--   - **HN Ideal CHSH.** The EPR Born weight of one pair of single-qubit axis outcomes.
--   - **RSP Score Decision.** Check the real score threshold using only integer arithmetic. The first comparison checks the sign of the endpoint before the squaring comparison.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPAttemptParameters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptParameters.lean), [Lem_QSampVerif_HNIdealCHSH](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNIdealCHSH.lean), [Lem_QSampVerif_RSPScoreDecision](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPScoreDecision.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPAttemptParameters.lean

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

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Mathlib.Algebra.Order.Floor.Div
import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPAttemptParameters


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms

abbrev rspCalibrationScale : ℕ := 8192 * 63 ^ 2

/-- The numerator of the published RSP calibration L₀ over 2Kd. -/
def rspCalibrationNumerator (C₀ K d : ℕ) : ℕ :=
  C₀ * (2 * rspCalibrationScale * K ^ 2 - d ^ 2)

def rspKeepNumerator (K d : ℕ) : ℕ := K * d ^ 3

def rspKeepDenominator (C₀ K d : ℕ) : ℕ := rspCalibrationNumerator C₀ K d ^ 2

/-- The exact paper attempt count, computed by natural integer division. -/
def rspAttemptCount (C₀ K d : ℕ) : ℕ := (4 * rspKeepDenominator C₀ K d) ⌈/⌉ d ^ 3

noncomputable def rspKeepProbability (C₀ K d : ℕ) : ℝ :=
  (rspKeepNumerator K d : ℝ) / rspKeepDenominator C₀ K d

noncomputable def rspScoreTolerance (C₀ K d : ℕ) : ℝ :=
  ((d : ℝ) ^ 2) / (8 * rspCalibrationNumerator C₀ K d)

private theorem cvqcPrivate1_rspCalibration_inner_lower (K d : ℕ) (hdK : d ≤ K) :
    rspCalibrationScale * K ^ 2 ≤ 2 * rspCalibrationScale * K ^ 2 - d ^ 2 := by
  have hd := Nat.pow_le_pow_left hdK 2
  have hK : K ^ 2 ≤ rspCalibrationScale * K ^ 2 := by
    have h := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ rspCalibrationScale by decide)
    simpa only [one_mul] using h
  rw [show 2 * rspCalibrationScale * K ^ 2 = rspCalibrationScale * K ^ 2 + rspCalibrationScale * K ^ 2 by ring]
  exact Nat.le_sub_of_add_le (Nat.add_le_add_left (hd.trans hK) _)

private theorem cvqcPrivate1_rspCalibrationNumerator_lower (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hdK : d ≤ K) :
    rspCalibrationScale * K ^ 2 ≤ rspCalibrationNumerator C₀ K d := by
  unfold rspCalibrationNumerator
  calc
    _ ≤ 2 * rspCalibrationScale * K ^ 2 - d ^ 2 := cvqcPrivate1_rspCalibration_inner_lower K d hdK
    _ ≤ C₀ * (2 * rspCalibrationScale * K ^ 2 - d ^ 2) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2 * rspCalibrationScale * K ^ 2 - d ^ 2) hC₀

theorem rspCalibrationNumerator_pos (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    0 < rspCalibrationNumerator C₀ K d :=
  (Nat.mul_pos (by decide : 0 < rspCalibrationScale) (pow_pos (hd.trans_le hdK) _)).trans_le
    (cvqcPrivate1_rspCalibrationNumerator_lower C₀ K d hC₀ hdK)

theorem rspKeepNumerator_le_denominator (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hdK : d ≤ K) :
    rspKeepNumerator K d ≤ rspKeepDenominator C₀ K d := by
  have hl := cvqcPrivate1_rspCalibrationNumerator_lower C₀ K d hC₀ hdK
  have hK : K ^ 2 ≤ rspCalibrationScale * K ^ 2 := by
    have h := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ rspCalibrationScale by decide)
    simpa only [one_mul] using h
  calc
    _ ≤ K * K ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdK 3)
    _ = (K ^ 2) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (hK.trans hl) 2

theorem rspKeepNumerator_lt_denominator (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hK : 0 < K) (hdK : d ≤ K) :
    rspKeepNumerator K d < rspKeepDenominator C₀ K d := by
  have hScale : K ^ 2 < rspCalibrationScale * K ^ 2 := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
      (show 1 < rspCalibrationScale by decide) (pow_pos hK 2)
  have hC := hScale.trans_le (cvqcPrivate1_rspCalibrationNumerator_lower C₀ K d hC₀ hdK)
  calc
    rspKeepNumerator K d ≤ K * K ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdK 3)
    _ = (K ^ 2) ^ 2 := by ring
    _ < rspKeepDenominator C₀ K d := Nat.pow_lt_pow_left hC (by decide)

/-- The rational verification parameters coincide with their formulas in
the paper. A single integer numerator supplies both divisions. -/
theorem rspAttemptParameters_exact (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let β : ℝ := d / K
    let L₀ : ℝ := C₀ * (rspCalibrationScale / β - β / 2)
    L₀ = (rspCalibrationNumerator C₀ K d : ℝ) / (2 * K * d) ∧
    rspKeepProbability C₀ K d = β / (4 * L₀ ^ 2) ∧
    rspScoreTolerance C₀ K d = β / (16 * L₀) := by
  let β : ℝ := d / K
  let L₀ : ℝ := C₀ * (rspCalibrationScale / β - β / 2)
  let T := rspCalibrationNumerator C₀ K d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hKR : (0 : ℝ) < K := by exact_mod_cast hd.trans_le hdK
  have hT : (0 : ℝ) < T := by exact_mod_cast rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK
  have hSub : d ^ 2 ≤ 2 * rspCalibrationScale * K ^ 2 := by
    have h := Nat.pow_le_pow_left hdK 2
    have hg := Nat.mul_le_mul_right (K ^ 2) (show 1 ≤ 2 * rspCalibrationScale by decide)
    simp only [one_mul] at hg
    exact h.trans hg
  have hCal : L₀ = (T : ℝ) / (2 * K * d) := by
    unfold L₀ β T rspCalibrationNumerator
    push_cast [Nat.cast_sub hSub]
    field_simp
  refine ⟨hCal, ?_, ?_⟩
  · change (rspKeepNumerator K d : ℝ) / rspKeepDenominator C₀ K d = β / (4 * L₀ ^ 2)
    rw [hCal]
    unfold rspKeepNumerator rspKeepDenominator β
    change ((K * d ^ 3 : ℕ) : ℝ) / ((T ^ 2 : ℕ) : ℝ) = _
    push_cast
    field_simp
    ring
  · change (d : ℝ)^2 / (8 * T) = β / (16 * L₀)
    rw [hCal]
    unfold β
    field_simp
    ring

/-- Rounding the attempt count upward gives at least 4K expected keeps.
It also preserves the exponent in the paper's honest score tail bound. -/
theorem rspAttemptCount_honest_margins (C₀ K d : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let N : ℝ := rspAttemptCount C₀ K d
    N * rspKeepProbability C₀ K d ≥ 4 * K ∧
      2 * rspScoreTolerance C₀ K d ^ 2 * N ≥ d / 8 := by
  let T := rspCalibrationNumerator C₀ K d
  let N := rspAttemptCount C₀ K d
  have hd3 : 0 < d ^ 3 := pow_pos hd _
  have hT : (0 : ℝ) < T := by exact_mod_cast rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK
  have hCount : 4 * T ^ 2 ≤ N * d ^ 3 := by
    have h : (4 * T ^ 2) ⌈/⌉ d ^ 3 ≤ N := le_rfl
    have h' : 4 * T ^ 2 ≤ d ^ 3 • N := (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) hd3).mp h
    change 4 * T ^ 2 ≤ d ^ 3 * N at h'
    exact h'.trans_eq (Nat.mul_comm _ _)
  have hCountR : 4 * (T : ℝ)^2 ≤ (N : ℝ) * (d : ℝ)^3 := by exact_mod_cast hCount
  have hK : (0 : ℝ) ≤ K := by positivity
  constructor
  · change 4 * (K : ℝ) ≤ N * (((K * d ^ 3 : ℕ) : ℝ) / ((T ^ 2 : ℕ) : ℝ))
    push_cast
    have h := mul_le_mul_of_nonneg_left hCountR hK
    field_simp
    nlinarith only [h]
  · change (d : ℝ) / 8 ≤ 2 * ((d : ℝ)^2 / (8 * T))^2 * N
    field_simp
    nlinarith only [hCountR]

/-- The integer implementation has a polynomial upper bound in the public
grid size and the calibration constant. -/
theorem rspAttemptCount_bound (C₀ K d : ℕ) (hd : 0 < d) :
    rspAttemptCount C₀ K d ≤ 4 * (C₀ * (2 * rspCalibrationScale * K ^ 2)) ^ 2 := by
  have h := show 1 ≤ d ^ 3 from pow_pos hd _
  calc
    rspAttemptCount C₀ K d ≤ 4 * rspKeepDenominator C₀ K d := by
      apply (ceilDiv_le_iff_le_smul (α := ℕ) (β := ℕ) (pow_pos hd 3)).2
      change 4 * rspKeepDenominator C₀ K d ≤ d ^ 3 * (4 * rspKeepDenominator C₀ K d)
      simpa only [one_mul] using Nat.mul_le_mul_right (4 * rspKeepDenominator C₀ K d) h
    _ ≤ _ := by
      unfold rspKeepDenominator rspCalibrationNumerator
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

/-- A bounded fair-coin implementation of the preparation choice. -/
def rspKeepThreshold (C₀ K d bits : ℕ) : ℕ :=
  2 ^ bits * rspKeepNumerator K d / rspKeepDenominator C₀ K d

def rspChoosePreparation (C₀ K d : ℕ) {bits : ℕ} (coin : Qubits bits) : Bool :=
  decide (bitsToNat coin < rspKeepThreshold C₀ K d bits)

theorem rspKeepThreshold_le (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    rspKeepThreshold C₀ K d bits ≤ 2 ^ bits := by
  let D := rspKeepDenominator C₀ K d
  have hD : 0 < D := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  calc
    _ ≤ 2 ^ bits * D / D := Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (rspKeepNumerator_le_denominator C₀ K d hC₀ hdK))
    _ = _ := Nat.mul_div_cancel _ hD

/-- The integer threshold gives exactly the claimed dyadic probability
on the real finite fair-bit sample space. -/
theorem rspChoosePreparation_count (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    ((Finset.univ : Finset (Qubits bits)).filter (fun coin => rspChoosePreparation C₀ K d coin = true)).card =
      rspKeepThreshold C₀ K d bits := by
  let t := rspKeepThreshold C₀ K d bits
  have ht : t ≤ 2 ^ bits := rspKeepThreshold_le C₀ K d bits hC₀ hd hdK
  let e := bitsEquivFin bits
  let f : {coin : Qubits bits // bitsToNat coin < t} ≃ Fin t := {
    toFun := fun c => ⟨bitsToNat c.1, c.2⟩
    invFun := fun d => ⟨e.symm ⟨d.val, d.isLt.trans_le ht⟩, by
      rw [← bitsEquivFin_apply]
      change (e (e.symm ⟨d.val, d.isLt.trans_le ht⟩)).val < t
      rw [Equiv.apply_symm_apply]
      exact d.isLt⟩
    left_inv := by
      intro c
      apply Subtype.ext
      change e.symm ⟨bitsToNat c.val, _⟩ = c.val
      have h : e c.val = ⟨bitsToNat c.val, c.2.trans_le ht⟩ := Fin.ext (bitsEquivFin_apply c.val)
      rw [← h, Equiv.symm_apply_apply]
    right_inv := by
      intro d
      apply Fin.ext
      change bitsToNat (e.symm ⟨d.val, d.isLt.trans_le ht⟩) = d.val
      rw [← bitsEquivFin_apply]
      change (e (e.symm ⟨d.val, d.isLt.trans_le ht⟩)).val = d.val
      rw [Equiv.apply_symm_apply] }
  have h := Fintype.card_congr f
  simpa only [Fintype.card_subtype, Fintype.card_fin, rspChoosePreparation, decide_eq_true_eq] using h

theorem rspKeepThreshold_error (C₀ K d bits : ℕ) (hC₀ : 1 ≤ C₀) (hd : 0 < d) (hdK : d ≤ K) :
    let q := rspKeepProbability C₀ K d
    let u := (rspKeepThreshold C₀ K d bits : ℝ) / (2 : ℝ)^bits
    u ≤ q ∧ q - u < ((2 : ℝ)^bits)⁻¹ := by
  let m := rspKeepNumerator K d
  let D := rspKeepDenominator C₀ K d
  let H : ℕ := 2 ^ bits
  let t := rspKeepThreshold C₀ K d bits
  have hD : 0 < D := pow_pos (rspCalibrationNumerator_pos C₀ K d hC₀ hd hdK) _
  have hFloor : t * D ≤ H * m := Nat.div_mul_le_self _ _
  have hCeil : H * m < (t + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self t)
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hHR : (0 : ℝ) < H := by unfold H; positivity
  have hFloorR : (t : ℝ) * D ≤ H * m := by exact_mod_cast hFloor
  have hCeilR : (H : ℝ) * m < ((t : ℝ) + 1) * D := by exact_mod_cast hCeil
  have hH : (H : ℝ) = (2 : ℝ)^bits := by norm_num [H]
  dsimp only
  rw [← hH]
  change (t : ℝ) / H ≤ (m : ℝ) / D ∧ (m : ℝ) / D - (t : ℝ) / H < (H : ℝ)⁻¹
  constructor
  · exact (div_le_div_iff₀ hHR hDR).2 (by simpa only [mul_comm (H : ℝ)] using hFloorR)
  · have he := (div_lt_div_iff₀ hDR hHR).2 (by simpa only [mul_comm (H : ℝ)] using hCeilR)
    rw [add_div, one_div] at he
    linarith only [he]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HNIdealCHSH


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Matrix

noncomputable section

/-- The EPR Born weight of one pair of single-qubit axis outcomes. -/
def localEPRWeight (w z : Axis) (a b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ((sourceTagState (w, a) * sourceTagState (z, b)).trace).re

private theorem cvqcPrivate2_localAlice_effect (x a : Bool) :
    sourceTagState (if x then X else Y, a) =
      (1 / 2 : ℂ) • (1 + (if a then (-1 : ℂ) else 1) • (if x then pauliX else pauliY)) := by
  cases x <;> rw [sourceTagState_formula] <;> rfl

private theorem cvqcPrivate2_localBob_effect (y b : Bool) :
    sourceTagState (if y then G else F, b) =
      (1 / 2 : ℂ) • (1 + (if b then (-1 : ℂ) else 1) • (if y then sourceAxisG else sourceAxisF)) := by
  cases y <;> rw [sourceTagState_formula] <;> rfl

set_option maxHeartbeats 1200000 in
/-- The genuine X/Y versus F/G axis convention has the CHSH winning parity
chosen by the trial. Each of the two winning outcomes has equal mass. -/
theorem localChsh_weight (x y a b : Bool) :
    localEPRWeight (if x then X else Y) (if y then G else F) a b =
      if xor a b = (x && !y) then (2 + Real.sqrt 2) / 8 else (2 - Real.sqrt 2) / 8 := by
  have hScale : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith only [h]
  unfold localEPRWeight
  rw [cvqcPrivate2_localAlice_effect, cvqcPrivate2_localBob_effect]
  cases x <;> cases y <;> cases a <;> cases b <;>
    norm_num [sourceAxisF, sourceAxisG, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, pauliX, pauliY, Matrix.of_apply,
      Complex.real_smul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, hScale] <;> ring

/-- Every question pair attains the exact CHSH probability on the shared
EPR qubit with the native orientation of both measurement axes. -/
theorem localChsh_win (x y : Bool) :
    (∑ a : Bool, ∑ b : Bool, if xor a b = (x && !y) then
      localEPRWeight (if x then X else Y) (if y then G else F) a b else 0) =
      1 / 2 + Real.sqrt 2 / 4 := by
  simp only [localChsh_weight, Fintype.sum_bool]
  cases x <;> cases y <;> simp <;> ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPScoreDecision


set_option autoImplicit false

namespace QSampVerif

/-- Check the real score threshold using only integer arithmetic. The first
comparison checks the sign of the endpoint before the squaring comparison. -/
def rspScoreDecisionOfCounts (P N d tests wins : ℕ) : Bool :=
  let left := 8 * P * tests
  let addends := 192 * P * wins + 24 * d ^ 2 * N
  let offset := 176 * P * tests
  decide (offset ≤ addends ∧ 2 * left ^ 2 ≤ (addends - offset) ^ 2)

def rspScoreAccepted (C₀ K d tests wins : ℕ) : Bool :=
  rspScoreDecisionOfCounts (rspCalibrationNumerator C₀ K d) (rspAttemptCount C₀ K d) d tests wins

theorem rspScoreAccepted_iff (C₀ K d tests wins : ℕ)
    (hPositive : 0 < rspCalibrationNumerator C₀ K d) :
    rspScoreAccepted C₀ K d tests wins = true ↔
      ((22 + Real.sqrt 2) / 24) * (tests : ℝ) - wins ≤
        rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d := by
  let P := rspCalibrationNumerator C₀ K d
  let N := rspAttemptCount C₀ K d
  let left := 8 * P * tests
  let addends := 192 * P * wins + 24 * d ^ 2 * N
  let offset := 176 * P * tests
  have hP : 0 < (P : ℝ) := by exact_mod_cast hPositive
  have hEquiv : (((22 + Real.sqrt 2) / 24) * (tests : ℝ) - wins ≤
      rspScoreTolerance C₀ K d * rspAttemptCount C₀ K d) ↔
      (left : ℝ) * Real.sqrt 2 ≤ (addends : ℝ) - offset := by
    change (22 + Real.sqrt 2) / 24 * tests - wins ≤ ((d : ℝ)^2 / (8 * P)) * N ↔ _
    have he : ((d : ℝ)^2 / (8 * P)) * N = (d : ℝ)^2 * N / (8 * P) := by ring
    rw [he, le_div_iff₀ (by positivity)]
    dsimp only [left, addends, offset]
    push_cast
    constructor <;> intro h <;> nlinarith only [h]
  rw [hEquiv]
  change decide (offset ≤ addends ∧ 2 * left ^ 2 ≤ (addends - offset) ^ 2) = true ↔ _
  rw [decide_eq_true_eq]
  have hLeft : 0 ≤ (left : ℝ) * Real.sqrt 2 := by positivity
  have hLeftSquare : ((left : ℝ) * Real.sqrt 2) ^ 2 = 2 * (left : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  constructor
  · rintro ⟨hOrder, hSquare⟩
    have hReal : (offset : ℝ) ≤ addends := by exact_mod_cast hOrder
    have hPow : 2 * (left : ℝ)^2 ≤ ((addends : ℝ) - offset)^2 := by
      rw [← Nat.cast_sub hOrder]
      exact_mod_cast hSquare
    apply (pow_le_pow_iff_left₀ hLeft (sub_nonneg.mpr hReal) (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [hLeftSquare]
  · intro h
    have hReal : (offset : ℝ) ≤ addends := sub_nonneg.mp (hLeft.trans h)
    have hOrder : offset ≤ addends := by exact_mod_cast hReal
    have hPow := pow_le_pow_left₀ hLeft h 2
    rw [hLeftSquare, ← Nat.cast_sub hOrder] at hPow
    exact ⟨hOrder, by exact_mod_cast hPow⟩

end QSampVerif

end


