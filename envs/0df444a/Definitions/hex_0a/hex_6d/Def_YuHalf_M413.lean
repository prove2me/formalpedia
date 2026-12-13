-- Prove2me | Definitions.hex_0a.hex_6d.Def_YuHalf_M413
-- name    : YuHalf_M413
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T07:19:23.413846+00:00
-- url     : https://prove2.me/theorems/0a6d3a88-e749-568c-8e44-ccd422f37e2e

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_0f.hex_d9.Def_YuHalf_M412
import Definitions.hex_5b.hex_9f.Def_YuHalf_M405
import Definitions.hex_28.hex_9e.Def_YuHalf_M400
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B1 arithmetic core: real semantics of the balls (soundness)

Semantics of the fixed-point balls of `QStab/Cert/Pair/Ball.lean` (design `tasks/L3_CB1_DESIGN.md`; AI-assisted design audit,
§4): `B.mid a = (M - 2^128)/2^64`, `B.rad a = R/2^64`, the conditional membership
`Bmem a x :↔ (a.ok = true → |x - mid| ≤ rad)` (exported), and the raw membership `Bin a x :↔ |x - mid| ≤ rad`
(the flag is not inspected) used for the raw operations of the jets.

* Raw soundness, for EVERY input ball (saturation residuals are part of the radii): `Bin_addR`, `Bin_negR`,
  `Bin_mulR`, `Bin_dot2`; under the validity conditions: `Bin_invR` (`B.invV`, symmetric enclosure
  `m/(m²-r²) ± r/(m²-r²)`, `inv_err`), `Bin_sqrtR` (`B.sqrtV`, a-posteriori Newton error `sqrtE`, `sqrt_err`);
  `ne_zero_of_invV`, `pos_of_sqrtV`; constants `Bmem_ofRat` (`n/d`, also for `d = 0`).
* Exports: `ballArith_rel : ArithRel realArith ballArith (fun x b => Bmem b x)`, `B.pos_sound`, `B.sup_sound`.

All lemmas are stated with numerical premises; no tactic ever unfolds the Newton iteration `B.newton` or the
quotients on symbolic arguments (they are generalized first). This file contains no `sorry`.
-/

/-! (scratch, W5) BallSound for W1's variant-N balls: semantics, raw soundness lemmas, `ballArith_rel`. -/

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Semantics -/

/-- Midpoint `m = (M - 2^128) / 2^64`. -/
noncomputable def B.mid (a : B) : ℝ := ((a.M : ℝ) - 2 ^ 128) / 2 ^ 64

/-- Radius `r = R / 2^64`. -/
noncomputable def B.rad (a : B) : ℝ := (a.R : ℝ) / 2 ^ 64

/-- Conditional membership (`ok = false` means no information). -/
def Bmem (a : B) (x : ℝ) : Prop := a.ok = true → |x - a.mid| ≤ a.rad

/-- Raw membership (the flag is not inspected). -/
def Bin (a : B) (x : ℝ) : Prop := |x - a.mid| ≤ a.rad

/-! ## Arithmetic helpers -/

theorem band_eq_true' {x y : Bool} : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem natsub_cast (p q : ℕ) : ((p - q : ℕ) : ℝ) = (p : ℝ) - q + ((q - p : ℕ) : ℝ) := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem cO_cast : ((B.cO : ℕ) : ℝ) = 2 ^ 128 := by unfold B.cO; norm_num

theorem cO2_cast : ((B.cO2 : ℕ) : ℝ) = 2 * 2 ^ 128 := by unfold B.cO2; norm_num

theorem cC_cast : ((B.cC : ℕ) : ℝ) = 2 ^ 128 * 2 ^ 128 + 2 ^ 128 * 2 ^ 64 := by
  unfold B.cC; norm_num

theorem cC2_cast : ((B.cC2 : ℕ) : ℝ) = 2 * (2 ^ 128 * 2 ^ 128) + 2 ^ 128 * 2 ^ 64 := by
  unfold B.cC2; norm_num

theorem shl_cast (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [show Nat.shiftLeft x n = x * 2 ^ n from Nat.shiftLeft_eq x n]
  push_cast; ring

/-- Floor bounds for `x >>> n`. -/
theorem shr_bounds (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧ (x : ℝ) < ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [show Nat.shiftRight x n = x / 2 ^ n from Nat.shiftRight_eq_div_pow x n]
  have h1 := Nat.div_mul_le_self x (2 ^ n)
  have h2 := Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (by positivity)
  constructor
  · have : (((x / 2 ^ n) * 2 ^ n : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    push_cast at this; exact this
  · have : (x : ℝ) < (((x / 2 ^ n) * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

/-- Floor bounds for `x / d`, `d > 0`. -/
theorem div_bounds (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) < ((x / d : ℕ) + 1) * d := by
  have h1 := Nat.div_mul_le_self x d
  have h2 := Nat.lt_div_mul_add (a := x) (b := d) hd
  constructor
  · exact_mod_cast h1
  · have : (x : ℝ) < (((x / d) * d + d : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

theorem am_cast (a : B) : (B.am a : ℝ) = |(a.M : ℝ) - 2 ^ 128| := by
  unfold B.am
  change ((a.M - B.cO + (B.cO - a.M) : ℕ) : ℝ) = _
  rcases le_total a.M B.cO with h | h
  · have h' : (a.M : ℝ) ≤ 2 ^ 128 := by rw [← cO_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonpos (by linarith), cO_cast]
    push_cast; ring
  · have h' : (2 : ℝ) ^ 128 ≤ a.M := by rw [← cO_cast]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_add, Nat.cast_sub h, abs_of_nonneg (by linarith), cO_cast]
    push_cast; ring

/-- Scaled form of the raw membership: `|x·2^64 - (M - 2^128)| ≤ R`. -/
theorem Bin_iff (a : B) (x : ℝ) :
    Bin a x ↔ |x * 2 ^ 64 - ((a.M : ℝ) - 2 ^ 128)| ≤ (a.R : ℝ) := by
  unfold Bin B.mid B.rad
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have e : x * 2 ^ 64 - ((a.M : ℝ) - 2 ^ 128) = (x - ((a.M : ℝ) - 2 ^ 128) / 2 ^ 64) * 2 ^ 64 := by
    field_simp
  rw [e, abs_mul, abs_of_pos hS, le_div_iff₀ hS]

/-- `|xy - ab| ≤ |a| s + (|b| + s) r` for `|x - a| ≤ r`, `|y - b| ≤ s`. -/
theorem mul_err {x y a b r s : ℝ} (hx : |x - a| ≤ r) (hy : |y - b| ≤ s) :
    |x * y - a * b| ≤ |a| * s + (|b| + s) * r := by
  have hy' : |y| ≤ |b| + s := by
    have := abs_sub_abs_le_abs_sub y b
    linarith
  have e : x * y - a * b = a * (y - b) + (x - a) * y := by ring
  rw [e]
  calc |a * (y - b) + (x - a) * y| ≤ |a * (y - b)| + |(x - a) * y| := abs_add_le _ _
    _ = |a| * |y - b| + |x - a| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * s + r * (|b| + s) := by
        gcongr
        exact (abs_nonneg _).trans hx
    _ = |a| * s + (|b| + s) * r := by ring

/-! ## Raw soundness: sum, negation -/

theorem Bin_addR {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.addR a b k) (x + y) := by
  rw [Bin_iff] at *
  change |(x + y) * 2 ^ 64 - (((a.M + b.M - B.cO : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((a.R + b.R + (B.cO - (a.M + b.M)) : ℕ) : ℝ)
  rw [natsub_cast, cO_cast]
  push_cast
  have hr : (0 : ℝ) ≤ ((B.cO - (a.M + b.M) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem Bin_negR {a : B} {x : ℝ} (k : Bool) (ha : Bin a x) : Bin (B.negR a k) (-x) := by
  rw [Bin_iff] at *
  change |(-x) * 2 ^ 64 - (((B.cO2 - a.M : ℕ) : ℝ) - 2 ^ 128)| ≤ ((a.R + (a.M - B.cO2) : ℕ) : ℝ)
  rw [natsub_cast, cO2_cast]
  push_cast
  have hr : (0 : ℝ) ≤ ((a.M - B.cO2 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2]

/-! ## Raw soundness: product and fused dot product -/

theorem Bin_mulR {a b : B} {x y : ℝ} (k : Bool) (ha : Bin a x) (hb : Bin b y) :
    Bin (B.mulR a b k) (x * y) := by
  rw [Bin_iff] at *
  have hm := mul_err ha hb
  rw [← am_cast, ← am_cast] at hm
  -- abstract the integer data
  change |x * y * 2 ^ 64 - (((Nat.shiftRight (a.M * b.M + B.cC - Nat.shiftLeft (a.M + b.M) 128) 64 : ℕ) :
      ℝ) - 2 ^ 128)| ≤ (((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 64 + 3 +
        Nat.shiftRight (Nat.shiftLeft (a.M + b.M) 128 - (a.M * b.M + B.cC)) 64 : ℕ) : ℝ))
  have hQ := shl_cast (a.M + b.M) 128
  push_cast at hQ
  generalize hPd : a.M * b.M + B.cC = P at *
  generalize hQd : Nat.shiftLeft (a.M + b.M) 128 = Q at *
  have hP : (P : ℝ) = (a.M : ℝ) * b.M + (2 ^ 128 * 2 ^ 128 + 2 ^ 128 * 2 ^ 64) := by
    rw [← hPd]; push_cast; rw [cC_cast]
  generalize hTd : B.am a * b.R + (B.am b + b.R) * a.R = T at *
  have hT : (T : ℝ) = (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by rw [← hTd]; push_cast; ring
  obtain ⟨f1, f2⟩ := shr_bounds (P - Q) 64
  obtain ⟨f3, f4⟩ := shr_bounds (Q - P) 64
  obtain ⟨f5, f6⟩ := shr_bounds T 64
  have hPQ := natsub_cast P Q
  generalize Nat.shiftRight (P - Q) 64 = M' at *
  generalize Nat.shiftRight (Q - P) 64 = V' at *
  generalize Nat.shiftRight T 64 = T' at *
  push_cast
  -- the exact product of the midpoints
  set A := (a.M : ℝ) - 2 ^ 128
  set Bb := (b.M : ℝ) - 2 ^ 128
  have hAB : A * Bb = (P : ℝ) - Q - 2 ^ 128 * 2 ^ 64 := by
    rw [hP, hQ]; simp only [A, Bb]; ring
  have key : x * y * 2 ^ 64 = (x * 2 ^ 64) * (y * 2 ^ 64) / 2 ^ 64 := by field_simp
  rw [key]
  have hm' : |(x * 2 ^ 64) * (y * 2 ^ 64) - A * Bb| ≤ (T : ℝ) := by rw [hT]; exact hm
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

end QStab.Cert.Pair


namespace QStab.Cert.Pair

open QStab.Sec9

theorem Bin_dot2 {x1 y1 x2 y2 : B} {a b c d : ℝ} (k : Bool) (h1 : Bin x1 a) (h2 : Bin y1 b)
    (h3 : Bin x2 c) (h4 : Bin y2 d) : Bin (B.dot2 x1 y1 x2 y2 k) (a * b + c * d) := by
  rw [Bin_iff] at *
  have hm1 := mul_err h1 h2
  have hm2 := mul_err h3 h4
  rw [← am_cast, ← am_cast] at hm1 hm2
  change |(a * b + c * d) * 2 ^ 64 - (((Nat.shiftRight (x1.M * y1.M + x2.M * y2.M + B.cC2 -
      Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128) 64 : ℕ) : ℝ) - 2 ^ 128)| ≤
    (((Nat.shiftRight (B.am x1 * y1.R + (B.am y1 + y1.R) * x1.R + (B.am x2 * y2.R + (B.am y2 + y2.R) * x2.R))
      64 + 3 + Nat.shiftRight (Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128 -
        (x1.M * y1.M + x2.M * y2.M + B.cC2)) 64 : ℕ) : ℝ))
  have hQ := shl_cast (x1.M + y1.M + (x2.M + y2.M)) 128
  push_cast at hQ
  generalize hPd : x1.M * y1.M + x2.M * y2.M + B.cC2 = P at *
  generalize hQd : Nat.shiftLeft (x1.M + y1.M + (x2.M + y2.M)) 128 = Q at *
  have hP : (P : ℝ) = (x1.M : ℝ) * y1.M + (x2.M : ℝ) * y2.M +
      (2 * (2 ^ 128 * 2 ^ 128) + 2 ^ 128 * 2 ^ 64) := by
    rw [← hPd]; push_cast; rw [cC2_cast]
  generalize hTd : B.am x1 * y1.R + (B.am y1 + y1.R) * x1.R + (B.am x2 * y2.R + (B.am y2 + y2.R) * x2.R) = T
    at *
  have hT : (T : ℝ) = ((B.am x1 : ℝ) * y1.R + ((B.am y1 : ℝ) + y1.R) * x1.R) +
      ((B.am x2 : ℝ) * y2.R + ((B.am y2 : ℝ) + y2.R) * x2.R) := by
    rw [← hTd]; push_cast; ring
  obtain ⟨f1, f2⟩ := shr_bounds (P - Q) 64
  obtain ⟨f3, f4⟩ := shr_bounds (Q - P) 64
  obtain ⟨f5, f6⟩ := shr_bounds T 64
  have hPQ := natsub_cast P Q
  generalize Nat.shiftRight (P - Q) 64 = M' at *
  generalize Nat.shiftRight (Q - P) 64 = V' at *
  generalize Nat.shiftRight T 64 = T' at *
  push_cast
  set A1 := (x1.M : ℝ) - 2 ^ 128
  set B1 := (y1.M : ℝ) - 2 ^ 128
  set A2 := (x2.M : ℝ) - 2 ^ 128
  set B2 := (y2.M : ℝ) - 2 ^ 128
  have hAB : A1 * B1 + A2 * B2 = (P : ℝ) - Q - 2 ^ 128 * 2 ^ 64 := by
    rw [hP, hQ]; simp only [A1, B1, A2, B2]; ring
  have key : (a * b + c * d) * 2 ^ 64 =
      ((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) / 2 ^ 64 := by field_simp
  rw [key]
  have hm' : |((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) - (A1 * B1 + A2 * B2)| ≤ (T : ℝ) := by
    rw [hT]
    calc |((a * 2 ^ 64) * (b * 2 ^ 64) + (c * 2 ^ 64) * (d * 2 ^ 64)) - (A1 * B1 + A2 * B2)|
        = |((a * 2 ^ 64) * (b * 2 ^ 64) - A1 * B1) + ((c * 2 ^ 64) * (d * 2 ^ 64) - A2 * B2)| := by
          ring_nf
      _ ≤ |(a * 2 ^ 64) * (b * 2 ^ 64) - A1 * B1| + |(c * 2 ^ 64) * (d * 2 ^ 64) - A2 * B2| :=
          abs_add_le _ _
      _ ≤ _ := add_le_add hm1 hm2
  rw [abs_le] at hm' ⊢
  have hV : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hV' : (0 : ℝ) ≤ (V' : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hm'.1, hm'.2]

/-! ## Inverse -/

/-- Symmetric enclosure of the inverse: `|1/X - A/(A² - R²)| ≤ R/(A² - R²)` for `|X - A| ≤ R < |A|`. -/
theorem inv_err {X A R : ℝ} (hx : |X - A| ≤ R) (hR : 0 ≤ R) (hRA : R < |A|) :
    |X⁻¹ - A / (A ^ 2 - R ^ 2)| ≤ R / (A ^ 2 - R ^ 2) := by
  have hA2 : R ^ 2 < A ^ 2 := by
    rw [← sq_abs A]
    exact pow_lt_pow_left₀ hRA hR (by norm_num)
  have hD : 0 < A ^ 2 - R ^ 2 := by linarith
  have hXpos : 0 < |X| := by
    have := abs_sub_abs_le_abs_sub A X
    rw [abs_sub_comm] at this
    linarith
  have hX : X ≠ 0 := abs_pos.mp hXpos
  have key : |A ^ 2 - R ^ 2 - A * X| ≤ R * |X| := by
    have he : (X - A) ^ 2 ≤ R ^ 2 := by
      have h := abs_le.mp hx
      nlinarith [h.1, h.2]
    have hsq : (A ^ 2 - R ^ 2 - A * X) ^ 2 ≤ (R * |X|) ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [he, hA2, sq_nonneg (X - A), mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hA2.le)]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have e : X⁻¹ - A / (A ^ 2 - R ^ 2) = (A ^ 2 - R ^ 2 - A * X) / (X * (A ^ 2 - R ^ 2)) := by
    field_simp
  rw [e, abs_div, abs_mul, abs_of_pos hD, div_le_div_iff₀ (by positivity) hD]
  calc |A ^ 2 - R ^ 2 - A * X| * (A ^ 2 - R ^ 2) ≤ R * |X| * (A ^ 2 - R ^ 2) :=
        mul_le_mul_of_nonneg_right key hD.le
    _ = R * (|X| * (A ^ 2 - R ^ 2)) := by ring

theorem ne_zero_of_invV {a : B} {x : ℝ} (hv : B.invV a = true) (ha : Bin a x) : x ≠ 0 := by
  rw [Bin_iff] at ha
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 128| := by rw [← am_cast]; exact_mod_cast hlt
  intro hx
  rw [hx, zero_mul, zero_sub, abs_neg] at ha
  linarith

theorem Bin_invR {a : B} {x : ℝ} (k : Bool) (hv : B.invV a = true) (ha : Bin a x) :
    Bin (B.invR a k) x⁻¹ := by
  have hne := ne_zero_of_invV hv ha
  rw [Bin_iff] at *
  have hlt : a.R < B.am a := Eq.mp Nat.blt_eq hv
  have hlt' : (a.R : ℝ) < |(a.M : ℝ) - 2 ^ 128| := by rw [← am_cast]; exact_mod_cast hlt
  have hRR : a.R * a.R ≤ B.am a * B.am a := Nat.mul_le_mul hlt.le hlt.le
  have hDcast : ((B.invD a : ℕ) : ℝ) = ((a.M : ℝ) - 2 ^ 128) ^ 2 - (a.R : ℝ) ^ 2 := by
    change ((B.am a * B.am a - a.R * a.R : ℕ) : ℝ) = _
    rw [Nat.cast_sub hRR]
    push_cast
    rw [am_cast]
    have : |(a.M : ℝ) - 2 ^ 128| * |(a.M : ℝ) - 2 ^ 128| = ((a.M : ℝ) - 2 ^ 128) ^ 2 := by
      rw [← sq, sq_abs]
    rw [this]; ring
  have hDpos : 0 < B.invD a := by
    change 0 < B.am a * B.am a - a.R * a.R
    have : a.R * a.R < B.am a * B.am a := Nat.mul_self_lt_mul_self hlt
    omega
  have hpn : ((a.M - B.cO : ℕ) : ℝ) - ((B.cO - a.M : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by
    rw [natsub_cast a.M B.cO, cO_cast]; ring
  change |x⁻¹ * 2 ^ 64 - (((B.cO + Nat.shiftLeft (a.M - B.cO) 128 / B.invD a -
      Nat.shiftLeft (B.cO - a.M) 128 / B.invD a : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((Nat.shiftLeft a.R 128 / B.invD a + 3 +
      (Nat.shiftLeft (B.cO - a.M) 128 / B.invD a - (B.cO + Nat.shiftLeft (a.M - B.cO) 128 / B.invD a)) :
        ℕ) : ℝ)
  generalize hDd : B.invD a = D at *
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  obtain ⟨q1, q2⟩ := div_bounds (Nat.shiftLeft (a.M - B.cO) 128) D hDpos
  obtain ⟨q3, q4⟩ := div_bounds (Nat.shiftLeft (B.cO - a.M) 128) D hDpos
  obtain ⟨q5, q6⟩ := div_bounds (Nat.shiftLeft a.R 128) D hDpos
  rw [shl_cast] at q1 q2 q3 q4 q5 q6
  have hres := natsub_cast (B.cO + Nat.shiftLeft (a.M - B.cO) 128 / D) (Nat.shiftLeft (B.cO - a.M) 128 / D)
  generalize Nat.shiftLeft (a.M - B.cO) 128 / D = pq at *
  generalize Nat.shiftLeft (B.cO - a.M) 128 / D = nq at *
  generalize Nat.shiftLeft a.R 128 / D = rq at *
  generalize hp : a.M - B.cO = pn at *
  generalize hn : B.cO - a.M = nn at *
  rw [hres]
  push_cast
  rw [cO_cast]
  -- real variables
  set A := (a.M : ℝ) - 2 ^ 128
  set X := x * 2 ^ 64
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hinv := inv_err ha hR0 hlt'
  rw [← hDcast] at hinv
  -- scale by `O = 2^128`
  have hxinv : x⁻¹ * 2 ^ 64 = 2 ^ 128 * X⁻¹ := by
    simp only [X]; field_simp
  rw [hxinv]
  have hO : (0 : ℝ) < 2 ^ 128 := by positivity
  have hinvO : |2 ^ 128 * X⁻¹ - A * 2 ^ 128 / D| ≤ (a.R : ℝ) * 2 ^ 128 / D := by
    have e1 : 2 ^ 128 * X⁻¹ - A * 2 ^ 128 / D = 2 ^ 128 * (X⁻¹ - A / D) := by ring
    rw [e1, abs_mul, abs_of_pos hO]
    calc 2 ^ 128 * |X⁻¹ - A / D| ≤ 2 ^ 128 * ((a.R : ℝ) / D) :=
          mul_le_mul_of_nonneg_left hinv hO.le
      _ = (a.R : ℝ) * 2 ^ 128 / D := by ring
  -- quotient bounds in divided form
  have hq1 : (pq : ℝ) ≤ (pn : ℝ) * 2 ^ 128 / D := by rw [le_div_iff₀ hDr]; exact q1
  have hq2 : (pn : ℝ) * 2 ^ 128 / D < pq + 1 := by rw [div_lt_iff₀ hDr]; exact q2
  have hq3 : (nq : ℝ) ≤ (nn : ℝ) * 2 ^ 128 / D := by rw [le_div_iff₀ hDr]; exact q3
  have hq4 : (nn : ℝ) * 2 ^ 128 / D < nq + 1 := by rw [div_lt_iff₀ hDr]; exact q4
  have hq6 : (a.R : ℝ) * 2 ^ 128 / D < rq + 1 := by rw [div_lt_iff₀ hDr]; exact q6
  have hc : A * 2 ^ 128 / D = (pn : ℝ) * 2 ^ 128 / D - (nn : ℝ) * 2 ^ 128 / D := by
    rw [← hpn]; ring
  rw [hc] at hinvO
  rw [abs_le] at hinvO ⊢
  have hres0 : (0 : ℝ) ≤ ((nq - (B.cO + pq) : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith [hinvO.1, hinvO.2]

/-! ## Square root -/

/-- `|√(XS) - √(pS)| (2p - R) ≤ R √(pS)` for `|X - p| ≤ R < p`, `S > 0`. -/
theorem sqrt_err {X p R S : ℝ} (hx : |X - p| ≤ R) (hR : 0 ≤ R) (hRp : R < p) (hS : 0 < S) :
    |Real.sqrt (X * S) - Real.sqrt (p * S)| * (2 * p - R) ≤ R * Real.sqrt (p * S) := by
  have hX : p - R ≤ X := by linarith [(abs_le.mp hx).1]
  have hXpos : 0 < X := by linarith
  have hppos : 0 < p := by linarith
  set u := Real.sqrt (X * S)
  set w := Real.sqrt (p * S)
  have hu2 : u ^ 2 = X * S := Real.sq_sqrt (by positivity)
  have hw2 : w ^ 2 = p * S := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have huw : (p - R) * S ≤ u * w := by
    have h1 : ((p - R) * S) ^ 2 ≤ (u * w) ^ 2 := by
      rw [mul_pow, mul_pow u w, hu2, hw2]
      have h2 : (p - R) ^ 2 ≤ X * p := by nlinarith
      nlinarith [sq_nonneg S]
    exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h1 (by positivity))
  have hdiff : |u - w| * (u + w) ≤ S * R := by
    have e : |u - w| * (u + w) = |u ^ 2 - w ^ 2| := by
      rw [show u ^ 2 - w ^ 2 = (u - w) * (u + w) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ u + w)]
    rw [e, hu2, hw2, show X * S - p * S = (X - p) * S by ring, abs_mul, abs_of_pos hS]
    nlinarith [hx]
  have hsum : (2 * p - R) * S ≤ (u + w) * w := by nlinarith [huw, hw2]
  have h1 : |u - w| * ((2 * p - R) * S) ≤ |u - w| * ((u + w) * w) :=
    mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have h2 : |u - w| * ((u + w) * w) ≤ S * R * w := by
    calc |u - w| * ((u + w) * w) = (|u - w| * (u + w)) * w := by ring
      _ ≤ (S * R) * w := mul_le_mul_of_nonneg_right hdiff hw0
  have h3 : |u - w| * (2 * p - R) * S ≤ R * w * S := by nlinarith
  exact le_of_mul_le_mul_right h3 hS

theorem pos_of_sqrtV {a : B} {x : ℝ} (hv : B.sqrtV a = true) (ha : Bin a x) : 0 < x := by
  rw [Bin_iff] at ha
  have hv1 := (band_eq_true'.mp hv).1
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by rw [Nat.cast_sub hMO, cO_cast]
  have hlt' : (a.R : ℝ) < (a.M : ℝ) - 2 ^ 128 := by rw [← hp]; exact_mod_cast hlt
  have h := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have : 0 < x * 2 ^ 64 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

theorem Bin_sqrtR {a : B} {x : ℝ} (k : Bool) (hv : B.sqrtV a = true) (ha : Bin a x) :
    Bin (B.sqrtR a k) (Real.sqrt x) := by
  have hxpos := pos_of_sqrtV hv ha
  rw [Bin_iff] at *
  obtain ⟨hv1, hv2⟩ := band_eq_true'.mp hv
  have hlt : a.R < a.M - B.cO := Eq.mp Nat.blt_eq hv1
  have hs : 0 < B.newton (B.sqrtN a) := Eq.mp Nat.blt_eq hv2
  have hMO : B.cO ≤ a.M := by omega
  have hp : ((a.M - B.cO : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 128 := by rw [Nat.cast_sub hMO, cO_cast]
  change |Real.sqrt x * 2 ^ 64 - (((B.cO + B.newton (B.sqrtN a) : ℕ) : ℝ) - 2 ^ 128)| ≤
    ((a.R * (B.newton (B.sqrtN a) + B.sqrtE (B.newton (B.sqrtN a)) (B.sqrtN a)) /
      (a.M - B.cO + (a.M - B.cO) - a.R) + 1 + B.sqrtE (B.newton (B.sqrtN a)) (B.sqrtN a) : ℕ) : ℝ)
  have hN : ((B.sqrtN a : ℕ) : ℝ) = ((a.M - B.cO : ℕ) : ℝ) * 2 ^ 64 := shl_cast _ _
  generalize B.newton (B.sqrtN a) = s at *
  generalize B.sqrtN a = N at *
  generalize hpd : a.M - B.cO = p at *
  -- the Newton error `e`
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hE : |(s : ℝ) ^ 2 - N| / s < (B.sqrtE s N : ℝ) := by
    change |(s : ℝ) ^ 2 - N| / s < ((((s * s - N) + (N - s * s)) / s + 1 : ℕ) : ℝ)
    have hsum : (((s * s - N) + (N - s * s) : ℕ) : ℝ) = |(s : ℝ) ^ 2 - N| := by
      rcases le_total (s * s) N with h | h
      · have h' : ((s : ℝ)) ^ 2 ≤ N := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
        push_cast; ring
      · have h' : (N : ℝ) ≤ (s : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
        push_cast; ring
    obtain ⟨_, d2⟩ := div_bounds ((s * s - N) + (N - s * s)) s hs
    rw [hsum] at d2
    push_cast
    rw [div_lt_iff₀ hsr]
    linarith
  generalize B.sqrtE s N = e at *
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  -- `|√N - s| < e`
  have hNs : |Real.sqrt N - s| < e := by
    have hw0 := Real.sqrt_nonneg (N : ℝ)
    have hw2 := Real.sq_sqrt hN0
    have h1 : |Real.sqrt N - s| * (Real.sqrt N + s) = |(s : ℝ) ^ 2 - N| := by
      have hid : (s : ℝ) ^ 2 - N = -((Real.sqrt N - s) * (Real.sqrt N + s)) := by
        linear_combination hw2
      rw [hid, abs_neg, abs_mul, abs_of_pos (add_pos_of_nonneg_of_pos hw0 hsr)]
    have h2 : |Real.sqrt N - s| * s ≤ |Real.sqrt N - s| * (Real.sqrt N + s) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h3 : |Real.sqrt N - s| ≤ |(s : ℝ) ^ 2 - N| / s := by
      rw [le_div_iff₀ hsr]; linarith
    linarith
  -- the main bound
  have hpR : (a.R : ℝ) < p := by exact_mod_cast hlt
  have hR0 : (0 : ℝ) ≤ a.R := Nat.cast_nonneg _
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have hxS : Real.sqrt x * 2 ^ 64 = Real.sqrt (x * 2 ^ 64 * 2 ^ 64) := by
    rw [mul_assoc, Real.sqrt_mul hxpos.le, Real.sqrt_mul_self hS.le]
  rw [← hp] at ha
  have herr := sqrt_err ha hR0 hpR hS
  rw [← hN] at herr
  rw [hxS]
  have hden : (0 : ℝ) < 2 * p - a.R := by linarith
  have hdnat : 0 < p + p - a.R := by omega
  have hdcast : ((p + p - a.R : ℕ) : ℝ) = 2 * p - a.R := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨_, d2⟩ := div_bounds (a.R * (s + e)) (p + p - a.R) hdnat
  rw [hdcast] at d2
  push_cast at d2 ⊢
  rw [cO_cast]
  -- `|√(XS) - √N| ≤ R √N / (2p - R) ≤ R (s + e) / (2p - R)`
  have hw : Real.sqrt N ≤ s + e := by linarith [(abs_lt.mp hNs).2]
  have hmain : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| * (2 * p - a.R) ≤ a.R * (s + e) :=
    le_trans herr (mul_le_mul_of_nonneg_left hw hR0)
  have hq : a.R * (s + e) < ((a.R * (s + e) / (p + p - a.R) : ℕ) + 1 : ℝ) * (2 * p - a.R) := by
    exact d2
  generalize ((a.R * (s + e) / (p + p - a.R) : ℕ) : ℝ) = Q at hq ⊢
  have hmain' : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| < Q + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt hmain hq) hden.le
  have htri : |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - ((2 ^ 128 + s) - 2 ^ 128)| ≤
      |Real.sqrt (x * 2 ^ 64 * 2 ^ 64) - Real.sqrt N| + |Real.sqrt N - s| := by
    rw [show (2 : ℝ) ^ 128 + s - 2 ^ 128 = s by ring]
    exact abs_sub_le _ _ _
  linarith

/-! ## Constants -/

/-- Floor/remainder facts for `x = q d + r`, `r < d`: `|x/d - q| = r/d ≤ R` where `R` is the inexactness ulp. -/
theorem frac_le_bsel {x d q r : ℕ} (hd : 0 < d) (hdm : d * q + r = x) (hr : r < d) :
    |(x : ℝ) / d - q| ≤ ((bsel (Nat.beq r 0) 0 1 : ℕ) : ℝ) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm' : (d : ℝ) * q + r = x := by exact_mod_cast hdm
  have hr' : (r : ℝ) < d := by exact_mod_cast hr
  have e : (x : ℝ) / d - q = (r : ℝ) / d := by
    rw [← hdm']; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  cases hb : Nat.beq r 0
  · rw [show bsel false (0 : ℕ) 1 = 1 from rfl, div_le_iff₀ hdr]; push_cast; linarith
  · have h0 : r = 0 := Nat.eq_of_beq_eq_true hb
    rw [h0]; simp

/-- A ball with midpoint `0` contains `0`. -/
theorem Bin_of_M_eq {a : B} (hM : a.M = B.cO) : Bin a 0 := by
  unfold Bin B.mid B.rad
  rw [hM, cO_cast]
  simp only [sub_self, zero_div, abs_zero]
  positivity

theorem Bin_ofRat_nat (k d : ℕ) : Bin (B.ofRat (Int.ofNat k) d) ((k : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft k 64) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.ofNat k) 0).M = B.cO := by
      show Nat.add B.cO (Nat.div (Nat.shiftLeft k 64) 0) = B.cO
      rw [h0]; rfl
    have hv : (k : ℝ) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq hM
  rw [Bin_iff]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft k 64 : ℕ) : ℝ) = (k : ℝ) * 2 ^ 64 := shl_cast k 64
  rcases Nat.eq_zero_or_pos d with _ | _
  · omega
  · have hdm : d * Nat.div (Nat.shiftLeft k 64) d + Nat.mod (Nat.shiftLeft k 64) d =
        Nat.shiftLeft k 64 := Nat.div_add_mod _ _
    have hmod : Nat.mod (Nat.shiftLeft k 64) d < d := Nat.mod_lt _ hd
    generalize Nat.div (Nat.shiftLeft k 64) d = q at *
    generalize Nat.mod (Nat.shiftLeft k 64) d = r at *
    generalize Nat.shiftLeft k 64 = x at *
    have h := frac_le_bsel hd hdm hmod
    simp only [Nat.add_eq]
    push_cast
    rw [cO_cast]
    have e : (k : ℝ) / d * 2 ^ 64 - (2 ^ 128 + (q : ℝ) - 2 ^ 128) = (x : ℝ) / d - q := by
      rw [hk]; ring
    rw [e]; exact h

theorem Bin_ofRat_neg (k d : ℕ) : Bin (B.ofRat (Int.negSucc k) d) (-((k : ℝ) + 1) / d) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : Nat.div (Nat.shiftLeft (Nat.add k 1) 64) 0 = 0 := Nat.div_zero _
    have hM : (B.ofRat (Int.negSucc k) 0).M = B.cO := by
      show Nat.sub B.cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 64) 0) = B.cO
      rw [h0]; rfl
    have hv : -((k : ℝ) + 1) / ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero, div_zero]
    rw [hv]; exact Bin_of_M_eq hM
  rw [Bin_iff]
  simp only [B.ofRat]
  have hk : ((Nat.shiftLeft (Nat.add k 1) 64 : ℕ) : ℝ) = ((k : ℝ) + 1) * 2 ^ 64 := by
    rw [shl_cast]; push_cast; ring
  rcases Nat.eq_zero_or_pos d with _ | _
  · omega
  · have hdm : d * Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d + Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d =
        Nat.shiftLeft (Nat.add k 1) 64 := Nat.div_add_mod _ _
    have hmod : Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d < d := Nat.mod_lt _ hd
    generalize Nat.div (Nat.shiftLeft (Nat.add k 1) 64) d = q at *
    generalize Nat.mod (Nat.shiftLeft (Nat.add k 1) 64) d = r at *
    generalize Nat.shiftLeft (Nat.add k 1) 64 = x at *
    have h := frac_le_bsel hd hdm hmod
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [natsub_cast, cO_cast]
    push_cast
    have hres : (0 : ℝ) ≤ ((q - B.cO : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : -((k : ℝ) + 1) / d * 2 ^ 64 - (2 ^ 128 - q + ((q - B.cO : ℕ) : ℝ) - 2 ^ 128) =
        -((x : ℝ) / d - q) - ((q - B.cO : ℕ) : ℝ) := by
      rw [hk]; ring
    rw [e]
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]

theorem Bmem_ofRat (n : Int) (d : Nat) : Bmem (B.ofRat n d) ((n : ℝ) / (d : ℝ)) := by
  intro _
  rcases n with k | k
  · have h := Bin_ofRat_nat k d
    have e : ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) := by simp
    rw [e]; exact h
  · have h := Bin_ofRat_neg k d
    have e : ((Int.negSucc k : ℤ) : ℝ) = -((k : ℝ) + 1) := by simp [Int.cast_negSucc]
    rw [e]; exact h

/-! ## Tests -/

theorem B.pos_sound {a : B} {x : ℝ} (h : B.pos a = true) (hx : Bmem a x) : 0 < x := by
  obtain ⟨hok, hlt⟩ := band_eq_true'.mp h
  have ha := hx hok
  change Bin a x at ha
  rw [Bin_iff] at ha
  have hlt' : B.cO + a.R < a.M := Eq.mp Nat.blt_eq hlt
  have hlt'' : (2 : ℝ) ^ 128 + a.R < a.M := by rw [← cO_cast]; exact_mod_cast hlt'
  have h1 := (abs_le.mp ha).1
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  have : 0 < x * 2 ^ 64 := by linarith
  exact (mul_pos_iff_of_pos_right hS).mp this

theorem B.sup_sound {a : B} {x : ℝ} (hok : a.ok = true) (hx : Bmem a x) :
    |x| ≤ (B.sup a : ℝ) / 2 ^ 64 := by
  have ha := hx hok
  change Bin a x at ha
  rw [Bin_iff] at ha
  have hS : (0 : ℝ) < 2 ^ 64 := by positivity
  change |x| ≤ ((B.am a + a.R : ℕ) : ℝ) / 2 ^ 64
  push_cast
  rw [am_cast, le_div_iff₀ hS]
  have h1 : |x * 2 ^ 64| ≤ |(a.M : ℝ) - 2 ^ 128| + (a.R : ℝ) := by
    have := abs_sub_abs_le_abs_sub (x * 2 ^ 64) ((a.M : ℝ) - 2 ^ 128)
    linarith
  rw [abs_mul, abs_of_pos hS] at h1
  exact h1

/-! ## The relation -/

theorem ballArith_rel : ArithRel realArith ballArith (fun x b => Bmem b x) where
  ofRat n d := Bmem_ofRat n d
  add := @fun _ _ b b' ha hb hok => by
    have hk : band b.ok b'.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_addR _ (ha h.1) (hb h.2)
  neg := fun ha hok => Bin_negR _ (ha hok)
  mul := @fun _ _ b b' ha hb hok => by
    have hk : band b.ok b'.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_mulR _ (ha h.1) (hb h.2)
  inv := @fun _ b ha hok => by
    have hk : band b.ok (B.invV b) = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_invR _ h.2 (ha h.1)
  sqrt := @fun _ b ha hok => by
    have hk : band b.ok (B.sqrtV b) = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_sqrtR _ h.2 (ha h.1)
  sq := @fun _ b ha hok => by
    have hk : band b.ok b.ok = true := hok
    have h := band_eq_true'.mp hk
    exact Bin_mulR _ (ha h.1) (ha h.2)

end QStab.Cert.Pair
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B1 arithmetic core: first-order jets of balls (computational part)

Core Lean only. A jet `⟨v, d0, d1, d2⟩ : J` encloses, on a box `X` with half-widths `h`, a function `g` and its
partial derivatives with respect to the normalised coordinates: `v ∋ g(p)` and `dₖ ∋ hₖ · ∂ₖ g(p)` for every
point `p` of the box (`QStab.Cert.Pair.JEnc` in `JetSound.lean`), provided `J.ok`.

Validity (approved design, lead 2026-10-10): the derivative balls produced by jet operations are always flagged
`true`, and the flag of the value ball `v` carries the validity of the inputs' value flags and of the inverse /
square-root conditions. `JEnc` carries the invariant "derivative flags are `true`" as a non-gated conjunct, so
`J.ok` of a result (which then equals its `v.ok`) implies `J.ok` of all inputs, which is what the chain rule needs.

Rules: `(fg)' = f'g + fg'` (fused `B.dot2`), `(1/f)' = f' · (-(1/f)²)`, `(√f)' = f' · 1/(√f + √f)`.

Kernel-cost notes (see `scratch/cb1a`): the jet arguments are destructured with `J.casesOn`, so the field
expressions of every jet are built from the fields of its inputs (not from tuple projections); identical values
reached through different tuple entries (e.g. the `w`-independent entries of the two `φ`-tuples of Case 1) are
then structurally equal and computed once by the kernel's whnf cache. Products and sums with the exact zero jet
(the zero entries of `QStab.Sec9.Tup.const`) are detected by one cheap test (`B.isZ0` of the value ball first).
-/

namespace QStab.Cert.Pair

open QStab.Sec9

/-- A first-order jet: value ball `v` and the balls `d0, d1, d2` of the three scaled partial derivatives. -/
structure J where
  /-- value -/
  v : B
  /-- scaled derivative along coordinate 0 -/
  d0 : B
  /-- scaled derivative along coordinate 1 -/
  d1 : B
  /-- scaled derivative along coordinate 2 -/
  d2 : B

namespace J

/-- Validity of a jet: all four flags (`band` = `&&`, see `J.ok_eq_true`). -/
def ok (a : J) : Bool := band a.v.ok (band a.d0.ok (band a.d1.ok a.d2.ok))

/-- Mean-value bound `Σₖ sup |dₖ|` (fixed point, scale `2^64`). -/
def dsum (a : J) : Nat := Nat.add (Nat.add (B.sup a.d0) (B.sup a.d1)) (B.sup a.d2)

/-- The constant jet of `n / d` (zero derivatives). -/
def ofRat (n : Int) (d : Nat) : J := ⟨B.ofRat n d, B.zero, B.zero, B.zero⟩

/-- The three balls are exact zeros. -/
def isC (a0 a1 a2 : B) : Bool := bsel (B.isZ0 a0) (bsel (B.isZ0 a1) (B.isZ0 a2) false) false

/-- General sum (fields of the two jets). -/
def addG (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  ⟨B.addR av bv (band av.ok bv.ok), B.addR a0 b0 true, B.addR a1 b1 true, B.addR a2 b2 true⟩

/-- `a + 0` (the second jet is the exact zero jet). -/
def addKa (av a0 a1 a2 bv : B) : J :=
  ⟨⟨av.M, av.R, band av.ok bv.ok⟩, ⟨a0.M, a0.R, true⟩, ⟨a1.M, a1.R, true⟩, ⟨a2.M, a2.R, true⟩⟩

/-- `0 + b` (the first jet is the exact zero jet). -/
def addKb (av bv b0 b1 b2 : B) : J :=
  ⟨⟨bv.M, bv.R, band av.ok bv.ok⟩, ⟨b0.M, b0.R, true⟩, ⟨b1.M, b1.R, true⟩, ⟨b2.M, b2.R, true⟩⟩

/-- Sum with the zero-jet shortcuts. -/
def addF (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  bsel (B.isZ0 bv) (bsel (isC b0 b1 b2) (addKa av a0 a1 a2 bv) (addG av a0 a1 a2 bv b0 b1 b2))
    (bsel (B.isZ0 av) (bsel (isC a0 a1 a2) (addKb av bv b0 b1 b2) (addG av a0 a1 a2 bv b0 b1 b2))
      (addG av a0 a1 a2 bv b0 b1 b2))

/-- Sum. -/
def add (a b : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  J.casesOn (motive := fun _ => J) b fun bv b0 b1 b2 => addF av a0 a1 a2 bv b0 b1 b2

/-- Negation. -/
def neg (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  ⟨B.negR av av.ok, B.negR a0 true, B.negR a1 true, B.negR a2 true⟩

/-- General product (Leibniz rule, fused derivative products). -/
def mulG (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  ⟨B.mulR av bv (band av.ok bv.ok), B.dot2 a0 bv av b0 true, B.dot2 a1 bv av b1 true,
    B.dot2 a2 bv av b2 true⟩

/-- Product with the exact zero jet. -/
def mulZ (av bv : B) : J := ⟨⟨B.cO, 0, band av.ok bv.ok⟩, B.zero, B.zero, B.zero⟩

/-- Product with the zero-jet shortcuts. -/
def mulF (av a0 a1 a2 bv b0 b1 b2 : B) : J :=
  bsel (B.isZ0 av) (bsel (isC a0 a1 a2) (mulZ av bv) (mulG av a0 a1 a2 bv b0 b1 b2))
    (bsel (B.isZ0 bv) (bsel (isC b0 b1 b2) (mulZ av bv) (mulG av a0 a1 a2 bv b0 b1 b2))
      (mulG av a0 a1 a2 bv b0 b1 b2))

/-- Product. -/
def mul (a b : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  J.casesOn (motive := fun _ => J) b fun bv b0 b1 b2 => mulF av a0 a1 a2 bv b0 b1 b2

/-- Inverse from the fields: value `invR av` (flag `k`), derivatives `aₖ · q` with `q = -(1/f)²`. -/
def invF (av a0 a1 a2 q : B) (k : Bool) : J :=
  ⟨B.invR av k, B.mulR a0 q true, B.mulR a1 q true, B.mulR a2 q true⟩

/-- Inverse: value `1/f`, derivatives `f' · (-(1/f)²)`; valid when `B.invV a.v`. -/
def inv (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  invF av a0 a1 a2 (B.negR (B.mulR (B.invR av true) (B.invR av true) true) true) (band av.ok (B.invV av))

/-- Square root from the fields: value `sqrtR av` (flag `k`), derivatives `aₖ · 1/t` with `t = √f + √f`. -/
def sqrtF (av a0 a1 a2 t : B) (k : Bool) : J :=
  ⟨B.sqrtR av k, B.mulR a0 (B.invR t true) true, B.mulR a1 (B.invR t true) true,
    B.mulR a2 (B.invR t true) true⟩

/-- Square root: value `√f`, derivatives `f' · 1/(√f + √f)`; valid when `B.sqrtV a.v` and the inverse of
`√f + √f` is valid. -/
def sqrt (a : J) : J :=
  J.casesOn (motive := fun _ => J) a fun av a0 a1 a2 =>
  sqrtF av a0 a1 a2 (B.addR (B.sqrtR av true) (B.sqrtR av true) true)
    (band av.ok (band (B.sqrtV av) (B.invV (B.addR (B.sqrtR av true) (B.sqrtR av true) true))))

end J

/-- The jet arithmetic (box pass of the pair certificate). -/
def jetArith : Arith J where
  ofRat := J.ofRat
  add := J.add
  neg := J.neg
  mul := J.mul
  inv := J.inv
  sqrt := J.sqrt
  sq a := J.mul a a

end QStab.Cert.Pair
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B1: leaves and split trees of the pair certificate (core Lean only)

The kernel-checked part of the pair certificate (target `QStab.Sec9.PairBoxCert`, (M) Lemma 9.7 and Remark 9.8,
`refs/check/programs/induction.py`, `verify_pair`, l. 187-238). No Mathlib: the data files
`QStab/Cert/Pair/Data/*.lean` import only this file and are checked by `decide +kernel`.

* `Eval`: a case evaluator, i.e. the pair of expressions `(Z₁, E₁)`, `(Z₂, E₂)` or `(Y₃, E₃)` written once over an
  arbitrary `QStab.Sec9.Arith`; `evB1`/`evB2`/`evB3` are the Stage B evaluators (`QStab.Sec9.pair1/2/3` with the
  exact rational cell parameters `α, Λ, μ` as `ofRat n d`), `evC1`/`evC2`/`evC3` the Stage C evaluators
  (`QStab.Stage3.pair1/2/3` with the splitting `(L, U, V)`).
* `DBox`: a dyadic box, given for each axis `k` by its lower end `lo k` and half-width `h k` in units of
  `2⁻⁶⁴`, i.e. the real box `∏ₖ [lo k, lo k + 2 h k] / 2⁶⁴` with centre `(lo k + h k) / 2⁶⁴`.
* `checkLeaf ev b`: evaluates `ev` at the jet arithmetic `jetArith` on the input jets of `b` (value `[c ± h]`,
  derivative `h` with respect to the normalised coordinate of its own axis, `0` for the others) and, if the value
  test fails, at the ball arithmetic `ballArith` on the exact centre balls; it accepts iff both jets are `J.ok`
  and each of the two expressions passes the value test (`B.pos` of the jet value) or the mean-value test
  (`2^128 + R_c + Σₖ sup |∂ₖ| < M_c` for the centre ball `⟨M_c, R_c, ok⟩`, `ok = true`).
* `PTree`, `checkTree`: a bisection tree (`lf` leaf, `sp a t₀ t₁` bisection of axis `a ∈ {0,1,2}`, `t₀` lower
  half, `t₁` upper half); `checkTree` recomputes every box exactly (the half-width must be even and the axis
  must be `0`, `1` or `2`; invalid data gives `false`) and runs `checkLeaf` at every leaf.
* Cell data: `cqB k` (Stage B cell `k`, (M) Table 2 / `induction.py` `ROWS`, as in `QStab.Sec9.cell k`) and the
  root boxes `rootB12 k`, `rootB3 k` of the three cases ((M) Sec. 9.7.1).

The soundness proofs are in `QStab/Cert/Pair/LeafSound.lean`.
-/

set_option autoImplicit false

namespace QStab.Cert.Pair

open QStab.Sec9

/-! ## Case evaluators -/

/-- A case evaluator: for an arithmetic `A` and the three coordinates of a point of the case box (`(u, v, δ)`
in Cases 1-2, `(l, u, δ)` in Case 3), the pair of expressions which must be positive. -/
abbrev Eval : Type 1 := (α : Type) → Arith α → α → α → α → α × α

/-- Exact rational cell parameters `α = aN/aD`, `Λ = lN/lD`, `μ = mN/mD`. -/
structure CellQ where
  /-- numerator of `α` -/
  aN : Int
  /-- denominator of `α` -/
  aD : Nat
  /-- numerator of `Λ` -/
  lN : Int
  /-- denominator of `Λ` -/
  lD : Nat
  /-- numerator of `μ` -/
  mN : Int
  /-- denominator of `μ` -/
  mD : Nat

/-- Exact rational splitting parameters `(L, U, V)` of Stage C (`QStab.Stage3.NMR`). -/
structure SplitQ where
  /-- numerator of `L` -/
  LN : Int
  /-- denominator of `L` -/
  LD : Nat
  /-- numerator of `U` -/
  UN : Int
  /-- denominator of `U` -/
  UD : Nat
  /-- numerator of `V` -/
  VN : Int
  /-- denominator of `V` -/
  VD : Nat

/-- Stage B, Case 1: `(Z₁, E₁)` at `(u, v, δ)` (`QStab.Sec9.pair1`). -/
def evB1 (q : CellQ) : Eval := fun _ A x y d =>
  pair1 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 2: `(Z₂, E₂)` at `(u, v, δ)` (`QStab.Sec9.pair2`). -/
def evB2 (q : CellQ) : Eval := fun _ A x y d =>
  pair2 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage B, Case 3: `(Y₃, E₃)` at `(l, u, δ)` (`QStab.Sec9.pair3`). -/
def evB3 (q : CellQ) : Eval := fun _ A x y d =>
  pair3 A (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 1 (`QStab.Stage3.pair1` with splitting `(L, U, V)`). -/
def evC1 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair1 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 2 (`QStab.Stage3.pair2` with splitting `(L, U, V)`). -/
def evC2 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair2 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-- Stage C, Case 3 (`QStab.Stage3.pair3` with splitting `(L, U, V)`). -/
def evC3 (s : SplitQ) (q : CellQ) : Eval := fun _ A x y d =>
  QStab.Stage3.pair3 A (A.ofRat s.LN s.LD) (A.ofRat s.UN s.UD) (A.ofRat s.VN s.VD)
    (A.ofRat q.aN q.aD) (A.ofRat q.lN q.lD) (A.ofRat q.mN q.mD) x y d

/-! ## Dyadic boxes, input jets and centre balls -/

/-- A dyadic box: axis `k` is `[lo k, lo k + 2 h k] / 2⁶⁴` (lower end `lo k`, half-width `h k`). -/
structure DBox where
  /-- lower end of axis 0 (units `2⁻⁶⁴`) -/
  lo0 : Nat
  /-- half-width of axis 0 (units `2⁻⁶⁴`) -/
  h0 : Nat
  /-- lower end of axis 1 -/
  lo1 : Nat
  /-- half-width of axis 1 -/
  h1 : Nat
  /-- lower end of axis 2 -/
  lo2 : Nat
  /-- half-width of axis 2 -/
  h2 : Nat

/-- The ball `[lo + h ± h]` (units `2⁻⁶⁴`): the value of an input coordinate on its axis interval. -/
def valB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), h, true⟩

/-- The exact ball `{lo + h}`: the centre of an axis interval. -/
def ctrB (lo h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 (Nat.add lo h), 0, true⟩

/-- The exact ball `{h}`: the derivative of an input coordinate with respect to its normalised coordinate. -/
def exB (h : Nat) : B := ⟨Nat.add 340282366920938463463374607431768211456 h, 0, true⟩

/-- Input jet of axis 0 on the box. -/
def DBox.jet0 (b : DBox) : J := ⟨valB b.lo0 b.h0, exB b.h0, B.zero, B.zero⟩

/-- Input jet of axis 1 on the box. -/
def DBox.jet1 (b : DBox) : J := ⟨valB b.lo1 b.h1, B.zero, exB b.h1, B.zero⟩

/-- Input jet of axis 2 on the box. -/
def DBox.jet2 (b : DBox) : J := ⟨valB b.lo2 b.h2, B.zero, B.zero, exB b.h2⟩

/-- Centre ball of axis 0. -/
def DBox.ctr0 (b : DBox) : B := ctrB b.lo0 b.h0

/-- Centre ball of axis 1. -/
def DBox.ctr1 (b : DBox) : B := ctrB b.lo1 b.h1

/-- Centre ball of axis 2. -/
def DBox.ctr2 (b : DBox) : B := ctrB b.lo2 b.h2

/-! ## The leaf test -/

/-- One expression passes, given its box jet `j` (with `J.ok j`) and its centre ball `c`: value test (`B.pos` of
the jet value) or mean-value test (`c.ok` and `2^128 + R_c + Σₖ sup |∂ₖ| < M_c`, i.e.
`inf F(c) > Σₖ sup |∂F/∂ξₖ|`). -/
def exprOK (j : J) (c : B) : Bool :=
  B.pos j.v ||
    (c.ok && Nat.blt (Nat.add (Nat.add 340282366920938463463374607431768211456 c.R) (J.dsum j)) c.M)

/-- The leaf test: both box jets are `J.ok`, and both expressions pass the value test, or (after the centre
pass) each expression passes the value test or the mean-value test. -/
def checkLeaf (ev : Eval) (b : DBox) : Bool :=
  let r := ev J jetArith b.jet0 b.jet1 b.jet2
  J.ok r.1 && J.ok r.2 &&
    ((B.pos r.1.v && B.pos r.2.v) ||
      (let s := ev B ballArith b.ctr0 b.ctr1 b.ctr2
       exprOK r.1 s.1 && exprOK r.2 s.2))

/-! ## Split trees -/

/-- A bisection tree: `lf` is a leaf, `sp a t₀ t₁` bisects axis `a` (`t₀`: lower half, `t₁`: upper half). -/
inductive PTree where
  /-- a leaf (checked by `checkLeaf`) -/
  | lf : PTree
  /-- bisection of axis `a`: lower half `t₀`, upper half `t₁` -/
  | sp : Nat → PTree → PTree → PTree

/-- Axis `a` can be bisected exactly: `a ∈ {0, 1, 2}` and its half-width is even. -/
def DBox.splitOK (b : DBox) : Nat → Bool
  | 0 => Nat.beq (b.h0 % 2) 0
  | 1 => Nat.beq (b.h1 % 2) 0
  | 2 => Nat.beq (b.h2 % 2) 0
  | _ => false

/-- Lower half of axis `a`: `[lo, lo + h]`. -/
def DBox.lower (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2, b.h2 / 2⟩

/-- Upper half of axis `a`: `[lo + h, lo + 2h]`. -/
def DBox.upper (b : DBox) : Nat → DBox
  | 0 => ⟨b.lo0 + b.h0, b.h0 / 2, b.lo1, b.h1, b.lo2, b.h2⟩
  | 1 => ⟨b.lo0, b.h0, b.lo1 + b.h1, b.h1 / 2, b.lo2, b.h2⟩
  | _ => ⟨b.lo0, b.h0, b.lo1, b.h1, b.lo2 + b.h2, b.h2 / 2⟩

/-- The tree checker: every split is exact and every leaf passes `checkLeaf`. -/
def checkTree (ev : Eval) : PTree → DBox → Bool
  | .lf, b => checkLeaf ev b
  | .sp a t₀ t₁, b => b.splitOK a && checkTree ev t₀ (b.lower a) && checkTree ev t₁ (b.upper a)

/-! ## Stage B cell data and root boxes -/

/-- Root box of Cases 1-2: `[0, 1] × [0, 13/16] × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2628, 2654). -/
def root12 (lo2 h2 : Nat) : DBox :=
  ⟨0, 9223372036854775808, 0, 7493989779944505344, lo2, h2⟩

/-- Root box of Case 3: `[0, 19/32]² × [lo2, lo2 + 2 h2] / 2⁶⁴` ((M) l. 2672). -/
def root3 (lo2 h2 : Nat) : DBox :=
  ⟨0, 5476377146882523136, 0, 5476377146882523136, lo2, h2⟩

/-- Stage B cell parameters `(α, Λ, μ)` of `QStab.Sec9.cell k` (`induction.py` `ROWS`). -/
def cqB : Nat → CellQ
  | 0 => ⟨681, 1000, 1091, 1000, 20414, 100000⟩
  | 1 => ⟨667, 1000, 1127, 1000, 20498, 100000⟩
  | 2 => ⟨634, 1000, 1248, 1000, 20755, 100000⟩
  | 3 => ⟨609, 1000, 1227, 1000, 20877, 100000⟩
  | 4 => ⟨577, 1000, 1226, 1000, 20991, 100000⟩
  | 5 => ⟨559, 1000, 1207, 1000, 21050, 100000⟩
  | 6 => ⟨538, 1000, 1218, 1000, 21128, 100000⟩
  | 7 => ⟨524, 1000, 1227, 1000, 21161, 100000⟩
  | 8 => ⟨519, 1000, 1229, 1000, 21160, 100000⟩
  | _ => ⟨515, 1000, 1231, 1000, 21156, 100000⟩

/-- Stage B `δ`-ranges `[d₀, d₁]` of `QStab.Sec9.cell k` as `(d₀ · 2⁶⁴, (d₁ - d₀) · 2⁶³)` (exact: the `dᵢ` are
dyadic). -/
def dB : Nat → Nat × Nat
  | 0 => (270215977642229760, 38280596832649216)        -- [15/1024, 77/4096]
  | 1 => (342273571680157696, 94575592174780416)        -- [19/1024, 59/2048]
  | 2 => (526921156402348032, 207165582859042816)       -- [117/4096, 209/4096]
  | 3 => (936748722493063168, 412079365904400384)       -- [13/256, 391/4096]
  | 4 => (1756403854674493440, 454863562364420096)      -- [195/2048, 37/256]
  | 5 => (2661627379775963136, 378302368699121664)      -- [591/4096, 759/4096]
  | 6 => (3413728517546835968, 283726776524341248)      -- [379/2048, 221/1024]
  | 7 => (3976678470968147968, 112589990684262400)      -- [883/4096, 933/4096]
  | 8 => (4197354852709302272, 101330991615836160)      -- [233/1024, 977/4096]
  | _ => (4395513236313604096, 54043195528445952)       -- [61/256, 125/512]

/-- Stage B root box of Cases 1-2 for cell `k`. -/
def rootB12 (k : Nat) : DBox := root12 (dB k).1 (dB k).2

/-- Stage B root box of Case 3 for cell `k`. -/
def rootB3 (k : Nat) : DBox := root3 (dB k).1 (dB k).2

/-! ## Stage C cell data and root boxes

Index `k` as in `QStab.Stage3.loopCell`: `0..3` = `O0..O3`, `4..8` = `H0..H4`, `9..11` = `K0..K2`
(`QStab/Stage3/Defs.lean`). -/

/-- Stage C cell parameters `(α, Λ, μ)`. -/
def cqC : Nat → CellQ
  | 0 => ⟨719831, 1000000, 1057405, 1000000, 208056, 1000000⟩   -- O0
  | 1 => ⟨718862, 1000000, 1055607, 1000000, 208035, 1000000⟩   -- O1
  | 2 => ⟨715126, 1000000, 1066388, 1000000, 208196, 1000000⟩   -- O2
  | 3 => ⟨712478, 1000000, 1041637, 1000000, 207941, 1000000⟩   -- O3
  | 4 => ⟨7224611, 10000000, 10858751, 10000000, 2079883, 10000000⟩   -- H0
  | 5 => ⟨1444347, 2000000, 10802321, 10000000, 2080033, 10000000⟩   -- H1
  | 6 => ⟨7220611, 10000000, 10784061, 10000000, 2080049, 10000000⟩   -- H2
  | 7 => ⟨359599, 500000, 10885269, 10000000, 2080909, 10000000⟩   -- H3
  | 8 => ⟨895549, 1250000, 273297, 250000, 2081151, 10000000⟩   -- H4
  | 9 => ⟨720265194, 1000000000, 1120631830, 1000000000, 208115754, 1000000000⟩   -- K0
  | 10 => ⟨720011606, 1000000000, 1119401044, 1000000000, 208122260, 1000000000⟩   -- K1
  | _ => ⟨719566043, 1000000000, 1115474758, 1000000000, 208087250, 1000000000⟩   -- K2

/-- Stage C splitting parameters `(L, U, V)`. -/
def spC : Nat → SplitQ
  | 0 => ⟨662748, 1000000, -239823, 1000000, 112405, 1000000⟩   -- O0
  | 1 => ⟨662683, 1000000, -239778, 1000000, 112357, 1000000⟩   -- O1
  | 2 => ⟨662421, 1000000, -239601, 1000000, 112166, 1000000⟩   -- O2
  | 3 => ⟨662268, 1000000, -239498, 1000000, 112055, 1000000⟩   -- O3
  | 4 => ⟨207161, 312500, -601027, 2500000, 56537, 500000⟩   -- H0
  | 5 => ⟨828617, 1250000, -60099, 250000, 1130581, 10000000⟩   -- H1
  | 6 => ⟨1325789, 2000000, -2403967, 10000000, 282647, 2500000⟩   -- H2
  | 7 => ⟨3313299, 5000000, -600593, 2500000, 1128873, 10000000⟩   -- H3
  | 8 => ⟨3312193, 5000000, -240087, 1000000, 1127257, 10000000⟩   -- H4
  | 9 => ⟨662669329, 1000000000, -240137432, 1000000000, 112765709, 1000000000⟩   -- K0
  | 10 => ⟨662647636, 1000000000, -240067724, 1000000000, 112682851, 1000000000⟩   -- K1
  | _ => ⟨662551518, 1000000000, -240153924, 1000000000, 112755263, 1000000000⟩   -- K2

/-- Stage C dyadic `δ`-boxes `(lo₂, h₂)`: `[lo₂, lo₂ + 2h₂] / 2⁶⁴ ⊇ [d₀, d₁]` (`lo₂`, `2h₂` multiples of `2²⁶`). -/
def dC : Nat → Nat × Nat
  | 0 => (164637190825967616, 3901486417313792)    -- O0: [8925/10⁶, 9348/10⁶]
  | 1 => (172421716843167744, 5847617904836608)    -- O1: [9347/10⁶, 9981/10⁶]
  | 2 => (184098505835413504, 20937054565171200)   -- O2: [9980/10⁶, 12250/10⁶]
  | 3 => (225788147395461120, 22781728993050624)   -- O3: [12240/10⁶, 14710/10⁶]
  | 4 => (128589153829912576, 2548537627770880)    -- H0: [6970832/10⁹, 7247145/10⁹]
  | 5 => (133686210630516736, 861564433334272)     -- H1: [7247144/10⁹, 7340555/10⁹]
  | 6 => (135409320975138816, 3506790633308160)    -- H2: [7340554/10⁹, 7720761/10⁹]
  | 7 => (142422883719708672, 5443053158400000)    -- H3: [7720760/10⁹, 8310897/10⁹]
  | 8 => (153308971514462208, 5664663102554112)    -- H4: [8310896/10⁹, 8925060/10⁹]
  | 9 => (118718448850173952, 807659875860480)     -- K0: [6435740009/10¹², 6523306665/10¹²]
  | 10 => (120333768534786048, 1633166985003008)   -- K1: [6523306664/10¹², 6700374982/10¹²]
  | _ => (123600102437683200, 2494530393735168)    -- K2: [6700374981/10¹², 6970832506/10¹²]

/-- Stage C root box of Cases 1-2 for cell `k`. -/
def rootC12 (k : Nat) : DBox := root12 (dC k).1 (dC k).2

/-- Stage C root box of Case 3 for cell `k`. -/
def rootC3 (k : Nat) : DBox := root3 (dC k).1 (dC k).2

end QStab.Cert.Pair


