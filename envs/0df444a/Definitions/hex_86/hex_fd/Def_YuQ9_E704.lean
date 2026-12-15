-- Prove2me | Definitions.hex_86.hex_fd.Def_YuQ9_E704
-- name    : YuQ9_E704
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:04:08.568046+00:00
-- url     : https://prove2.me/theorems/86fd50c2-2e0a-5ec5-ae22-ce1d5a9ffed2

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Definitions.hex_c4.hex_c7.Def_YuQ9_E703
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Part3D`: Soundness of the Universal 3D Partition Engine

Real-number semantics and soundness theorems for `YuQ9.Cert.Part3DEval`:
* Semantics `QInt.toReal` and exact order / arithmetic lemmas (`qLe_sound`, `qLt_sound`,
  `qEq_sound`, `qNorm_toReal`, `qAdd_toReal`, `qSub_toReal`, `qMul_toReal`, `qDiv_toReal`,
  `qMid_toReal`, etc.).
* `MemBox3D`: membership `(r, β, v) ∈ [rLo, rHi] × [bLo, bHi] × [vLo, vHi]`.
* **`partTree3D_sound`** (and **`partTree3D_sound_valid`**): binary split tree soundness.
* **`rootGrid3D_sound`** (and **`rootGrid3D_sound_valid`**): Cartesian root-grid cover soundness.
* **`slabCover3D_sound`** (and **`slabCover3D_sound_valid`**): contiguous `r`-slab forest cover
  soundness with zero gaps.
* **`slabCover3D_sharded`** (plus `intervals1D_sharded`, `box3D_sharded_B`, `box3D_sharded_V`,
  and `partTree3D_sharded`): zero-recheck assembly of independently compiled certificate shards.
-/

set_option autoImplicit false

namespace YuQ9.Cert

/-! ## Basic Combinator & Integer Primitive Lemmas -/

theorem band_eq_true (x y : Bool) : band x y = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> simp [band]

theorem bor_eq_true (x y : Bool) : bor x y = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> simp [bor]

theorem bsel_true {α : Type} (t e : α) : bsel true t e = t := rfl
theorem bsel_false {α : Type} (t e : α) : bsel false t e = e := rfl

theorem bsel_eq_ite {α : Type} (c : Bool) (t e : α) : bsel c t e = if c = true then t else e := by
  cases c <;> rfl

theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

theorem withInt_eq {α : Type} (z : Int) (k : Int → α) : withInt z k = k z := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

theorem intBle_iff (a b : Int) : intBle a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [intBle, Nat.ble_eq] <;> omega

theorem intBlt_iff (a b : Int) : intBlt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [intBlt, Nat.blt_eq] <;> omega

theorem intBeq_iff (a b : Int) : intBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intBeq, Nat.beq_eq]

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_shiftLeft_eq (a s : Nat) : Nat.shiftLeft a s = a * 2 ^ s := Nat.shiftLeft_eq a s
private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private theorem int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_neg_eq (a : Int) : Int.neg a = -a := rfl

theorem intShiftLeft_eq (z : Int) (s : Nat) : intShiftLeft z s = z * (2 : Int) ^ s := by
  cases z with
  | ofNat n =>
    simp only [intShiftLeft, nat_shiftLeft_eq, Int.ofNat_eq_natCast]
    push_cast
    rfl
  | negSucc n =>
    simp only [intShiftLeft, nat_add_eq, nat_sub_eq, nat_shiftLeft_eq]
    have hpos : 1 ≤ (n + 1) * 2 ^ s := Nat.mul_pos (Nat.succ_pos n) (Nat.pow_pos (by omega))
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have hsub : (((n + 1) * 2 ^ s - 1 : Nat) : Int) = ((n + 1 : Nat) : Int) * (2 : Int) ^ s - 1 := by
      zify [hpos]
    rw [hsub]
    push_cast
    ring

theorem intPowAux_eq (n : Nat) (a acc : Int) : intPowAux n a acc = acc * a ^ n := by
  induction n generalizing acc with
  | zero => simp [intPowAux]
  | succ k ih =>
    simp only [intPowAux, ih, pow_succ, int_mul_eq]
    ring

theorem intPow_eq (a : Int) (n : Nat) : intPow a n = a ^ n := by
  simp [intPow, intPowAux_eq]

theorem intDivExact_mul {z : Int} {g : Nat} (_hg : 0 < g) (hdvd : g ∣ z.natAbs) :
    intDivExact z g * (g : Int) = z := by
  cases z with
  | ofNat a =>
    simp only [intDivExact, nat_div_eq, Int.ofNat_eq_natCast]
    have h : a / g * g = a := Nat.div_mul_cancel hdvd
    exact_mod_cast h
  | negSucc a =>
    simp only [intDivExact, nat_add_eq, nat_div_eq, nat_sub_eq]
    have h : (a + 1) / g * g = a + 1 := Nat.div_mul_cancel hdvd
    have hqpos : 0 < (a + 1) / g := by
      rcases Nat.eq_zero_or_pos ((a + 1) / g) with h0 | hp
      · rw [h0, zero_mul] at h; omega
      · exact hp
    have hqne : Nat.beq ((a + 1) / g) 0 = false := by
      cases hq : ((a + 1) / g) with
      | zero => omega
      | succ _ => rfl
    rw [hqne, bsel_false, Int.negSucc_eq, Int.negSucc_eq]
    have hsub : (((a + 1) / g - 1 : Nat) : Int) = (((a + 1) / g : Nat) : Int) - 1 := by omega
    have hcast : ((((a + 1) / g : Nat) : Int) * (g : Int)) = ((a + 1 : Nat) : Int) := by
      exact_mod_cast h
    rw [hsub]
    push_cast at hcast ⊢
    linarith

theorem natLcm_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < natLcm a b := by
  unfold natLcm
  have ha0 : Nat.beq a 0 = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [ha0, bsel_false, nat_mul_eq, nat_div_eq]
  have hgcd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hle : Nat.gcd a b ≤ a := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  exact Nat.mul_pos (Nat.div_pos hle hgcd) hb

theorem natLcm_dvd_left {a b : Nat} (ha : 0 < a) : a ∣ natLcm a b := by
  unfold natLcm
  have ha0 : Nat.beq a 0 = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [ha0, bsel_false, nat_mul_eq, nat_div_eq]
  have h1 : a / Nat.gcd a b * b = a * (b / Nat.gcd a b) := by
    have hda := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hdb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    have heq : a / Nat.gcd a b * b * Nat.gcd a b = a * (b / Nat.gcd a b) * Nat.gcd a b := by
      calc a / Nat.gcd a b * b * Nat.gcd a b
          = (a / Nat.gcd a b * Nat.gcd a b) * b := by ring
        _ = a * b := by rw [hda]
        _ = a * (b / Nat.gcd a b * Nat.gcd a b) := by rw [hdb]
        _ = a * (b / Nat.gcd a b) * Nat.gcd a b := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  rw [h1]
  exact Nat.dvd_mul_right a _

theorem natLcm_dvd_right {a b : Nat} (ha : 0 < a) : b ∣ natLcm a b := by
  unfold natLcm
  have ha0 : Nat.beq a 0 = false := by
    cases a with
    | zero => omega
    | succ _ => rfl
  rw [ha0, bsel_false, nat_mul_eq, nat_div_eq]
  exact Nat.dvd_mul_left b _

/-! ## Real-Number Semantics of `QInt` -/

/-- Real value `(q.n : ℝ) / (q.d : ℝ)` of an exact rational `q : QInt`. -/
noncomputable def QInt.toReal (q : QInt) : ℝ :=
  (q.n : ℝ) / (q.d : ℝ)

theorem QInt.valid_iff (q : QInt) : q.valid = true ↔ 0 < q.d := by
  simp [QInt.valid, Nat.blt_eq]

theorem QInt.d_pos {q : QInt} (h : q.valid = true) : (0 : ℝ) < (q.d : ℝ) := by
  exact_mod_cast (QInt.valid_iff q).mp h

theorem QInt.ofInt_valid (z : Int) : (QInt.ofInt z).valid = true := rfl
theorem QInt.ofNat_valid (k : Nat) : (QInt.ofNat k).valid = true := rfl
theorem QInt.zero_valid : QInt.zero.valid = true := rfl
theorem QInt.one_valid : QInt.one.valid = true := rfl
theorem QInt.half_valid : QInt.half.valid = true := rfl

@[simp] theorem QInt.ofInt_toReal (z : Int) : (QInt.ofInt z).toReal = (z : ℝ) := by
  simp [QInt.ofInt, QInt.toReal]

@[simp] theorem QInt.ofNat_toReal (k : Nat) : (QInt.ofNat k).toReal = (k : ℝ) := by
  simp [QInt.ofNat, QInt.toReal]

@[simp] theorem QInt.zero_toReal : QInt.zero.toReal = 0 := by
  simp [QInt.zero, QInt.toReal]

@[simp] theorem QInt.one_toReal : QInt.one.toReal = 1 := by
  simp [QInt.one, QInt.toReal]

@[simp] theorem QInt.half_toReal : QInt.half.toReal = 1 / 2 := by
  simp [QInt.half, QInt.toReal]

theorem qNorm_valid {q : QInt} (hq : q.valid = true) : (qNorm q).valid = true := by
  have hd : 0 < q.d := (QInt.valid_iff q).mp hq
  have hg : 0 < Nat.gcd q.n.natAbs q.d := Nat.gcd_pos_of_pos_right _ hd
  have hgne : Nat.beq (Nat.gcd q.n.natAbs q.d) 0 = false := by
    cases h : Nat.gcd q.n.natAbs q.d with
    | zero => omega
    | succ _ => rfl
  unfold qNorm
  simp only [hgne, bsel_false, QInt.valid_iff]
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg

theorem qNorm_toReal {q : QInt} (hq : q.valid = true) : (qNorm q).toReal = q.toReal := by
  have hd : 0 < q.d := (QInt.valid_iff q).mp hq
  have hg : 0 < Nat.gcd q.n.natAbs q.d := Nat.gcd_pos_of_pos_right _ hd
  have hgne : Nat.beq (Nat.gcd q.n.natAbs q.d) 0 = false := by
    cases h : Nat.gcd q.n.natAbs q.d with
    | zero => omega
    | succ _ => rfl
  unfold qNorm
  simp only [hgne, bsel_false, QInt.toReal, nat_div_eq]
  have hnum : (intDivExact q.n (Nat.gcd q.n.natAbs q.d) : ℝ) * (Nat.gcd q.n.natAbs q.d : ℝ) = (q.n : ℝ) := by
    exact_mod_cast intDivExact_mul hg (Nat.gcd_dvd_left _ _)
  have hden : ((q.d / Nat.gcd q.n.natAbs q.d : Nat) : ℝ) * (Nat.gcd q.n.natAbs q.d : ℝ) = (q.d : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right q.n.natAbs q.d)
  have hdr : (q.d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd'r : ((q.d / Nat.gcd q.n.natAbs q.d : Nat) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg).ne'
  rw [div_eq_div_iff hd'r hdr]
  calc (intDivExact q.n (Nat.gcd q.n.natAbs q.d) : ℝ) * (q.d : ℝ)
      = (intDivExact q.n (Nat.gcd q.n.natAbs q.d) : ℝ) *
          (((q.d / Nat.gcd q.n.natAbs q.d : Nat) : ℝ) * (Nat.gcd q.n.natAbs q.d : ℝ)) := by rw [hden]
    _ = ((intDivExact q.n (Nat.gcd q.n.natAbs q.d) : ℝ) * (Nat.gcd q.n.natAbs q.d : ℝ)) *
          ((q.d / Nat.gcd q.n.natAbs q.d : Nat) : ℝ) := by ring
    _ = (q.n : ℝ) * ((q.d / Nat.gcd q.n.natAbs q.d : Nat) : ℝ) := by rw [hnum]

theorem qLe_sound {x y : QInt} (h : qLe x y = true) :
    x.valid = true ∧ y.valid = true ∧ x.toReal ≤ y.toReal := by
  rw [qLe, band_eq_true, band_eq_true, intBle_iff] at h
  obtain ⟨hx, hy, hle⟩ := h
  refine ⟨hx, hy, ?_⟩
  have hxd : (0 : ℝ) < (x.d : ℝ) := QInt.d_pos hx
  have hyd : (0 : ℝ) < (y.d : ℝ) := QInt.d_pos hy
  unfold QInt.toReal
  rw [div_le_div_iff₀ hxd hyd]
  exact_mod_cast hle

theorem qLt_sound {x y : QInt} (h : qLt x y = true) :
    x.valid = true ∧ y.valid = true ∧ x.toReal < y.toReal := by
  rw [qLt, band_eq_true, band_eq_true, intBlt_iff] at h
  obtain ⟨hx, hy, hlt⟩ := h
  refine ⟨hx, hy, ?_⟩
  have hxd : (0 : ℝ) < (x.d : ℝ) := QInt.d_pos hx
  have hyd : (0 : ℝ) < (y.d : ℝ) := QInt.d_pos hy
  unfold QInt.toReal
  rw [div_lt_div_iff₀ hxd hyd]
  exact_mod_cast hlt

theorem qEq_sound {x y : QInt} (h : qEq x y = true) :
    x.valid = true ∧ y.valid = true ∧ x.toReal = y.toReal := by
  rw [qEq, band_eq_true, band_eq_true, intBeq_iff] at h
  obtain ⟨hx, hy, heq⟩ := h
  refine ⟨hx, hy, ?_⟩
  have hxd : (x.d : ℝ) ≠ 0 := (QInt.d_pos hx).ne'
  have hyd : (y.d : ℝ) ≠ 0 := (QInt.d_pos hy).ne'
  unfold QInt.toReal
  rw [div_eq_div_iff hxd hyd]
  exact_mod_cast heq

theorem qNeg_valid {x : QInt} (hx : x.valid = true) : (qNeg x).valid = true := hx

theorem qNeg_toReal (x : QInt) : (qNeg x).toReal = -x.toReal := by
  unfold qNeg QInt.toReal
  rw [int_neg_eq, Int.cast_neg, neg_div]

theorem qAdd_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAdd x y).valid = true := by
  rw [QInt.valid_iff] at hx hy ⊢
  exact Nat.mul_pos hx hy

theorem qAdd_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAdd x y).toReal = x.toReal + y.toReal := by
  have hxd : (x.d : ℝ) ≠ 0 := (QInt.d_pos hx).ne'
  have hyd : (y.d : ℝ) ≠ 0 := (QInt.d_pos hy).ne'
  unfold qAdd QInt.toReal
  simp only [int_add_eq, int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
  push_cast
  field_simp

theorem qSub_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSub x y).valid = true := by
  rw [QInt.valid_iff] at hx hy ⊢
  exact Nat.mul_pos hx hy

theorem qSub_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSub x y).toReal = x.toReal - y.toReal := by
  have hxd : (x.d : ℝ) ≠ 0 := (QInt.d_pos hx).ne'
  have hyd : (y.d : ℝ) ≠ 0 := (QInt.d_pos hy).ne'
  unfold qSub QInt.toReal
  simp only [int_sub_eq, int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
  push_cast
  field_simp

theorem qMul_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMul x y).valid = true := by
  rw [QInt.valid_iff] at hx hy ⊢
  exact Nat.mul_pos hx hy

theorem qMul_toReal (x y : QInt) : (qMul x y).toReal = x.toReal * y.toReal := by
  unfold qMul QInt.toReal
  simp only [int_mul_eq, nat_mul_eq]
  push_cast
  rw [div_mul_div_comm]

theorem qDiv_valid {x y : QInt} (hx : x.valid = true) (hyne : y.n ≠ 0) :
    (qDiv x y).valid = true := by
  rw [QInt.valid_iff] at hx
  unfold qDiv
  cases h : y.n with
  | ofNat k =>
    cases k with
    | zero => exact absurd h hyne
    | succ k' =>
      rw [QInt.valid_iff]
      exact Nat.mul_pos hx (Nat.succ_pos k')
  | negSucc k =>
    rw [QInt.valid_iff]
    exact Nat.mul_pos hx (Nat.succ_pos k)

theorem qDiv_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) (hyne : y.n ≠ 0) :
    (qDiv x y).toReal = x.toReal / y.toReal := by
  have hxd : (x.d : ℝ) ≠ 0 := (QInt.d_pos hx).ne'
  have hyd : (y.d : ℝ) ≠ 0 := (QInt.d_pos hy).ne'
  unfold qDiv QInt.toReal
  cases h : y.n with
  | ofNat k =>
    cases k with
    | zero => exact absurd h hyne
    | succ k' =>
      have hk : ((Nat.succ k' : Nat) : ℝ) ≠ 0 := by positivity
      simp only [int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
      push_cast
      field_simp
  | negSucc k =>
    have hk : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
    simp only [int_neg_eq, int_mul_eq, nat_mul_eq, nat_add_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]
    push_cast
    have hneg : -((k : ℝ) + 1) ≠ 0 := by linarith
    field_simp

theorem qMid_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMid x y).valid = true := by
  unfold qMid
  apply qNorm_valid
  rw [QInt.valid_iff] at hx hy ⊢
  exact Nat.mul_pos (by omega) (Nat.mul_pos hx hy)

theorem qMid_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMid x y).toReal = (x.toReal + y.toReal) / 2 := by
  have hraw : (QInt.mk (Int.add (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)))
      (Nat.mul 2 (Nat.mul x.d y.d))).valid = true := by
    rw [QInt.valid_iff] at hx hy ⊢
    exact Nat.mul_pos (by omega) (Nat.mul_pos hx hy)
  unfold qMid
  rw [qNorm_toReal hraw]
  have hxd : (x.d : ℝ) ≠ 0 := (QInt.d_pos hx).ne'
  have hyd : (y.d : ℝ) ≠ 0 := (QInt.d_pos hy).ne'
  unfold QInt.toReal
  simp only [int_add_eq, int_mul_eq, nat_mul_eq, Int.ofNat_eq_natCast]
  push_cast
  field_simp

theorem qAddN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAddN x y).valid = true := qNorm_valid (qAdd_valid hx hy)

theorem qAddN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qAddN x y).toReal = x.toReal + y.toReal := by
  rw [qAddN, qNorm_toReal (qAdd_valid hx hy), qAdd_toReal hx hy]

theorem qSubN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSubN x y).valid = true := qNorm_valid (qSub_valid hx hy)

theorem qSubN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qSubN x y).toReal = x.toReal - y.toReal := by
  rw [qSubN, qNorm_toReal (qSub_valid hx hy), qSub_toReal hx hy]

theorem qMulN_valid {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMulN x y).valid = true := qNorm_valid (qMul_valid hx hy)

theorem qMulN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) :
    (qMulN x y).toReal = x.toReal * y.toReal := by
  rw [qMulN, qNorm_toReal (qMul_valid hx hy), qMul_toReal]

theorem qDivN_valid {x y : QInt} (hx : x.valid = true) (hyne : y.n ≠ 0) :
    (qDivN x y).valid = true := qNorm_valid (qDiv_valid hx hyne)

theorem qDivN_toReal {x y : QInt} (hx : x.valid = true) (hy : y.valid = true) (hyne : y.n ≠ 0) :
    (qDivN x y).toReal = x.toReal / y.toReal := by
  rw [qDivN, qNorm_toReal (qDiv_valid hx hyne), qDiv_toReal hx hy hyne]

/-! ## 3D Box Membership and Binary Split Tree Soundness -/

/-- Membership `(r, β, v) ∈ [box.rLo, box.rHi] × [box.bLo, box.bHi] × [box.vLo, box.vHi]`. -/
def MemBox3D (box : Box3D) (r β v : ℝ) : Prop :=
  box.rLo.toReal ≤ r ∧ r ≤ box.rHi.toReal ∧
  box.bLo.toReal ≤ β ∧ β ≤ box.bHi.toReal ∧
  box.vLo.toReal ≤ v ∧ v ≤ box.vHi.toReal

theorem boxValid_sound {b : Box3D} (hb : boxValid b = true) :
    (b.rLo.valid = true ∧ b.rHi.valid = true ∧ b.rLo.toReal ≤ b.rHi.toReal) ∧
    (b.bLo.valid = true ∧ b.bHi.valid = true ∧ b.bLo.toReal ≤ b.bHi.toReal) ∧
    (b.vLo.valid = true ∧ b.vHi.valid = true ∧ b.vLo.toReal ≤ b.vHi.toReal) := by
  rw [boxValid, band_eq_true, band_eq_true] at hb
  exact ⟨qLe_sound hb.1, qLe_sound hb.2.1, qLe_sound hb.2.2⟩

private theorem boxValid_splitBoxLo {axis : SplitAxis} {mid : QInt} {box : Box3D}
    (hb : boxValid box = true) (hm : splitMidInBox axis mid box = true) :
    boxValid (splitBoxLo axis mid box) = true := by
  rw [boxValid, band_eq_true, band_eq_true] at hb ⊢
  cases axis <;> simp only [splitMidInBox, band_eq_true] at hm <;>
    simp only [splitBoxLo]
  · exact ⟨hm.1, hb.2.1, hb.2.2⟩
  · exact ⟨hb.1, hm.1, hb.2.2⟩
  · exact ⟨hb.1, hb.2.1, hm.1⟩

private theorem boxValid_splitBoxHi {axis : SplitAxis} {mid : QInt} {box : Box3D}
    (hb : boxValid box = true) (hm : splitMidInBox axis mid box = true) :
    boxValid (splitBoxHi axis mid box) = true := by
  rw [boxValid, band_eq_true, band_eq_true] at hb ⊢
  cases axis <;> simp only [splitMidInBox, band_eq_true] at hm <;>
    simp only [splitBoxHi]
  · exact ⟨hm.2, hb.2.1, hb.2.2⟩
  · exact ⟨hb.1, hm.2, hb.2.2⟩
  · exact ⟨hb.1, hb.2.1, hm.2⟩

/-- **Binary split tree soundness (with `boxValid` invariant propagated to leaves):**
if `boxValid box = true` and `checkTree3D leafOK box t = true`, and every valid leaf box passing
`leafOK` implies `Goal`, then `Goal` holds on all of `box`. -/
theorem partTree3D_sound_valid {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    (t : PartTree3D α) :
    ∀ (box : Box3D), boxValid box = true → checkTree3D leafOK box t = true →
      ∀ r β v, MemBox3D box r β v → Goal r β v := by
  induction t with
  | leaf p =>
    intro box hbv hok r β v hmem
    exact hleaf box p hbv hok r β v hmem
  | split axis mid lo hi ihlo ihhi =>
    intro box hbv hok r β v hmem
    simp only [checkTree3D, band_eq_true] at hok
    obtain ⟨hmid, hlo, hhi⟩ := hok
    obtain ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩ := hmem
    cases axis with
    | axisR =>
      rcases le_total r mid.toReal with hle | hge
      · exact ihlo (splitBoxLo .axisR mid box) (boxValid_splitBoxLo hbv hmid) hlo
          r β v ⟨hr1, hle, hb1, hb2, hv1, hv2⟩
      · exact ihhi (splitBoxHi .axisR mid box) (boxValid_splitBoxHi hbv hmid) hhi
          r β v ⟨hge, hr2, hb1, hb2, hv1, hv2⟩
    | axisB =>
      rcases le_total β mid.toReal with hle | hge
      · exact ihlo (splitBoxLo .axisB mid box) (boxValid_splitBoxLo hbv hmid) hlo
          r β v ⟨hr1, hr2, hb1, hle, hv1, hv2⟩
      · exact ihhi (splitBoxHi .axisB mid box) (boxValid_splitBoxHi hbv hmid) hhi
          r β v ⟨hr1, hr2, hge, hb2, hv1, hv2⟩
    | axisV =>
      rcases le_total v mid.toReal with hle | hge
      · exact ihlo (splitBoxLo .axisV mid box) (boxValid_splitBoxLo hbv hmid) hlo
          r β v ⟨hr1, hr2, hb1, hb2, hv1, hle⟩
      · exact ihhi (splitBoxHi .axisV mid box) (boxValid_splitBoxHi hbv hmid) hhi
          r β v ⟨hr1, hr2, hb1, hb2, hge, hv2⟩

/-- **Universal binary split tree soundness (`partTree3D_sound`):**
if `checkTree3D leafOK box t = true` and `∀ b p, leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v`,
then `∀ r β v, MemBox3D box r β v → Goal r β v`. -/
theorem partTree3D_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {box : Box3D} {t : PartTree3D α} (hok : checkTree3D leafOK box t = true) :
    ∀ r β v, MemBox3D box r β v → Goal r β v := by
  induction t generalizing box with
  | leaf p =>
    exact hleaf box p hok
  | split axis mid lo hi ihlo ihhi =>
    simp only [checkTree3D, band_eq_true] at hok
    obtain ⟨_, hlo, hhi⟩ := hok
    intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
    cases axis with
    | axisR =>
      rcases le_total r mid.toReal with hle | hge
      · exact ihlo hlo r β v ⟨hr1, hle, hb1, hb2, hv1, hv2⟩
      · exact ihhi hhi r β v ⟨hge, hr2, hb1, hb2, hv1, hv2⟩
    | axisB =>
      rcases le_total β mid.toReal with hle | hge
      · exact ihlo hlo r β v ⟨hr1, hr2, hb1, hle, hv1, hv2⟩
      · exact ihhi hhi r β v ⟨hr1, hr2, hge, hb2, hv1, hv2⟩
    | axisV =>
      rcases le_total v mid.toReal with hle | hge
      · exact ihlo hlo r β v ⟨hr1, hr2, hb1, hb2, hv1, hle⟩
      · exact ihhi hhi r β v ⟨hr1, hr2, hb1, hb2, hge, hv2⟩

/-! ## Cartesian Root-Grid Cover Soundness (`rootGrid3D_sound`) -/

private theorem checkGridV_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {rLo rHi bLo bHi : QInt} (hr : qLe rLo rHi = true) (hb : qLe bLo bHi = true) :
    ∀ (vPart : List QInt) (ts rem : List (PartTree3D α)) (v0 v1 : QInt) (rest : List QInt),
      vPart = v0 :: v1 :: rest →
      checkGridV leafOK rLo rHi bLo bHi vPart ts = some rem →
      ∀ r β v,
        rLo.toReal ≤ r → r ≤ rHi.toReal →
        bLo.toReal ≤ β → β ≤ bHi.toReal →
        v0.toReal ≤ v → v ≤ (lastQ (v1 :: rest)).toReal →
        Goal r β v := by
  intro vPart
  induction vPart with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons a vs ih =>
    intro ts rem v0 v1 rest heq hcheck r β v hr1 hr2 hb1 hb2 hv1 hv2
    rcases List.cons.inj heq with ⟨rfl, rfl⟩
    cases ts with
    | nil => simp [checkGridV] at hcheck
    | cons t ts' =>
      simp only [checkGridV] at hcheck
      cases hcond : band (qLe a v1) (checkTree3D leafOK ⟨rLo, rHi, bLo, bHi, a, v1⟩ t)
      · rw [hcond, bsel_false] at hcheck; cases hcheck
      · rw [hcond, bsel_true] at hcheck
        rw [band_eq_true] at hcond
        have hbv : boxValid ⟨rLo, rHi, bLo, bHi, a, v1⟩ = true := by
          simp [boxValid, band_eq_true, hr, hb, hcond.1]
        rcases le_total v v1.toReal with hvle | hvge
        · exact partTree3D_sound_valid hleaf t ⟨rLo, rHi, bLo, bHi, a, v1⟩ hbv hcond.2
            r β v ⟨hr1, hr2, hb1, hb2, hv1, hvle⟩
        · cases rest with
          | nil =>
            simp only [lastQ] at hv2
            have hveq : v ≤ v1.toReal := hv2
            exact partTree3D_sound_valid hleaf t ⟨rLo, rHi, bLo, bHi, a, v1⟩ hbv hcond.2
              r β v ⟨hr1, hr2, hb1, hb2, hv1, hveq⟩
          | cons v2 rest' =>
            exact ih ts' rem v1 v2 rest' rfl hcheck r β v hr1 hr2 hb1 hb2 hvge hv2

private theorem checkGridB_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {rLo rHi : QInt} (hr : qLe rLo rHi = true)
    {vPart : List QInt} {v0 v1 : QInt} {vrest : List QInt} (hvPart : vPart = v0 :: v1 :: vrest) :
    ∀ (bPart : List QInt) (ts rem : List (PartTree3D α)) (b0 b1 : QInt) (rest : List QInt),
      bPart = b0 :: b1 :: rest →
      checkGridB leafOK rLo rHi vPart bPart ts = some rem →
      ∀ r β v,
        rLo.toReal ≤ r → r ≤ rHi.toReal →
        b0.toReal ≤ β → β ≤ (lastQ (b1 :: rest)).toReal →
        v0.toReal ≤ v → v ≤ (lastQ (v1 :: vrest)).toReal →
        Goal r β v := by
  intro bPart
  induction bPart with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons a bs ih =>
    intro ts rem b0 b1 rest heq hcheck r β v hr1 hr2 hb1 hb2 hv1 hv2
    rcases List.cons.inj heq with ⟨rfl, rfl⟩
    simp only [checkGridB] at hcheck
    cases hble : qLe a b1
    · rw [hble, bsel_false] at hcheck; cases hcheck
    · rw [hble, bsel_true] at hcheck
      cases hvres : checkGridV leafOK rLo rHi a b1 vPart ts with
      | none => rw [hvres] at hcheck; cases hcheck
      | some ts' =>
        rw [hvres] at hcheck
        rcases le_total β b1.toReal with hle | hge
        · exact checkGridV_sound hleaf hr hble vPart ts ts' v0 v1 vrest hvPart hvres
            r β v hr1 hr2 hb1 hle hv1 hv2
        · cases rest with
          | nil =>
            simp only [lastQ] at hb2
            exact checkGridV_sound hleaf hr hble vPart ts ts' v0 v1 vrest hvPart hvres
              r β v hr1 hr2 hb1 hb2 hv1 hv2
          | cons b2 rest' =>
            exact ih ts' rem b1 b2 rest' rfl hcheck r β v hr1 hr2 hge hb2 hv1 hv2

private theorem checkGridR_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {bPart vPart : List QInt}
    {b0 b1 : QInt} {brest : List QInt} (hbPart : bPart = b0 :: b1 :: brest)
    {v0 v1 : QInt} {vrest : List QInt} (hvPart : vPart = v0 :: v1 :: vrest) :
    ∀ (rPart : List QInt) (ts rem : List (PartTree3D α)) (r0 r1 : QInt) (rest : List QInt),
      rPart = r0 :: r1 :: rest →
      checkGridR leafOK bPart vPart rPart ts = some rem →
      ∀ r β v,
        r0.toReal ≤ r → r ≤ (lastQ (r1 :: rest)).toReal →
        b0.toReal ≤ β → β ≤ (lastQ (b1 :: brest)).toReal →
        v0.toReal ≤ v → v ≤ (lastQ (v1 :: vrest)).toReal →
        Goal r β v := by
  intro rPart
  induction rPart with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons a rs ih =>
    intro ts rem r0 r1 rest heq hcheck r β v hr1 hr2 hb1 hb2 hv1 hv2
    rcases List.cons.inj heq with ⟨rfl, rfl⟩
    simp only [checkGridR] at hcheck
    cases hrle : qLe a r1
    · rw [hrle, bsel_false] at hcheck; cases hcheck
    · rw [hrle, bsel_true] at hcheck
      cases hbres : checkGridB leafOK a r1 vPart bPart ts with
      | none => rw [hbres] at hcheck; cases hcheck
      | some ts' =>
        rw [hbres] at hcheck
        rcases le_total r r1.toReal with hle | hge
        · exact checkGridB_sound hleaf hrle hvPart bPart ts ts' b0 b1 brest hbPart hbres
            r β v hr1 hle hb1 hb2 hv1 hv2
        · cases rest with
          | nil =>
            simp only [lastQ] at hr2
            exact checkGridB_sound hleaf hrle hvPart bPart ts ts' b0 b1 brest hbPart hbres
              r β v hr1 hr2 hb1 hb2 hv1 hv2
          | cons r2 rest' =>
            exact ih ts' rem r1 r2 rest' rfl hcheck r β v hge hr2 hb1 hb2 hv1 hv2

private theorem checkPartEndpoints_unpack {lo hi : QInt} {ps : List QInt}
    (h : checkPartEndpoints lo hi ps = true) :
    ∃ p0 p1 rest, ps = p0 :: p1 :: rest ∧ p0.toReal ≤ lo.toReal ∧ hi.toReal ≤ (lastQ (p1 :: rest)).toReal := by
  cases ps with
  | nil => simp [checkPartEndpoints] at h
  | cons p0 tail =>
    cases tail with
    | nil => simp [checkPartEndpoints] at h
    | cons p1 rest =>
      simp only [checkPartEndpoints, band_eq_true] at h
      exact ⟨p0, p1, rest, rfl, (qLe_sound h.1).2.2, (qLe_sound h.2).2.2⟩

/-- **Cartesian root-grid soundness (with `boxValid` invariant):**
if `checkRootGrid3D leafOK box grid = true`, then `Goal` holds on all of `box`. -/
theorem rootGrid3D_sound_valid {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {box : Box3D} {grid : RootGrid3D α} (hok : checkRootGrid3D leafOK box grid = true) :
    ∀ r β v, MemBox3D box r β v → Goal r β v := by
  simp only [checkRootGrid3D, band_eq_true] at hok
  obtain ⟨hrEnd, hbEnd, hvEnd, hgrid⟩ := hok
  obtain ⟨r0, r1, rrest, hrEq, hrLo, hrHi⟩ := checkPartEndpoints_unpack hrEnd
  obtain ⟨b0, b1, brest, hbEq, hbLo, hbHi⟩ := checkPartEndpoints_unpack hbEnd
  obtain ⟨v0, v1, vrest, hvEq, hvLo, hvHi⟩ := checkPartEndpoints_unpack hvEnd
  cases hres : checkGridR leafOK grid.bPart grid.vPart grid.rPart grid.trees with
  | none => rw [hres] at hgrid; exact absurd hgrid Bool.false_ne_true
  | some rem =>
    cases rem with
    | cons _ _ => rw [hres] at hgrid; exact absurd hgrid Bool.false_ne_true
    | nil =>
      intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
      exact checkGridR_sound hleaf hbEq hvEq grid.rPart grid.trees [] r0 r1 rrest hrEq hres
        r β v (le_trans hrLo hr1) (le_trans hr2 hrHi)
              (le_trans hbLo hb1) (le_trans hb2 hbHi)
              (le_trans hvLo hv1) (le_trans hv2 hvHi)

/-- **Cartesian root-grid soundness (`rootGrid3D_sound`).** -/
theorem rootGrid3D_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {box : Box3D} {grid : RootGrid3D α} (hok : checkRootGrid3D leafOK box grid = true) :
    ∀ r β v, MemBox3D box r β v → Goal r β v :=
  rootGrid3D_sound_valid (fun b p _ h => hleaf b p h) hok

/-! ## Contiguous `r`-Slab Forest Soundness (`slabCover3D_sound`) -/

private theorem checkSlabChain_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    (bLo bHi vLo vHi rEnd : QInt) :
    ∀ (slabs : List (Slab3D α)) (cur : QInt),
      checkSlabChain leafOK bLo bHi vLo vHi cur rEnd slabs = true →
      ∀ r β v, r ≤ rEnd.toReal →
        bLo.toReal ≤ β → β ≤ bHi.toReal →
        vLo.toReal ≤ v → v ≤ vHi.toReal →
        (r ≤ cur.toReal → Goal r β v) →
        Goal r β v := by
  intro slabs
  induction slabs with
  | nil =>
    intro cur hcheck r β v hrEnd _ _ _ _ hprev
    have hle : rEnd.toReal ≤ cur.toReal := (qLe_sound hcheck).2.2
    exact hprev (le_trans hrEnd hle)
  | cons s rest ih =>
    intro cur hcheck r β v hrEnd hb1 hb2 hv1 hv2 hprev
    simp only [checkSlabChain, band_eq_true] at hcheck
    obtain ⟨hlink, _, hgrid, hrest⟩ := hcheck
    have hlinkR : s.rLo.toReal ≤ cur.toReal := (qLe_sound hlink).2.2
    exact ih s.rHi hrest r β v hrEnd hb1 hb2 hv1 hv2 fun hr_le_shi => by
      rcases le_total r cur.toReal with hle | hge
      · exact hprev hle
      · exact rootGrid3D_sound_valid hleaf hgrid r β v
          ⟨le_trans hlinkR hge, hr_le_shi, hb1, hb2, hv1, hv2⟩

/-- **Contiguous `r`-slab forest soundness (with `boxValid` invariant):**
if `checkSlabCover3D leafOK domain slabs = true`, then `Goal` holds on all of `domain` with zero gaps. -/
theorem slabCover3D_sound_valid {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, boxValid b = true → leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {domain : Box3D} {slabs : List (Slab3D α)}
    (hok : checkSlabCover3D leafOK domain slabs = true) :
    ∀ r β v, MemBox3D domain r β v → Goal r β v := by
  cases slabs with
  | nil => simp [checkSlabCover3D] at hok
  | cons s rest =>
    simp only [checkSlabCover3D, band_eq_true] at hok
    obtain ⟨hstart, _, hgrid, hchain⟩ := hok
    have hstartR : s.rLo.toReal ≤ domain.rLo.toReal := (qLe_sound hstart).2.2
    intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
    exact checkSlabChain_sound hleaf domain.bLo domain.bHi domain.vLo domain.vHi domain.rHi
      rest s.rHi hchain r β v hr2 hb1 hb2 hv1 hv2 fun hr_le_shi =>
        rootGrid3D_sound_valid hleaf hgrid r β v
          ⟨le_trans hstartR hr1, hr_le_shi, hb1, hb2, hv1, hv2⟩

/-- **Contiguous `r`-slab forest soundness (`slabCover3D_sound`):**
contiguous union of certified slabs covers `[r_start, r_end] × [B_start, B_end] × [V_start, V_end]`
with zero gaps. -/
theorem slabCover3D_sound {α : Type} {leafOK : Box3D → α → Bool} {Goal : ℝ → ℝ → ℝ → Prop}
    (hleaf : ∀ b p, leafOK b p = true → ∀ r β v, MemBox3D b r β v → Goal r β v)
    {domain : Box3D} {slabs : List (Slab3D α)}
    (hok : checkSlabCover3D leafOK domain slabs = true) :
    ∀ r β v, MemBox3D domain r β v → Goal r β v :=
  slabCover3D_sound_valid (fun b p _ h => hleaf b p h) hok

/-! ## Sharded Cover Combinators (Zero Re-Checking Assembly) -/

private theorem checkIntervals1DChain_sound {P : ℝ → Prop} (hiEnd : QInt) :
    ∀ (ivs : List Interval1Q) (cur : QInt),
      checkIntervals1DChain cur hiEnd ivs = true →
      (∀ iv ∈ ivs, ∀ x, iv.lo.toReal ≤ x → x ≤ iv.hi.toReal → P x) →
      ∀ x, x ≤ hiEnd.toReal → (x ≤ cur.toReal → P x) → P x := by
  intro ivs
  induction ivs with
  | nil =>
    intro cur hcheck _ x hx hprev
    exact hprev (le_trans hx (qLe_sound hcheck).2.2)
  | cons iv rest ih =>
    intro cur hcheck hall x hx hprev
    simp only [checkIntervals1DChain, band_eq_true] at hcheck
    obtain ⟨hlink, _, hrest⟩ := hcheck
    have hlinkR : iv.lo.toReal ≤ cur.toReal := (qLe_sound hlink).2.2
    exact ih iv.hi hrest (fun iv' hiv' => hall iv' (List.mem_cons_of_mem iv hiv')) x hx fun hx_le => by
      rcases le_total x cur.toReal with hle | hge
      · exact hprev hle
      · exact hall iv (List.mem_cons_self ..) x (le_trans hlinkR hge) hx_le

/-- **1D sharded interval cover combinator:**
given a list of shard intervals verified contiguous by `checkIntervals1D loStart hiEnd ivs = true`
(via `decide +kernel` in `< 1 ms`) and independent shard proofs on each interval, concludes `P x`
for all `x ∈ [loStart, hiEnd]` with zero re-checking of shard payloads. -/
theorem intervals1D_sharded {P : ℝ → Prop} {loStart hiEnd : QInt} {ivs : List Interval1Q}
    (hok : checkIntervals1D loStart hiEnd ivs = true)
    (hshards : ∀ iv ∈ ivs, ∀ x, iv.lo.toReal ≤ x → x ≤ iv.hi.toReal → P x) :
    ∀ x, loStart.toReal ≤ x → x ≤ hiEnd.toReal → P x := by
  cases ivs with
  | nil => simp [checkIntervals1D] at hok
  | cons iv rest =>
    simp only [checkIntervals1D, band_eq_true] at hok
    obtain ⟨hstart, _, hchain⟩ := hok
    have hstartR : iv.lo.toReal ≤ loStart.toReal := (qLe_sound hstart).2.2
    intro x hx1 hx2
    exact checkIntervals1DChain_sound hiEnd rest iv.hi hchain
      (fun iv' hiv' => hshards iv' (List.mem_cons_of_mem iv hiv')) x hx2 fun hx_le =>
        hshards iv (List.mem_cons_self ..) x (le_trans hstartR hx1) hx_le

/-- **Sharded `r`-slab cover combinator (`slabCover3D_sharded`):**
splits a large 3D cover (e.g., `q9_cover`'s 37 slabs / 13,772 roots) into `S` independent shard
files covering `[iv.lo, iv.hi] × [bLo, bHi] × [vLo, vHi]`; the master file only verifies
`checkIntervals1D domain.rLo domain.rHi shards = true` (zero re-checking of leaf proofs). -/
theorem slabCover3D_sharded {Goal : ℝ → ℝ → ℝ → Prop}
    {domain : Box3D} {shards : List Interval1Q}
    (hok : checkIntervals1D domain.rLo domain.rHi shards = true)
    (hshards : ∀ iv ∈ shards, ∀ r β v,
      MemBox3D ⟨iv.lo, iv.hi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ r β v → Goal r β v) :
    ∀ r β v, MemBox3D domain r β v → Goal r β v := by
  intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
  exact intervals1D_sharded (P := fun r' => Goal r' β v) hok
    (fun iv hiv r' hr'1 hr'2 => hshards iv hiv r' β v ⟨hr'1, hr'2, hb1, hb2, hv1, hv2⟩)
    r hr1 hr2

/-- **Sharded `B`-axis cover combinator** (enables nested 2D/3D sharding within a single large `r`-slab). -/
theorem box3D_sharded_B {Goal : ℝ → ℝ → ℝ → Prop}
    {domain : Box3D} {shards : List Interval1Q}
    (hok : checkIntervals1D domain.bLo domain.bHi shards = true)
    (hshards : ∀ iv ∈ shards, ∀ r β v,
      MemBox3D ⟨domain.rLo, domain.rHi, iv.lo, iv.hi, domain.vLo, domain.vHi⟩ r β v → Goal r β v) :
    ∀ r β v, MemBox3D domain r β v → Goal r β v := by
  intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
  exact intervals1D_sharded (P := fun β' => Goal r β' v) hok
    (fun iv hiv β' hb'1 hb'2 => hshards iv hiv r β' v ⟨hr1, hr2, hb'1, hb'2, hv1, hv2⟩)
    β hb1 hb2

/-- **Sharded `V`-axis cover combinator** (enables nested 3D sharding along `V`). -/
theorem box3D_sharded_V {Goal : ℝ → ℝ → ℝ → Prop}
    {domain : Box3D} {shards : List Interval1Q}
    (hok : checkIntervals1D domain.vLo domain.vHi shards = true)
    (hshards : ∀ iv ∈ shards, ∀ r β v,
      MemBox3D ⟨domain.rLo, domain.rHi, domain.bLo, domain.bHi, iv.lo, iv.hi⟩ r β v → Goal r β v) :
    ∀ r β v, MemBox3D domain r β v → Goal r β v := by
  intro r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
  exact intervals1D_sharded (P := fun v' => Goal r β v') hok
    (fun iv hiv v' hv'1 hv'2 => hshards iv hiv r β v' ⟨hr1, hr2, hb1, hb2, hv'1, hv'2⟩)
    v hv1 hv2

/-- Recursive proof-carrying leaf predicate for sharded `PartTree3D` assembly. -/
def PartTree3D.AllLeaves {α : Type} (P : Box3D → α → Prop) : Box3D → PartTree3D α → Prop
  | box, .leaf payload => P box payload
  | box, .split axis mid lo hi =>
      PartTree3D.AllLeaves P (splitBoxLo axis mid box) lo ∧
      PartTree3D.AllLeaves P (splitBoxHi axis mid box) hi

/-- **Sharded `PartTree3D` combinator (`partTree3D_sharded`):**
a top-level skeleton tree whose leaves carry already-proved shard theorems immediately covers `box`
without re-evaluating any shard. -/
theorem partTree3D_sharded {α : Type} {Goal : ℝ → ℝ → ℝ → Prop} :
    ∀ (t : PartTree3D α) (box : Box3D),
      PartTree3D.AllLeaves (fun b _ => ∀ r β v, MemBox3D b r β v → Goal r β v) box t →
      ∀ r β v, MemBox3D box r β v → Goal r β v := by
  intro t
  induction t with
  | leaf p => intro box h; exact h
  | split axis mid lo hi ihlo ihhi =>
    intro box ⟨hlo, hhi⟩ r β v ⟨hr1, hr2, hb1, hb2, hv1, hv2⟩
    cases axis with
    | axisR =>
      rcases le_total r mid.toReal with hle | hge
      · exact ihlo _ hlo r β v ⟨hr1, hle, hb1, hb2, hv1, hv2⟩
      · exact ihhi _ hhi r β v ⟨hge, hr2, hb1, hb2, hv1, hv2⟩
    | axisB =>
      rcases le_total β mid.toReal with hle | hge
      · exact ihlo _ hlo r β v ⟨hr1, hr2, hb1, hle, hv1, hv2⟩
      · exact ihhi _ hhi r β v ⟨hr1, hr2, hge, hb2, hv1, hv2⟩
    | axisV =>
      rcases le_total v mid.toReal with hle | hge
      · exact ihlo _ hlo r β v ⟨hr1, hr2, hb1, hb2, hv1, hle⟩
      · exact ihhi _ hhi r β v ⟨hr1, hr2, hb1, hb2, hge, hv2⟩

/-! ## Smoke Tests (`decide +kernel`) -/

section SmokeTests

private def smokeDomain : Box3D :=
  ⟨⟨3, 20⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩

private def smokeLeafOK (b : Box3D) (_ : Unit) : Bool :=
  band (boxValid b) (qLe (qAdd b.rHi (qAdd b.bHi b.vHi)) ⟨3, 1⟩)

private def smokeSlab1 : Slab3D Unit :=
  ⟨⟨3, 20⟩, ⟨1, 2⟩,
    ⟨[⟨3, 20⟩, ⟨1, 2⟩], [⟨0, 1⟩, ⟨15, 16⟩], [⟨0, 1⟩, ⟨29, 32⟩],
      [.split .axisR ⟨1, 4⟩ (.leaf ()) (.leaf ())]⟩⟩

private def smokeSlab2 : Slab3D Unit :=
  ⟨⟨1, 2⟩, ⟨15, 16⟩,
    ⟨[⟨1, 2⟩, ⟨3, 4⟩, ⟨15, 16⟩], [⟨0, 1⟩, ⟨15, 16⟩], [⟨0, 1⟩, ⟨29, 32⟩],
      [.split .axisB ⟨1, 2⟩ (.leaf ()) (.leaf ()),
       .split .axisV ⟨1, 2⟩ (.leaf ()) (.leaf ())]⟩⟩

private theorem smoke_slabCover_ok :
    checkSlabCover3D smokeLeafOK smokeDomain [smokeSlab1, smokeSlab2] = true := by
  decide +kernel

private theorem smoke_leaf_sound :
    ∀ b p, smokeLeafOK b p = true → ∀ r β v, MemBox3D b r β v → r + β + v ≤ 3 := by
  intro b _ hok r β v ⟨_, hr2, _, hb2, _, hv2⟩
  rw [smokeLeafOK, band_eq_true] at hok
  obtain ⟨⟨_, hrv, _⟩, ⟨_, hbv, _⟩, ⟨_, hvv, _⟩⟩ := boxValid_sound hok.1
  have hle := (qLe_sound hok.2).2.2
  rw [qAdd_toReal hrv (qAdd_valid hbv hvv), qAdd_toReal hbv hvv] at hle
  have h3 : (QInt.mk 3 1).toReal = 3 := by simp [QInt.toReal]
  linarith

example : ∀ r β v, MemBox3D smokeDomain r β v → r + β + v ≤ 3 :=
  slabCover3D_sound smoke_leaf_sound smoke_slabCover_ok

private def smokeShardIvs : List Interval1Q :=
  [⟨⟨3, 20⟩, ⟨1, 2⟩⟩, ⟨⟨1, 2⟩, ⟨15, 16⟩⟩]

private theorem smoke_shards_ok :
    checkIntervals1D smokeDomain.rLo smokeDomain.rHi smokeShardIvs = true := by
  decide +kernel

private theorem smoke_shard1_ok :
    checkRootGrid3D smokeLeafOK ⟨⟨3, 20⟩, ⟨1, 2⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩ smokeSlab1.grid = true := by
  decide +kernel

private theorem smoke_shard2_ok :
    checkRootGrid3D smokeLeafOK ⟨⟨1, 2⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨15, 16⟩, ⟨0, 1⟩, ⟨29, 32⟩⟩ smokeSlab2.grid = true := by
  decide +kernel

example : ∀ r β v, MemBox3D smokeDomain r β v → r + β + v ≤ 3 := by
  refine slabCover3D_sharded smoke_shards_ok ?_
  intro iv hiv
  simp only [smokeShardIvs, List.mem_cons, List.not_mem_nil, or_false] at hiv
  rcases hiv with rfl | rfl
  · exact rootGrid3D_sound smoke_leaf_sound smoke_shard1_ok
  · exact rootGrid3D_sound smoke_leaf_sound smoke_shard2_ok

end SmokeTests

end YuQ9.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.KronSOSPolySound`: Soundness of `LDL^T` PSD & Multivariate Kronecker Packing

Proves over `ℝ` (strictly using standard axioms `{propext, Classical.choice, Quot.sound}`):
1. **Part (a) (`LDL^T` PSD):**
   * `checkLDLt_sound_fin`: `checkLDLt sQ Q L ds = true → ∀ v : Fin L.length → ℝ, 0 ≤ ∑ i j, (Q[i][j] : ℝ) * v i * v j`.
   * `checkLDLt_sound`: list-form quadratic form `0 ≤ evalQuadFormReal Q vs` for `vs.length = L.length`.
   * `checkLDLtLower_sound`: symmetric lower-triangular `LDL^T` PSD soundness.
2. **Part (b) (Multivariate Kronecker Packing):**
   * `checkPolyEqKron_sound_poly`, `checkPolyEqKron_sound`, `checkPolyEqKronAuto_sound`:
     single-GMP-integer Kronecker equality implies formal polynomial equality in `MvPolynomial (Fin k) ℤ`
     and pointwise equality `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`.
   * `checkNonnegKron_sound`, `checkNonnegKron_eval_nonneg`, `checkNonnegKronAuto_eval_nonneg`:
     single-`Nat.land` Kronecker bitmask check implies every multivariate coefficient `c_α ≥ 0`,
     hence `∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ evalReal k e x`.
   * `checkPosKron_sound`, `checkPosKronAuto_sound`: strict positivity of all in-box coefficients (`c_α ≥ 1`).
-/

set_option autoImplicit false

namespace YuQ9.Cert

open scoped BigOperators
open MvPolynomial

/-! ## Raw Primitive Rewrite Helpers -/

private theorem nat_add_rfl (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_rfl (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_rfl (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_rfl (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_pow_rfl (a b : Nat) : Nat.pow a b = a ^ b := rfl
private theorem nat_land_rfl (a b : Nat) : Nat.land a b = (a &&& b) := rfl
private theorem nat_shiftLeft_rfl (a s : Nat) : Nat.shiftLeft a s = a * 2 ^ s := Nat.shiftLeft_eq a s
private theorem int_add_rfl (a b : Int) : Int.add a b = a + b := rfl
private theorem int_sub_rfl (a b : Int) : Int.sub a b = a - b := rfl
private theorem int_mul_rfl (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_neg_rfl (a : Int) : Int.neg a = -a := rfl

theorem intPowFast_eq (a : Int) (n : Nat) : intPowFast a n = a ^ n := by
  match n with
  | 0 => simp [intPowFast]
  | 1 => simp [intPowFast]
  | 2 => simp [intPowFast, sq]
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    simp only [intPowFast, intPowAux_eq, pow_succ']

theorem getNatD_eq_getD : ∀ (l : List Nat) (i : Nat), getNatD l i = l.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, Nat.succ i => by
    simp [getNatD, getNatD_eq_getD xs i]

/-! ## Part (a): Soundness of Exact Integer `LDL^T` Positive-Semidefiniteness -/

/-- Safe matrix entry `(i, j)` of `Q : List (List Int)` (defaults to `0`). -/
def matGet (Q : List (List Int)) (i j : Nat) : Int :=
  (Q.getD i []).getD j 0

/-- Symmetric matrix entry from a lower-triangular matrix `QLower` (uses `(i, j)` if `j ≤ i`, else `(j, i)`). -/
def matGetLowerSym (QLower : List (List Int)) (i j : Nat) : Int :=
  if j ≤ i then matGet QLower i j else matGet QLower j i

private theorem allNonneg_sound : ∀ {ds : List Int}, allNonneg ds = true → ∀ d ∈ ds, (0 : Int) ≤ d
  | [], _ => fun _ h => nomatch h
  | d :: ds, h => by
    simp only [allNonneg, band_eq_true, intBle_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact allNonneg_sound h.2 x hx'

private theorem weightedDotAux_eq : ∀ (ds a b : List Int) (acc : Int),
    weightedDotAux ds a b acc =
      acc + ∑ k : Fin ds.length, ds[k] * (a.getD k.val 0) * (b.getD k.val 0)
  | [], a, b, acc => by simp [weightedDotAux]
  | d :: ds, [], b, acc => by
    simp only [weightedDotAux, List.getD_nil, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  | d :: ds, a :: as, [], acc => by
    simp only [weightedDotAux, List.getD_nil, mul_zero, Finset.sum_const_zero, add_zero]
  | d :: ds, a :: as, b :: bs, acc => by
    simp only [weightedDotAux, int_add_rfl, int_mul_rfl]
    rw [weightedDotAux_eq ds as bs (acc + d * (a * b))]
    have hsum : ∑ k : Fin (d :: ds).length, (d :: ds)[k] * (a :: as).getD k.val 0 * (b :: bs).getD k.val 0 =
        d * a * b + ∑ k : Fin ds.length, ds[k] * as.getD k.val 0 * bs.getD k.val 0 := by
      change ∑ k : Fin (ds.length + 1), (d :: ds)[k.val] * (a :: as).getD k.val 0 * (b :: bs).getD k.val 0 = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        List.getD_cons_zero, List.getD_cons_succ]
      rfl
    rw [hsum]
    ring

theorem weightedDot_eq (ds a b : List Int) :
    weightedDot ds a b = ∑ k : Fin ds.length, ds[k] * (a.getD k.val 0) * (b.getD k.val 0) := by
  simpa [weightedDot] using weightedDotAux_eq ds a b 0

theorem weightedDot_comm (ds a b : List Int) : weightedDot ds a b = weightedDot ds b a := by
  rw [weightedDot_eq, weightedDot_eq]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem checkLDLtRow_spec (sQ : Int) (ds lRow : List Int) :
    ∀ (qRow : List Int) (Lall : List (List Int)),
      checkLDLtRow sQ ds lRow qRow Lall = true →
      qRow.length = Lall.length ∧
      ∀ (j : Nat), j < Lall.length →
        sQ * qRow.getD j 0 = weightedDot ds lRow (Lall.getD j [])
  | [], [], _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | q :: qs, l2 :: ls, h => by
    simp only [checkLDLtRow, band_eq_true, intBeq_iff, int_mul_rfl] at h
    obtain ⟨hlen, hrest⟩ := checkLDLtRow_spec sQ ds lRow qs ls h.2
    refine ⟨by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact hrest j' (Nat.lt_of_succ_lt_succ hj)
  | [], _ :: _, h => by simp [checkLDLtRow] at h
  | _ :: _, [], h => by simp [checkLDLtRow] at h

private theorem checkLDLtRows_spec (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    ∀ (Q L : List (List Int)),
      checkLDLtRows sQ ds Lall Q L = true →
      Q.length = L.length ∧
      ∀ (i : Nat), i < L.length →
        (Q.getD i []).length = Lall.length ∧
        ∀ (j : Nat), j < Lall.length →
          sQ * matGet Q i j = weightedDot ds (L.getD i []) (Lall.getD j [])
  | [], [], _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | qRow :: qRows, lRow :: lRows, h => by
    simp only [checkLDLtRows, band_eq_true] at h
    obtain ⟨hrowLen, hrowEq⟩ := checkLDLtRow_spec sQ ds lRow qRow Lall h.1
    obtain ⟨hlen, hrest⟩ := checkLDLtRows_spec sQ ds Lall qRows lRows h.2
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      refine ⟨by simpa using hrowLen, fun j hj => ?_⟩
      simpa [matGet] using hrowEq j hj
    | succ i' =>
      obtain ⟨h1, h2⟩ := hrest i' (Nat.lt_of_succ_lt_succ hi)
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      simpa [matGet] using h2 j hj
  | [], _ :: _, h => by simp [checkLDLtRows] at h
  | _ :: _, [], h => by simp [checkLDLtRows] at h

/-- **Exact `LDL^T` Positive-Semidefiniteness Soundness (`checkLDLt_sound_fin`):**
if `checkLDLt sQ Q L ds = true`, then `Q` is `m × m` (`m = L.length`) and positive semidefinite:
`∀ v : Fin L.length → ℝ, 0 ≤ ∑ i, ∑ j, (matGet Q i j : ℝ) * v i * v j`. -/
theorem checkLDLt_sound_fin {sQ : Nat} {Q L : List (List Int)} {ds : List Int}
    (hok : checkLDLt sQ Q L ds = true) (v : Fin L.length → ℝ) :
    0 ≤ ∑ i : Fin L.length, ∑ j : Fin L.length, (matGet Q i.val j.val : ℝ) * v i * v j := by
  simp only [checkLDLt, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hsQpos, hds, hrows⟩ := hok
  have hds_nn : ∀ k : Fin ds.length, (0 : ℝ) ≤ (ds[k] : ℝ) := fun k => by
    exact_mod_cast allNonneg_sound hds ds[k] (List.getElem_mem k.isLt)
  obtain ⟨_, hentry⟩ := checkLDLtRows_spec (Int.ofNat sQ) ds L Q L hrows
  have hsQr : (0 : ℝ) < (sQ : ℝ) := by exact_mod_cast hsQpos
  have hscaled : (sQ : ℝ) * ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGet Q i.val j.val : ℝ) * v i * v j =
      ∑ k : Fin ds.length, (ds[k] : ℝ) *
        (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : Fin L.length,
        (sQ : ℝ) * ∑ j : Fin L.length, (matGet Q i.val j.val : ℝ) * v i * v j =
        ∑ j : Fin L.length, ∑ k : Fin ds.length,
          (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
            (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqZ := (hentry i.val i.isLt).2 j.val j.isLt
      rw [weightedDot_eq] at heqZ
      have heqR : (sQ : ℝ) * (matGet Q i.val j.val : ℝ) =
          ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
            ((L.getD j.val []).getD k.val 0 : ℝ) := by
        have hcast : ((Int.ofNat sQ * matGet Q i.val j.val : Int) : ℝ) =
            ((∑ k : Fin ds.length, ds[k] * (L.getD i.val []).getD k.val 0 *
              (L.getD j.val []).getD k.val 0 : Int) : ℝ) := congrArg (Int.cast : Int → ℝ) heqZ
        simpa [Int.ofNat_eq_natCast] using hcast
      calc (sQ : ℝ) * ((matGet Q i.val j.val : ℝ) * v i * v j)
          = ((sQ : ℝ) * (matGet Q i.val j.val : ℝ)) * (v i * v j) := by ring
        _ = (∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ)) * (v i * v j) := by rw [heqR]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ) * (v i * v j) := by rw [Finset.sum_mul]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
            refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin L.length, ∑ j : Fin L.length, ∑ k : Fin ds.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j)
        = ∑ i : Fin L.length, ∑ k : Fin ds.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin ds.length, ∑ i : Fin L.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := Finset.sum_comm
      _ = ∑ k : Fin ds.length, (ds[k] : ℝ) *
            (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_nn : 0 ≤ ∑ k : Fin ds.length, (ds[k] : ℝ) *
      (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hds_nn k) (sq_nonneg _)
  nlinarith

/-- Check that `Q` has exact square dimensions `L.length × L.length` whenever `checkLDLt` succeeds. -/
theorem checkLDLt_dims {sQ : Nat} {Q L : List (List Int)} {ds : List Int}
    (hok : checkLDLt sQ Q L ds = true) :
    Q.length = L.length ∧ ∀ i < L.length, (Q.getD i []).length = L.length := by
  simp only [checkLDLt, band_eq_true] at hok
  obtain ⟨hlen, hentry⟩ := checkLDLtRows_spec (Int.ofNat sQ) ds L Q L hok.2.2
  exact ⟨hlen, fun i hi => (hentry i hi).1⟩

private theorem checkLDLtLowerRow_spec (sQ : Int) (ds lRow : List Int) :
    ∀ (cnt : Nat) (qRow : List Int) (Lall : List (List Int)),
      checkLDLtLowerRow sQ ds lRow cnt qRow Lall = true →
      cnt ≤ Lall.length ∧
      ∀ (j : Nat), j < cnt → sQ * qRow.getD j 0 = weightedDot ds lRow (Lall.getD j [])
  | 0, [], _, _ => ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | Nat.succ k, q :: qs, l2 :: ls, h => by
    simp only [checkLDLtLowerRow, band_eq_true, intBeq_iff, int_mul_rfl] at h
    obtain ⟨hle, hrest⟩ := checkLDLtLowerRow_spec sQ ds lRow k qs ls h.2
    refine ⟨Nat.succ_le_succ hle, fun j hj => ?_⟩
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact hrest j' (Nat.lt_of_succ_lt_succ hj)
  | 0, _ :: _, _, h => by simp [checkLDLtLowerRow] at h
  | Nat.succ _, [], _, h => by simp [checkLDLtLowerRow] at h
  | Nat.succ _, _ :: _, [], h => by simp [checkLDLtLowerRow] at h

private theorem checkLDLtLowerRows_spec (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    ∀ (idx : Nat) (Q L : List (List Int)),
      checkLDLtLowerRows sQ ds Lall idx Q L = true →
      Q.length = L.length ∧
      ∀ (i : Nat), i < L.length →
        ∀ (j : Nat), j ≤ idx + i →
          sQ * matGet Q i j = weightedDot ds (L.getD i []) (Lall.getD j [])
  | _, [], [], _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | idx, qRow :: qRows, lRow :: lRows, h => by
    simp only [checkLDLtLowerRows, band_eq_true, nat_add_rfl] at h
    obtain ⟨_, hrow⟩ := checkLDLtLowerRow_spec sQ ds lRow (idx + 1) qRow Lall h.1
    obtain ⟨hlen, hrest⟩ := checkLDLtLowerRows_spec sQ ds Lall (idx + 1) qRows lRows h.2
    refine ⟨by simp [hlen], fun i hi j hj => ?_⟩
    cases i with
    | zero =>
      have hlt : j < idx + 1 := by omega
      simpa [matGet] using hrow j hlt
    | succ i' =>
      have hj' : j ≤ idx + 1 + i' := by omega
      simpa [matGet] using hrest i' (Nat.lt_of_succ_lt_succ hi) j hj'
  | _, [], _ :: _, h => by simp [checkLDLtLowerRows] at h
  | _, _ :: _, [], h => by simp [checkLDLtLowerRows] at h

/-- **Lower-Triangular `LDL^T` Positive-Semidefiniteness Soundness (`checkLDLtLower_sound`):**
if `checkLDLtLower sQ QLower L ds = true`, then the symmetrized matrix `matGetLowerSym QLower`
is positive semidefinite over `ℝ`. -/
theorem checkLDLtLower_sound {sQ : Nat} {QLower L : List (List Int)} {ds : List Int}
    (hok : checkLDLtLower sQ QLower L ds = true) (v : Fin L.length → ℝ) :
    0 ≤ ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j := by
  simp only [checkLDLtLower, band_eq_true, Nat.blt_eq] at hok
  obtain ⟨hsQpos, hds, hrows⟩ := hok
  have hds_nn : ∀ k : Fin ds.length, (0 : ℝ) ≤ (ds[k] : ℝ) := fun k => by
    exact_mod_cast allNonneg_sound hds ds[k] (List.getElem_mem k.isLt)
  obtain ⟨_, hentry⟩ := checkLDLtLowerRows_spec (Int.ofNat sQ) ds L 0 QLower L hrows
  have hsym : ∀ (i j : Fin L.length),
      Int.ofNat sQ * matGetLowerSym QLower i.val j.val =
        weightedDot ds (L.getD i.val []) (L.getD j.val []) := by
    intro i j
    unfold matGetLowerSym
    split_ifs with hji
    · exact hentry i.val i.isLt j.val (by omega)
    · rw [weightedDot_comm]
      exact hentry j.val j.isLt i.val (by omega)
  have hsQr : (0 : ℝ) < (sQ : ℝ) := by exact_mod_cast hsQpos
  have hscaled : (sQ : ℝ) * ∑ i : Fin L.length, ∑ j : Fin L.length,
      (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j =
      ∑ k : Fin ds.length, (ds[k] : ℝ) *
        (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
    rw [Finset.mul_sum]
    have h1 : ∀ i : Fin L.length,
        (sQ : ℝ) * ∑ j : Fin L.length, (matGetLowerSym QLower i.val j.val : ℝ) * v i * v j =
        ∑ j : Fin L.length, ∑ k : Fin ds.length,
          (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
            (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heqZ := hsym i j
      rw [weightedDot_eq] at heqZ
      have heqR : (sQ : ℝ) * (matGetLowerSym QLower i.val j.val : ℝ) =
          ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
            ((L.getD j.val []).getD k.val 0 : ℝ) := by
        have hcast := congrArg (Int.cast : Int → ℝ) heqZ
        simpa [Int.ofNat_eq_natCast] using hcast
      calc (sQ : ℝ) * ((matGetLowerSym QLower i.val j.val : ℝ) * v i * v j)
          = ((sQ : ℝ) * (matGetLowerSym QLower i.val j.val : ℝ)) * (v i * v j) := by ring
        _ = (∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ)) * (v i * v j) := by rw [heqR]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * ((L.getD i.val []).getD k.val 0 : ℝ) *
              ((L.getD j.val []).getD k.val 0 : ℝ) * (v i * v j) := by rw [Finset.sum_mul]
        _ = ∑ k : Fin ds.length, (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
            refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [h1]
    calc ∑ i : Fin L.length, ∑ j : Fin L.length, ∑ k : Fin ds.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j)
        = ∑ i : Fin L.length, ∑ k : Fin ds.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin ds.length, ∑ i : Fin L.length, ∑ j : Fin L.length,
            (ds[k] : ℝ) * (((L.getD i.val []).getD k.val 0 : ℝ) * v i) *
              (((L.getD j.val []).getD k.val 0 : ℝ) * v j) := Finset.sum_comm
      _ = ∑ k : Fin ds.length, (ds[k] : ℝ) *
            (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_nn : 0 ≤ ∑ k : Fin ds.length, (ds[k] : ℝ) *
      (∑ i : Fin L.length, ((L.getD i.val []).getD k.val 0 : ℝ) * v i) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hds_nn k) (sq_nonneg _)
  nlinarith

/-! ## Part (b): Univariate Base-`X` Digit & Kronecker Lemmas -/

/-- Integer base-`X` evaluation `∑_k l_k * X^k`. -/
def ieval (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + X * ieval X l

@[simp] theorem ieval_nil (X : ℤ) : ieval X [] = 0 := rfl
@[simp] theorem ieval_cons (X a : ℤ) (l : List ℤ) : ieval X (a :: l) = a + X * ieval X l := rfl

theorem ieval_eq_sum (X : ℤ) : ∀ (l : List ℤ),
    ieval X l = ∑ j : Fin l.length, l[j] * X ^ j.val
  | [] => by simp
  | a :: l => by
    rw [ieval_cons, ieval_eq_sum X l]
    have hsum : ∑ j : Fin (a :: l).length, (a :: l)[j] * X ^ j.val =
        a + X * ∑ j : Fin l.length, l[j] * X ^ j.val := by
      change ∑ j : Fin (l.length + 1), (a :: l)[j.val] * X ^ j.val = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
        pow_zero, mul_one, pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      change l[j.val] * (X * X ^ j.val) = X * (l[j.val] * X ^ j.val)
      ring
    exact hsum.symm

/-- **Univariate Kronecker uniqueness:** if `ieval X l = 0` and every `|c| < X`, then every `c = 0`. -/
theorem eq_zero_of_ieval_zero {X : ℤ} (hX : 0 < X) :
    ∀ (l : List ℤ), ieval X l = 0 → (∀ c ∈ l, |c| < X) → ∀ c ∈ l, c = 0
  | [], _, _ => fun _ hc => nomatch hc
  | a :: l, h0, hbd => by
    rw [ieval_cons] at h0
    have ha := hbd a (List.mem_cons_self ..)
    rw [abs_lt] at ha
    have hr0 : ieval X l = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ieval X l ≤ -1 := by omega
        have : X * ieval X l ≤ -X := by nlinarith
        linarith
      · have hge : 1 ≤ ieval X l := by omega
        have : X ≤ X * ieval X l := by nlinarith
        linarith
    have ha0 : a = 0 := by rw [hr0, mul_zero, add_zero] at h0; exact h0
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ha0
    · exact eq_zero_of_ieval_zero hX l hr0 (fun y hy => hbd y (List.mem_cons_of_mem a hy)) c hc'

/-- **Digit nonnegativity lemma:** if `(W : ℤ) = ieval (2 * h) l` with `-h ≤ f < 2 * h` for all
`f ∈ l`, and bit `h` of every base-`(2 * h)` digit of `W` below `l.length` is `0`, then every `f ≥ 0`. -/
theorem digits_nonneg {h : ℕ} (hh : 0 < h) :
    ∀ (l : List ℤ) (W : ℕ), (W : ℤ) = ieval (2 * h) l →
      (∀ f ∈ l, -(h : ℤ) ≤ f ∧ f < 2 * h) →
      (∀ k < l.length, W / (2 * h) ^ k / h % 2 = 0) →
      ∀ f ∈ l, 0 ≤ f := by
  intro l
  induction l with
  | nil => intro W _ _ _ f hf; simp at hf
  | cons a l ih =>
    intro W hW hbd hbits
    obtain ⟨ha1, ha2⟩ := hbd a (List.mem_cons_self ..)
    have h0 := hbits 0 (by simp)
    simp only [pow_zero, Nat.div_one] at h0
    rw [ieval_cons] at hW
    have hh' : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    have ha : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      have hW'1 : 1 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ 0 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ 0 := by nlinarith
        linarith
      obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = ieval (2 * h) l - 1 :=
        ⟨(ieval (2 * h) l - 1).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = a + 2 * h :=
        ⟨(a + 2 * h).toNat, Int.toNat_of_nonneg (by linarith)⟩
      have hWn : W = r + h * (2 * q) := by
        have : (W : ℤ) = r + h * (2 * q) := by rw [hW, hr, hq]; ring
        exact_mod_cast this
      have hr1 : h ≤ r := by
        have : (h : ℤ) ≤ r := by rw [hr]; linarith
        exact_mod_cast this
      have hr2 : r < 2 * h := by
        have : (r : ℤ) < 2 * h := by rw [hr]; linarith
        exact_mod_cast this
      have hdiv : W / h = r / h + 2 * q := by rw [hWn, Nat.add_mul_div_left _ _ hh]
      have hrh : r / h = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hdiv, hrh] at h0
      omega
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ha
    · have hW'0 : 0 ≤ ieval (2 * h) l := by
        by_contra hc
        push Not at hc
        have h1 : ieval (2 * (h : ℤ)) l ≤ -1 := by omega
        have h2 : (2 * (h : ℤ)) * ieval (2 * h) l ≤ -(2 * h) := by nlinarith
        linarith
      obtain ⟨w', hw'⟩ : ∃ w' : ℕ, (w' : ℤ) = ieval (2 * h) l :=
        ⟨(ieval (2 * h) l).toNat, Int.toNat_of_nonneg hW'0⟩
      obtain ⟨an, han⟩ : ∃ an : ℕ, (an : ℤ) = a := ⟨a.toNat, Int.toNat_of_nonneg ha⟩
      have hWn : W = an + 2 * h * w' := by
        have : (W : ℤ) = an + 2 * h * w' := by rw [hW, han, hw']
        exact_mod_cast this
      have han2 : an < 2 * h := by
        have : (an : ℤ) < 2 * h := by rw [han]; exact ha2
        exact_mod_cast this
      have hdivX : W / (2 * h) = w' := by
        rw [hWn, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt han2, zero_add]
      refine ih w' hw' (fun g hg => hbd g (List.mem_cons_of_mem a hg)) (fun k hk => ?_) f hf'
      have hb := hbits (k + 1) (by simp; omega)
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdivX] at hb
      exact hb

/-- All-ones number `∑_{j < K} X^j`. -/
def onesN (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | K + 1 => 1 + X * onesN X K

private theorem onesN_mul_sub_one (X : ℕ) (hX : 1 ≤ X) : ∀ K : ℕ, onesN X K * (X - 1) + 1 = X ^ K
  | 0 => by simp [onesN]
  | K + 1 => by
    have ih := onesN_mul_sub_one X hX K
    simp only [onesN, pow_succ]
    zify [hX] at ih ⊢
    have h1 : ((X : ℤ) ^ K) = (onesN X K : ℤ) * ((X : ℤ) - 1) + 1 := by rw [← ih]
    rw [h1]
    ring

theorem onesMask_eq_onesN {B : ℕ} (hB : 1 ≤ B) (K : ℕ) :
    onesMask B K = onesN (2 ^ B) K := by
  unfold onesMask
  simp only [nat_div_rfl, nat_sub_rfl, nat_mul_rfl, nat_shiftLeft_rfl, one_mul]
  have h2 : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h := onesN_mul_sub_one (2 ^ B) (by omega) K
  rw [← pow_mul] at h
  apply Nat.div_eq_of_eq_mul_left (by omega)
  omega

private theorem onesN_div_pow {X : ℕ} (hX : 2 ≤ X) :
    ∀ (k K : ℕ), k ≤ K → onesN X K / X ^ k = onesN X (K - k)
  | 0, K, _ => by simp
  | k + 1, K, hK => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 : onesN X (K' + 1) / X = onesN X K' := by
      show (1 + X * onesN X K') / X = onesN X K'
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1, onesN_div_pow hX k K' (by omega), Nat.add_sub_add_right]

private theorem onesN_odd {X : ℕ} (hX : 2 ∣ X) : ∀ K, 1 ≤ K → onesN X K % 2 = 1 := by
  intro K hK
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨c, rfl⟩ := hX
  show (1 + 2 * c * onesN (2 * c) K') % 2 = 1
  rw [mul_assoc, Nat.add_mul_mod_self_left]

private theorem two_mul_two_pow_pred {B : ℕ} (hB : 1 ≤ B) : 2 * 2 ^ (B - 1) = 2 ^ B := by
  rw [← pow_succ']
  congr 1
  omega

theorem bits_of_land_topMask {B K : ℕ} (hB : 1 ≤ B) {z : ℕ}
    (hz : Nat.land z (topMask B K) = 0) :
    ∀ k < K, z / (2 ^ B) ^ k / 2 ^ (B - 1) % 2 = 0 := by
  rw [nat_land_rfl, topMask, nat_shiftLeft_rfl, nat_sub_rfl, onesMask_eq_onesN hB] at hz
  intro k hk
  have hX : 2 ≤ 2 ^ B := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have hpow : 2 ^ (B * k + (B - 1)) = 2 ^ (B - 1) * (2 ^ B) ^ k := by
    rw [pow_add, pow_mul, mul_comm]
  have htop : (onesN (2 ^ B) K * 2 ^ (B - 1)).testBit (B * k + (B - 1)) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, hpow, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by positivity), onesN_div_pow hX k K hk.le]
    exact onesN_odd ⟨2 ^ (B - 1), (two_mul_two_pow_pred hB).symm⟩ (K - k) (by omega)
  have hzb : z.testBit (B * k + (B - 1)) = false := by
    have := congrArg (fun n => n.testBit (B * k + (B - 1))) hz
    simp only [Nat.testBit_and, Nat.zero_testBit, htop, Bool.and_true] at this
    exact this
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, hpow, mul_comm,
    ← Nat.div_div_eq_div_mul] at hzb
  rcases Nat.mod_two_eq_zero_or_one (z / (2 ^ B) ^ k / 2 ^ (B - 1)) with h | h
  · exact h
  · exact absurd h hzb

private theorem onesN_cast (X : ℕ) : ∀ K, ((onesN X K : ℕ) : ℤ) = ieval X (List.replicate K 1)
  | 0 => rfl
  | K + 1 => by simp [onesN, List.replicate_succ, ieval_cons, onesN_cast X K]

private theorem ieval_map_sub_one (X : ℤ) : ∀ l : List ℤ,
    ieval X (l.map (· - 1)) = ieval X l - ieval X (List.replicate l.length 1)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, ieval_cons, List.length_cons, List.replicate_succ, ieval_map_sub_one X l]
    ring

theorem nonneg_of_digit_test {B : ℕ} (hB : 1 ≤ B) (l : List ℤ) {M : ℕ} (hM : 4 * M < 2 ^ B)
    (hl : ∀ e ∈ l, |e| ≤ M) {z : ℕ}
    (hz : (z : ℤ) = ieval (2 ^ B) l)
    (hand : Nat.land z (topMask B l.length) = 0) :
    ∀ e ∈ l, 0 ≤ e := by
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have h2 := two_mul_two_pow_pred hB
  have h2z : (2 : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast h2
  refine digits_nonneg hh l z ?_ ?_ ?_
  · rw [h2z]; exact hz
  · intro f hf
    have hb := hl f hf
    rw [abs_le] at hb
    have hMz : (4 : ℤ) * (M : ℤ) < 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by rw [h2z]; exact_mod_cast hM
    constructor <;> linarith
  · intro k hk
    rw [h2]
    exact bits_of_land_topMask hB hand k hk

theorem pos_of_digit_test {B : ℕ} (hB : 1 ≤ B) (l : List ℤ) {M : ℕ} (hM : 4 * M < 2 ^ B)
    (hl : ∀ e ∈ l, |e| ≤ M) {z : ℕ}
    (hz : ieval (2 ^ B) l - (onesMask B l.length : ℕ) = z)
    (hand : Nat.land z (topMask B l.length) = 0) :
    ∀ e ∈ l, 1 ≤ e := by
  have hh : 0 < 2 ^ (B - 1) := by positivity
  have h2 := two_mul_two_pow_pred hB
  have h2z : (2 : ℤ) * ((2 ^ (B - 1) : ℕ) : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast h2
  have hdig := digits_nonneg hh (l.map (· - 1)) z ?_ ?_ ?_
  · intro e he
    have := hdig (e - 1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    linarith
  · rw [← hz, h2z, ieval_map_sub_one, onesMask_eq_onesN hB, onesN_cast]
    push_cast
    rfl
  · intro f hf
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have hb := hl e he
    rw [abs_le] at hb
    have hMz : (4 : ℤ) * (M : ℤ) < 2 * ((2 ^ (B - 1) : ℕ) : ℤ) := by rw [h2z]; exact_mod_cast hM
    constructor <;> linarith
  · intro k hk
    rw [List.length_map] at hk
    rw [h2]
    exact bits_of_land_topMask hB hand k hk

/-! ## Multivariate Polynomial Semantics `toMvPoly` & `evalReal` -/

/-- Convert a sparse term list to `MvPolynomial (Fin k) ℤ`. -/
noncomputable def sparseToMvPoly (k : Nat) : List (Int × List Nat) → MvPolynomial (Fin k) ℤ
  | [] => 0
  | (c, exps) :: ts =>
    MvPolynomial.C c * (∏ i : Fin k, (MvPolynomial.X i) ^ (getNatD exps i.val)) +
      sparseToMvPoly k ts

/-- Formal integer multivariate polynomial represented by `e : PolyExpr` in `k` variables. -/
noncomputable def toMvPoly (k : Nat) : PolyExpr → MvPolynomial (Fin k) ℤ
  | .const c => MvPolynomial.C c
  | .var idx => if h : idx < k then MvPolynomial.X ⟨idx, h⟩ else 0
  | .neg e => -toMvPoly k e
  | .add e1 e2 => toMvPoly k e1 + toMvPoly k e2
  | .sub e1 e2 => toMvPoly k e1 - toMvPoly k e2
  | .mul e1 e2 => toMvPoly k e1 * toMvPoly k e2
  | .pow e n => (toMvPoly k e) ^ n
  | .sparse ts => sparseToMvPoly k ts

/-- Real-valued evaluation of `e : PolyExpr` at `x : Fin k → ℝ`. -/
noncomputable def evalReal (k : Nat) (e : PolyExpr) (x : Fin k → ℝ) : ℝ :=
  MvPolynomial.aeval x (toMvPoly k e)

@[simp] theorem evalReal_const (k : Nat) (c : Int) (x : Fin k → ℝ) :
    evalReal k (.const c) x = (c : ℝ) := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_var {k idx : Nat} (h : idx < k) (x : Fin k → ℝ) :
    evalReal k (.var idx) x = x ⟨idx, h⟩ := by
  simp [evalReal, toMvPoly, h]

@[simp] theorem evalReal_neg (k : Nat) (e : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.neg e) x = -evalReal k e x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_add (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.add e1 e2) x = evalReal k e1 x + evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_sub (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.sub e1 e2) x = evalReal k e1 x - evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_mul (k : Nat) (e1 e2 : PolyExpr) (x : Fin k → ℝ) :
    evalReal k (.mul e1 e2) x = evalReal k e1 x * evalReal k e2 x := by
  simp [evalReal, toMvPoly]

@[simp] theorem evalReal_pow (k : Nat) (e : PolyExpr) (n : Nat) (x : Fin k → ℝ) :
    evalReal k (.pow e n) x = (evalReal k e x) ^ n := by
  simp [evalReal, toMvPoly]

theorem evalReal_sparse_nil (k : Nat) (x : Fin k → ℝ) :
    evalReal k (.sparse []) x = 0 := by
  simp [evalReal, toMvPoly, sparseToMvPoly]

theorem evalReal_sparse_cons (k : Nat) (c : Int) (exps : List Nat) (ts : List (Int × List Nat))
    (x : Fin k → ℝ) :
    evalReal k (.sparse ((c, exps) :: ts)) x =
      (c : ℝ) * (∏ i : Fin k, (x i) ^ (getNatD exps i.val)) + evalReal k (.sparse ts) x := by
  simp [evalReal, toMvPoly, sparseToMvPoly, map_prod]

/-! ## `L_1`-Norm Majorant Bounds -/

/-- `L_1`-norm `∑_m |coeff m f|` of a multivariate integer polynomial. -/
noncomputable def l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

theorem coeff_natAbs_le_l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) (m : Fin k →₀ ℕ) :
    (f.coeff m).natAbs ≤ l1Norm f := by
  by_cases hm : m ∈ f.support
  · exact Finset.single_le_sum (f := fun s => (f.coeff s).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    exact Nat.zero_le _

theorem coeff_abs_le_l1Norm {k : Nat} (f : MvPolynomial (Fin k) ℤ) (m : Fin k →₀ ℕ) :
    |f.coeff m| ≤ (l1Norm f : ℤ) := by
  have h : (f.coeff m).natAbs ≤ l1Norm f := coeff_natAbs_le_l1Norm f m
  have habs : |f.coeff m| = ((f.coeff m).natAbs : ℤ) := Int.abs_eq_natAbs (f.coeff m)
  rw [habs]
  exact_mod_cast h

private theorem l1Norm_zero (k : Nat) : l1Norm (0 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [l1Norm]

private theorem l1Norm_C {k : Nat} (c : ℤ) : l1Norm (MvPolynomial.C c : MvPolynomial (Fin k) ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    rw [MvPolynomial.support_C, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_C, if_pos rfl]

private theorem l1Norm_X {k : Nat} (i : Fin k) : l1Norm (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) = 1 := by
  unfold l1Norm
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem l1Norm_neg {k : Nat} (f : MvPolynomial (Fin k) ℤ) : l1Norm (-f) = l1Norm f := by
  unfold l1Norm
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

private theorem l1Norm_eq_sum_of_subset {k : Nat} (f : MvPolynomial (Fin k) ℤ)
    {S : Finset (Fin k →₀ ℕ)} (hS : f.support ⊆ S) :
    l1Norm f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold l1Norm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  rfl

private theorem l1Norm_add_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  have hsub : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [l1Norm_eq_sum_of_subset (f + g) hsub,
      l1Norm_eq_sum_of_subset f Finset.subset_union_left,
      l1Norm_eq_sum_of_subset g Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

private theorem l1Norm_sub_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f - g) ≤ l1Norm f + l1Norm g := by
  rw [sub_eq_add_neg]
  exact (l1Norm_add_le f (-g)).trans (by rw [l1Norm_neg])

private theorem l1Norm_monomial {k : Nat} (m : Fin k →₀ ℕ) (c : ℤ) :
    l1Norm (MvPolynomial.monomial m c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1Norm]
  · unfold l1Norm
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private theorem l1Norm_sum_le {k : Nat} {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (F : ι → MvPolynomial (Fin k) ℤ) :
    l1Norm (∑ x ∈ S, F x) ≤ ∑ x ∈ S, l1Norm (F x) := by
  induction S using Finset.induction_on with
  | empty => simp [l1Norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem l1Norm_monomial_mul_le {k : Nat} (a : Fin k →₀ ℕ) (c : ℤ)
    (g : MvPolynomial (Fin k) ℤ) :
    l1Norm (MvPolynomial.monomial a c * g) ≤ c.natAbs * l1Norm g := by
  classical
  have h1 : MvPolynomial.monomial a c * g =
      ∑ b ∈ g.support, MvPolynomial.monomial (a + b) (c * g.coeff b) := by
    conv_lhs => rw [g.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MvPolynomial.monomial_mul]
  rw [h1]
  refine (l1Norm_sum_le g.support _).trans (le_of_eq ?_)
  change ∑ b ∈ g.support, l1Norm (MvPolynomial.monomial (a + b) (c * g.coeff b)) =
    c.natAbs * ∑ b ∈ g.support, (g.coeff b).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [l1Norm_monomial, Int.natAbs_mul]

private theorem l1Norm_mul_le {k : Nat} (f g : MvPolynomial (Fin k) ℤ) :
    l1Norm (f * g) ≤ l1Norm f * l1Norm g := by
  classical
  have h1 : f * g = ∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) * g := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.sum_mul]
  rw [h1]
  calc l1Norm (∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) * g)
      ≤ ∑ a ∈ f.support, l1Norm (MvPolynomial.monomial a (f.coeff a) * g) := l1Norm_sum_le _ _
    _ ≤ ∑ a ∈ f.support, (f.coeff a).natAbs * l1Norm g :=
        Finset.sum_le_sum fun a _ => l1Norm_monomial_mul_le a (f.coeff a) g
    _ = l1Norm f * l1Norm g := by rw [← Finset.sum_mul]; rfl

private theorem l1Norm_pow_le {k : Nat} (f : MvPolynomial (Fin k) ℤ) :
    ∀ n : Nat, l1Norm (f ^ n) ≤ (l1Norm f) ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    have : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
    rw [this, l1Norm_C]
    rfl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (l1Norm_mul_le (f ^ n) f).trans (Nat.mul_le_mul_right _ (l1Norm_pow_le f n))

private theorem l1Norm_prod_X_pow {k : Nat} (exps : List Nat) :
    l1Norm (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 := by
  have hprod : ∀ (S : Finset (Fin k)),
      l1Norm (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      have : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
      rw [this, l1Norm_C]
      rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hX : l1Norm ((MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ^ (getNatD exps a.val)) ≤ 1 := by
        have := l1Norm_pow_le (MvPolynomial.X a : MvPolynomial (Fin k) ℤ) (getNatD exps a.val)
        rw [l1Norm_X, one_pow] at this
        exact this
      have hmul : l1Norm ((MvPolynomial.X a : MvPolynomial (Fin k) ℤ) ^ (getNatD exps a.val)) *
          l1Norm (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) ≤ 1 :=
        (Nat.mul_le_mul hX ih).trans (by decide)
      exact (l1Norm_mul_le _ _).trans hmul
  exact hprod Finset.univ

private theorem sparseMajAux_eq : ∀ (ts : List (Int × List Nat)) (acc : Nat),
    sparseMajAux ts acc = acc + sparseMajAux ts 0
  | [], acc => by simp [sparseMajAux]
  | (c, _) :: ts, acc => by
    simp only [sparseMajAux, nat_add_rfl, zero_add]
    rw [sparseMajAux_eq ts (acc + c.natAbs), sparseMajAux_eq ts c.natAbs]
    omega

private theorem l1Norm_sparseToMvPoly (k : Nat) :
    ∀ (ts : List (Int × List Nat)), l1Norm (sparseToMvPoly k ts) ≤ sparseMajAux ts 0
  | [] => by simp [sparseToMvPoly, sparseMajAux, l1Norm_zero]
  | (c, exps) :: ts => by
    simp only [sparseToMvPoly, sparseMajAux, nat_add_rfl, zero_add]
    rw [sparseMajAux_eq ts c.natAbs]
    have hterm : l1Norm (MvPolynomial.C c * ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^
        (getNatD exps i.val)) ≤ c.natAbs := by
      have h1 := l1Norm_mul_le (MvPolynomial.C c)
        (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val))
      rw [l1Norm_C] at h1
      exact h1.trans ((Nat.mul_le_mul_left _ (l1Norm_prod_X_pow exps)).trans (by rw [Nat.mul_one]))
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add hterm (l1Norm_sparseToMvPoly k ts))

/-- **Exact `L_1`-norm majorant soundness (`l1Norm_le_evalMaj`):**
for any `PolyExpr` `e` and any variable count `k`, `l1Norm (toMvPoly k e) ≤ evalMaj e`. -/
theorem l1Norm_le_evalMaj (k : Nat) : ∀ (e : PolyExpr), l1Norm (toMvPoly k e) ≤ evalMaj e
  | .const c => by rw [toMvPoly, evalMaj, l1Norm_C]
  | .var idx => by
    simp only [toMvPoly, evalMaj]
    split_ifs
    · rw [l1Norm_X]
    · rw [l1Norm_zero]; omega
  | .neg e => by
    simp only [toMvPoly, evalMaj, l1Norm_neg]
    exact l1Norm_le_evalMaj k e
  | .add e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_add_rfl]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .sub e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_add_rfl]
    exact (l1Norm_sub_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .mul e1 e2 => by
    simp only [toMvPoly, evalMaj, nat_mul_rfl]
    exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul (l1Norm_le_evalMaj k e1) (l1Norm_le_evalMaj k e2))
  | .pow e n => by
    simp only [toMvPoly, evalMaj, nat_pow_rfl]
    exact (l1Norm_pow_le _ n).trans (Nat.pow_le_pow_left (l1Norm_le_evalMaj k e) n)
  | .sparse ts => l1Norm_sparseToMvPoly k ts

/-! ## Partial Degree Bounds `HasDegBounds` -/

/-- Partial degree bound predicate: `dims` has length `k` and every monomial in `f` has `m i ≤ dims[i]`. -/
def HasDegBounds (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) : Prop :=
  dims.length = k ∧ ∀ m ∈ f.support, ∀ i : Fin k, m i ≤ getNatD dims i.val

private theorem zerosN_length : ∀ k : Nat, (zerosN k).length = k
  | 0 => rfl
  | Nat.succ k => by simp [zerosN, zerosN_length k]

private theorem getNatD_zerosN : ∀ (k i : Nat), getNatD (zerosN k) i = 0
  | 0, _ => rfl
  | Nat.succ _, 0 => rfl
  | Nat.succ k, Nat.succ i => getNatD_zerosN k i

private theorem unitDeg_length : ∀ (k idx : Nat), (unitDeg k idx).length = k
  | 0, _ => rfl
  | Nat.succ k, 0 => by simp [unitDeg, zerosN_length]
  | Nat.succ k, Nat.succ i => by simp [unitDeg, unitDeg_length k i]

private theorem getNatD_unitDeg_self : ∀ (k idx : Nat), idx < k → getNatD (unitDeg k idx) idx = 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | Nat.succ _, 0, _ => rfl
  | Nat.succ k, Nat.succ i, h => getNatD_unitDeg_self k i (Nat.lt_of_succ_lt_succ h)

private theorem vecMax_length : ∀ (xs ys : List Nat), xs.length = ys.length →
    (vecMax xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [vecMax, vecMax_length xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem getNatD_vecMax : ∀ (xs ys : List Nat) (i : Nat),
    xs.length = ys.length → getNatD (vecMax xs ys) i = max (getNatD xs i) (getNatD ys i)
  | [], [], _, _ => by simp [vecMax, getNatD]
  | x :: _, y :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, Nat.succ i, h => getNatD_vecMax xs ys i (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem vecAdd_length : ∀ (xs ys : List Nat), xs.length = ys.length →
    (vecAdd xs ys).length = xs.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by simp [vecAdd, vecAdd_length xs ys (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem getNatD_vecAdd : ∀ (xs ys : List Nat) (i : Nat),
    xs.length = ys.length → getNatD (vecAdd xs ys) i = getNatD xs i + getNatD ys i
  | [], [], _, _ => by simp [vecAdd, getNatD]
  | x :: _, y :: _, 0, _ => rfl
  | _ :: xs, _ :: ys, Nat.succ i, h => getNatD_vecAdd xs ys i (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

private theorem vecScale_length (n : Nat) : ∀ (xs : List Nat), (vecScale n xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [vecScale, vecScale_length n xs]

private theorem getNatD_vecScale (n : Nat) : ∀ (xs : List Nat) (i : Nat),
    getNatD (vecScale n xs) i = n * getNatD xs i
  | [], _ => by simp [vecScale, getNatD]
  | _ :: _, 0 => rfl
  | _ :: xs, Nat.succ i => getNatD_vecScale n xs i

private theorem padExps_length : ∀ (k : Nat) (exps : List Nat), (padExps k exps).length = k
  | 0, _ => rfl
  | Nat.succ k, [] => by simp [padExps, padExps_length k []]
  | Nat.succ k, _ :: es => by simp [padExps, padExps_length k es]

private theorem getNatD_padExps : ∀ (k : Nat) (exps : List Nat) (i : Nat),
    i < k → getNatD (padExps k exps) i = getNatD exps i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | Nat.succ _, [], 0, _ => rfl
  | Nat.succ _, _ :: _, 0, _ => rfl
  | Nat.succ k, [], Nat.succ i, h => by
    simp only [padExps, getNatD]
    rw [getNatD_padExps k [] i (Nat.lt_of_succ_lt_succ h)]
    rfl
  | Nat.succ k, _ :: es, Nat.succ i, h => by
    simp only [padExps, getNatD]
    exact getNatD_padExps k es i (Nat.lt_of_succ_lt_succ h)

private theorem sparseDegBounds_length (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat),
      acc.length = k → (sparseDegBounds k ts acc).length = k
  | [], acc, h => h
  | (_, exps) :: ts, acc, h =>
    sparseDegBounds_length k ts (vecMax acc (padExps k exps))
      (by rw [vecMax_length acc (padExps k exps) (by rw [h, padExps_length]), h])

theorem degBounds_length (k : Nat) : ∀ (e : PolyExpr), (degBounds k e).length = k
  | .const _ => zerosN_length k
  | .var idx => unitDeg_length k idx
  | .neg e => degBounds_length k e
  | .add e1 e2 => by
    simp only [degBounds]
    rw [vecMax_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .sub e1 e2 => by
    simp only [degBounds]
    rw [vecMax_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .mul e1 e2 => by
    simp only [degBounds]
    rw [vecAdd_length _ _ (by rw [degBounds_length k e1, degBounds_length k e2]), degBounds_length k e1]
  | .pow e n => by
    simp only [degBounds, vecScale_length, degBounds_length]
  | .sparse ts => sparseDegBounds_length k ts (zerosN k) (zerosN_length k)

private theorem hasDegBounds_mono {k : Nat} {d1 d2 : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d1 f) (hlen : d2.length = k)
    (hle : ∀ i : Fin k, getNatD d1 i.val ≤ getNatD d2 i.val) :
    HasDegBounds k d2 f :=
  ⟨hlen, fun m hm i => (hf.2 m hm i).trans (hle i)⟩

private theorem hasDegBounds_add {k : Nat} {d : List Nat} {f g : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d f) (hg : HasDegBounds k d g) : HasDegBounds k d (f + g) := by
  refine ⟨hf.1, fun m hm i => ?_⟩
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf.2 m h i
  · exact hg.2 m h i

private theorem hasDegBounds_mul {k : Nat} {d1 d2 : List Nat} {f g : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d1 f) (hg : HasDegBounds k d2 g) :
    HasDegBounds k (vecAdd d1 d2) (f * g) := by
  have hlen : d1.length = d2.length := by rw [hf.1, hg.1]
  refine ⟨by rw [vecAdd_length d1 d2 hlen, hf.1], fun m hm i => ?_⟩
  have hmem := MvPolynomial.support_mul f g hm
  rw [Finset.mem_add] at hmem
  obtain ⟨a, ha, b, hb, rfl⟩ := hmem
  rw [Finsupp.add_apply, getNatD_vecAdd d1 d2 i.val hlen]
  exact Nat.add_le_add (hf.2 a ha i) (hg.2 b hb i)

private theorem eq_zero_of_mem_support_C {k : Nat} {c : ℤ} {m : Fin k →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C c : MvPolynomial (Fin k) ℤ).support) : m = 0 := by
  by_cases hc : c = 0
  · subst hc; simp at hm
  · rw [MvPolynomial.support_C, if_neg hc, Finset.mem_singleton] at hm
    exact hm

private theorem hasDegBounds_pow {k : Nat} {d : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hf : HasDegBounds k d f) : ∀ n : Nat, HasDegBounds k (vecScale n d) (f ^ n)
  | 0 => by
    refine ⟨by rw [vecScale_length, hf.1], fun m hm i => ?_⟩
    have h1 : (1 : MvPolynomial (Fin k) ℤ) = MvPolynomial.C 1 := rfl
    rw [pow_zero, h1] at hm
    have hm0 : m = 0 := eq_zero_of_mem_support_C hm
    subst hm0
    simp
  | n + 1 => by
    rw [pow_succ]
    have hmul := hasDegBounds_mul (hasDegBounds_pow hf n) hf
    refine hasDegBounds_mono hmul (by rw [vecScale_length, hf.1]) fun i => ?_
    rw [getNatD_vecAdd _ _ _ (by rw [vecScale_length]), getNatD_vecScale, getNatD_vecScale]
    ring_nf
    exact le_rfl

private theorem getNatD_sparseDegBounds_ge_acc (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat), acc.length = k →
      ∀ i : Fin k, getNatD acc i.val ≤ getNatD (sparseDegBounds k ts acc) i.val
  | [], acc, _, _ => le_rfl
  | (_, exps) :: ts, acc, hlen, i => by
    have hlen' : (vecMax acc (padExps k exps)).length = k := by
      rw [vecMax_length acc (padExps k exps) (by rw [hlen, padExps_length]), hlen]
    have h1 : getNatD acc i.val ≤ getNatD (vecMax acc (padExps k exps)) i.val := by
      rw [getNatD_vecMax acc (padExps k exps) i.val (by rw [hlen, padExps_length])]
      exact le_max_left _ _
    exact h1.trans (getNatD_sparseDegBounds_ge_acc k ts _ hlen' i)

private theorem prod_monomial_one {k : Nat} (S : Finset (Fin k)) (e : Fin k → ℕ) :
    (∏ i ∈ S, (MvPolynomial.monomial (Finsupp.single i (e i)) (1 : ℤ))) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i (e i)) (1 : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, one_mul]

private theorem prod_X_pow_eq_monomial {k : Nat} (exps : List Nat) :
    (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k => getNatD exps i.val) 1 := by
  have h1 : (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (getNatD exps i.val)) =
      ∏ i : Fin k, MvPolynomial.monomial (Finsupp.single i (getNatD exps i.val)) (1 : ℤ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [h1, prod_monomial_one]
  have hm : (∑ i : Fin k, Finsupp.single i (getNatD exps i.val)) =
      Finsupp.equivFunOnFinite.symm fun i : Fin k => getNatD exps i.val := by
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hm]

private theorem hasDegBounds_sparse_acc (k : Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : List Nat), acc.length = k →
      HasDegBounds k (sparseDegBounds k ts acc) (sparseToMvPoly k ts)
  | [], acc, hlen => ⟨hlen, fun m hm => by simp [sparseToMvPoly] at hm⟩
  | (c, exps) :: ts, acc, hlen => by
    simp only [sparseDegBounds, sparseToMvPoly]
    set acc' := vecMax acc (padExps k exps)
    have hlen' : acc'.length = k := by
      rw [vecMax_length acc (padExps k exps) (by rw [hlen, padExps_length]), hlen]
    have hrest := hasDegBounds_sparse_acc k ts acc' hlen'
    have hterm : HasDegBounds k (sparseDegBounds k ts acc')
        (MvPolynomial.C c * ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^
          (getNatD exps i.val)) := by
      rw [prod_X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
      refine ⟨sparseDegBounds_length k ts acc' hlen', fun m hm i => ?_⟩
      have hmEq : m = Finsupp.equivFunOnFinite.symm fun j : Fin k => getNatD exps j.val :=
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst hmEq
      change getNatD exps i.val ≤ getNatD (sparseDegBounds k ts acc') i.val
      have hpad : getNatD exps i.val ≤ getNatD acc' i.val := by
        rw [getNatD_vecMax acc (padExps k exps) i.val (by rw [hlen, padExps_length]),
            getNatD_padExps k exps i.val i.isLt]
        exact le_max_right _ _
      exact hpad.trans (getNatD_sparseDegBounds_ge_acc k ts acc' hlen' i)
    exact hasDegBounds_add hterm hrest

/-- **Syntactic partial degree bound soundness (`hasDegBounds_degBounds`):**
every monomial in `toMvPoly k e` is coordinatewise bounded by `degBounds k e`. -/
theorem hasDegBounds_degBounds (k : Nat) :
    ∀ (e : PolyExpr), HasDegBounds k (degBounds k e) (toMvPoly k e)
  | .const c => by
    refine ⟨zerosN_length k, fun m hm i => ?_⟩
    have hm0 : m = 0 := eq_zero_of_mem_support_C hm
    subst hm0
    simp
  | .var idx => by
    refine ⟨unitDeg_length k idx, fun m hm i => ?_⟩
    simp only [toMvPoly] at hm
    split_ifs at hm with hlt
    · rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
      subst hm
      by_cases hi : i.val = idx
      · have hieq : i = ⟨idx, hlt⟩ := Fin.ext hi
        subst hieq
        simp only [Finsupp.single_eq_same, degBounds]
        rw [getNatD_unitDeg_self k idx hlt]
      · have hine : i ≠ (⟨idx, hlt⟩ : Fin k) := fun h => hi (congrArg Fin.val h)
        rw [Finsupp.single_eq_of_ne hine]
        exact Nat.zero_le _
    · simp at hm
  | .neg e => by
    obtain ⟨hlen, hbd⟩ := hasDegBounds_degBounds k e
    refine ⟨hlen, fun m hm i => ?_⟩
    rw [toMvPoly, MvPolynomial.support_neg] at hm
    exact hbd m hm i
  | .add e1 e2 => by
    have h1 := hasDegBounds_degBounds k e1
    have h2 := hasDegBounds_degBounds k e2
    have heq : (degBounds k e1).length = (degBounds k e2).length := by rw [h1.1, h2.1]
    have hlen : (vecMax (degBounds k e1) (degBounds k e2)).length = k := by
      rw [vecMax_length _ _ heq, h1.1]
    simp only [degBounds, toMvPoly]
    exact hasDegBounds_add
      (hasDegBounds_mono h1 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_left _ _)
      (hasDegBounds_mono h2 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_right _ _)
  | .sub e1 e2 => by
    have h1 := hasDegBounds_degBounds k e1
    have h2 := hasDegBounds_degBounds k e2
    have heq : (degBounds k e1).length = (degBounds k e2).length := by rw [h1.1, h2.1]
    have hlen : (vecMax (degBounds k e1) (degBounds k e2)).length = k := by
      rw [vecMax_length _ _ heq, h1.1]
    have hneg2 : HasDegBounds k (degBounds k e2) (-toMvPoly k e2) :=
      ⟨h2.1, fun m hm i => by rw [MvPolynomial.support_neg] at hm; exact h2.2 m hm i⟩
    simp only [degBounds, toMvPoly]
    rw [sub_eq_add_neg]
    exact hasDegBounds_add
      (hasDegBounds_mono h1 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_left _ _)
      (hasDegBounds_mono hneg2 hlen fun i => by rw [getNatD_vecMax _ _ _ heq]; exact le_max_right _ _)
  | .mul e1 e2 => hasDegBounds_mul (hasDegBounds_degBounds k e1) (hasDegBounds_degBounds k e2)
  | .pow e n => hasDegBounds_pow (hasDegBounds_degBounds k e) n
  | .sparse ts => hasDegBounds_sparse_acc k ts (zerosN k) (zerosN_length k)

/-! ## Mixed-Radix Kronecker Slot Injection & Packing Evaluation -/

/-- Slot index `∑_{i < k} m i * stride_i` of multi-index `m : Fin k →₀ ℕ`. -/
def slotOf {k : Nat} (dims : List Nat) (m : Fin k →₀ ℕ) : Nat :=
  ∑ i : Fin k, m i * getNatD (mkStrides dims) i.val

private theorem mkStridesAux_scale (s : Nat) :
    ∀ (ds : List Nat) (i : Nat), getNatD (mkStridesAux s ds) i = s * getNatD (mkStrides ds) i
  | [], _ => by simp [mkStrides, mkStridesAux, getNatD]
  | _ :: _, 0 => by simp [mkStrides, mkStridesAux, getNatD]
  | d :: ds, Nat.succ i => by
    simp only [mkStrides, mkStridesAux, getNatD, nat_mul_rfl, nat_add_rfl]
    rw [mkStridesAux_scale (s * (d + 1)) ds i, mkStridesAux_scale (1 * (d + 1)) ds i]
    ring

private theorem prodDims_pos : ∀ dims : List Nat, 0 < prodDims dims
  | [] => by simp [prodDims]
  | d :: ds => by
    simp only [prodDims, nat_mul_rfl, nat_add_rfl]
    exact Nat.mul_pos (Nat.succ_pos d) (prodDims_pos ds)

private theorem slotOf_cons {k : Nat} (d : Nat) (ds : List Nat) (m : Fin (k + 1) →₀ ℕ) :
    slotOf (d :: ds) m = m 0 + (d + 1) * slotOf ds (Finsupp.equivFunOnFinite.symm (fun i : Fin k => m i.succ)) := by
  unfold slotOf
  rw [Fin.sum_univ_succ]
  simp only [mkStrides, mkStridesAux, Fin.val_zero, Fin.val_succ, getNatD, mul_one,
    nat_mul_rfl, nat_add_rfl, one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change m i.succ * getNatD (mkStridesAux (d + 1) ds) i.val =
    (d + 1) * (m i.succ * getNatD (mkStrides ds) i.val)
  rw [mkStridesAux_scale (d + 1) ds i.val]
  ring

private theorem slotOf_lt_and_inj : ∀ (k : Nat) (dims : List Nat), dims.length = k →
    (∀ m : Fin k →₀ ℕ, (∀ i : Fin k, m i ≤ getNatD dims i.val) → slotOf dims m < prodDims dims) ∧
    (∀ m1 m2 : Fin k →₀ ℕ, (∀ i : Fin k, m1 i ≤ getNatD dims i.val) →
      (∀ i : Fin k, m2 i ≤ getNatD dims i.val) → slotOf dims m1 = slotOf dims m2 → m1 = m2)
  | 0, [], _ =>
    ⟨fun _ _ => by simp [slotOf, prodDims], fun m1 m2 _ _ _ => by ext i; exact i.elim0⟩
  | Nat.succ k, d :: ds, hlen => by
    have hlen' : ds.length = k := by simpa using hlen
    obtain ⟨ihlt, ihinj⟩ := slotOf_lt_and_inj k ds hlen'
    constructor
    · intro m hm
      rw [slotOf_cons, prodDims, nat_mul_rfl, nat_add_rfl]
      set m' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.succ
      have hm0 : m 0 < d + 1 := Nat.lt_succ_of_le (hm 0)
      have hm' : slotOf ds m' < prodDims ds :=
        ihlt m' fun i => by simpa [m', getNatD] using hm i.succ
      have hle : (d + 1) * (slotOf ds m' + 1) ≤ (d + 1) * prodDims ds :=
        Nat.mul_le_mul_left (d + 1) hm'
      rw [mul_add, mul_one] at hle
      omega
    · intro m1 m2 hm1 hm2 heq
      rw [slotOf_cons, slotOf_cons] at heq
      set m1' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m1 i.succ
      set m2' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m2 i.succ
      have h10 : m1 0 < d + 1 := Nat.lt_succ_of_le (hm1 0)
      have h20 : m2 0 < d + 1 := Nat.lt_succ_of_le (hm2 0)
      have hmod := congrArg (· % (d + 1)) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h10, Nat.mod_eq_of_lt h20] at hmod
      have hdiv := congrArg (· / (d + 1)) heq
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.add_mul_div_left _ _ (Nat.succ_pos d),
          Nat.div_eq_of_lt h10, Nat.div_eq_of_lt h20, zero_add, zero_add] at hdiv
      have hm'eq : m1' = m2' := ihinj m1' m2'
        (fun i => by simpa [m1', getNatD] using hm1 i.succ)
        (fun i => by simpa [m2', getNatD] using hm2 i.succ) hdiv
      ext i
      refine Fin.cases hmod (fun j => ?_) i
      have := congrArg (fun f : Fin k →₀ ℕ => f j) hm'eq
      simpa [m1', m2'] using this
  | 0, _ :: _, hlen => by simp at hlen
  | Nat.succ _, [], hlen => by simp at hlen

/-- The Kronecker coefficient vector of length `prodDims dims` for `f : MvPolynomial (Fin k) ℤ`. -/
noncomputable def kronList (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) : List ℤ :=
  List.ofFn fun n : Fin (prodDims dims) =>
    ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m

private theorem kronList_length (k : Nat) (dims : List Nat) (f : MvPolynomial (Fin k) ℤ) :
    (kronList k dims f).length = prodDims dims :=
  List.length_ofFn

private theorem kronList_get_of_mem {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {m : Fin k →₀ ℕ} (hm : m ∈ f.support) :
    ∃ (n : Fin (prodDims dims)), n.val = slotOf dims m ∧ (kronList k dims f)[n.val]'(by rw [kronList_length]; exact n.isLt) = f.coeff m := by
  obtain ⟨hlt, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
  have hnlt : slotOf dims m < prodDims dims := hlt m (hbd.2 m hm)
  refine ⟨⟨slotOf dims m, hnlt⟩, rfl, ?_⟩
  simp only [kronList, List.getElem_ofFn]
  rw [Finset.sum_eq_single m]
  · intro m' hm' hne
    rw [Finset.mem_filter] at hm'
    exact absurd (hinj m' m (hbd.2 m' hm'.1) (hbd.2 m hm) hm'.2) hne
  · intro hnot
    exact absurd (Finset.mem_filter.mpr ⟨hm, rfl⟩) (by simpa using hnot)

private theorem kronList_mem_cases {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {c : ℤ} (hc : c ∈ kronList k dims f) :
    c = 0 ∨ ∃ m ∈ f.support, c = f.coeff m := by
  obtain ⟨_, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
  rw [kronList, List.mem_ofFn] at hc
  obtain ⟨n, rfl⟩ := hc
  by_cases hne : (f.support.filter (fun m => slotOf dims m = n.val)).Nonempty
  · obtain ⟨m, hm⟩ := hne
    rw [Finset.mem_filter] at hm
    right
    refine ⟨m, hm.1, ?_⟩
    rw [Finset.sum_eq_single m]
    · intro m' hm' hneq
      rw [Finset.mem_filter] at hm'
      exact absurd (hinj m' m (hbd.2 m' hm'.1) (hbd.2 m hm.1) (hm'.2.trans hm.2.symm)) hneq
    · intro hnot; exact absurd (Finset.mem_filter.mpr hm) hnot
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private theorem kronList_abs_le {k : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) {c : ℤ} (hc : c ∈ kronList k dims f) :
    |c| ≤ (l1Norm f : ℤ) := by
  rcases kronList_mem_cases hbd hc with rfl | ⟨m, _, rfl⟩
  · simp
  · exact coeff_abs_le_l1Norm f m

/-- Evaluate `f : MvPolynomial (Fin k) ℤ` at the Kronecker point `x_i = 2^{B * strides[i]}`. -/
private theorem ieval_kronList {k B : Nat} {dims : List Nat} {f : MvPolynomial (Fin k) ℤ}
    (hbd : HasDegBounds k dims f) :
    ieval ((2 : ℤ) ^ B) (kronList k dims f) =
      MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD (mkStrides dims) i.val)) f := by
  obtain ⟨hlt, _⟩ := slotOf_lt_and_inj k dims hbd.1
  rw [ieval_eq_sum]
  have h1 : ∑ j : Fin (kronList k dims f).length, (kronList k dims f)[j] * ((2 : ℤ) ^ B) ^ j.val =
      ∑ n : Fin (prodDims dims),
        (∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val := by
    refine Finset.sum_bij (fun j _ => ⟨j.val, by rw [← kronList_length k dims f]; exact j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun n _ => ⟨⟨n.val, by rw [kronList_length]; exact n.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)
    have hget : (kronList k dims f)[j] =
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = j.val), f.coeff m := by
      change (List.ofFn fun n : Fin (prodDims dims) =>
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m)[j.val]'(by
          rw [List.length_ofFn, ← kronList_length k dims f]; exact j.isLt) = _
      rw [List.getElem_ofFn]
    rw [hget]
  rw [h1]
  have h2 : ∑ n : Fin (prodDims dims),
        (∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val =
      ∑ n : Fin (prodDims dims),
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  rw [h2]
  let slotFin : (Fin k →₀ ℕ) → Fin (prodDims dims) :=
    fun m => if h : slotOf dims m < prodDims dims then ⟨slotOf dims m, h⟩ else ⟨0, prodDims_pos dims⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := f.support) (t := (Finset.univ : Finset (Fin (prodDims dims))))
    (g := slotFin)
    (fun _ _ => Finset.mem_univ _)
    (fun m => f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m))
  have hfib' : ∑ n : Fin (prodDims dims),
        ∑ m ∈ f.support.filter (fun m => slotOf dims m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) =
      ∑ m ∈ f.support, f.coeff m * ((2 : ℤ) ^ B) ^ (slotOf dims m) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hslot⟩
      refine ⟨hm, Fin.ext ?_⟩
      simp [slotFin, hslot]
    · rintro ⟨hm, heq⟩
      refine ⟨hm, ?_⟩
      have hv := congrArg Fin.val heq
      simpa [slotFin, hlt m (hbd.2 m hm)] using hv
  rw [hfib', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [eq_intCast, Int.cast_id]
  congr 1
  unfold slotOf
  rw [← pow_mul, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul]
  congr 1
  ring

/-- Bridge: `dotSlot exps strides = ∑ i : Fin k, getNatD exps i * getNatD strides i` when `exps.length ≤ k`. -/
private theorem dotSlot_eq_sum : ∀ (k : Nat) (exps strides : List Nat),
    exps.length ≤ k →
    dotSlot exps strides = ∑ i : Fin k, getNatD exps i.val * getNatD strides i.val
  | 0, [], _, _ => by simp [dotSlot]
  | 0, _ :: _, _, h => by simp at h
  | Nat.succ k, [], strides, _ => by
    simp only [dotSlot, getNatD, zero_mul, Finset.sum_const_zero]
  | Nat.succ k, e :: es, [], _ => by
    simp only [dotSlot, getNatD, mul_zero, Finset.sum_const_zero]
  | Nat.succ k, e :: es, s :: ss, h => by
    simp only [dotSlot, nat_add_rfl, nat_mul_rfl]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, getNatD]
    rw [dotSlot_eq_sum k es ss (by simpa using h)]

private theorem evalSparseKronAux_eq (k B : Nat) (strides : List Nat) :
    ∀ (ts : List (Int × List Nat)) (acc : Int),
      sparseInRange k ts = true →
      evalSparseKronAux B strides ts acc =
        acc + MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD strides i.val))
          (sparseToMvPoly k ts)
  | [], acc, _ => by simp [evalSparseKronAux, sparseToMvPoly]
  | (c, exps) :: ts, acc, hrange => by
    simp only [sparseInRange, band_eq_true, Nat.ble_eq] at hrange
    simp only [evalSparseKronAux, sparseToMvPoly, int_add_rfl, nat_mul_rfl, map_add, map_mul,
      eq_intCast, map_prod, map_pow, MvPolynomial.aeval_X]
    rw [evalSparseKronAux_eq k B strides ts _ hrange.2, intShiftLeft_eq,
        dotSlot_eq_sum k exps strides hrange.1]
    have hpow : (2 : ℤ) ^ (B * ∑ i : Fin k, getNatD exps i.val * getNatD strides i.val) =
        ∏ i : Fin k, ((2 : ℤ) ^ (B * getNatD strides i.val)) ^ getNatD exps i.val := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow, map_intCast, Int.cast_id]
    ring

/-- **Exact bridge between GMP kernel evaluator `evalKronInt` and `MvPolynomial.aeval`:**
whenever `varsInRange k e = true`, `evalKronInt B strides e` equals
`MvPolynomial.aeval (fun i => 2^(B * strides[i])) (toMvPoly k e)`. -/
theorem evalKronInt_eq_aeval (k B : Nat) (strides : List Nat) :
    ∀ (e : PolyExpr), varsInRange k e = true →
      evalKronInt B strides e =
        MvPolynomial.aeval (fun i : Fin k => (2 : ℤ) ^ (B * getNatD strides i.val)) (toMvPoly k e)
  | .const c, _ => by simp [evalKronInt, toMvPoly]
  | .var idx, h => by
    simp only [varsInRange, Nat.blt_eq] at h
    simp only [evalKronInt, toMvPoly, h, dite_true, MvPolynomial.aeval_X,
      nat_shiftLeft_rfl, nat_mul_rfl, one_mul, Int.ofNat_eq_natCast]
    push_cast
    rfl
  | .neg e, h => by
    simp only [evalKronInt, toMvPoly, int_neg_rfl, map_neg]
    rw [evalKronInt_eq_aeval k B strides e h]
  | .add e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_add_rfl, map_add]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .sub e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_sub_rfl, map_sub]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .mul e1 e2, h => by
    simp only [varsInRange, band_eq_true] at h
    simp only [evalKronInt, toMvPoly, int_mul_rfl, map_mul]
    rw [evalKronInt_eq_aeval k B strides e1 h.1, evalKronInt_eq_aeval k B strides e2 h.2]
  | .pow e n, h => by
    simp only [evalKronInt, toMvPoly, intPowFast_eq, map_pow]
    rw [evalKronInt_eq_aeval k B strides e h]
  | .sparse ts, h => by
    simpa [evalKronInt, toMvPoly] using evalSparseKronAux_eq k B strides ts 0 h

/-! ## Headline Soundness Theorems for Part (b) -/

/-- **Formal Multivariate Polynomial Identity Soundness (`checkPolyEqKron_sound_poly`):**
if `checkPolyEqKron k B p q = true`, then `toMvPoly k p = toMvPoly k q` in `MvPolynomial (Fin k) ℤ`. -/
theorem checkPolyEqKron_sound_poly {k B : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKron k B p q = true) :
    toMvPoly k p = toMvPoly k q := by
  simp only [checkPolyEqKron, band_eq_true, Nat.blt_eq, intBeq_iff,
    nat_mul_rfl, nat_add_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hp, hq, hmaj, heval⟩ := hok
  set dims := vecMax (degBounds k p) (degBounds k q)
  have hdp := hasDegBounds_degBounds k p
  have hdq := hasDegBounds_degBounds k q
  have hlenEq : (degBounds k p).length = (degBounds k q).length := by rw [hdp.1, hdq.1]
  have hdimsLen : dims.length = k := by rw [vecMax_length _ _ hlenEq, hdp.1]
  have hbdp : HasDegBounds k dims (toMvPoly k p) :=
    hasDegBounds_mono hdp hdimsLen fun i => by rw [getNatD_vecMax _ _ _ hlenEq]; exact le_max_left _ _
  have hbdq : HasDegBounds k dims (-toMvPoly k q) :=
    hasDegBounds_mono ⟨hdq.1, fun m hm i => by rw [MvPolynomial.support_neg] at hm; exact hdq.2 m hm i⟩
      hdimsLen fun i => by rw [getNatD_vecMax _ _ _ hlenEq]; exact le_max_right _ _
  have hbddiff : HasDegBounds k dims (toMvPoly k p - toMvPoly k q) := by
    rw [sub_eq_add_neg]; exact hasDegBounds_add hbdp hbdq
  have hieval0 : ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k p - toMvPoly k q)) = 0 := by
    rw [ieval_kronList hbddiff, map_sub, ← evalKronInt_eq_aeval k B (mkStrides dims) p hp,
        ← evalKronInt_eq_aeval k B (mkStrides dims) q hq, heval, sub_self]
  have hl1 : l1Norm (toMvPoly k p - toMvPoly k q) ≤ evalMaj p + evalMaj q :=
    (l1Norm_sub_le _ _).trans (Nat.add_le_add (l1Norm_le_evalMaj k p) (l1Norm_le_evalMaj k q))
  have hall0 : ∀ c ∈ kronList k dims (toMvPoly k p - toMvPoly k q), c = 0 := by
    refine eq_zero_of_ieval_zero (by positivity) _ hieval0 fun c hc => ?_
    have hc1 := kronList_abs_le hbddiff hc
    have hlt : (l1Norm (toMvPoly k p - toMvPoly k q) : ℤ) < (2 : ℤ) ^ B := by
      have : l1Norm (toMvPoly k p - toMvPoly k q) < 2 ^ B := by omega
      exact_mod_cast this
    linarith
  apply sub_eq_zero.mp
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ (toMvPoly k p - toMvPoly k q).support
  · obtain ⟨n, _, hnEq⟩ := kronList_get_of_mem hbddiff hm
    rw [← hnEq]
    exact hall0 _ (List.getElem_mem _)
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- **Pointwise Real Polynomial Identity Soundness (`checkPolyEqKron_sound`):**
if `checkPolyEqKron k B p q = true`, then `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`. -/
theorem checkPolyEqKron_sound {k B : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKron k B p q = true) (x : Fin k → ℝ) :
    evalReal k p x = evalReal k q x := by
  unfold evalReal
  rw [checkPolyEqKron_sound_poly hok]

/-- Automatic-`B` polynomial identity soundness (formal). -/
theorem checkPolyEqKronAuto_sound_poly {k : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKronAuto k p q = true) :
    toMvPoly k p = toMvPoly k q :=
  checkPolyEqKron_sound_poly hok

/-- Automatic-`B` polynomial identity soundness (over `ℝ`). -/
theorem checkPolyEqKronAuto_sound {k : Nat} {p q : PolyExpr}
    (hok : checkPolyEqKronAuto k p q = true) (x : Fin k → ℝ) :
    evalReal k p x = evalReal k q x :=
  checkPolyEqKron_sound hok x

/-- **All-Coefficients-Nonneg Soundness (`checkNonnegKron_sound`):**
if `checkNonnegKron k B e = true`, then EVERY coefficient of `toMvPoly k e` is `≥ 0`. -/
theorem checkNonnegKron_sound {k B : Nat} {e : PolyExpr}
    (hok : checkNonnegKron k B e = true) (m : Fin k →₀ ℕ) :
    0 ≤ (toMvPoly k e).coeff m := by
  simp only [checkNonnegKron, band_eq_true, Nat.ble_eq, Nat.blt_eq,
    nat_mul_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hvars, hB, hmaj, htest⟩ := hok
  set dims := degBounds k e
  have hbd := hasDegBounds_degBounds k e
  cases hz : evalKronInt B (mkStrides dims) e with
  | negSucc _ => rw [hz] at htest; exact absurd htest Bool.false_ne_true
  | ofNat z =>
    rw [hz] at htest
    have hand : Nat.land z (topMask B (kronList k dims (toMvPoly k e)).length) = 0 := by
      rw [kronList_length]
      exact Nat.eq_of_beq_eq_true htest
    have hieval : (z : ℤ) = ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k e)) := by
      rw [ieval_kronList hbd, ← evalKronInt_eq_aeval k B (mkStrides dims) e hvars, hz]
      rfl
    have hallnn : ∀ c ∈ kronList k dims (toMvPoly k e), 0 ≤ c :=
      nonneg_of_digit_test hB (kronList k dims (toMvPoly k e)) hmaj
        (fun c hc => (kronList_abs_le hbd hc).trans (by exact_mod_cast l1Norm_le_evalMaj k e))
        hieval hand
    by_cases hm : m ∈ (toMvPoly k e).support
    · obtain ⟨n, _, hnEq⟩ := kronList_get_of_mem hbd hm
      rw [← hnEq]
      exact hallnn _ (List.getElem_mem _)
    · rw [MvPolynomial.notMem_support_iff.mp hm]

/-- **Evaluation Nonnegativity on `[0, ∞)^k` (`checkNonnegKron_eval_nonneg`):**
if `checkNonnegKron k B e = true` and `∀ i, 0 ≤ x i`, then `0 ≤ evalReal k e x`. -/
theorem checkNonnegKron_eval_nonneg {k B : Nat} {e : PolyExpr}
    (hok : checkNonnegKron k B e = true) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evalReal k e x := by
  rw [evalReal, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_nonneg fun m _ => ?_
  have hc : (0 : ℝ) ≤ (algebraMap ℤ ℝ ((toMvPoly k e).coeff m)) := by
    rw [eq_intCast]
    exact_mod_cast checkNonnegKron_sound hok m
  exact mul_nonneg hc (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

theorem checkNonnegKronAuto_sound {k : Nat} {e : PolyExpr}
    (hok : checkNonnegKronAuto k e = true) (m : Fin k →₀ ℕ) :
    0 ≤ (toMvPoly k e).coeff m :=
  checkNonnegKron_sound hok m

theorem checkNonnegKronAuto_eval_nonneg {k : Nat} {e : PolyExpr}
    (hok : checkNonnegKronAuto k e = true) {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ evalReal k e x :=
  checkNonnegKron_eval_nonneg hok hx

/-- **All-In-Box-Coefficients-Positive Soundness (`checkPosKron_sound`):**
if `checkPosKron k B e = true`, then every coefficient `(toMvPoly k e).coeff m` with
`∀ i, m i ≤ getNatD (degBounds k e) i` satisfies `1 ≤ (toMvPoly k e).coeff m`. -/
theorem checkPosKron_sound {k B : Nat} {e : PolyExpr}
    (hok : checkPosKron k B e = true) {m : Fin k →₀ ℕ}
    (hm : ∀ i : Fin k, m i ≤ getNatD (degBounds k e) i.val) :
    1 ≤ (toMvPoly k e).coeff m := by
  simp only [checkPosKron, band_eq_true, Nat.ble_eq, Nat.blt_eq,
    nat_mul_rfl, nat_shiftLeft_rfl, one_mul] at hok
  obtain ⟨hvars, hB, hmaj, htest⟩ := hok
  set dims := degBounds k e
  have hbd := hasDegBounds_degBounds k e
  cases hz : Int.sub (evalKronInt B (mkStrides dims) e) (Int.ofNat (onesMask B (prodDims dims))) with
  | negSucc _ => rw [hz] at htest; exact absurd htest Bool.false_ne_true
  | ofNat z =>
    rw [hz] at htest
    have hand : Nat.land z (topMask B (kronList k dims (toMvPoly k e)).length) = 0 := by
      rw [kronList_length]
      exact Nat.eq_of_beq_eq_true htest
    have hieval : ieval ((2 : ℤ) ^ B) (kronList k dims (toMvPoly k e)) -
        (onesMask B (kronList k dims (toMvPoly k e)).length : ℕ) = z := by
      rw [kronList_length, ieval_kronList hbd, ← evalKronInt_eq_aeval k B (mkStrides dims) e hvars]
      simpa [int_sub_rfl, Int.ofNat_eq_natCast] using hz
    have hallpos : ∀ c ∈ kronList k dims (toMvPoly k e), 1 ≤ c :=
      pos_of_digit_test hB (kronList k dims (toMvPoly k e)) hmaj
        (fun c hc => (kronList_abs_le hbd hc).trans (by exact_mod_cast l1Norm_le_evalMaj k e))
        hieval hand
    obtain ⟨hlt, hinj⟩ := slotOf_lt_and_inj k dims hbd.1
    have hnlt : slotOf dims m < prodDims dims := hlt m hm
    have hentry : (kronList k dims (toMvPoly k e))[slotOf dims m]'(by rw [kronList_length]; exact hnlt) =
        (toMvPoly k e).coeff m := by
      simp only [kronList, List.getElem_ofFn]
      by_cases hms : m ∈ (toMvPoly k e).support
      · rw [Finset.sum_eq_single m]
        · intro m' hm' hne
          rw [Finset.mem_filter] at hm'
          exact absurd (hinj m' m (hbd.2 m' hm'.1) hm hm'.2) hne
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hms, rfl⟩) (by simpa using hnot)
      · rw [MvPolynomial.notMem_support_iff.mp hms]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        rw [Finset.mem_filter] at hm'
        have heq := hinj m' m (hbd.2 m' hm'.1) hm hm'.2
        subst heq
        exact absurd hm'.1 hms
    rw [← hentry]
    exact hallpos _ (List.getElem_mem _)

theorem checkPosKronAuto_sound {k : Nat} {e : PolyExpr}
    (hok : checkPosKronAuto k e = true) {m : Fin k →₀ ℕ}
    (hm : ∀ i : Fin k, m i ≤ getNatD (degBounds k e) i.val) :
    1 ≤ (toMvPoly k e).coeff m :=
  checkPosKron_sound hok hm

end YuQ9.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Cert.Poly3DDefs`: Pure-`Init` Data Structures for 3D Separable Affine Positivity Certificates

Pure Lean 4 core (**ZERO Mathlib imports**) so every computational certificate checked via
`decide +kernel` runs at full GMP speed without loading Mathlib `.olean`s.

Certifies pointwise nonnegativity on `T₀ × [0, ∞)` where
`T₀ = { (a, b) ∈ ℝ² : |a| + b ≤ 1, 0 ≤ b } = conv((-1, 0), (1, 0), (0, 1))`
of separable affine-coupled functions:
`P(a, b, y) = F(a, b) + a · A(y) + b · B(y) + C(y)`
`            + ∑_h w_h · max(0, L_h(a, b))`
`            + ∑_q w_q · max(0, y - t_q)^3`
`            - ∑_r w_r · √(R_r(a, b))`
with `deg_ab(F) ≤ 8`, `deg_y(A) ≤ 5`, `deg_y(B) ≤ 4`, `deg_y(C) ≤ 12`.

Key speed features (matching Track B1 `SOS_3D_BENCHMARK.md`):
* `Ctx2D`: precomputed Kronecker packing context (`B = 160`, `9 × 9 = 81` 2D homogeneous
  barycentric slots per GMP `Int`, `TOP` sign-bit mask).
* `Vec13`: flat 13-slot `Int` structure (zero `Array` overhead in kernel reduction).
* Base-`2^W` packed integer square vectors (`Q0Sq`, `QsSq`, `Q2DSq`) for compact Lean ASTs
  (1 `Nat` literal per square instead of 25 AST nodes).
* Binary `SplitTree` (`cutLine`, `cutY`, `triNode`) + triangle subtree `TriTree`
  (`triCutY`, `triBisect`, `triLeafBern`, `triLeafSOS`).
-/

namespace YuQ9.Cert.Poly3D

/-! ## Exact Rational & Integer Geometry Primitives -/

/-- Exact rational `num / den` (kernel checks `0 < den`). -/
structure RatQ where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

/-- Integer affine line `L(a, b) = c0 + ca · a + cb · b`. -/
structure LineI where
  c0 : Int
  ca : Int
  cb : Int
  deriving Repr, DecidableEq

/-- Exact rational triangle `conv((a0/den, b0/den), (a1/den, b1/den), (a2/den, b2/den))`
with shared positive denominator `den > 0`. -/
structure TriI where
  a0  : Int
  b0  : Int
  a1  : Int
  b1  : Int
  a2  : Int
  b2  : Int
  den : Nat
  deriving Repr, DecidableEq

/-! ## Separable Affine-Coupled Function Specification -/

/-- Linear hinge term `(wNum / wDen) · max(0, L(a, b))` with `wNum ≥ 0`, `wDen > 0`. -/
structure HingeSpec where
  line : LineI
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Cubic `ep3` hinge term `(wNum / wDen) · max(0, y - t)^3` with `wNum ≥ 0`, `wDen > 0`. -/
structure Ep3Spec where
  t    : RatQ
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Radical `rhc` term `-(wNum / wDen) · √(L(a, b) / rDen)` with `wNum ≥ 0`, `wDen > 0`, `rDen > 0`. -/
structure RhcSpec where
  line : LineI
  rDen : Nat
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Full exact separable affine-coupled specification on `T₀ × [0, ∞)` with cutoff `K`.
* `fTerms`: sparse `(ia, ib, coeff)` with `ia + ib ≤ 8`
* `aTerms`: sparse `(iy, coeff)` with `iy ≤ 5`
* `bTerms`: sparse `(iy, coeff)` with `iy ≤ 4`
* `cTerms`: sparse `(iy, coeff)` with `iy ≤ 12`
All polynomial terms share positive common denominator `denP > 0`. -/
structure Poly3DSpec where
  denP   : Nat
  fTerms : List (Nat × Nat × Int)
  aTerms : List (Nat × Int)
  bTerms : List (Nat × Int)
  cTerms : List (Nat × Int)
  hinges : List HingeSpec
  ep3s   : List Ep3Spec
  rhcs   : List RhcSpec
  K      : RatQ
  deriving Repr, DecidableEq

/-! ## Kronecker 2D Packing Context & Flat `Vec13` -/

/-- Precomputed 2D Kronecker packing context for degree-8 homogeneous `(u, v, w)` polynomials
packed at `(u, v, w) = (1, 2^B, 2^(9B))` into `9 × 9 = 81` base-`2^B` slots. -/
structure Ctx2D where
  B    : Nat
  B9   : Nat    -- 9 * B
  Xnat : Nat    -- 2^B
  TOP  : Nat    -- ((2^(81*B) - 1) / (2^B - 1)) * 2^(B - 1)
  deriving Repr, DecidableEq

/-- Flat 13-element `Int` vector for `s^0..s^12` or homogeneous `(t, sp)` degree-12 slices.
Avoids `Array.get!` kernel overhead completely. -/
structure Vec13 where
  v0  : Int
  v1  : Int
  v2  : Int
  v3  : Int
  v4  : Int
  v5  : Int
  v6  : Int
  v7  : Int
  v8  : Int
  v9  : Int
  v10 : Int
  v11 : Int
  v12 : Int
  deriving Repr, DecidableEq

/-- Flat 2D polynomial of total degree `≤ 8` in `(v, w)`, stored as 9 rows `r0..r8` where
`r_iw` holds the univariate polynomial in `v` multiplying `w^iw` (length `≤ 9 - iw`). -/
abbrev Poly2DInt := List (List Int)

/-- Univariate integer polynomial in `s` or `y`, lowest degree first `[c0, c1, ...]`. -/
abbrev Poly1DInt := List Int

/-! ## Packed 5-Block Putinar/SOS Square Descriptors -/

/-- One weighted square in block `Q₀` (multiplier `1`, 25 basis monomials in `(v, w, s)`),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.b0`):
* lanes `0..14`: 2D deg `≤ 4` in `(v, w)`:
  `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0),`
  `(0,4), (1,3), (2,2), (3,1), (4,0)`
* lanes `15..20`: `s^1, s^2, s^3, s^4, s^5, s^6`
* lanes `21..24`: `v·s, w·s, v·s^2, w·s^2`. -/
structure Q0Sq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-- One weighted square in block `Q_s` (multiplier `1 - s^2`, 13 basis monomials in `(v, w, s)`),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.bs`):
* lanes `0..5`: `(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)`
* lanes `6..10`: `s^1, s^2, s^3, s^4, s^5`
* lanes `11..12`: `v·s, w·s`. -/
structure QsSq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-- One weighted square in block `Q_{uv}`, `Q_{vw}`, or `Q_{wu}` (pure 2D deg `≤ 3`, 10 monomials),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.buv`):
* lanes `0..9`: `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0)`. -/
structure Q2DSq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-! ## Leaf Certificates, Triangle Subtrees, and Binary `SplitTree` -/

/-- Exact rational minorant weights for hinges, `ep3` cubics, and `rhc` radicals on a triangle node:
* `thetaDen > 0`: shared denominator for `thetaH` and `thetaE` (`0 ≤ th ≤ thetaDen`)
* `thetaH`: one numerator per hinge in `spec.hinges`
* `thetaE`: one numerator per `ep3` in `spec.ep3s`
* `rhcS`: one tangent point `s_r ≥ 0` per `rhc` in `spec.rhcs` (`s_r = 0` drops when `R ≤ 0`). -/
structure LeafMinorant where
  thetaDen : Nat
  thetaH   : List Nat
  thetaE   : List Nat
  rhcS     : List RatQ
  deriving Repr, DecidableEq

/-- 0-split 3D homogeneous barycentric Bernstein certificate after outward `2^(-truncBits)` truncation. -/
structure BernCert where
  truncBits : Nat
  ctxBits   : Nat
  deriving Repr, DecidableEq

/-- 5-block Newton-polytope 3D Putinar/SOS certificate on `P_trunc` (`2^(-truncBits)` outward truncation):
certifies `2^dShift · P_trunc - SOS(q0, qs, quv, qvw, qwu)` has all homogeneous 3D Bernstein
coefficients `≥ 0` at Kronecker slot width `ctxBits`. -/
structure SOSCert where
  truncBits : Nat
  ctxBits   : Nat
  dShift    : Nat
  pBits     : Nat
  q0        : List Q0Sq
  qs        : List QsSq
  quv       : List Q2DSq
  qvw       : List Q2DSq
  qwu       : List Q2DSq
  deriving Repr, DecidableEq

/-- Triangle-level subdivision tree under a fixed `LeafMinorant`:
* `triCutY ym lo hi`: splits `[ya, yb]` at `ym` (`ya ≤ ym ≤ yb`)
* `triBisect edge l r`: bisects edge `0` (`v0-v1`), `1` (`v1-v2`), or `2` (`v2-v0`) at exact midpoint
* `triLeafBern cert`: certifies current sub-triangle × `[ya, yb]` by 3D homogeneous Bernstein
* `triLeafSOS cert`: certifies current sub-triangle × `[ya, yb]` by 5-block 3D Putinar/SOS. -/
inductive TriTree where
  | triCutY     (ym : RatQ) (lo hi : TriTree)
  | triBisect   (edge : Nat) (l r : TriTree)
  | triLeafBern (cert : BernCert)
  | triLeafSOS  (cert : SOSCert)
  deriving Repr, DecidableEq

/-- Binary space partition tree on `T₀ × [ya, yb]`:
* `cutLine L pos neg`: splits by half-plane `L(a, b) ≥ 0` (`pos`) vs `-L(a, b) ≥ 0` (`neg`)
* `cutY t lo hi`: splits `[ya, yb]` into `[ya, t]` and `[t, yb]` (`ya ≤ t ≤ yb`)
* `triNode tri i0 i1 i2 minor sub`: certifies that `tri` contains the active H-rep region (via
  inward edge witness indices `i0, i1, i2` into the ancestor half-plane stack `H`), applies
  `minor`, and verifies `sub` on `tri × [ya, yb]`. -/
inductive SplitTree where
  | cutLine (L : LineI) (pos neg : SplitTree)
  | cutY    (t : RatQ) (lo hi : SplitTree)
  | triNode (tri : TriI) (i0 i1 i2 : Nat) (minor : LeafMinorant) (sub : TriTree)
  deriving Repr, DecidableEq

/-- Complete 3D positivity certificate for `spec` on `T₀ × [0, ∞)`:
* `specT`: optional state-level pre-truncated lower-bound specification (use `spec` itself for exact)
* `tree`: `SplitTree` certifying `specT` on `T₀ × [0, K]`
* Tail `y ≥ K` (`j = 1..12`) is verified directly on exact `spec` via 3-vertex affine check! -/
structure Poly3DCert where
  specT : Poly3DSpec
  tree  : SplitTree
  deriving Repr, DecidableEq

/-- One `y`-panel certificate on `T₀ × [ya, yb]` (used for smooth `low_beta` Taylor-(5,9) panels
and for the 2D `y = K` `tail0` slice with `ya = yb = K`). -/
structure PanelCert3D where
  ya    : RatQ
  yb    : RatQ
  specT : Poly3DSpec
  tree  : SplitTree
  deriving Repr, DecidableEq

/-! ## Low-Level Shift & `sAB` Helpers (Shared by `Poly3DSOS` and `Poly3DKernel`) -/

/-- Exact `Int` left bit-shift `z * 2^k`. -/
def intShiftL (z : Int) (k : Nat) : Int :=
  match z with
  | Int.ofNat n   => Int.ofNat (Nat.shiftLeft n k)
  | Int.negSucc n => Int.negOfNat (Nat.shiftLeft (Nat.add n 1) k)

/-- Multiply a 2D Kronecker-packed `Int` by `sAB = 1 + 2^B + 2^(9B)` using pure shifts & adds. -/
def mulSAB (ctx : Ctx2D) (z : Int) : Int :=
  Int.add (Int.add z (intShiftL z ctx.B)) (intShiftL z ctx.B9)

def mulSAB2 (ctx : Ctx2D) (z : Int) : Int := mulSAB ctx (mulSAB ctx z)
def mulSAB3 (ctx : Ctx2D) (z : Int) : Int := mulSAB ctx (mulSAB2 ctx z)
def mulSAB4 (ctx : Ctx2D) (z : Int) : Int := mulSAB2 ctx (mulSAB2 ctx z)
def mulSAB7 (ctx : Ctx2D) (z : Int) : Int := mulSAB3 ctx (mulSAB4 ctx z)
def mulSAB8 (ctx : Ctx2D) (z : Int) : Int := mulSAB4 ctx (mulSAB4 ctx z)

end YuQ9.Cert.Poly3D


