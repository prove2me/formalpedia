-- Prove2me | Definitions.hex_6c.hex_99.Def_YuQ9_Cert_Part3D
-- name    : YuQ9_Cert_Part3D
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:41:00.842126+00:00
-- url     : https://prove2.me/theorems/6c998c70-71f1-5237-90b7-08ada91a456f
-- title:
--   YuQ9.Cert.Part3D: verbatim lift of upstream YuQ9/Cert/Part3D.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Part3D.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 64 public constants, 27 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 898-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_00.hex_18.Def_YuQ9_Cert_Part3DEval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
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


