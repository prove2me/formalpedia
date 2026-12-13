-- Prove2me | Definitions.hex_46.hex_e3.Def_YuHalf_M406
-- name    : YuHalf_M406
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T06:53:26.039269+00:00
-- url     : https://prove2.me/theorems/46e3a60c-1ba6-5ef0-ba12-e80fd420b7b3

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Definitions.hex_32.hex_98.Def_YuHalf_M401
import Definitions.hex_5b.hex_9f.Def_YuHalf_M405
import Definitions.hex_28.hex_9e.Def_YuHalf_M400
import Definitions.hex_a3.hex_2d.Def_YuHalf_M402
import Definitions.hex_3d.hex_da.Def_YuHalf_M403
import Definitions.hex_8a.hex_e9.Def_YuHalf_M404
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: real semantics of the interval core `Iv`

Soundness of every operation of `QStab/Stage2/Cont/Cert/Iv.lean` (computational, W4) for the *weak*
membership `Iv.mem I x :↔ (I.ok = true → I.lo/S ≤ x ≤ I.hi/S)`
(design `scratch/cb5/DESIGN.md` §0; interface `scratch/cb5/W5_SPEC.lean`).

* `Iv.mem` and one lemma per operation: `mem_pt`, `mem_cst`, `mem_bad`, `mem_one`, `mem_add`, `mem_sub`,
  `mem_neg`, `mem_dbl`, `mem_mul`, `mem_sq`, `mem_inv`, `mem_sqrt`, `mem_divNat`, `mem_mulNat`, `mem_meet`,
  `mem_hullUp`, `mem_hullDn`, `mem_cube`, `mem_pow5`;
* the decision lemmas `pos_of_posB`, `neg_of_negB`, `nonneg_of_nonnegB`.

Rounding facts: `fdN`/`fdS` round down and `cdN`/`cdS` round up (`fdN_mul_le`, `le_cdN_mul`); the validated
square roots satisfy `sqrtLoN n ^ 2 ≤ n S ≤ sqrtHiN n ^ 2` (`sqrtLoN_mul_self_le`, `le_sqrtHiN_mul_self`).

This file contains no `sorry`.
-/

namespace QStab.Cont.Cert

open Iv

/-! ## Real semantics -/

/-- Real semantics (weak): if valid, `lo/S ≤ x ≤ hi/S`. -/
def Iv.mem (I : Iv) (x : ℝ) : Prop :=
  I.ok = true → (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

theorem S_pos : (0 : ℝ) < (S : ℝ) := by unfold S; norm_num

theorem S_nat_pos : 0 < S := by unfold S; norm_num

/-! ## `Int` helpers -/

theorem ile_iff (a b : Int) : ile a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [ile, Int.negSucc_eq] <;> omega

theorem ilt_iff (a b : Int) : ilt a b = true ↔ a < b := by
  cases a <;> cases b <;> simp [ilt, Int.negSucc_eq] <;> omega

theorem imin_eq (a b : Int) : imin a b = min a b := by
  unfold imin
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [min_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem imax_eq (a b : Int) : imax a b = max a b := by
  unfold imax
  cases h : ile a b
  · have : ¬ a ≤ b := fun h' => by simp [(ile_iff a b).mpr h'] at h
    simp [max_def, this]
  · have : a ≤ b := (ile_iff a b).mp h
    simp [this]

theorem fdN_mul_le (x : Int) {d : Nat} (hd : 0 < d) : fdN x d * (d : Int) ≤ x := by
  cases x with
  | ofNat n =>
    change ((n / d : Nat) : Int) * (d : Int) ≤ (n : Int)
    exact_mod_cast Nat.div_mul_le_self n d
  | negSucc n =>
    change Int.negSucc (n / d) * (d : Int) ≤ Int.negSucc n
    rw [Int.negSucc_eq, Int.negSucc_eq]
    have h := Nat.lt_div_mul_add (a := n) hd
    have h' : (n : Int) + 1 ≤ ((n / d : Nat) : Int) * d + d := by exact_mod_cast h
    nlinarith

theorem le_cdN_mul (x : Int) {d : Nat} (hd : 0 < d) : x ≤ cdN x d * (d : Int) := by
  cases x with
  | ofNat n =>
    change (n : Int) ≤ (((n + (d - 1)) / d : Nat) : Int) * (d : Int)
    have h := Nat.lt_div_mul_add (a := n + (d - 1)) hd
    have h3 : n ≤ (n + (d - 1)) / d * d := by omega
    exact_mod_cast h3
  | negSucc n =>
    change Int.negSucc n ≤ Int.negOfNat ((n + 1) / d) * (d : Int)
    rw [Int.negSucc_eq, Int.negOfNat_eq]
    have h := Nat.div_mul_le_self (n + 1) d
    have h' : (((n + 1) / d : Nat) : Int) * d ≤ (n : Int) + 1 := by exact_mod_cast h
    simp only [Int.ofNat_eq_natCast]
    nlinarith

theorem fdS_eq (x : Int) : fdS x = fdN x S := by
  cases x <;> rfl

theorem cdS_eq (x : Int) : cdS x = cdN x S := by
  cases x <;> rfl

/-- `⌊x/d⌋ ≤ x/d` in `ℝ`. -/
theorem fdN_le_div (x : Int) {d : Nat} (hd : 0 < d) : ((fdN x d : Int) : ℝ) ≤ (x : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast fdN_mul_le x hd

/-- `x/d ≤ ⌈x/d⌉` in `ℝ`. -/
theorem div_le_cdN (x : Int) {d : Nat} (hd : 0 < d) : (x : ℝ) / d ≤ ((cdN x d : Int) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  exact_mod_cast le_cdN_mul x hd

theorem fdS_le_div (x : Int) : ((fdS x : Int) : ℝ) ≤ (x : ℝ) / S := by
  rw [fdS_eq]; exact fdN_le_div x S_nat_pos

theorem div_le_cdS (x : Int) : (x : ℝ) / S ≤ ((cdS x : Int) : ℝ) := by
  rw [cdS_eq]; exact div_le_cdN x S_nat_pos

/-- Lower rounding step: if `q ≤ m/S` (`q = fdS m`) and `m/S² ≤ r`, then `q/S ≤ r`. -/
theorem fdS_div_le {m : Int} {r : ℝ} (h : (m : ℝ) / S / S ≤ r) :
    ((fdS m : Int) : ℝ) / S ≤ r :=
  (div_le_div_of_nonneg_right (fdS_le_div m) S_pos.le).trans h

/-- Upper rounding step: if `r ≤ m/S²`, then `r ≤ cdS m / S`. -/
theorem le_cdS_div {m : Int} {r : ℝ} (h : r ≤ (m : ℝ) / S / S) :
    r ≤ ((cdS m : Int) : ℝ) / S :=
  h.trans (div_le_div_of_nonneg_right (div_le_cdS m) S_pos.le)

/-- Corner bounds for a product of real intervals. -/
theorem mul_mem_corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨hcy, hyd⟩ := hy
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : a * y ≤ x * y := mul_le_mul_of_nonneg_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * c ≤ a * y := mul_le_mul_of_nonneg_left hcy ha0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : a * d ≤ a * y := mul_le_mul_of_nonpos_left hyd ha0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
    · have h1 : b * y ≤ x * y := mul_le_mul_of_nonpos_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hcy hb0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : b * d ≤ b * y := mul_le_mul_of_nonpos_left hyd hb0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_total 0 y with hy0 | hy0
    · have h1 : x * y ≤ b * y := mul_le_mul_of_nonneg_right hxb hy0
      rcases le_total 0 b with hb0 | hb0
      · have h2 : b * y ≤ b * d := mul_le_mul_of_nonneg_left hyd hb0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : b * y ≤ b * c := mul_le_mul_of_nonpos_left hcy hb0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : x * y ≤ a * y := mul_le_mul_of_nonpos_right hax hy0
      rcases le_total 0 a with ha0 | ha0
      · have h2 : a * y ≤ a * d := mul_le_mul_of_nonneg_left hyd ha0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h2 : a * y ≤ a * c := mul_le_mul_of_nonpos_left hcy ha0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))

/-! ## Validated square roots -/

/-- Validation of the lower root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem cond_lo_mul_self_le (N r : Nat) :
    cond (Nat.ble (Nat.mul r r) N) r 0 * cond (Nat.ble (Nat.mul r r) N) r 0 ≤ N := by
  cases h : Nat.ble (Nat.mul r r) N
  · simp
  · simpa using Nat.le_of_ble_eq_true h

/-- Validation of the upper root for an arbitrary proposed root `r` (never unfolds `isqrt`). -/
theorem le_cond_hi_mul_self (N r : Nat) :
    N ≤ cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) *
        cond (Nat.ble N (Nat.mul r r)) r
          (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N)) := by
  cases h1 : Nat.ble N (Nat.mul r r)
  · cases h2 : Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))
    · simp only [cond_false]
      change N ≤ (N + 1) * (N + 1)
      nlinarith
    · simpa using Nat.le_of_ble_eq_true h2
  · simpa using Nat.le_of_ble_eq_true h1

theorem sqrtLoN_mul_self_le (n : Nat) : sqrtLoN n * sqrtLoN n ≤ n * S :=
  cond_lo_mul_self_le (Nat.mul n S) (isqrt (Nat.mul n S))

theorem le_sqrtHiN_mul_self (n : Nat) : n * S ≤ sqrtHiN n * sqrtHiN n :=
  le_cond_hi_mul_self (Nat.mul n S) (isqrt (Nat.mul n S))

/-! ## One lemma per operation -/

theorem Iv.mem_pt (n : ℕ) : (pt n).mem ((n : ℝ) / (S : ℝ)) := by
  intro _
  simp [pt]

theorem Iv.mem_cst {lo hi : ℤ} {x : ℝ} (h1 : (lo : ℝ) / (S : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ) / (S : ℝ)) :
    (cst lo hi).mem x :=
  fun _ => ⟨h1, h2⟩

theorem Iv.mem_bad (x : ℝ) : bad.mem x := by
  intro h
  simp [bad] at h

theorem Iv.mem_one : one.mem 1 := by
  have h := Iv.mem_pt S
  rwa [div_self S_pos.ne'] at h

theorem Iv.mem_add {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (add a b).mem (x + y) := by
  intro hok
  simp only [add, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  simp only [add, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_sub {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (sub a b).mem (x - y) := by
  intro hok
  simp only [sub, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := ha hok.1
  obtain ⟨h3, h4⟩ := hb hok.2
  have e1 : Int.sub a.lo b.hi = a.lo - b.hi := rfl
  have e2 : Int.sub a.hi b.lo = a.hi - b.lo := rfl
  simp only [sub, e1, e2, Int.cast_sub, sub_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_neg {a : Iv} {x : ℝ} (ha : a.mem x) : (neg a).mem (-x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  have e1 : Int.neg a.hi = -a.hi := rfl
  have e2 : Int.neg a.lo = -a.lo := rfl
  simp only [neg, e1, e2, Int.cast_neg, neg_div]
  exact ⟨by linarith, by linarith⟩

theorem Iv.mem_dbl {a : Iv} {x : ℝ} (ha : a.mem x) : (dbl a).mem (2 * x) := by
  intro hok
  obtain ⟨h1, h2⟩ := ha hok
  simp only [dbl, Int.add_def, Int.cast_add, add_div]
  exact ⟨by linarith, by linarith⟩

/-- Scaled form of membership: `lo ≤ x S ≤ hi`. -/
theorem Iv.scaled {a : Iv} {x : ℝ} (ha : a.mem x) (hok : a.ok = true) :
    (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ) := by
  obtain ⟨h1, h2⟩ := ha hok
  exact ⟨(div_le_iff₀ S_pos).mp h1, (le_div_iff₀ S_pos).mp h2⟩

theorem Iv.mem_mul {a b : Iv} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (mul a b).mem (x * y) := by
  intro hok
  simp only [mul, Bool.and_eq_true] at hok
  obtain ⟨h1, h2⟩ := Iv.scaled ha hok.1
  obtain ⟨h3, h4⟩ := Iv.scaled hb hok.2
  obtain ⟨hc1, hc2⟩ := mul_mem_corners ⟨h1, h2⟩ ⟨h3, h4⟩
  have hS := S_pos
  have hxy : x * S * (y * S) / S / S = x * y := by field_simp
  simp only [mul, Int.mul_def, imin_eq, imax_eq]
  constructor
  · apply fdS_div_le
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc1 hS.le) hS.le
  · apply le_cdS_div
    push_cast
    rw [← hxy]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc2 hS.le) hS.le

theorem Iv.mem_sq {a : Iv} {x : ℝ} (ha : a.mem x) : (sq a).mem (x ^ 2) := by
  have hS := S_pos
  have hx2 : x ^ 2 = x * S * (x * S) / S / S := by field_simp
  unfold sq
  simp only [Int.mul_def]
  cases h1 : ile 0 a.lo
  · cases h2 : ile a.hi 0
    · -- `lo < 0 < hi`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      simp only [cond_false]
      constructor
      · simp only [Int.cast_zero, zero_div]; positivity
      · apply le_cdS_div
        rw [imax_eq, hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        rcases le_total 0 (x * S) with h0 | h0
        · exact le_max_of_le_right (by nlinarith)
        · exact le_max_of_le_left (by nlinarith)
    · -- `hi ≤ 0`
      intro hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      have hhi : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (ile_iff a.hi 0).mp h2
      simp only [cond_false, cond_true]
      constructor
      · apply fdS_div_le
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
      · apply le_cdS_div
        rw [hx2]
        apply div_le_div_of_nonneg_right _ hS.le
        apply div_le_div_of_nonneg_right _ hS.le
        push_cast
        nlinarith
  · -- `0 ≤ lo`
    intro hok
    obtain ⟨hl, hh⟩ := Iv.scaled ha hok
    have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp h1
    simp only [cond_true]
    constructor
    · apply fdS_div_le
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith
    · apply le_cdS_div
      rw [hx2]
      apply div_le_div_of_nonneg_right _ hS.le
      apply div_le_div_of_nonneg_right _ hS.le
      push_cast
      nlinarith

theorem Iv.mem_inv {a : Iv} {x : ℝ} (ha : a.mem x) : (inv a).mem x⁻¹ := by
  rcases a with ⟨lo, hi, ok⟩
  have hS := S_pos
  rcases lo with (_ | n) | n
  · exact Iv.mem_bad _
  · rcases hi with (_ | m) | m
    · exact Iv.mem_bad _
    · intro hok
      change ok = true at hok
      obtain ⟨hl, hh⟩ := Iv.scaled ha hok
      change ((Int.ofNat (n + 1) : Int) : ℝ) ≤ x * S at hl
      change x * S ≤ ((Int.ofNat (m + 1) : Int) : ℝ) at hh
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hl hh
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast at hl hh
      have hxS : 0 < x * S := lt_of_lt_of_le hn hl
      have hx : 0 < x := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hxS) hS.le
      change ((Int.ofNat (S2 / (m + 1)) : Int) : ℝ) / S ≤ x⁻¹ ∧
        x⁻¹ ≤ ((Int.ofNat ((S2 + n) / (n + 1)) : Int) : ℝ) / S
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hS2 : ((S2 : ℕ) : ℝ) = (S : ℝ) * S := by unfold S2 S; norm_num
      constructor
      · -- `⌊S²/(m+1)⌋ / S ≤ S²/((m+1) S) = S/(m+1) ≤ x⁻¹`
        have h1 : ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := by
          have := Nat.cast_div_le (m := S2) (n := m + 1) (α := ℝ)
          simpa using this
        rw [div_le_iff₀ hS]
        calc ((S2 / (m + 1) : ℕ) : ℝ) ≤ (S2 : ℝ) / ((m : ℝ) + 1) := h1
          _ = S * S / ((m : ℝ) + 1) := by rw [hS2]
          _ ≤ x⁻¹ * S := by
            rw [div_le_iff₀ hm]
            have : x⁻¹ * S * ((m : ℝ) + 1) ≥ x⁻¹ * S * (x * S) :=
              mul_le_mul_of_nonneg_left hh (by positivity)
            have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
            linarith
      · -- `x⁻¹ ≤ S/(n+1) = S²/((n+1) S) ≤ ⌈S²/(n+1)⌉ / S`
        have hq := Nat.lt_div_mul_add (a := S2 + n) (b := n + 1) (by omega)
        have hq' : S2 ≤ (S2 + n) / (n + 1) * (n + 1) := by omega
        have hq'' : (S2 : ℝ) ≤ (((S2 + n) / (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) := by
          exact_mod_cast hq'
        rw [le_div_iff₀ hS]
        have hxx : x⁻¹ * S * (x * S) = S * S := by field_simp
        have h3 : x⁻¹ * S * ((n : ℝ) + 1) ≤ x⁻¹ * S * (x * S) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        rw [hS2] at hq''
        nlinarith
    · exact Iv.mem_bad _
  · exact Iv.mem_bad _

theorem Iv.mem_sqrt {a : Iv} {x : ℝ} (ha : a.mem x) : (Iv.sqrt a).mem (Real.sqrt x) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨hl, hh⟩ := Iv.scaled ha hok
  have hS := S_pos
  have hr := sqrtLoN_mul_self_le a.lo.toNat
  have hR := le_sqrtHiN_mul_self a.hi.toNat
  change ((Int.ofNat (sqrtLoN a.lo.toNat) : Int) : ℝ) / S ≤ Real.sqrt x ∧
    Real.sqrt x ≤ ((Int.ofNat (sqrtHiN a.hi.toNat) : Int) : ℝ) / S
  generalize sqrtLoN a.lo.toNat = r at hr ⊢
  generalize sqrtHiN a.hi.toNat = R at hR ⊢
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
  constructor
  · -- lower end
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · rw [hr0]; simp [Real.sqrt_nonneg]
    · -- then `a.lo.toNat > 0`, so `a.lo > 0`
      have hpos : 0 < a.lo.toNat := by
        rcases Nat.eq_zero_or_pos a.lo.toNat with h0 | h0
        · rw [h0, Nat.zero_mul] at hr
          have : r * r = 0 := Nat.le_zero.mp hr
          have h := mul_self_eq_zero.mp this
          omega
        · exact h0
      have hlo : (a.lo.toNat : ℤ) = a.lo := Int.toNat_of_nonneg (by omega)
      have hlo' : ((a.lo.toNat : ℕ) : ℝ) = (a.lo : ℝ) := by exact_mod_cast hlo
      have hrr : (r : ℝ) * r ≤ (a.lo.toNat : ℝ) * S := by exact_mod_cast hr
      rw [hlo'] at hrr
      have hlo0 : (0 : ℝ) < a.lo := by rw [← hlo']; exact_mod_cast hpos
      have hx0 : 0 ≤ x := by
        have h1 : 0 < x * S := lt_of_lt_of_le hlo0 hl
        exact (lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h1) hS.le).le
      rw [Real.le_sqrt (by positivity) hx0]
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h2 : (a.lo : ℝ) * S ≤ x * S * S := mul_le_mul_of_nonneg_right hl hS.le
      nlinarith
  · -- upper end
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Real.sqrt_eq_zero'.mpr hx0]; positivity
    · have hxS : 0 < x * S := mul_pos hx0 hS
      have hhi0 : (0 : ℝ) < a.hi := lt_of_lt_of_le hxS hh
      have hhi : (a.hi.toNat : ℤ) = a.hi := Int.toNat_of_nonneg (by exact_mod_cast hhi0.le)
      have hhi' : ((a.hi.toNat : ℕ) : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhi
      have hRR : (a.hi.toNat : ℝ) * S ≤ (R : ℝ) * R := by exact_mod_cast hR
      rw [hhi'] at hRR
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have h2 : x * S * S ≤ (a.hi : ℝ) * S := mul_le_mul_of_nonneg_right hh hS.le
      nlinarith

theorem Iv.mem_divNat {a : Iv} {x : ℝ} (ha : a.mem x) {d : ℕ} (hd : 0 < d) :
    (divNat a d).mem (x / (d : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hS := S_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change ((fdN a.lo d : Int) : ℝ) / S ≤ x / d ∧ x / d ≤ ((cdN a.hi d : Int) : ℝ) / S
  constructor
  · calc ((fdN a.lo d : Int) : ℝ) / S ≤ (a.lo : ℝ) / d / S :=
          div_le_div_of_nonneg_right (fdN_le_div a.lo hd) hS.le
      _ = (a.lo : ℝ) / S / d := by ring
      _ ≤ x / d := div_le_div_of_nonneg_right h1 hd'.le
  · calc x / d ≤ (a.hi : ℝ) / S / d := div_le_div_of_nonneg_right h2 hd'.le
      _ = (a.hi : ℝ) / d / S := by ring
      _ ≤ ((cdN a.hi d : Int) : ℝ) / S := div_le_div_of_nonneg_right (div_le_cdN a.hi hd) hS.le

theorem Iv.mem_mulNat {a : Iv} {x : ℝ} (ha : a.mem x) (n : ℕ) : (mulNat a n).mem (x * (n : ℝ)) := by
  intro hok
  change a.ok = true at hok
  obtain ⟨h1, h2⟩ := ha hok
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  change ((Int.mul a.lo (Int.ofNat n) : Int) : ℝ) / S ≤ x * n ∧
    x * n ≤ ((Int.mul a.hi (Int.ofNat n) : Int) : ℝ) / S
  simp only [Int.mul_def, Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  constructor
  · calc (a.lo : ℝ) * n / S = (a.lo : ℝ) / S * n := by ring
      _ ≤ x * n := mul_le_mul_of_nonneg_right h1 hn
  · calc x * n ≤ (a.hi : ℝ) / S * n := mul_le_mul_of_nonneg_right h2 hn
      _ = (a.hi : ℝ) * n / S := by ring

theorem Iv.mem_meet {a b : Iv} {x : ℝ} (ha : a.mem x) (hb : b.mem x) : (meet a b).mem x := by
  unfold meet
  cases hA : a.ok
  · simpa [hA] using hb
  · cases hB : b.ok
    · simpa [hA, hB] using ha
    · intro _
      obtain ⟨h1, h2⟩ := ha hA
      obtain ⟨h3, h4⟩ := hb hB
      simp only [cond_true, imax_eq, imin_eq, Int.cast_max, Int.cast_min]
      have hS := S_pos
      constructor
      · rw [← max_div_div_right hS.le]
        exact max_le h1 h3
      · rw [← min_div_div_right hS.le]
        exact le_min h2 h4

/-- monotone hull: `a ∋ f(l)`, `b ∋ f(h)`, `f(l) ≤ y ≤ f(h)` -/
theorem Iv.mem_hullUp {a b : Iv} {u y v : ℝ} (ha : a.mem u) (hb : b.mem v) (h1 : u ≤ y) (h2 : y ≤ v) :
    (hullUp a b).mem y := by
  intro hok
  simp only [hullUp, Bool.and_eq_true] at hok
  exact ⟨(ha hok.1).1.trans h1, h2.trans (hb hok.2).2⟩

/-- antitone hull: `a ∋ f(l)` (the larger), `b ∋ f(h)` (the smaller), `f(h) ≤ y ≤ f(l)` -/
theorem Iv.mem_hullDn {a b : Iv} {u y v : ℝ} (ha : a.mem v) (hb : b.mem u) (h1 : u ≤ y) (h2 : y ≤ v) :
    (hullDn a b).mem y := by
  intro hok
  simp only [hullDn, Bool.and_eq_true] at hok
  exact ⟨(hb hok.2).1.trans h1, h2.trans (ha hok.1).2⟩

theorem Iv.mem_cube {a : Iv} {x : ℝ} (ha : a.mem x) : (cube a).mem (x ^ 3) := by
  have h := Iv.mem_mul (Iv.mem_sq ha) ha
  have e : x ^ 2 * x = x ^ 3 := by ring
  rw [e] at h
  exact h

theorem Iv.mem_pow5 {a : Iv} {x : ℝ} (ha : a.mem x) : (pow5 a).mem (x ^ 5) := by
  have h := Iv.mem_mul (Iv.mem_sq (Iv.mem_sq ha)) ha
  have e : (x ^ 2) ^ 2 * x = x ^ 5 := by ring
  rw [e] at h
  exact h

theorem Iv.pos_of_posB {a : Iv} {x : ℝ} (h : posB a = true) (ha : a.mem x) : 0 < x := by
  simp only [posB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast (ilt_iff 0 a.lo).mp hlt
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

theorem Iv.neg_of_negB {a : Iv} {x : ℝ} (h : negB a = true) (ha : a.mem x) : x < 0 := by
  simp only [negB, Bool.and_eq_true] at h
  obtain ⟨hok, hlt⟩ := h
  have hhi : (a.hi : ℝ) < 0 := by exact_mod_cast (ilt_iff a.hi 0).mp hlt
  have := (Iv.scaled ha hok).2
  have hS := S_pos
  nlinarith

theorem Iv.nonneg_of_nonnegB {a : Iv} {x : ℝ} (h : nonnegB a = true) (ha : a.mem x) : 0 ≤ x := by
  simp only [nonnegB, Bool.and_eq_true] at h
  obtain ⟨hok, hle⟩ := h
  have hlo : (0 : ℝ) ≤ a.lo := by exact_mod_cast (ile_iff 0 a.lo).mp hle
  have := (Iv.scaled ha hok).1
  have hS := S_pos
  nlinarith

end QStab.Cont.Cert
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B3: soundness of the base-gap checker

* `ivOfRat_mem`, `ivArith_rel`: the interval arithmetic `ivArith` (`QStab/Cert/BaseIv.lean`) encloses the real
  arithmetic `QStab.Sec9.realArith` for the weak membership `Iv.mem` of `QStab/Stage2/Cont/Cert/IvSound.lean`
  (relation preserved by every operation, `QStab.Cert.Pair.ArithRel`);
* `baseGap_rel`: relational parametricity of the generic base gap (`QStab/Cert/BaseExpr.lean`), one lemma per
  generic definition;
* `pieceOK_sound`, `chkPieces_sound`, `chkCell_sound`: an accepted certificate proves that the real base gap is
  positive on the whole range `[R0/10⁴, R1/10⁴]`;
* `gap_pos_of_split`: gluing two ranges.
-/

set_option autoImplicit false

namespace QStab.Sec9.CB3

open QStab.Sec9 QStab.Cont.Cert QStab.Cert.Pair

/-! ## The interval arithmetic encloses the real one -/

theorem ivOfRat_mem (n : Int) (d : Nat) : (ivOfRat n d).mem ((n : ℝ) / (d : ℝ)) := by
  unfold ivOfRat
  cases hd : Nat.beq d 0
  · have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    simp only [cond_false]
    intro _
    have hx : ((Int.mul n (Int.ofNat S) : Int) : ℝ) = (n : ℝ) * (S : ℝ) := by
      rw [show Int.mul n (Int.ofNat S) = n * (S : Int) from rfl]; push_cast; ring
    have h1 := fdN_le_div (Int.mul n (Int.ofNat S)) hdpos
    have h2 := div_le_cdN (Int.mul n (Int.ofNat S)) hdpos
    rw [hx] at h1 h2
    have hS := S_pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
    constructor
    · rw [div_le_iff₀ hS]
      calc ((fdN (Int.mul n (Int.ofNat S)) d : Int) : ℝ) ≤ (n : ℝ) * S / d := h1
        _ = (n : ℝ) / d * S := by ring
    · rw [le_div_iff₀ hS]
      calc (n : ℝ) / d * S = (n : ℝ) * S / d := by ring
        _ ≤ _ := h2
  · simp only [cond_true]
    exact Iv.mem_bad _

/-- `ivArith` encloses `realArith` (weak membership is preserved by every operation). -/
theorem ivArith_rel : ArithRel realArith ivArith (fun x I => I.mem x) where
  ofRat n d := ivOfRat_mem n d
  add ha hb := Iv.mem_add ha hb
  neg ha := Iv.mem_neg ha
  mul ha hb := Iv.mem_mul ha hb
  inv ha := Iv.mem_inv ha
  sqrt ha := Iv.mem_sqrt ha
  sq {a} {_} ha := by
    have h := Iv.mem_sq ha
    rw [pow_two] at h
    exact h

/-! ## Relational parametricity of the generic base gap -/

section Rel

variable {α β : Type} {A : Arith α} {B : Arith β} {R : α → β → Prop}

theorem foldl_rel {γ : Type} {fA : α → γ → α} {fB : β → γ → β}
    (hf : ∀ (a : α) (b : β) (y : γ), R a b → R (fA a y) (fB b y)) :
    ∀ (l : List γ) {a : α} {b : β}, R a b → R (l.foldl fA a) (l.foldl fB b)
  | [], _, _, hab => hab
  | y :: t, _, _, hab => foldl_rel hf t (hf _ _ y hab)

theorem kf_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (bx by' : Bool) :
    R (kf A ρ bx by') (kf B ρ' bx by') := by
  unfold kf
  by_cases hb : bx = by'
  · rw [if_pos hb, if_pos hb]
    exact h.mul (h.add (h.ofInt 1) hρ) (h.ofRat 1 2)
  · rw [if_neg hb, if_neg hb]
    exact h.mul (h.sub (h.ofInt 1) hρ) (h.ofRat 1 2)

theorem wt_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (x y : Nat) :
    R (wt A ρ x y) (wt B ρ' x y) :=
  h.mul (h.mul (kf_rel h hρ _ _) (kf_rel h hρ _ _)) (kf_rel h hρ _ _)

theorem wsum_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (mem : Nat → Bool) (b : Bool)
    (x : Nat) : R (wsum A ρ mem b x) (wsum B ρ' mem b x) := by
  unfold wsum
  refine foldl_rel (fun a a' y hab => ?_) _ (h.ofInt 0)
  by_cases hm : mem y = b
  · rw [if_pos hm, if_pos hm]
    exact h.add hab (wt_rel h hρ x y)
  · rw [if_neg hm, if_neg hm]
    exact hab

theorem G2_rel (h : ArithRel A B R) {p q : α} {p' q' : β} (hp : R p p') (hq : R q q') :
    R (G2 A p q) (G2 B p' q') := by
  have hs : R (A.sqrt (A.mul p q)) (B.sqrt (B.mul p' q')) := h.sqrt (h.mul hp hq)
  have hh : R (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))) (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q'))) :=
    h.mul (h.ofInt 2) hs
  have hlam : R (A.add (A.add A.LG (A.mul A.UG (A.mul (A.ofInt 2) (A.sqrt (A.mul p q)))))
      (A.mul A.VG (A.sq (A.mul (A.ofInt 2) (A.sqrt (A.mul p q))))))
      (B.add (B.add B.LG (B.mul B.UG (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q')))))
      (B.mul B.VG (B.sq (B.mul (B.ofInt 2) (B.sqrt (B.mul p' q')))))) :=
    h.add (h.add h.LG (h.mul h.UG hh)) (h.mul h.VG (h.sq hh))
  exact h.mul (h.sub (h.sqrt (h.add (h.ofInt 1) (h.sqrt (h.mul (h.ofInt 4) (h.mul hp hq))))) (h.ofInt 1))
    (h.div (h.add (h.mul (h.ofInt 2) hp) (h.mul hh hlam)) (h.add (h.ofInt 1) (h.mul hh hlam)))

theorem rhoA_rel (h : ArithRel A B R) {r : α} {r' : β} (hr : R r r') : R (rhoA A r) (rhoA B r') :=
  h.sqrt (h.sub (h.ofInt 1) (h.sq (h.sub (h.sq hr) (h.ofInt 1))))

theorem EG_rel (h : ArithRel A B R) {ρ : α} {ρ' : β} (hρ : R ρ ρ') (mem : Nat → Bool) :
    R (EG A ρ mem) (EG B ρ' mem) := by
  unfold EG
  exact h.mul (foldl_rel (fun a a' x hab => h.add hab (G2_rel h (wsum_rel h hρ mem true x)
    (wsum_rel h hρ mem false x))) _ (h.ofInt 0)) (h.ofRat 1 8)

theorem Ef_rel (h : ArithRel A B R) (mem : Nat → Bool) : R (Ef A mem) (Ef B mem) := by
  unfold Ef
  refine h.mul (foldl_rel (fun a a' y hab => ?_) _ (h.ofInt 0)) (h.ofRat 1 8)
  by_cases hm : mem y = true
  · rw [if_pos hm, if_pos hm]
    exact h.add hab (h.ofInt 1)
  · rw [if_neg hm, if_neg hm]
    exact h.add hab (h.ofInt (-1))

theorem powS_rel (h : ArithRel A B R) {m : α} {m' : β} (hm : R m m') :
    ∀ n : Nat, R (powS A m n) (powS B m' n)
  | 0 => hm
  | n + 1 => h.mul (powS_rel h hm n) hm

theorem PhatA_rel (h : ArithRel A B R) (coef : List Int) {m : α} {m' : β} (hm : R m m') :
    R (PhatA A coef m) (PhatA B coef m') := by
  unfold PhatA
  exact foldl_rel (fun a a' j hab => h.add hab (h.mul (h.ofRat (coef.getD j 0) 1000000000) (powS_rel h hm j)))
    _ (h.ofInt 1)

theorem BhatA_rel (h : ArithRel A B R) (coef : List Int) {m : α} {m' : β} (hm : R m m') :
    R (BhatA A coef m) (BhatA B coef m') :=
  h.mul (h.sub (h.ofInt 1) (h.sq hm)) (PhatA_rel h coef hm)

theorem baseGap_rel (h : ArithRel A B R) (coef : List Int) (mem : Nat → Bool) {r : α} {r' : β}
    (hr : R r r') : R (baseGap A coef mem r) (baseGap B coef mem r') :=
  h.sub (EG_rel h (rhoA_rel h hr) mem) (h.mul (h.sub hr (h.ofInt 1)) (BhatA_rel h coef (Ef_rel h mem)))

end Rel

/-! ## Soundness of the checker -/

theorem pieceOK_sound {coef : List Int} {mem : Nat → Bool} {a b : Nat} (hp : pieceOK coef mem a b = true)
    {r : ℝ} (hr0 : (a : ℝ) / (S : ℝ) ≤ r) (hr1 : r ≤ (b : ℝ) / (S : ℝ)) :
    0 < baseGap realArith coef mem r := by
  have hmem : (Iv.cst (Int.ofNat a) (Int.ofNat b)).mem r :=
    Iv.mem_cst (by simpa using hr0) (by simpa using hr1)
  exact Iv.pos_of_posB hp (baseGap_rel ivArith_rel coef mem hmem)

theorem chkPieces_sound {coef : List Int} {mem : Nat → Bool} {R1 : Nat} :
    ∀ (a : Nat) (bs : List Nat), chkPieces coef mem R1 a bs = true →
      ∀ r : ℝ, (a : ℝ) / (S : ℝ) ≤ r → r ≤ (R1 : ℝ) / 10000 → 0 < baseGap realArith coef mem r
  | _, [], h => by simp [chkPieces] at h
  | a, [b], h => by
    simp only [chkPieces, Bool.and_eq_true] at h
    intro r hr0 hr1
    refine pieceOK_sound h.1 hr0 (hr1.trans ?_)
    have hle : R1 * S ≤ b * 10000 := Nat.le_of_ble_eq_true h.2
    have hle' : (R1 : ℝ) * (S : ℝ) ≤ (b : ℝ) * 10000 := by exact_mod_cast hle
    rw [div_le_div_iff₀ (by norm_num) S_pos]
    linarith
  | a, b :: c :: rest, h => by
    simp only [chkPieces, Bool.and_eq_true] at h
    intro r hr0 hr1
    by_cases hrb : r ≤ (b : ℝ) / (S : ℝ)
    · exact pieceOK_sound h.1 hr0 hrb
    · exact chkPieces_sound b (c :: rest) h.2 r (le_of_lt (not_le.mp hrb)) hr1

/-- An accepted certificate for `(coef, idx)` on `[R0/10⁴, R1/10⁴]` proves the real base gap positive there. -/
theorem chkCell_sound {coef : List Int} {idx R0 R1 : Nat} {bs : List Nat}
    (h : chkCell coef idx R0 R1 bs = true) :
    ∀ r : ℝ, (R0 : ℝ) / 10000 ≤ r → r ≤ (R1 : ℝ) / 10000 → 0 < baseGap realArith coef (memOf idx) r := by
  cases bs with
  | nil => simp [chkCell] at h
  | cons b0 rest =>
    simp only [chkCell, Bool.and_eq_true] at h
    intro r hr0 hr1
    refine chkPieces_sound b0 rest h.2 r (le_trans ?_ hr0) hr1
    have hle : b0 * 10000 ≤ R0 * S := Nat.le_of_ble_eq_true h.1
    have hle' : (b0 : ℝ) * 10000 ≤ (R0 : ℝ) * (S : ℝ) := by exact_mod_cast hle
    rw [div_le_div_iff₀ S_pos (by norm_num)]
    linarith

/-- Gluing two ranges `[a, m]` and `[m, b]`. -/
theorem gap_pos_of_split {P : ℝ → Prop} {a m b : ℝ} (h1 : ∀ r, a ≤ r → r ≤ m → P r)
    (h2 : ∀ r, m ≤ r → r ≤ b → P r) : ∀ r, a ≤ r → r ≤ b → P r := by
  intro r ha hb
  rcases le_total r m with hm | hm
  · exact h1 r ha hm
  · exact h2 r hm hb

end QStab.Sec9.CB3
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B3: the generic base gap is positive on every cell (assembly of the kernel checks)

For each cell `k` and representative `idx`, the kernel-checked certificates `chk<k>_<idx>_<j>`
(`QStab/Cert/BaseData<k>.lean`, one per sub-range `[s_j/10⁴, s_{j+1}/10⁴]`) give, by `chkCell_sound` and
`gap_pos_of_split` (`QStab/Cert/BaseSound.lean`), `0 < baseGap realArith coef<k> (memOf idx) r` on
`[r₀, r₁]`; `gapPos` restates this for `cell k`. Generated by `scratch/cb3/gen_cells.py`.
-/

set_option autoImplicit false

namespace QStab.Sec9.CB3

open QStab.Sec9

/-- The generic base gap is positive on cell 0 for all seven representatives. -/
theorem gapPos0 (idx : Fin 7) (r : ℝ) (hr0 : (cell0.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell0.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell0.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell0.coef = coef0 := by decide
  have h0 : (cell0.r0 : ℝ) = (((11139 : ℕ)) : ℝ) / 10000 := by norm_num [cell0]
  have h1 : (cell0.r1 : ℝ) = (((11270 : ℕ)) : ℝ) / 10000 := by norm_num [cell0]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk0_0_0) r hr0 hr1
  · exact (gap_pos_of_split (gap_pos_of_split (chkCell_sound chk0_1_0) (chkCell_sound chk0_1_1)) (chkCell_sound chk0_1_2)) r hr0 hr1
  · exact (chkCell_sound chk0_2_0) r hr0 hr1
  · exact (chkCell_sound chk0_3_0) r hr0 hr1
  · exact (chkCell_sound chk0_4_0) r hr0 hr1
  · exact (chkCell_sound chk0_5_0) r hr0 hr1
  · exact (chkCell_sound chk0_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 1 for all seven representatives. -/
theorem gapPos1 (idx : Fin 7) (r : ℝ) (hr0 : (cell1.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell1.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell1.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell1.coef = coef1 := by decide
  have h0 : (cell1.r0 : ℝ) = (((11270 : ℕ)) : ℝ) / 10000 := by norm_num [cell1]
  have h1 : (cell1.r1 : ℝ) = (((11550 : ℕ)) : ℝ) / 10000 := by norm_num [cell1]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk1_0_0) r hr0 hr1
  · exact (gap_pos_of_split (gap_pos_of_split (chkCell_sound chk1_1_0) (chkCell_sound chk1_1_1)) (chkCell_sound chk1_1_2)) r hr0 hr1
  · exact (chkCell_sound chk1_2_0) r hr0 hr1
  · exact (chkCell_sound chk1_3_0) r hr0 hr1
  · exact (chkCell_sound chk1_4_0) r hr0 hr1
  · exact (chkCell_sound chk1_5_0) r hr0 hr1
  · exact (chkCell_sound chk1_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 2 for all seven representatives. -/
theorem gapPos2 (idx : Fin 7) (r : ℝ) (hr0 : (cell2.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell2.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell2.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell2.coef = coef2 := by decide
  have h0 : (cell2.r0 : ℝ) = (((11550 : ℕ)) : ℝ) / 10000 := by norm_num [cell2]
  have h1 : (cell2.r1 : ℝ) = (((12000 : ℕ)) : ℝ) / 10000 := by norm_num [cell2]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk2_0_0) r hr0 hr1
  · exact (gap_pos_of_split (chkCell_sound chk2_1_0) (chkCell_sound chk2_1_1)) r hr0 hr1
  · exact (chkCell_sound chk2_2_0) r hr0 hr1
  · exact (chkCell_sound chk2_3_0) r hr0 hr1
  · exact (chkCell_sound chk2_4_0) r hr0 hr1
  · exact (chkCell_sound chk2_5_0) r hr0 hr1
  · exact (chkCell_sound chk2_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 3 for all seven representatives. -/
theorem gapPos3 (idx : Fin 7) (r : ℝ) (hr0 : (cell3.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell3.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell3.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell3.coef = coef3 := by decide
  have h0 : (cell3.r0 : ℝ) = (((12000 : ℕ)) : ℝ) / 10000 := by norm_num [cell3]
  have h1 : (cell3.r1 : ℝ) = (((12600 : ℕ)) : ℝ) / 10000 := by norm_num [cell3]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk3_0_0) r hr0 hr1
  · exact (chkCell_sound chk3_1_0) r hr0 hr1
  · exact (chkCell_sound chk3_2_0) r hr0 hr1
  · exact (chkCell_sound chk3_3_0) r hr0 hr1
  · exact (chkCell_sound chk3_4_0) r hr0 hr1
  · exact (chkCell_sound chk3_5_0) r hr0 hr1
  · exact (chkCell_sound chk3_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 4 for all seven representatives. -/
theorem gapPos4 (idx : Fin 7) (r : ℝ) (hr0 : (cell4.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell4.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell4.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell4.coef = coef4 := by decide
  have h0 : (cell4.r0 : ℝ) = (((12600 : ℕ)) : ℝ) / 10000 := by norm_num [cell4]
  have h1 : (cell4.r1 : ℝ) = (((13050 : ℕ)) : ℝ) / 10000 := by norm_num [cell4]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk4_0_0) r hr0 hr1
  · exact (chkCell_sound chk4_1_0) r hr0 hr1
  · exact (chkCell_sound chk4_2_0) r hr0 hr1
  · exact (chkCell_sound chk4_3_0) r hr0 hr1
  · exact (chkCell_sound chk4_4_0) r hr0 hr1
  · exact (chkCell_sound chk4_5_0) r hr0 hr1
  · exact (chkCell_sound chk4_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 5 for all seven representatives. -/
theorem gapPos5 (idx : Fin 7) (r : ℝ) (hr0 : (cell5.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell5.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell5.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell5.coef = coef5 := by decide
  have h0 : (cell5.r0 : ℝ) = (((13050 : ℕ)) : ℝ) / 10000 := by norm_num [cell5]
  have h1 : (cell5.r1 : ℝ) = (((13330 : ℕ)) : ℝ) / 10000 := by norm_num [cell5]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk5_0_0) r hr0 hr1
  · exact (chkCell_sound chk5_1_0) r hr0 hr1
  · exact (chkCell_sound chk5_2_0) r hr0 hr1
  · exact (chkCell_sound chk5_3_0) r hr0 hr1
  · exact (chkCell_sound chk5_4_0) r hr0 hr1
  · exact (chkCell_sound chk5_5_0) r hr0 hr1
  · exact (chkCell_sound chk5_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 6 for all seven representatives. -/
theorem gapPos6 (idx : Fin 7) (r : ℝ) (hr0 : (cell6.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell6.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell6.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell6.coef = coef6 := by decide
  have h0 : (cell6.r0 : ℝ) = (((13330 : ℕ)) : ℝ) / 10000 := by norm_num [cell6]
  have h1 : (cell6.r1 : ℝ) = (((13500 : ℕ)) : ℝ) / 10000 := by norm_num [cell6]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk6_0_0) r hr0 hr1
  · exact (chkCell_sound chk6_1_0) r hr0 hr1
  · exact (chkCell_sound chk6_2_0) r hr0 hr1
  · exact (chkCell_sound chk6_3_0) r hr0 hr1
  · exact (chkCell_sound chk6_4_0) r hr0 hr1
  · exact (chkCell_sound chk6_5_0) r hr0 hr1
  · exact (chkCell_sound chk6_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 7 for all seven representatives. -/
theorem gapPos7 (idx : Fin 7) (r : ℝ) (hr0 : (cell7.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell7.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell7.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell7.coef = coef7 := by decide
  have h0 : (cell7.r0 : ℝ) = (((13500 : ℕ)) : ℝ) / 10000 := by norm_num [cell7]
  have h1 : (cell7.r1 : ℝ) = (((13560 : ℕ)) : ℝ) / 10000 := by norm_num [cell7]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk7_0_0) r hr0 hr1
  · exact (chkCell_sound chk7_1_0) r hr0 hr1
  · exact (chkCell_sound chk7_2_0) r hr0 hr1
  · exact (chkCell_sound chk7_3_0) r hr0 hr1
  · exact (chkCell_sound chk7_4_0) r hr0 hr1
  · exact (chkCell_sound chk7_5_0) r hr0 hr1
  · exact (chkCell_sound chk7_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 8 for all seven representatives. -/
theorem gapPos8 (idx : Fin 7) (r : ℝ) (hr0 : (cell8.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell8.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell8.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell8.coef = coef8 := by decide
  have h0 : (cell8.r0 : ℝ) = (((13560 : ℕ)) : ℝ) / 10000 := by norm_num [cell8]
  have h1 : (cell8.r1 : ℝ) = (((13610 : ℕ)) : ℝ) / 10000 := by norm_num [cell8]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk8_0_0) r hr0 hr1
  · exact (chkCell_sound chk8_1_0) r hr0 hr1
  · exact (chkCell_sound chk8_2_0) r hr0 hr1
  · exact (chkCell_sound chk8_3_0) r hr0 hr1
  · exact (chkCell_sound chk8_4_0) r hr0 hr1
  · exact (chkCell_sound chk8_5_0) r hr0 hr1
  · exact (chkCell_sound chk8_6_0) r hr0 hr1

/-- The generic base gap is positive on cell 9 for all seven representatives. -/
theorem gapPos9 (idx : Fin 7) (r : ℝ) (hr0 : (cell9.r0 : ℝ) ≤ r) (hr1 : r ≤ (cell9.r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn cell9.coef) (memOf idx.val) r := by
  have hc : List.ofFn cell9.coef = coef9 := by decide
  have h0 : (cell9.r0 : ℝ) = (((13610 : ℕ)) : ℝ) / 10000 := by norm_num [cell9]
  have h1 : (cell9.r1 : ℝ) = (((13635 : ℕ)) : ℝ) / 10000 := by norm_num [cell9]
  rw [hc]
  rw [h0] at hr0
  rw [h1] at hr1
  fin_cases idx
  · exact (chkCell_sound chk9_0_0) r hr0 hr1
  · exact (chkCell_sound chk9_1_0) r hr0 hr1
  · exact (chkCell_sound chk9_2_0) r hr0 hr1
  · exact (chkCell_sound chk9_3_0) r hr0 hr1
  · exact (chkCell_sound chk9_4_0) r hr0 hr1
  · exact (chkCell_sound chk9_5_0) r hr0 hr1
  · exact (chkCell_sound chk9_6_0) r hr0 hr1

/-- The generic base gap is positive on every cell, for all seven representatives. -/
theorem gapPos (k : Fin 10) (idx : Fin 7) (r : ℝ) (hr0 : ((cell k).r0 : ℝ) ≤ r) (hr1 : r ≤ ((cell k).r1 : ℝ)) :
    0 < baseGap realArith (List.ofFn (cell k).coef) (memOf idx.val) r := by
  fin_cases k
  · exact gapPos0 idx r hr0 hr1
  · exact gapPos1 idx r hr0 hr1
  · exact gapPos2 idx r hr0 hr1
  · exact gapPos3 idx r hr0 hr1
  · exact gapPos4 idx r hr0 hr1
  · exact gapPos5 idx r hr0 hr1
  · exact gapPos6 idx r hr0 hr1
  · exact gapPos7 idx r hr0 hr1
  · exact gapPos8 idx r hr0 hr1
  · exact gapPos9 idx r hr0 hr1

end QStab.Sec9.CB3


