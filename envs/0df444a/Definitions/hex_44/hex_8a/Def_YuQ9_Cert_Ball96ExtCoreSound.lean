-- Prove2me | Definitions.hex_44.hex_8a.Def_YuQ9_Cert_Ball96ExtCoreSound
-- name    : YuQ9_Cert_Ball96ExtCoreSound
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:16:00.770504+00:00
-- url     : https://prove2.me/theorems/448aabfb-75be-5140-b42a-e4b3b5ca3e26
-- title:
--   YuQ9.Cert.Ball96ExtCoreSound: verbatim lift of upstream YuQ9/Cert/Ball96ExtCoreSound.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Ball96ExtCoreSound.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 77 public constants, 13 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 553-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Ball96ExtCoreSound`: Soundness of Core Transcendental `Ball96Ext` Operations

Proves real soundness (`Bmem`) for:
* `B.powNat`, `B.scalePow2`, and exact auxiliary constants (`unitSym`, `unitPos`, `negOne`,
  `negTwo`, `negHalf`, `nineHalves`, `nine`, `neg67`).
* `B.ln2Ball`, `B.piBall` (via Machin's formula `16 arctan(1/5) - 4 arctan(1/239) = π`),
  `B.halfPiBall`, `B.twoPiBall`, `B.sqrt2Ball`, `B.sqrtPiBall`, `B.invSqrtPiBall`,
  `B.sqrt2DivPiBall`.
* `B.exp`, `B.log`, `B.sin`, `B.cos`, `B.cos2pi`, `B.rpow`, and `B.h2Ball`.

`B.erfc`, `B.erf`, `B.Phi`, and `B.PhiNeg` are proved sound in `YuQ9/Cert/Ball96ExtSound.lean`.
-/

namespace YuHalf.Cert

/-! ## 1. Elementary Helpers & Exact Auxiliary Constants -/

private theorem natsub_cast (p q : ℕ) :
    ((p - q : ℕ) : ℝ) = (p : ℝ) - q + ((q - p : ℕ) : ℝ) := by
  rcases le_total p q with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

private theorem cS_cast : ((B.cS : ℕ) : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
private theorem cO_cast : ((B.cO : ℕ) : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num

private theorem shl_cast (x n : ℕ) : ((Nat.shiftLeft x n : ℕ) : ℝ) = (x : ℝ) * 2 ^ n := by
  rw [show Nat.shiftLeft x n = x * 2 ^ n from Nat.shiftLeft_eq x n]
  push_cast; ring

private theorem shr_bounds (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
      (x : ℝ) < ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [show Nat.shiftRight x n = x / 2 ^ n from Nat.shiftRight_eq_div_pow x n]
  have h1 := Nat.div_mul_le_self x (2 ^ n)
  have h2 := Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (by positivity)
  constructor
  · have : (((x / 2 ^ n) * 2 ^ n : ℕ) : ℝ) ≤ x := by exact_mod_cast h1
    push_cast at this; exact this
  · have : (x : ℝ) < (((x / 2 ^ n) * 2 ^ n + 2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith

theorem Bmem_padRadius {poly : B} {okDom : Bool} {pad : Nat} {x y : ℝ}
    (hpoly : Bmem poly y)
    (herr : okDom = true → poly.ok = true → |x - y| ≤ (pad : ℝ) / 2 ^ 96) :
    Bmem ⟨poly.M, Nat.add poly.R pad, band okDom poly.ok⟩ x := by
  intro hok
  obtain ⟨hdom, hp_ok⟩ := band_eq_true_iff.mp hok
  have hy : |y - poly.mid| ≤ poly.rad := hpoly hp_ok
  have hxy := herr hdom hp_ok
  unfold Bin B.mid B.rad at hy ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  calc |x - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96|
      = |(x - y) + (y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96)| := by congr 1; ring
    _ ≤ |x - y| + |y - ((poly.M : ℝ) - 2 ^ 192) / 2 ^ 96| := abs_add_le _ _
    _ ≤ (pad : ℝ) / 2 ^ 96 + (poly.R : ℝ) / 2 ^ 96 := add_le_add hxy hy
    _ = ((poly.R : ℝ) + (pad : ℝ)) / 2 ^ 96 := by ring

theorem Bmem_padRadius_plain {poly : B} {pad : Nat} {x y : ℝ}
    (hpoly : Bmem poly y)
    (herr : poly.ok = true → |x - y| ≤ (pad : ℝ) / 2 ^ 96) :
    Bmem ⟨poly.M, Nat.add poly.R pad, poly.ok⟩ x := by
  have h := Bmem_padRadius (okDom := true) (pad := pad) hpoly (fun _ hp => herr hp)
  have hb : band true poly.ok = poly.ok := by cases poly.ok <;> rfl
  rwa [hb] at h

theorem Bmem_false (x : ℝ) : Bmem ⟨0, 0, false⟩ x := fun h => by cases h

theorem Bmem_unitSym {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) : Bmem B.unitSym x := by
  intro _
  rw [Bin_iff_Icc]
  unfold B.unitSym B.lbOf B.ubOf B.mid B.rad B.cO B.cS
  constructor <;> norm_num <;> linarith

theorem Bmem_unitSym_with_ok (k : Bool) {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    Bmem ⟨B.cO, B.cS, k⟩ x := by
  intro _
  exact Bmem_unitSym hlo hhi rfl

theorem Bmem_unitPos {x : ℝ} (hlo : 0 ≤ x) (hhi : x ≤ 1) : Bmem B.unitPos x := by
  intro _
  rw [Bin_iff_Icc]
  have hM : B.unitPos.M = 2 ^ 192 + 2 ^ 95 := rfl
  have hR : B.unitPos.R = 2 ^ 95 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad
  rw [hM, hR]; push_cast
  constructor <;> linarith

theorem Bmem_unitPos_with_ok (k : Bool) {x : ℝ} (hlo : 0 ≤ x) (hhi : x ≤ 1) :
    Bmem ⟨B.unitPos.M, B.unitPos.R, k⟩ x := by
  intro _
  exact Bmem_unitPos hlo hhi rfl

theorem Bmem_negOne : Bmem B.negOne (-1) := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.negOne.M = 2 ^ 192 - 2 ^ 96 := rfl
  have hR : B.negOne.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

theorem Bmem_negTwo : Bmem B.negTwo (-2) := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.negTwo.M = 2 ^ 192 - 2 * 2 ^ 96 := rfl
  have hR : B.negTwo.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

theorem Bmem_negHalf : Bmem B.negHalf (-1 / 2) := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.negHalf.M = 2 ^ 192 - 2 ^ 95 := rfl
  have hR : B.negHalf.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

theorem Bmem_nineHalves : Bmem B.nineHalves (9 / 2) := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.nineHalves.M = 2 ^ 192 + 4 * 2 ^ 96 + 2 ^ 95 := rfl
  have hR : B.nineHalves.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

theorem Bmem_nine : Bmem B.nine 9 := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.nine.M = 2 ^ 192 + 9 * 2 ^ 96 := rfl
  have hR : B.nine.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

theorem Bmem_neg67 : Bmem B.neg67 (-67) := by
  intro _; rw [Bin_iff_Icc]
  have hM : B.neg67.M = 2 ^ 192 - 67 * 2 ^ 96 := rfl
  have hR : B.neg67.R = 0 := rfl
  unfold B.lbOf B.ubOf B.mid B.rad; rw [hM, hR]; norm_num

/-! ### `B.powNat` and `B.scalePow2` -/

theorem Bmem_powNat {a : B} {x : ℝ} (ha : Bmem a x) (n : ℕ) :
    Bmem (B.powNat a n) (x ^ n) := by
  induction n with
  | zero =>
    intro _
    rw [pow_zero]
    have h1 := Bmem_one rfl
    simpa [B.powNat, B.one, Bin, B.mid, B.rad] using h1
  | succ k ih =>
    cases k with
    | zero => simpa [B.powNat] using ha
    | succ m =>
      simp only [B.powNat, B.withStrict_eq, pow_succ]
      exact Bmem_mul ih ha

theorem Bmem_scalePow2 {a : B} {x : ℝ} (ha : Bmem a x) (k : Int) :
    Bmem (B.scalePow2 a k) (x * (2 : ℝ) ^ k) := by
  intro hok
  unfold B.scalePow2 at hok ⊢
  dsimp only [] at hok ⊢
  cases k with
  | ofNat n =>
    dsimp only [] at hok ⊢
    have hxa := (Bin_iff_scaled a x).mp (ha hok)
    rw [Bin_iff_scaled, Int.ofNat_eq_natCast, zpow_natCast]
    simp only [Nat.sub_eq, Nat.add_eq]
    have h2pos : (0 : ℝ) < 2 ^ n := by positivity
    rw [natsub_cast (B.cO + Nat.shiftLeft (a.M - B.cO) n) (Nat.shiftLeft (B.cO - a.M) n)]
    push_cast
    rw [cO_cast, shl_cast, shl_cast, shl_cast]
    have hres : (0 : ℝ) ≤ ((Nat.shiftLeft (B.cO - a.M) n - (B.cO + Nat.shiftLeft (a.M - B.cO) n) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hdiff : ((a.M - B.cO : ℕ) : ℝ) - ((B.cO - a.M : ℕ) : ℝ) = (a.M : ℝ) - 2 ^ 192 := by
      rw [natsub_cast a.M B.cO, cO_cast]; ring
    have hscaled : |(x * 2 ^ n) * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) * 2 ^ n| ≤ (a.R : ℝ) * 2 ^ n := by
      have he : (x * 2 ^ n) * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) * 2 ^ n =
          (x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192)) * 2 ^ n := by ring
      rw [he, abs_mul, abs_of_pos h2pos]
      exact mul_le_mul_of_nonneg_right hxa h2pos.le
    rw [← hdiff] at hscaled
    rw [abs_le] at hscaled ⊢
    constructor <;> linarith [hscaled.1, hscaled.2]
  | negSucc n =>
    dsimp only [] at hok ⊢
    have hxa := (Bin_iff_scaled a x).mp (ha hok)
    rw [Bin_iff_scaled, zpow_negSucc]
    simp only [Nat.sub_eq, Nat.add_eq]
    set s := n + 1
    have h2pos : (0 : ℝ) < 2 ^ s := by positivity
    rw [natsub_cast (B.cO + Nat.shiftRight (a.M - B.cO) s) (Nat.shiftRight (B.cO - a.M) s)]
    push_cast
    rw [cO_cast]
    obtain ⟨hp1, hp2⟩ := shr_bounds (a.M - B.cO) s
    obtain ⟨hn1, hn2⟩ := shr_bounds (B.cO - a.M) s
    obtain ⟨hr1, hr2⟩ := shr_bounds a.R s
    have hres : (0 : ℝ) ≤ ((Nat.shiftRight (B.cO - a.M) s - (B.cO + Nat.shiftRight (a.M - B.cO) s) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hdiv : |x * ((2 : ℝ) ^ s)⁻¹ * 2 ^ 96 - (((a.M : ℝ) - 2 ^ 192) / 2 ^ s)| ≤ (a.R : ℝ) / 2 ^ s := by
      have he : x * ((2 : ℝ) ^ s)⁻¹ * 2 ^ 96 - (((a.M : ℝ) - 2 ^ 192) / 2 ^ s) =
          (x * 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192)) / 2 ^ s := by field_simp
      rw [he, abs_div, abs_of_pos h2pos]
      exact div_le_div_of_nonneg_right hxa h2pos.le
    have hrad : (a.R : ℝ) / 2 ^ s < (Nat.shiftRight a.R s : ℝ) + 1 := by
      rw [div_lt_iff₀ h2pos]; exact hr2
    have hmid_err : |((a.M : ℝ) - 2 ^ 192) / 2 ^ s -
        ((Nat.shiftRight (a.M - B.cO) s : ℝ) - (Nat.shiftRight (B.cO - a.M) s : ℝ))| ≤ 1 := by
      rcases le_total a.M B.cO with hle | hle
      · have hzero : a.M - B.cO = 0 := Nat.sub_eq_zero_of_le hle
        have hshr0 : Nat.shiftRight (a.M - B.cO) s = 0 := by
          rw [hzero]; exact (Nat.shiftRight_eq_div_pow 0 s).trans (Nat.zero_div _)
        have hsub : ((B.cO - a.M : ℕ) : ℝ) = 2 ^ 192 - a.M := by
          rw [Nat.cast_sub hle, cO_cast]
        rw [hshr0, Nat.cast_zero, zero_sub, sub_neg_eq_add]
        have h1 : (Nat.shiftRight (B.cO - a.M) s : ℝ) ≤ (2 ^ 192 - a.M) / 2 ^ s := by
          rw [le_div_iff₀ h2pos, ← hsub]; exact hn1
        have h2 : (2 ^ 192 - a.M) / 2 ^ s < (Nat.shiftRight (B.cO - a.M) s : ℝ) + 1 := by
          rw [div_lt_iff₀ h2pos, ← hsub]; exact hn2
        rw [abs_le]
        have heq : ((a.M : ℝ) - 2 ^ 192) / 2 ^ s = -((2 ^ 192 - (a.M : ℝ)) / 2 ^ s) := by ring
        rw [heq]
        constructor <;> linarith
      · have hzero : B.cO - a.M = 0 := Nat.sub_eq_zero_of_le hle
        have hshr0 : Nat.shiftRight (B.cO - a.M) s = 0 := by
          rw [hzero]; exact (Nat.shiftRight_eq_div_pow 0 s).trans (Nat.zero_div _)
        have hsub : ((a.M - B.cO : ℕ) : ℝ) = a.M - 2 ^ 192 := by
          rw [Nat.cast_sub hle, cO_cast]
        rw [hshr0, Nat.cast_zero, sub_zero]
        have h1 : (Nat.shiftRight (a.M - B.cO) s : ℝ) ≤ ((a.M : ℝ) - 2 ^ 192) / 2 ^ s := by
          rw [le_div_iff₀ h2pos, ← hsub]; exact hp1
        have h2 : ((a.M : ℝ) - 2 ^ 192) / 2 ^ s < (Nat.shiftRight (a.M - B.cO) s : ℝ) + 1 := by
          rw [div_lt_iff₀ h2pos, ← hsub]; exact hp2
        rw [abs_le]
        constructor <;> linarith
    rw [abs_le] at hdiv hmid_err ⊢
    constructor <;> linarith

/-! ## 2. Monotonicity from Nonnegative Derivative (Zero-Import MVT Helper) -/

theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have h0 := hnn c hc
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h0
    linarith

/-! ## 3. Odd-Denominator Series (`artanh` & `arctan`) and High-Precision Constants -/

/-- Partial sum `∑_{j=0}^{m-1} w^j / (2*(k + j) + 1)`. -/
noncomputable def oddSeriesTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, w ^ j / (2 * (k + j : ℝ) + 1)

theorem oddSeriesTail_zero_right (w : ℝ) (k : ℕ) : oddSeriesTail w k 0 = 0 := by
  simp [oddSeriesTail]

theorem oddSeriesTail_step (w : ℝ) (k m : ℕ) :
    1 / (2 * (k : ℝ) + 1) + w * oddSeriesTail w (k + 1) m = oddSeriesTail w k (m + 1) := by
  unfold oddSeriesTail
  rw [Finset.sum_range_succ' _ m, Finset.mul_sum]
  have h0 : w ^ 0 / (2 * (k + (0 : ℕ) : ℝ) + 1) = 1 / (2 * (k : ℝ) + 1) := by simp
  rw [h0]
  have hsum : ∑ j ∈ Finset.range m, w * (w ^ j / (2 * ((k + 1 : ℕ) + (j : ℕ) : ℝ) + 1)) =
      ∑ j ∈ Finset.range m, w ^ (j + 1) / (2 * ((k : ℝ) + (j + 1 : ℕ)) + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    push_cast
    ring
  rw [hsum]
  ring

theorem Bmem_oddSeriesHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (oddSeriesTail w k m) →
      Bmem (B.oddSeriesHorner wB k accB) (oddSeriesTail w 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    simpa [B.oddSeriesHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.oddSeriesHorner
    rw [B.withStrict_eq]
    have hinv : Bmem (B.invOddB k) (1 / (2 * (k : ℝ) + 1)) := by
      rw [B.invOddB_eq]
      have hcast : ((Int.ofNat 1 : ℤ) : ℝ) / ((Nat.add (Nat.mul 2 k) 1 : ℕ) : ℝ) =
          1 / (2 * (k : ℝ) + 1) := by
        simp only [Int.ofNat_eq_natCast, Nat.add_eq, Nat.mul_eq]
        push_cast; ring
      rw [← hcast]
      exact Bmem_ofRat 1 (Nat.add (Nat.mul 2 k) 1)
    have hstep : Bmem (B.add (B.invOddB k) (B.mul wB accB)) (oddSeriesTail w k (m + 1)) := by
      rw [← oddSeriesTail_step]
      exact Bmem_add hinv (Bmem_mul hw hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

/-- `artanh` Taylor remainder: for `|u| < 1` and `n : ℕ`,
`|log((1 + u)/(1 - u)) - 2 u ∑_{j<n} u^{2j}/(2j+1)| ≤ 2 |u|^{2n+1} / ((2n+1)(1 - u²))`. -/
theorem abs_log_artanh_sub_le (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    |Real.log ((1 + u) / (1 - u)) - 2 * u * oddSeriesTail (u ^ 2) 0 n| ≤
      2 * |u| ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - u ^ 2)) := by
  suffices hnonneg : ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      |Real.log ((1 + t) / (1 - t)) - 2 * t * oddSeriesTail (t ^ 2) 0 n| ≤
        2 * t ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - t ^ 2)) by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hu ⊢
      exact hnonneg hu0 hu
    · have ht0 : 0 ≤ -u := by linarith
      have ht1 : -u < 1 := by rwa [abs_of_nonpos hu0] at hu
      have h := hnonneg ht0 ht1
      rw [abs_of_nonpos hu0]
      have hinv : (1 + (-u)) / (1 - (-u)) = ((1 + u) / (1 - u))⁻¹ := by
        field_simp; ring
      have hlog : Real.log ((1 + (-u)) / (1 - (-u))) = -Real.log ((1 + u) / (1 - u)) := by
        rw [hinv, Real.log_inv]
      have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
      rw [hlog, hsq] at h
      have hneg : -Real.log ((1 + u) / (1 - u)) - 2 * (-u) * oddSeriesTail (u ^ 2) 0 n =
          -(Real.log ((1 + u) / (1 - u)) - 2 * u * oddSeriesTail (u ^ 2) 0 n) := by ring
      rwa [hneg, abs_neg] at h
  intro t ht0 ht1
  let P : ℝ → ℝ := fun x => 2 * ∑ j ∈ Finset.range n, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hP_eq : ∀ x, P x = 2 * x * oddSeriesTail (x ^ 2) 0 n := by
    intro x
    simp only [P, oddSeriesTail, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm 2 j, pow_succ']
    ring
  have hP_deriv : ∀ x, HasDerivAt P (2 * ∑ j ∈ Finset.range n, x ^ (2 * j)) x := by
    intro x
    have hsum : HasDerivAt (fun y => ∑ j ∈ Finset.range n, y ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (∑ j ∈ Finset.range n, x ^ (2 * j)) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
        simpa using hasDerivAt_pow (2 * j + 1) x
      refine (hp.div_const (2 * (j : ℝ) + 1)).congr_deriv ?_
      have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hc : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
      rw [hc]; field_simp [hne]
    exact hsum.const_mul 2
  let R : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - P x
  have hR0 : R 0 = 0 := by simp [R, P]
  have hR_deriv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt R (2 * x ^ (2 * n) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have hlog1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + x)) x := by
      have h := ((hasDerivAt_id x).const_add 1).log h1p.ne'
      simpa using h
    have hlog2 : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have h := ((hasDerivAt_id x).const_sub 1).log h1m.ne'
      simpa [div_eq_mul_inv] using h
    have hlog_eq : ∀ᶠ y in nhds x, Real.log ((1 + y) / (1 - y)) =
        Real.log (1 + y) - Real.log (1 - y) := by
      have hopen : IsOpen {y : ℝ | 0 < 1 + y ∧ 0 < 1 - y} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt continuous_const (continuous_const.sub continuous_id))
      filter_upwards [hopen.mem_nhds ⟨h1p, h1m⟩] with y hy
      exact Real.log_div hy.1.ne' hy.2.ne'
    have hlog_deriv : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      refine (hlog1.sub hlog2).congr_of_eventuallyEq hlog_eq |>.congr_deriv ?_
      have h1x2 : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
      rw [h1x2]; field_simp [h1p.ne', h1m.ne']; ring
    refine (hlog_deriv.sub (hP_deriv x)).congr_deriv ?_
    have hgeom : (∑ j ∈ Finset.range n, (x ^ 2) ^ j) * (1 - x ^ 2) = 1 - (x ^ 2) ^ n := by
      have := geom_sum_mul (x ^ 2) n
      linarith
    have hpow : ∀ j, x ^ (2 * j) = (x ^ 2) ^ j := fun j => pow_mul x 2 j
    simp_rw [hpow]
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx1]
    field_simp [hne]
    linarith [hgeom]
  have hR_nonneg : 0 ≤ R t := by
    have h := le_of_hasDerivAt_nonneg ht0
      (fun x hx => (hR_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hR_deriv x ⟨hx.1.le, hx.2.le⟩)
      (fun x hx => by
        have hx0 : 0 ≤ x := hx.1.le
        have hx1 : x < 1 := lt_of_lt_of_le hx.2 ht1.le
        have hden : 0 < 1 - x ^ 2 := by nlinarith
        positivity)
    linarith [hR0]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  let U : ℝ → ℝ := fun x => 2 * x ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - t ^ 2)) - R x
  have hU0 : U 0 = 0 := by simp [U, hR0]
  have hU_deriv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt U (2 * x ^ (2 * n) / (1 - t ^ 2) - 2 * x ^ (2 * n) / (1 - x ^ 2)) x := by
    intro x hx
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) x := by
      simpa using hasDerivAt_pow (2 * n + 1) x
    have h1 : HasDerivAt (fun y : ℝ => 2 * y ^ (2 * n + 1) / ((2 * n + 1 : ℝ) * (1 - t ^ 2)))
        (2 * x ^ (2 * n) / (1 - t ^ 2)) x := by
      refine ((hp.const_mul 2).div_const ((2 * n + 1 : ℝ) * (1 - t ^ 2))).congr_deriv ?_
      have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
      have hc : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
      rw [hc]; field_simp [hne, h1t2.ne']
    exact h1.sub (hR_deriv x hx)
  have hU_nonneg : 0 ≤ U t := by
    have h := le_of_hasDerivAt_nonneg ht0
      (fun x hx => (hU_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hU_deriv x ⟨hx.1.le, hx.2.le⟩)
      (fun x hx => by
        have hx0 : 0 ≤ x := hx.1.le
        have hx2 : x ^ 2 ≤ t ^ 2 := by nlinarith [hx.1, hx.2]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hx2, h1t2]
        have hle : 2 * x ^ (2 * n) / (1 - x ^ 2) ≤ 2 * x ^ (2 * n) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1t2 (by linarith)
        linarith)
    linarith [hU0]
  rw [← hP_eq t]
  change |R t| ≤ _
  rw [abs_of_nonneg hR_nonneg]
  dsimp only [U] at hU_nonneg
  linarith

/-- `arctan` Taylor remainder: for `0 ≤ u` and `n : ℕ`,
`|arctan u - u ∑_{j<n} (-u²)^j / (2j+1)| ≤ u^{2n+1} / (2n+1)`. -/
theorem abs_arctan_sub_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.arctan u - u * oddSeriesTail (-(u ^ 2)) 0 n| ≤
      u ^ (2 * n + 1) / (2 * n + 1 : ℝ) := by
  let P : ℝ → ℝ := fun x => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hP_eq : ∀ x, P x = x * oddSeriesTail (-(x ^ 2)) 0 n := by
    intro x
    simp only [P, oddSeriesTail, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show -(x ^ 2) = (-1 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 j, pow_succ']
    ring
  have hP_deriv : ∀ x, HasDerivAt P (∑ j ∈ Finset.range n, (-(x ^ 2)) ^ j) x := by
    intro x
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
      simpa using hasDerivAt_pow (2 * j + 1) x
    refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const (2 * (j : ℝ) + 1)).congr_deriv ?_
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hc : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
    rw [hc, show -(x ^ 2) = (-1 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 j]
    field_simp [hne]
  let R : ℝ → ℝ := fun x => Real.arctan x - P x
  have hR0 : R 0 = 0 := by simp [R, P]
  have hR_deriv : ∀ x : ℝ, HasDerivAt R ((-(x ^ 2)) ^ n / (1 + x ^ 2)) x := by
    intro x
    refine ((Real.hasDerivAt_arctan x).sub (hP_deriv x)).congr_deriv ?_
    have hgeom : (∑ j ∈ Finset.range n, (-(x ^ 2)) ^ j) * (1 + x ^ 2) = 1 - (-(x ^ 2)) ^ n := by
      have := geom_sum_mul (-(x ^ 2)) n
      linarith
    have hne : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    linarith
  have hbd : ∀ x : ℝ, |(-(x ^ 2)) ^ n / (1 + x ^ 2)| ≤ x ^ (2 * n) := by
    intro x
    have hden : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
    have hnn : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + x ^ 2), abs_pow, abs_neg,
      abs_of_nonneg (sq_nonneg x), ← pow_mul]
    exact div_le_self hnn hden
  let Bnd : ℝ → ℝ := fun x => x ^ (2 * n + 1) / (2 * n + 1 : ℝ)
  have hB0 : Bnd 0 = 0 := by simp [Bnd]
  have hB_deriv : ∀ x : ℝ, HasDerivAt Bnd (x ^ (2 * n)) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * n + 1)) (((2 * n + 1 : ℕ) : ℝ) * x ^ (2 * n)) x := by
      simpa using hasDerivAt_pow (2 * n + 1) x
    refine (hp.div_const (2 * n + 1 : ℝ)).congr_deriv ?_
    have hne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    have hc : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
    rw [hc]; field_simp [hne]
  have hpos : 0 ≤ Bnd u - R u := by
    have h := le_of_hasDerivAt_nonneg hu
      (fun x _ => ((hB_deriv x).sub (hR_deriv x)).continuousAt.continuousWithinAt)
      (fun x _ => (hB_deriv x).sub (hR_deriv x))
      (fun x _ => by have := (abs_le.mp (hbd x)).2; linarith)
    change Bnd 0 - R 0 ≤ Bnd u - R u at h
    linarith [hB0, hR0]
  have hneg : 0 ≤ Bnd u + R u := by
    have h := le_of_hasDerivAt_nonneg hu
      (fun x _ => ((hB_deriv x).add (hR_deriv x)).continuousAt.continuousWithinAt)
      (fun x _ => (hB_deriv x).add (hR_deriv x))
      (fun x _ => by have := (abs_le.mp (hbd x)).1; linarith)
    change Bnd 0 + R 0 ≤ Bnd u + R u at h
    linarith [hB0, hR0]
  rw [← hP_eq u]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Machin's formula: `16 * arctan(1/5) - 4 * arctan(1/239) = π`. -/
theorem machin_pi :
    16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) = Real.pi := by
  have h1 : Real.arctan (1 / 5) + Real.arctan (1 / 5) = Real.arctan (5 / 12) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h2 : Real.arctan (5 / 12) + Real.arctan (5 / 12) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h3 : Real.arctan 1 + Real.arctan (1 / 239) = Real.arctan (120 / 119) := by
    rw [Real.arctan_add (by norm_num)]; congr 1; norm_num
  have h4 := Real.arctan_one
  linarith

theorem Bmem_ln2Raw : Bmem B.ln2Raw (Real.log 2) := by
  unfold B.ln2Raw
  have hu : Bmem (B.ofRat 1 3) ((1 : ℝ) / 3) := by simpa using Bmem_ofRat 1 3
  have hw : Bmem (B.ofRat 1 9) (((1 : ℝ) / 3) ^ 2) := by
    have : ((1 : ℝ) / 3) ^ 2 = (1 : ℝ) / 9 := by norm_num
    rw [this]; simpa using Bmem_ofRat 1 9
  have hs : Bmem (B.oddSeriesHorner (B.ofRat 1 9) 32 B.zero)
      (oddSeriesTail (((1 : ℝ) / 3) ^ 2) 0 32) := by
    simpa using Bmem_oddSeriesHorner hw 32 0 (by rw [oddSeriesTail_zero_right]; exact Bmem_zero)
  have hv : Bmem (B.scalePow2 (B.mul (B.ofRat 1 3) (B.oddSeriesHorner (B.ofRat 1 9) 32 B.zero)) 1)
      (2 * ((1 : ℝ) / 3) * oddSeriesTail (((1 : ℝ) / 3) ^ 2) 0 32) := by
    have hmul := Bmem_scalePow2 (Bmem_mul hu hs) 1
    have he : ((1 : ℝ) / 3) * oddSeriesTail (((1 : ℝ) / 3) ^ 2) 0 32 * (2 : ℝ) ^ (1 : Int) =
        2 * ((1 : ℝ) / 3) * oddSeriesTail (((1 : ℝ) / 3) ^ 2) 0 32 := by norm_num; ring
    rwa [he] at hmul
  refine Bmem_padRadius_plain (pad := 1) hv fun _ => ?_
  have hlog2 : Real.log 2 = Real.log ((1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3)) := by
    congr 1; norm_num
  rw [hlog2]
  refine (abs_log_artanh_sub_le 32 (u := (1 : ℝ) / 3) (by norm_num)).trans ?_
  norm_num

theorem Bmem_ln2Ball : Bmem B.ln2Ball (Real.log 2) := by
  rw [B.ln2Ball_eq]; exact Bmem_ln2Raw

theorem Bmem_atanInv5Raw : Bmem B.atanInv5Raw (Real.arctan (1 / 5)) := by
  unfold B.atanInv5Raw
  have hu : Bmem (B.ofRat 1 5) ((1 : ℝ) / 5) := by simpa using Bmem_ofRat 1 5
  have hw : Bmem (B.ofRat (-1) 25) (-(((1 : ℝ) / 5) ^ 2)) := by
    have : -(((1 : ℝ) / 5) ^ 2) = (-1 : ℝ) / 25 := by norm_num
    rw [this]; simpa using Bmem_ofRat (-1) 25
  have hs : Bmem (B.oddSeriesHorner (B.ofRat (-1) 25) 22 B.zero)
      (oddSeriesTail (-(((1 : ℝ) / 5) ^ 2)) 0 22) := by
    simpa using Bmem_oddSeriesHorner hw 22 0 (by rw [oddSeriesTail_zero_right]; exact Bmem_zero)
  have hv := Bmem_mul hu hs
  refine Bmem_padRadius_plain (pad := 1) hv fun _ => ?_
  refine (abs_arctan_sub_le 22 (u := (1 : ℝ) / 5) (by norm_num)).trans ?_
  norm_num

theorem Bmem_atanInv239Raw : Bmem B.atanInv239Raw (Real.arctan (1 / 239)) := by
  unfold B.atanInv239Raw
  have hu : Bmem (B.ofRat 1 239) ((1 : ℝ) / 239) := by simpa using Bmem_ofRat 1 239
  have hw : Bmem (B.ofRat (-1) 57121) (-(((1 : ℝ) / 239) ^ 2)) := by
    have : -(((1 : ℝ) / 239) ^ 2) = (-1 : ℝ) / 57121 := by norm_num
    rw [this]; simpa using Bmem_ofRat (-1) 57121
  have hs : Bmem (B.oddSeriesHorner (B.ofRat (-1) 57121) 7 B.zero)
      (oddSeriesTail (-(((1 : ℝ) / 239) ^ 2)) 0 7) := by
    simpa using Bmem_oddSeriesHorner hw 7 0 (by rw [oddSeriesTail_zero_right]; exact Bmem_zero)
  have hv := Bmem_mul hu hs
  refine Bmem_padRadius_plain (pad := 1) hv fun _ => ?_
  refine (abs_arctan_sub_le 7 (u := (1 : ℝ) / 239) (by norm_num)).trans ?_
  norm_num

theorem Bmem_piRaw : Bmem B.piRaw Real.pi := by
  unfold B.piRaw
  rw [← machin_pi]
  have h1 : Bmem (B.scalePow2 B.atanInv5Raw 4) (16 * Real.arctan (1 / 5)) := by
    have := Bmem_scalePow2 Bmem_atanInv5Raw 4
    have he : Real.arctan (1 / 5) * (2 : ℝ) ^ (4 : Int) = 16 * Real.arctan (1 / 5) := by
      norm_num; ring
    rwa [he] at this
  have h2 : Bmem (B.scalePow2 B.atanInv239Raw 2) (4 * Real.arctan (1 / 239)) := by
    have := Bmem_scalePow2 Bmem_atanInv239Raw 2
    have he : Real.arctan (1 / 239) * (2 : ℝ) ^ (2 : Int) = 4 * Real.arctan (1 / 239) := by
      norm_num; ring
    rwa [he] at this
  exact Bmem_sub h1 h2

theorem Bmem_piBall : Bmem B.piBall Real.pi := by
  rw [B.piBall_eq]; exact Bmem_piRaw

theorem Bmem_halfPiBall : Bmem B.halfPiBall (Real.pi / 2) := by
  rw [B.halfPiBall_eq]; unfold B.halfPiRaw
  have := Bmem_scalePow2 Bmem_piRaw (-1)
  have he : Real.pi * (2 : ℝ) ^ (-1 : Int) = Real.pi / 2 := by norm_num; ring
  rwa [he] at this

theorem Bmem_twoPiBall : Bmem B.twoPiBall (2 * Real.pi) := by
  rw [B.twoPiBall_eq]; unfold B.twoPiRaw
  have := Bmem_scalePow2 Bmem_piRaw 1
  have he : Real.pi * (2 : ℝ) ^ (1 : Int) = 2 * Real.pi := by norm_num; ring
  rwa [he] at this

theorem Bmem_sqrt2Ball : Bmem B.sqrt2Ball (Real.sqrt 2) := by
  rw [B.sqrt2Ball_eq]; exact Bmem_sqrt Bmem_two

theorem Bmem_sqrtPiBall : Bmem B.sqrtPiBall (Real.sqrt Real.pi) := by
  rw [B.sqrtPiBall_eq]; exact Bmem_sqrt Bmem_piRaw

theorem Bmem_invSqrtPiBall : Bmem B.invSqrtPiBall (Real.sqrt Real.pi)⁻¹ := by
  rw [B.invSqrtPiBall_eq]; exact Bmem_inv (Bmem_sqrt Bmem_piRaw)

theorem Bmem_sqrt2DivPiBall : Bmem B.sqrt2DivPiBall (Real.sqrt (2 / Real.pi)) := by
  rw [B.sqrt2DivPiBall_eq]; exact Bmem_sqrt (Bmem_div Bmem_two Bmem_piRaw)

/-! ## 4. Soundness of `B.exp` -/

noncomputable def expPosTail (r : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), r ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)

theorem expPosTail_zero_right (r : ℝ) (k : ℕ) : expPosTail r k 0 = 1 := by
  unfold expPosTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')

theorem expPosTail_zero_left (r : ℝ) (m : ℕ) :
    expPosTail r 0 m = ∑ j ∈ Finset.range (m + 1), r ^ j / (j.factorial : ℝ) := by
  unfold expPosTail
  refine Finset.sum_congr rfl fun j _ => by simp

theorem expPosTail_step (r : ℝ) (k m : ℕ) :
    1 + (r * (1 / (k + 1 : ℝ))) * expPosTail r (k + 1) m = expPosTail r k (m + 1) := by
  unfold expPosTail
  have h0 : r ^ 0 * (k.factorial : ℝ) / ((k + 0).factorial : ℝ) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (m + 1),
      r * (1 / (k + 1 : ℝ)) * (r ^ j * ((k + 1).factorial : ℝ) / ((k + 1 + j).factorial : ℝ)) =
      ∑ j ∈ Finset.range (m + 1),
        r ^ (j + 1) * (k.factorial : ℝ) / ((k + (j + 1)).factorial : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hadd : k + 1 + j = k + (j + 1) := by omega
    rw [hadd, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    push_cast
    field_simp [hk1]
  rw [hsum]; ring

theorem Bmem_expHorner {rB : B} {r : ℝ} (hr : Bmem rB r) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (expPosTail r k m) →
      Bmem (B.expHorner rB k accB) (expPosTail r 0 (k + m)) := by
  induction k with
  | zero =>
    intro m accB hacc
    simpa [B.expHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.expHorner
    rw [B.withStrict_eq]
    have hinv : Bmem (B.invNatB k) (1 / (k + 1 : ℝ)) := by
      rw [B.invNatB_eq]
      have hcast : ((Int.ofNat 1 : ℤ) : ℝ) / ((Nat.add k 1 : ℕ) : ℝ) = 1 / (k + 1 : ℝ) := by
        simp only [Int.ofNat_eq_natCast, Nat.add_eq]; push_cast; ring
      rw [← hcast]; exact Bmem_ofRat 1 (Nat.add k 1)
    have hstep : Bmem (B.add B.one (B.mul (B.mul rB (B.invNatB k)) accB))
        (expPosTail r k (m + 1)) := by
      rw [← expPosTail_step]
      exact Bmem_add Bmem_one (Bmem_mul (Bmem_mul hr hinv) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_expSmall {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (B.expSmall rB) (Real.exp r) := by
  unfold B.expSmall
  have hpoly : Bmem (B.expHorner rB 24 B.one)
      (∑ j ∈ Finset.range 25, r ^ j / (j.factorial : ℝ)) := by
    rw [← expPosTail_zero_left r 24]
    exact Bmem_expHorner hr 24 0 (by rw [expPosTail_zero_right]; exact Bmem_one)
  refine Bmem_padRadius hpoly fun hdom _ => ?_
  obtain ⟨hlo, hhi⟩ := band_eq_true_iff.mp hdom
  have hr_lo : -1 / 2 ≤ r := B.le_sound hlo Bmem_negHalf hr
  have hr_hi : r ≤ 1 / 2 := B.le_sound hhi hr Bmem_half
  have habs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd := Real.exp_bound (n := 25) (by linarith) (by omega)
  have hpow : |r| ^ 25 ≤ (1 / 2 : ℝ) ^ 25 := pow_le_pow_left₀ (abs_nonneg r) habs 25
  simp only [Nat.cast_one]
  refine hbd.trans ?_
  calc |r| ^ 25 * ((Nat.succ 25 : ℕ) / ((Nat.factorial 25 : ℕ) * (25 : ℕ)))
      ≤ (1 / 2 : ℝ) ^ 25 * ((Nat.succ 25 : ℕ) / ((Nat.factorial 25 : ℕ) * (25 : ℕ))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ (1 : ℝ) / 2 ^ 96 := by norm_num [Nat.factorial]

theorem exp_neg67_le : Real.exp (-67) ≤ 1 / 2 ^ 96 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h1 : (96 : ℝ) * Real.log 2 < 67 := by linarith
  have h2 : Real.log ((2 : ℝ) ^ 96) < 67 := by
    rw [Real.log_pow]; push_cast; exact h1
  have h3 : (2 : ℝ) ^ 96 < Real.exp 67 := by
    have := Real.exp_lt_exp.mpr h2
    rwa [Real.exp_log (by positivity)] at this
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h3.le

theorem Bmem_expPt {p : B} {x : ℝ} (hp : Bmem p x) :
    Bmem (B.expPt p) (Real.exp x) := by
  unfold B.expPt
  cases hle : B.le p B.neg67
  · rw [bsel_false]
    set k := B.expHintK p
    have hr : Bmem (B.sub p (B.mul (B.ofInt k) B.ln2Ball)) (x - (k : ℝ) * Real.log 2) :=
      Bmem_sub hp (Bmem_mul (Bmem_ofInt k) Bmem_ln2Ball)
    have hsc := Bmem_scalePow2 (Bmem_expSmall hr) k
    have heq : Real.exp (x - (k : ℝ) * Real.log 2) * (2 : ℝ) ^ k = Real.exp x := by
      have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      rw [h2k, ← Real.exp_add]
      congr 1; ring
    rwa [heq] at hsc
  · rw [bsel_true]
    intro _
    have hx : x ≤ -67 := B.le_sound hle hp Bmem_neg67
    apply Bin_fromNonnegBounds
    · simp; exact (Real.exp_pos x).le
    · simp only [Nat.cast_one]
      exact (Real.exp_le_exp.mpr hx).trans exp_neg67_le

private theorem scalePow2_ok (a : B) (k : Int) : (B.scalePow2 a k).ok = a.ok := by
  unfold B.scalePow2; cases k <;> rfl

private theorem expPt_ok_imp {p : B} (hok : (B.expPt p).ok = true) : p.ok = true := by
  unfold B.expPt at hok
  cases hle : B.le p B.neg67
  · rw [hle, bsel_false, scalePow2_ok] at hok
    unfold B.expSmall at hok
    have hdom := (band_eq_true_iff.mp hok).1
    have hle1 := (band_eq_true_iff.mp hdom).1
    unfold B.le at hle1
    have hrok := (band_eq_true_iff.mp (band_eq_true_iff.mp hle1).1).2
    unfold B.sub B.subR B.addR at hrok
    exact (band_eq_true_iff.mp hrok).1
  · rw [hle, bsel_true] at hok
    unfold B.fromNonnegBounds at hok
    exact hok

private theorem exp_ok_imp {a : B} (hok : (B.exp a).ok = true) : a.ok = true := by
  unfold B.exp at hok
  cases hr0 : Nat.beq a.R 0
  · rw [hr0, bsel_false, B.withStrict_eq, B.withStrict_eq] at hok
    have hhi := (band_eq_true_iff.mp hok).2
    have hup := expPt_ok_imp hhi
    rwa [(B.upperBall_spec a).1] at hup
  · rw [hr0, bsel_true] at hok
    exact expPt_ok_imp hok

theorem Bmem_exp {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.exp a) (Real.exp x) := by
  unfold B.exp
  cases hr0 : Nat.beq a.R 0
  · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
    intro hok
    have hhi := (band_eq_true_iff.mp hok).2
    have ha_ok : a.ok = true := by
      have hup := expPt_ok_imp hhi
      rwa [(B.upperBall_spec a).1] at hup
    have hx := (Bin_iff_Icc a x).mp (ha ha_ok)
    have hmono : min (Real.exp a.lbOf) (Real.exp a.ubOf) ≤ Real.exp x ∧
        Real.exp x ≤ max (Real.exp a.lbOf) (Real.exp a.ubOf) := by
      have hle1 : Real.exp a.lbOf ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
      have hle2 : Real.exp x ≤ Real.exp a.ubOf := Real.exp_le_exp.mpr hx.2
      exact ⟨le_trans (min_le_left _ _) hle1, le_trans hle2 (le_max_right _ _)⟩
    exact Bmem_hull (Bmem_expPt (Bmem_lowerBall_lbOf a)) (Bmem_expPt (Bmem_upperBall_ubOf a)) hmono hok
  · rw [bsel_true]
    exact Bmem_expPt ha

/-! ## 5. Soundness of `B.log` -/

theorem Bmem_logPtNat (X : ℕ) : Bmem (B.logPtNat X) (Real.log ((X : ℝ) / 2 ^ 96)) := by
  unfold B.logPtNat
  cases hcs : Nat.beq X B.cS
  · rw [bsel_false]
    dsimp only []
    set b := B.bitLenNat X
    set p2b := Nat.shiftLeft 1 b
    set e := bsel (Nat.blt (Nat.mul 2 X) (Nat.mul 3 p2b)) b (Nat.add b 1)
    set p2e := Nat.shiftLeft 1 e
    set okLo := bsel (Nat.blt (Nat.mul 4 X) (Nat.mul 3 p2e)) false true
    set okHi := bsel (Nat.blt (Nat.mul 3 p2e) (Nat.mul 2 X)) false true
    set okDom := band (Nat.blt 0 X) (band okLo okHi)
    set uB := B.ofRat (Int.sub (Int.ofNat X) (Int.ofNat p2e)) (Nat.add X p2e)
    set wB := B.sq uB
    set sB := B.oddSeriesHorner wB 22 B.zero
    set twoUS := B.scalePow2 (B.mul uB sB) 1
    set uReal : ℝ := (((Int.sub (Int.ofNat X) (Int.ofNat p2e) : Int) : ℝ)) / ((Nat.add X p2e : ℕ) : ℝ)
    have hu : Bmem uB uReal := Bmem_ofRat _ _
    have hw : Bmem wB (uReal ^ 2) := Bmem_sq hu
    have hs : Bmem sB (oddSeriesTail (uReal ^ 2) 0 22) := by
      simpa using Bmem_oddSeriesHorner hw 22 0 (by rw [oddSeriesTail_zero_right]; exact Bmem_zero)
    have h2us : Bmem twoUS (2 * uReal * oddSeriesTail (uReal ^ 2) 0 22) := by
      have := Bmem_scalePow2 (Bmem_mul hu hs) 1
      have he : uReal * oddSeriesTail (uReal ^ 2) 0 22 * (2 : ℝ) ^ (1 : Int) =
          2 * uReal * oddSeriesTail (uReal ^ 2) 0 22 := by norm_num; ring
      rwa [he] at this
    have hlogM : Bmem ⟨twoUS.M, Nat.add twoUS.R 1, band okDom twoUS.ok⟩
        (Real.log ((X : ℝ) / (p2e : ℝ))) := by
      refine Bmem_padRadius h2us fun hdom _ => ?_
      obtain ⟨hXposB, hbounds⟩ := band_eq_true_iff.mp hdom
      obtain ⟨hLoB, hHiB⟩ := band_eq_true_iff.mp hbounds
      have hXpos : 0 < X := Eq.mp Nat.blt_eq hXposB
      have hLoNat : 3 * p2e ≤ 4 * X := by
        cases hlt : Nat.blt (Nat.mul 4 X) (Nat.mul 3 p2e)
        · exact Nat.le_of_not_lt fun h => by
            change Nat.blt (4 * X) (3 * p2e) = false at hlt
            rw [Nat.blt_eq.mpr h] at hlt; cases hlt
        · dsimp only [okLo] at hLoB; rw [hlt] at hLoB; cases hLoB
      have hHiNat : 2 * X ≤ 3 * p2e := by
        cases hlt : Nat.blt (Nat.mul 3 p2e) (Nat.mul 2 X)
        · exact Nat.le_of_not_lt fun h => by
            change Nat.blt (3 * p2e) (2 * X) = false at hlt
            rw [Nat.blt_eq.mpr h] at hlt; cases hlt
        · dsimp only [okHi] at hHiB; rw [hlt] at hHiB; cases hHiB
      have hp2e_pos : (0 : ℝ) < p2e := by
        have : p2e = 2 ^ e := by simp [p2e, Nat.shiftLeft_eq]
        rw [this]; positivity
      have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
      have hLoR : 3 * (p2e : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast hLoNat
      have hHiR : 2 * (X : ℝ) ≤ 3 * (p2e : ℝ) := by exact_mod_cast hHiNat
      have hu_eq : uReal = ((X : ℝ) - p2e) / ((X : ℝ) + p2e) := by
        dsimp only [uReal]
        have hsub : ((Int.sub (Int.ofNat X) (Int.ofNat p2e) : ℤ) : ℝ) = (X : ℝ) - p2e := by
          change (((X : ℤ) - (p2e : ℤ) : ℤ) : ℝ) = (X : ℝ) - p2e
          push_cast; rfl
        have hadd : ((Nat.add X p2e : ℕ) : ℝ) = (X : ℝ) + p2e := by
          simp only [Nat.add_eq]; push_cast; rfl
        rw [hsub, hadd]
      have hden_pos : (0 : ℝ) < (X : ℝ) + p2e := by linarith
      have hu_abs : |uReal| ≤ 1 / 5 := by
        rw [hu_eq, abs_le]
        constructor
        · rw [le_div_iff₀ hden_pos]; linarith
        · rw [div_le_iff₀ hden_pos]; linarith
      have hratio : (1 + uReal) / (1 - uReal) = (X : ℝ) / p2e := by
        rw [hu_eq]
        have h1mu : 1 - ((X : ℝ) - p2e) / ((X : ℝ) + p2e) = 2 * p2e / ((X : ℝ) + p2e) := by
          field_simp [hden_pos.ne']; ring
        have h1pu : 1 + ((X : ℝ) - p2e) / ((X : ℝ) + p2e) = 2 * X / ((X : ℝ) + p2e) := by
          field_simp [hden_pos.ne']; ring
        rw [h1pu, h1mu]; field_simp [hden_pos.ne', hp2e_pos.ne']
      rw [← hratio]
      simp only [Nat.cast_one]
      refine (abs_log_artanh_sub_le 22 (by linarith)).trans ?_
      have hpow : |uReal| ^ 45 ≤ (1 / 5 : ℝ) ^ 45 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 45
      have hu2 : 1 - (1 / 5 : ℝ) ^ 2 ≤ 1 - uReal ^ 2 := by
        have := sq_le_sq.mpr (show |uReal| ≤ |1 / 5| by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)])
        linarith
      calc 2 * |uReal| ^ (2 * 22 + 1) / ((2 * 22 + 1 : ℝ) * (1 - uReal ^ 2))
          ≤ 2 * (1 / 5 : ℝ) ^ 45 / ((45 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) := by
            have h45 : 2 * 22 + 1 = 45 := rfl
            rw [h45]
            have hnum : 2 * |uReal| ^ 45 ≤ 2 * (1 / 5 : ℝ) ^ 45 := by linarith
            have hden : (45 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2) ≤ (2 * (22 : ℝ) + 1) * (1 - uReal ^ 2) := by
              nlinarith
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
        _ ≤ (1 : ℝ) / 2 ^ 96 := by norm_num
    generalize twoUS = vB at hlogM ⊢
    intro hok
    have hadd := Bmem_add hlogM (Bmem_mul (Bmem_ofInt (Int.sub (Int.ofNat e) 96)) Bmem_ln2Ball) hok
    have hlm : (⟨vB.M, Nat.add vB.R 1, band okDom vB.ok⟩ : B).ok = true := by
      have h1 : band (⟨vB.M, Nat.add vB.R 1, band okDom vB.ok⟩ : B).ok
          (B.mul (B.ofInt (Int.sub (Int.ofNat e) 96)) B.ln2Ball).ok = true := hok
      exact (band_eq_true_iff.mp h1).1
    have hdom_ok : okDom = true := (band_eq_true_iff.mp hlm).1
    have hXpos : 0 < X := Eq.mp Nat.blt_eq (band_eq_true_iff.mp hdom_ok).1
    have hXr : (0 : ℝ) < X := by exact_mod_cast hXpos
    have hp2e_eq : (p2e : ℝ) = 2 ^ e := by
      have : p2e = 2 ^ e := by simp [p2e, Nat.shiftLeft_eq]
      rw [this]; push_cast; rfl
    have hlog_eq : Real.log ((X : ℝ) / (p2e : ℝ)) +
        ((Int.sub (Int.ofNat e) 96 : Int) : ℝ) * Real.log 2 = Real.log ((X : ℝ) / 2 ^ 96) := by
      rw [hp2e_eq, Real.log_div hXr.ne' (by positivity), Real.log_div hXr.ne' (by positivity),
        Real.log_pow, Real.log_pow]
      have hk : ((Int.sub (Int.ofNat e) 96 : Int) : ℝ) = (e : ℝ) - 96 := by
        change (((e : ℤ) - 96 : ℤ) : ℝ) = (e : ℝ) - 96
        push_cast; ring
      rw [hk]; ring
    rwa [hlog_eq] at hadd
  · rw [bsel_true]
    have hX : X = B.cS := Nat.eq_of_beq_eq_true hcs
    rw [hX, cS_cast, div_self (by positivity), Real.log_one]
    exact Bmem_zero

theorem Bmem_log {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.log a) (Real.log x) := by
  unfold B.log
  dsimp only []
  cases hpos : B.pos a
  · rw [bsel_false]; exact Bmem_false _
  · rw [bsel_true]
    have ⟨ha_ok, hlt⟩ := band_eq_true_iff.mp hpos
    have hltNat : B.cO + a.R < a.M := Eq.mp Nat.blt_eq hlt
    have hS : (0 : ℝ) < 2 ^ 96 := by positivity
    have hxa := abs_le.mp ((Bin_iff_scaled a x).mp (ha ha_ok))
    have hlo_pos : 0 < B.loNat a := by unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; omega
    have hlo_cast : (B.loNat a : ℝ) = (a.M : ℝ) - 2 ^ 192 - a.R := by
      unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]
      rw [Nat.cast_sub hltNat.le, Nat.cast_add, cO_cast]; ring
    have hhi_cast : (B.hiNat a : ℝ) = (a.M : ℝ) + a.R - 2 ^ 192 := by
      unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
      rw [Nat.cast_sub (by omega), Nat.cast_add, cO_cast]
    have hlo_le : (B.loNat a : ℝ) / 2 ^ 96 ≤ x := by
      rw [div_le_iff₀ hS, hlo_cast]; linarith [hxa.1]
    have hhi_ge : x ≤ (B.hiNat a : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS, hhi_cast]; linarith [hxa.2]
    have hlo_rpos : 0 < (B.loNat a : ℝ) / 2 ^ 96 := by positivity
    have hx_pos : 0 < x := lt_of_lt_of_le hlo_rpos hlo_le
    cases heq : Nat.beq (B.loNat a) (B.hiNat a)
    · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
      have h1 : Real.log ((B.loNat a : ℝ) / 2 ^ 96) ≤ Real.log x :=
        Real.log_le_log hlo_rpos hlo_le
      have h2 : Real.log x ≤ Real.log ((B.hiNat a : ℝ) / 2 ^ 96) :=
        Real.log_le_log hx_pos hhi_ge
      exact Bmem_hull (Bmem_logPtNat (B.loNat a)) (Bmem_logPtNat (B.hiNat a))
        ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · rw [bsel_true]
      have hsame : B.loNat a = B.hiNat a := Nat.eq_of_beq_eq_true heq
      have hxeq : x = (B.loNat a : ℝ) / 2 ^ 96 := by rw [← hsame] at hhi_ge; linarith
      rw [hxeq]; exact Bmem_logPtNat (B.loNat a)

/-! ## 6. Soundness of `B.sin`, `B.cos`, and `B.cos2pi` -/

noncomputable def cosPartSum (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * r ^ (2 * j) / ((2 * j).factorial : ℝ)

noncomputable def sinPartSum (n : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * r ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)

theorem hasDerivAt_sinPartSum (n : ℕ) (r : ℝ) :
    HasDerivAt (sinPartSum n) (cosPartSum n r) r := by
  unfold sinPartSum cosPartSum
  refine HasDerivAt.fun_sum fun j _ => ?_
  have hp : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * r ^ (2 * j)) r := by
    simpa using hasDerivAt_pow (2 * j + 1) r
  refine ((hp.const_mul ((-1 : ℝ) ^ j)).div_const ((2 * j + 1).factorial : ℝ)).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hne]

theorem hasDerivAt_cosPartSum (n : ℕ) (r : ℝ) :
    HasDerivAt (cosPartSum (n + 1)) (-sinPartSum n r) r := by
  have hfn : cosPartSum (n + 1) = fun x => 1 +
      ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    ext x; unfold cosPartSum; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [hfn]
  have hsum : HasDerivAt
      (fun x => ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * x ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ))
      (-sinPartSum n r) r := by
    unfold sinPartSum; rw [← Finset.sum_neg_distrib]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * (j + 1)))
        (((2 * (j + 1) : ℕ) : ℝ) * r ^ (2 * j + 1)) r := by
      simpa [show 2 * (j + 1) - 1 = 2 * j + 1 by omega] using hasDerivAt_pow (2 * (j + 1)) r
    refine ((hp.const_mul ((-1 : ℝ) ^ (j + 1))).div_const ((2 * (j + 1)).factorial : ℝ)).congr_deriv ?_
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne : (((2 * j + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hne]
  exact ((hasDerivAt_const r (1 : ℝ)).add hsum).congr_deriv (by ring)

theorem abs_cos_sin_partSum_le (n : ℕ) (r : ℝ) :
    |Real.cos r - cosPartSum n r| ≤ |r| ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
    |Real.sin r - sinPartSum n r| ≤ |r| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
  suffices hpos : ∀ {x : ℝ}, 0 ≤ x →
      |Real.cos x - cosPartSum n x| ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
      |Real.sin x - sinPartSum n x| ≤ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) by
    rcases le_total 0 r with hr | hr
    · rw [abs_of_nonneg hr]; exact hpos hr
    · rw [abs_of_nonpos hr]
      obtain ⟨hc, hs⟩ := hpos (by linarith : 0 ≤ -r)
      have hce : cosPartSum n (-r) = cosPartSum n r := by
        unfold cosPartSum; refine Finset.sum_congr rfl fun j _ => ?_
        have hnr : (-r) ^ (2 * j) = r ^ (2 * j) := Even.neg_pow ⟨j, two_mul j⟩ r
        rw [hnr]
      have hse : sinPartSum n (-r) = -sinPartSum n r := by
        unfold sinPartSum; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnr : (-r) ^ (2 * j + 1) = -(r ^ (2 * j + 1)) := Odd.neg_pow ⟨j, rfl⟩ r
        rw [hnr]; ring
      rw [Real.cos_neg, hce] at hc
      rw [Real.sin_neg, hse, show -Real.sin r - -sinPartSum n r = -(Real.sin r - sinPartSum n r) by ring,
        abs_neg] at hs
      exact ⟨hc, hs⟩
  induction n with
  | zero =>
    intro x hx
    have hcos0 : |Real.cos x - cosPartSum 0 x| ≤ 1 := by
      simp [cosPartSum, Real.abs_cos_le_one]
    have hsin0 : |Real.sin x - sinPartSum 0 x| ≤ x := by
      simp only [sinPartSum, Finset.range_zero, Finset.sum_empty, sub_zero]
      exact Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg hx])
    exact ⟨by simpa using hcos0, by simpa using hsin0⟩
  | succ k ih =>
    have hcos_all : ∀ {t : ℝ}, 0 ≤ t →
        |Real.cos t - cosPartSum (k + 1) t| ≤ t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
      intro t ht
      let Rc : ℝ → ℝ := fun u => Real.cos u - cosPartSum (k + 1) u
      let Bc : ℝ → ℝ := fun u => u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)
      have hRc0 : Rc 0 = 0 := by simp [Rc, cosPartSum, Finset.sum_range_succ']
      have hBc0 : Bc 0 = 0 := by simp [Bc]
      have hRc' : ∀ u, HasDerivAt Rc (-(Real.sin u - sinPartSum k u)) u := fun u =>
        ((Real.hasDerivAt_cos u).sub (hasDerivAt_cosPartSum k u)).congr_deriv (by ring)
      have hBc' : ∀ u, HasDerivAt Bc (u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) u := by
        intro u
        have hp : HasDerivAt (fun y : ℝ => y ^ (2 * (k + 1)))
            (((2 * (k + 1) : ℕ) : ℝ) * u ^ (2 * k + 1)) u := by
          simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hasDerivAt_pow (2 * (k + 1)) u
        refine (hp.div_const ((2 * (k + 1)).factorial : ℝ)).congr_deriv ?_
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have hne : (((2 * k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hne]
      have h1 : 0 ≤ Bc t - Rc t := by
        have h := le_of_hasDerivAt_nonneg ht
          (fun u _ => ((hBc' u).sub (hRc' u)).continuousAt.continuousWithinAt)
          (fun u _ => (hBc' u).sub (hRc' u))
          (fun u hu => by have := (abs_le.mp (ih hu.1.le).2).1; linarith)
        change Bc 0 - Rc 0 ≤ Bc t - Rc t at h
        linarith [hBc0, hRc0]
      have h2 : 0 ≤ Bc t + Rc t := by
        have h := le_of_hasDerivAt_nonneg ht
          (fun u _ => ((hBc' u).add (hRc' u)).continuousAt.continuousWithinAt)
          (fun u _ => (hBc' u).add (hRc' u))
          (fun u hu => by have := (abs_le.mp (ih hu.1.le).2).2; linarith)
        change Bc 0 + Rc 0 ≤ Bc t + Rc t at h
        linarith [hBc0, hRc0]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    intro x hx
    refine ⟨hcos_all hx, ?_⟩
    let Rs : ℝ → ℝ := fun t => Real.sin t - sinPartSum (k + 1) t
    let Bs : ℝ → ℝ := fun t => t ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)
    have hRs0 : Rs 0 = 0 := by simp [Rs, sinPartSum]
    have hBs0 : Bs 0 = 0 := by simp [Bs]
    have hRs' : ∀ t, HasDerivAt Rs (Real.cos t - cosPartSum (k + 1) t) t := fun t =>
      (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPartSum (k + 1) t)
    have hBs' : ∀ t, HasDerivAt Bs (t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) t := by
      intro t
      have hp : HasDerivAt (fun y : ℝ => y ^ (2 * (k + 1) + 1))
          (((2 * (k + 1) + 1 : ℕ) : ℝ) * t ^ (2 * (k + 1))) t := by
        simpa using hasDerivAt_pow (2 * (k + 1) + 1) t
      refine (hp.div_const ((2 * (k + 1) + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hne]
    have h1 : 0 ≤ Bs x - Rs x := by
      have h := le_of_hasDerivAt_nonneg hx
        (fun t _ => ((hBs' t).sub (hRs' t)).continuousAt.continuousWithinAt)
        (fun t _ => (hBs' t).sub (hRs' t))
        (fun t ht => by have := (abs_le.mp (hcos_all ht.1.le)).2; linarith)
      change Bs 0 - Rs 0 ≤ Bs x - Rs x at h
      linarith [hBs0, hRs0]
    have h2 : 0 ≤ Bs x + Rs x := by
      have h := le_of_hasDerivAt_nonneg hx
        (fun t _ => ((hBs' t).add (hRs' t)).continuousAt.continuousWithinAt)
        (fun t _ => (hBs' t).add (hRs' t))
        (fun t ht => by have := (abs_le.mp (hcos_all ht.1.le)).1; linarith)
      change Bs 0 + Rs 0 ≤ Bs x + Rs x at h
      linarith [hBs0, hRs0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def cosTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-w) ^ j * ((2 * k).factorial : ℝ) / ((2 * (k + j)).factorial : ℝ)

noncomputable def sinTail (w : ℝ) (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-w) ^ j * ((2 * k + 1).factorial : ℝ) / ((2 * (k + j) + 1).factorial : ℝ)

theorem cosTail_zero_right (w : ℝ) (k : ℕ) : cosTail w k 0 = 1 := by
  unfold cosTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

theorem sinTail_zero_right (w : ℝ) (k : ℕ) : sinTail w k 0 = 1 := by
  unfold sinTail
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

theorem cosTail_zero_left (r : ℝ) (m : ℕ) : cosTail (r ^ 2) 0 m = cosPartSum (m + 1) r := by
  unfold cosTail cosPartSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (-(r ^ 2)) ^ j = (-1 : ℝ) ^ j * r ^ (2 * j) := by
    rw [show -(r ^ 2) = (-1 : ℝ) * r ^ 2 by ring, mul_pow, ← pow_mul]
  rw [h1]; simp

theorem sinTail_zero_left (r : ℝ) (m : ℕ) : r * sinTail (r ^ 2) 0 m = sinPartSum (m + 1) r := by
  unfold sinTail sinPartSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : r * (-(r ^ 2)) ^ j = (-1 : ℝ) ^ j * r ^ (2 * j + 1) := by
    rw [show -(r ^ 2) = (-1 : ℝ) * r ^ 2 by ring, mul_pow, ← pow_mul, pow_succ']; ring
  simp only [Nat.mul_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [← mul_div_assoc, h1]

theorem cosTail_step (w : ℝ) (k m : ℕ) :
    1 - (w * (1 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)))) * cosTail w (k + 1) m = cosTail w k (m + 1) := by
  unfold cosTail
  have h0 : (-w) ^ 0 * ((2 * k).factorial : ℝ) / ((2 * (k + 0)).factorial : ℝ) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (m + 1),
      w * (1 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) *
        ((-w) ^ j * ((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1 + j)).factorial : ℝ)) =
      -∑ j ∈ Finset.range (m + 1),
        (-w) ^ (j + 1) * ((2 * k).factorial : ℝ) / ((2 * (k + (j + 1))).factorial : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * k + 2 : ℝ) ≠ 0 := by positivity
    have hf : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [show k + 1 + j = k + (j + 1) by omega, hf, pow_succ']
    push_cast
    field_simp [h1, h2]
  rw [hsum]; ring

theorem sinTail_step (w : ℝ) (k m : ℕ) :
    1 - (w * (1 / ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)))) * sinTail w (k + 1) m = sinTail w k (m + 1) := by
  unfold sinTail
  have h0 : (-w) ^ 0 * ((2 * k + 1).factorial : ℝ) / ((2 * (k + 0) + 1).factorial : ℝ) = 1 := by
    simp only [pow_zero, one_mul, add_zero]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  rw [Finset.sum_range_succ' _ (m + 1), h0, Finset.mul_sum]
  have hsum : ∑ j ∈ Finset.range (m + 1),
      w * (1 / ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ))) *
        ((-w) ^ j * ((2 * (k + 1) + 1).factorial : ℝ) / ((2 * (k + 1 + j) + 1).factorial : ℝ)) =
      -∑ j ∈ Finset.range (m + 1),
        (-w) ^ (j + 1) * ((2 * k + 1).factorial : ℝ) / ((2 * (k + (j + 1)) + 1).factorial : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (2 * k + 2 : ℝ) ≠ 0 := by positivity
    have h2 : (2 * k + 3 : ℝ) ≠ 0 := by positivity
    have hf : (2 * (k + 1) + 1).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [show k + 1 + j = k + (j + 1) by omega, hf, pow_succ']
    push_cast
    field_simp [h1, h2]
  rw [hsum]; ring

theorem Bmem_cosHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (cosTail w k m) →
      Bmem (B.cosHorner wB k accB) (cosTail w 0 (k + m)) := by
  induction k with
  | zero => intro m accB hacc; simpa [B.cosHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.cosHorner; rw [B.withStrict_eq]
    have hrat : Bmem (B.cosRatioB k) (1 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))) := by
      rw [B.cosRatioB_eq]
      have hc : ((Int.ofNat 1 : ℤ) : ℝ) /
          ((Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 2) : ℕ) : ℝ) =
          1 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ)) := by
        simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast; ring
      rw [← hc]; exact Bmem_ofRat 1 _
    have hstep : Bmem (B.sub B.one (B.mul (B.mul wB (B.cosRatioB k)) accB)) (cosTail w k (m + 1)) := by
      rw [← cosTail_step]; exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hw hrat) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_sinHorner {wB : B} {w : ℝ} (hw : Bmem wB w) (k : ℕ) :
    ∀ (m : ℕ) {accB : B}, Bmem accB (sinTail w k m) →
      Bmem (B.sinHorner wB k accB) (sinTail w 0 (k + m)) := by
  induction k with
  | zero => intro m accB hacc; simpa [B.sinHorner] using hacc
  | succ k ih =>
    intro m accB hacc
    unfold B.sinHorner; rw [B.withStrict_eq]
    have hrat : Bmem (B.sinRatioB k) (1 / ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ))) := by
      rw [B.sinRatioB_eq]
      have hc : ((Int.ofNat 1 : ℤ) : ℝ) /
          ((Nat.mul (Nat.add (Nat.mul 2 k) 2) (Nat.add (Nat.mul 2 k) 3) : ℕ) : ℝ) =
          1 / ((2 * k + 2 : ℝ) * (2 * k + 3 : ℝ)) := by
        simp only [Int.ofNat_eq_natCast, Nat.mul_eq, Nat.add_eq]; push_cast; ring
      rw [← hc]; exact Bmem_ofRat 1 _
    have hstep : Bmem (B.sub B.one (B.mul (B.mul wB (B.sinRatioB k)) accB)) (sinTail w k (m + 1)) := by
      rw [← sinTail_step]; exact Bmem_sub Bmem_one (Bmem_mul (Bmem_mul hw hrat) hacc)
    have hres := ih (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at hres

theorem Bmem_cosSmall {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (B.cosSmall rB) (Real.cos r) := by
  unfold B.cosSmall
  apply Bmem_inter _ (Bmem_unitSym (Real.neg_one_le_cos r) (Real.cos_le_one r))
  have hpoly : Bmem (B.cosHorner (B.sq rB) 17 B.one) (cosPartSum 18 r) := by
    rw [← cosTail_zero_left r 17]
    exact Bmem_cosHorner (Bmem_sq hr) 17 0 (by rw [cosTail_zero_right]; exact Bmem_one)
  refine Bmem_padRadius hpoly fun hdom _ => ?_
  obtain ⟨hlo, hhi⟩ := band_eq_true_iff.mp hdom
  have habs : |r| ≤ 2 := abs_le.mpr ⟨B.le_sound hlo Bmem_negTwo hr, B.le_sound hhi hr Bmem_two⟩
  simp only [Nat.cast_one]
  refine (abs_cos_sin_partSum_le 18 r).1.trans ?_
  calc |r| ^ (2 * 18) / ((2 * 18).factorial : ℝ)
      ≤ (2 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) habs 36) (by positivity)
    _ ≤ (1 : ℝ) / 2 ^ 96 := by norm_num [Nat.factorial]

theorem Bmem_sinSmall {rB : B} {r : ℝ} (hr : Bmem rB r) :
    Bmem (B.sinSmall rB) (Real.sin r) := by
  unfold B.sinSmall
  apply Bmem_inter _ (Bmem_unitSym (Real.neg_one_le_sin r) (Real.sin_le_one r))
  have hpoly : Bmem (B.mul rB (B.sinHorner (B.sq rB) 17 B.one)) (sinPartSum 18 r) := by
    rw [← sinTail_zero_left r 17]
    exact Bmem_mul hr (Bmem_sinHorner (Bmem_sq hr) 17 0 (by rw [sinTail_zero_right]; exact Bmem_one))
  refine Bmem_padRadius hpoly fun hdom _ => ?_
  obtain ⟨hlo, hhi⟩ := band_eq_true_iff.mp hdom
  have habs : |r| ≤ 2 := abs_le.mpr ⟨B.le_sound hlo Bmem_negTwo hr, B.le_sound hhi hr Bmem_two⟩
  simp only [Nat.cast_one]
  refine (abs_cos_sin_partSum_le 18 r).2.trans ?_
  calc |r| ^ (2 * 18 + 1) / ((2 * 18 + 1).factorial : ℝ)
      ≤ (2 : ℝ) ^ 37 / ((37 : ℕ).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg r) habs 37) (by positivity)
    _ ≤ (1 : ℝ) / 2 ^ 96 := by norm_num [Nat.factorial]

private theorem sin_quad_shift (r : ℝ) (k : Int) :
    Real.sin (r + (k : ℝ) * (Real.pi / 2)) =
      match Int.toNat (Int.emod k 4) with
      | 0 => Real.sin r
      | 1 => Real.cos r
      | 2 => -Real.sin r
      | _ => -Real.cos r := by
  have hmod_nonneg : 0 ≤ Int.emod k 4 := Int.emod_nonneg k (by decide)
  have hmod_lt : Int.emod k 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have hdiv : 4 * Int.ediv k 4 + Int.emod k 4 = k := Int.mul_ediv_add_emod k 4
  set q := Int.ediv k 4
  set rem := Int.toNat (Int.emod k 4)
  have hrem_cast : (rem : ℤ) = Int.emod k 4 := Int.toNat_of_nonneg hmod_nonneg
  have hrem_lt : rem < 4 := by omega
  have harg : r + (k : ℝ) * (Real.pi / 2) =
      (r + (rem : ℝ) * (Real.pi / 2)) + (q : ℝ) * (2 * Real.pi) := by
    have hk : (k : ℝ) = 4 * (q : ℝ) + (rem : ℝ) := by
      have : k = 4 * q + (rem : ℤ) := by omega
      exact_mod_cast this
    rw [hk]; ring
  rw [harg, Real.sin_add_int_mul_two_pi]
  rcases rem with _ | _ | _ | _ | rem
  · simp
  · simp [Real.sin_add_pi_div_two]
  · push_cast
    rw [show r + 2 * (Real.pi / 2) = (r + Real.pi / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  · push_cast
    rw [show r + 3 * (Real.pi / 2) = ((r + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · omega

private theorem cos_quad_shift (r : ℝ) (k : Int) :
    Real.cos (r + (k : ℝ) * (Real.pi / 2)) =
      match Int.toNat (Int.emod k 4) with
      | 0 => Real.cos r
      | 1 => -Real.sin r
      | 2 => -Real.cos r
      | _ => Real.sin r := by
  have hmod_nonneg : 0 ≤ Int.emod k 4 := Int.emod_nonneg k (by decide)
  have hmod_lt : Int.emod k 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have hdiv : 4 * Int.ediv k 4 + Int.emod k 4 = k := Int.mul_ediv_add_emod k 4
  set q := Int.ediv k 4
  set rem := Int.toNat (Int.emod k 4)
  have hrem_cast : (rem : ℤ) = Int.emod k 4 := Int.toNat_of_nonneg hmod_nonneg
  have hrem_lt : rem < 4 := by omega
  have harg : r + (k : ℝ) * (Real.pi / 2) =
      (r + (rem : ℝ) * (Real.pi / 2)) + (q : ℝ) * (2 * Real.pi) := by
    have hk : (k : ℝ) = 4 * (q : ℝ) + (rem : ℝ) := by
      have : k = 4 * q + (rem : ℤ) := by omega
      exact_mod_cast this
    rw [hk]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  rcases rem with _ | _ | _ | _ | rem
  · simp
  · simp [Real.cos_add_pi_div_two]
  · push_cast
    rw [show r + 2 * (Real.pi / 2) = (r + Real.pi / 2) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · push_cast
    rw [show r + 3 * (Real.pi / 2) = ((r + Real.pi / 2) + Real.pi / 2) + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_neg]
  · omega

theorem Bmem_sin {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.sin a) (Real.sin x) := by
  unfold B.sin
  dsimp only []
  set k := B.quadHintK a
  set rB := B.sub a (B.mul (B.ofInt k) B.halfPiBall)
  cases hok : band (B.le B.negTwo rB) (B.le rB B.two)
  · rw [bsel_false]
    exact Bmem_unitSym_with_ok a.ok (Real.neg_one_le_sin x) (Real.sin_le_one x)
  · rw [bsel_true]
    set r := x - (k : ℝ) * (Real.pi / 2)
    have hr : Bmem rB r := Bmem_sub ha (Bmem_mul (Bmem_ofInt k) Bmem_halfPiBall)
    have hx : x = r + (k : ℝ) * (Real.pi / 2) := by ring
    rw [hx, sin_quad_shift r k]
    cases Int.toNat (Int.emod k 4) with
    | zero => exact Bmem_sinSmall hr
    | succ q =>
      cases q with
      | zero => exact Bmem_cosSmall hr
      | succ q =>
        cases q with
        | zero => exact Bmem_neg (Bmem_sinSmall hr)
        | succ _ => exact Bmem_neg (Bmem_cosSmall hr)

theorem Bmem_cos {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.cos a) (Real.cos x) := by
  unfold B.cos
  dsimp only []
  set k := B.quadHintK a
  set rB := B.sub a (B.mul (B.ofInt k) B.halfPiBall)
  cases hok : band (B.le B.negTwo rB) (B.le rB B.two)
  · rw [bsel_false]
    exact Bmem_unitSym_with_ok a.ok (Real.neg_one_le_cos x) (Real.cos_le_one x)
  · rw [bsel_true]
    set r := x - (k : ℝ) * (Real.pi / 2)
    have hr : Bmem rB r := Bmem_sub ha (Bmem_mul (Bmem_ofInt k) Bmem_halfPiBall)
    have hx : x = r + (k : ℝ) * (Real.pi / 2) := by ring
    rw [hx, cos_quad_shift r k]
    cases Int.toNat (Int.emod k 4) with
    | zero => exact Bmem_cosSmall hr
    | succ q =>
      cases q with
      | zero => exact Bmem_neg (Bmem_sinSmall hr)
      | succ q =>
        cases q with
        | zero => exact Bmem_neg (Bmem_cosSmall hr)
        | succ _ => exact Bmem_sinSmall hr

theorem Bmem_cos2pi {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.cos2pi a) (Real.cos (2 * Real.pi * x)) := by
  unfold B.cos2pi
  dsimp only []
  set k := B.quad4HintK a
  set rB := B.mul B.twoPiBall (B.sub a (B.ofRat k 4))
  cases hok : band (B.le B.negTwo rB) (B.le rB B.two)
  · rw [bsel_false]
    exact Bmem_unitSym_with_ok a.ok (Real.neg_one_le_cos _) (Real.cos_le_one _)
  · rw [bsel_true]
    set r := (2 * Real.pi) * (x - (k : ℝ) / 4)
    have hr : Bmem rB r := Bmem_mul Bmem_twoPiBall (Bmem_sub ha (by simpa using Bmem_ofRat k 4))
    have hx : 2 * Real.pi * x = r + (k : ℝ) * (Real.pi / 2) := by ring
    rw [hx, cos_quad_shift r k]
    cases Int.toNat (Int.emod k 4) with
    | zero => exact Bmem_cosSmall hr
    | succ q =>
      cases q with
      | zero => exact Bmem_neg (Bmem_sinSmall hr)
      | succ q =>
        cases q with
        | zero => exact Bmem_neg (Bmem_cosSmall hr)
        | succ _ => exact Bmem_sinSmall hr

/-! ## 7. Soundness of `B.rpow` and `B.h2Ball` -/

private theorem log_ok_imp_pos {a : B} (hok : (B.log a).ok = true) : B.pos a = true := by
  unfold B.log at hok
  dsimp only [] at hok
  cases hp : B.pos a
  · rw [hp, bsel_false] at hok; cases hok
  · rfl

private theorem mul_ok_imp_right {a b : B} (hok : (B.mul a b).ok = true) : b.ok = true := by
  unfold B.mul at hok
  dsimp only [] at hok
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [hnn, bsel_false] at hok
    exact (band_eq_true_iff.mp hok).2
  · rw [hnn, bsel_true] at hok
    unfold B.mulNonnegR at hok
    dsimp only [] at hok
    cases hbor : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [hbor, bsel_false] at hok
      unfold B.fromNonnegBounds at hok
      exact (band_eq_true_iff.mp hok).2
    · rw [hbor, bsel_true] at hok
      exact (band_eq_true_iff.mp hok).2

theorem Bmem_rpow {a b : B} {x y : ℝ} (ha : Bmem a x) (hb : Bmem b y) :
    Bmem (B.rpow a b) (x ^ y) := by
  intro hok
  unfold B.rpow at hok ⊢
  have hmul_ok : (B.mul b (B.log a)).ok = true := exp_ok_imp hok
  have hlog_ok : (B.log a).ok = true := mul_ok_imp_right hmul_ok
  have hpos : B.pos a = true := log_ok_imp_pos hlog_ok
  have hx : 0 < x := B.pos_sound hpos ha
  rw [Real.rpow_def_of_pos hx, mul_comm]
  exact Bmem_exp (Bmem_mul hb (Bmem_log ha)) hok

/-- Natural-logarithm binary entropy `h2Real p = -(p log p + (1 - p) log (1 - p))`
(definitionally equal to `YuQ9.Spec.h2 p`). -/
noncomputable def h2Real (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

theorem h2Real_zero : h2Real 0 = 0 := by simp [h2Real]
theorem h2Real_one : h2Real 1 = 0 := by simp [h2Real]
theorem h2Real_half : h2Real (1 / 2) = Real.log 2 := by
  unfold h2Real
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]; ring

theorem continuous_h2Real : Continuous h2Real := by
  unfold h2Real
  exact ((Real.continuous_mul_log).add
    ((Real.continuous_mul_log).comp (continuous_const.sub continuous_id))).neg

theorem hasDerivAt_h2Real {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt h2Real (Real.log ((1 - p) / p)) p := by
  unfold h2Real
  have h1mp : 0 < 1 - p := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log p + 1) p := by
    have := (hasDerivAt_id p).mul (Real.hasDerivAt_log hp0.ne')
    refine this.congr_deriv ?_; simp only [id_eq]; field_simp [hp0.ne']
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - p) + 1)) p := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
    have hb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - p)) p := by
      simpa using ha.log h1mp.ne'
    refine (ha.mul hb).congr_deriv ?_; field_simp [h1mp.ne']; ring
  refine (h1.add h2).neg.congr_deriv ?_
  rw [Real.log_div h1mp.ne' hp0.ne']; ring

theorem monotoneOn_h2Real : MonotoneOn h2Real (Set.Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  refine le_of_hasDerivAt_nonneg hab continuous_h2Real.continuousOn
    (fun x hx => hasDerivAt_h2Real (lt_of_le_of_lt ha.1 hx.1) (by linarith [hx.2, hb.2]))
    (fun x hx => by
      have hx0 : 0 < x := lt_of_le_of_lt ha.1 hx.1
      have hratio : 1 ≤ (1 - x) / x := by rw [le_div_iff₀ hx0]; linarith [hx.2, hb.2]
      exact Real.log_nonneg hratio)

theorem antitoneOn_h2Real : AntitoneOn h2Real (Set.Icc (1 / 2) 1) := by
  intro a ha b hb hab
  have hneg := le_of_hasDerivAt_nonneg hab continuous_h2Real.neg.continuousOn
    (fun x hx => (hasDerivAt_h2Real (by linarith [ha.1, hx.1]) (lt_of_lt_of_le hx.2 hb.2)).neg)
    (fun x hx => by
      have hx0 : 0 < x := by linarith [ha.1, hx.1]
      have h1mx : 0 < 1 - x := by linarith [hx.2, hb.2]
      have hratio : (1 - x) / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith [ha.1, hx.1]
      have hlog : Real.log ((1 - x) / x) ≤ 0 := Real.log_nonpos (by positivity) hratio
      linarith)
  change -h2Real a ≤ -h2Real b at hneg
  linarith

theorem Bmem_h2Pt {q : B} {x : ℝ} (hq : Bmem q x) : Bmem (B.h2Pt q) (h2Real x) := by
  unfold B.h2Pt
  cases h01 : bor (B.exactEq q B.zero) (B.exactEq q B.one)
  · rw [bsel_false]
    cases hh : B.exactEq q B.half
    · rw [bsel_false]
      unfold h2Real
      exact Bmem_neg (Bmem_add (Bmem_mul hq (Bmem_log hq))
        (Bmem_mul (Bmem_sub Bmem_one hq) (Bmem_log (Bmem_sub Bmem_one hq))))
    · rw [bsel_true]
      have hx : x = 1 / 2 := B.exactEq_sound hh hq Bmem_half
      rw [hx, h2Real_half]
      intro _
      exact Bmem_ln2Ball rfl
  · rw [bsel_true]
    intro _
    rcases bor_eq_true_iff.mp h01 with h0 | h1
    · rw [B.exactEq_sound h0 hq Bmem_zero, h2Real_zero]
      simpa [B.zero, Bin, B.mid, B.rad] using Bin_zero
    · rw [B.exactEq_sound h1 hq Bmem_one, h2Real_one]
      simpa [B.zero, Bin, B.mid, B.rad] using Bin_zero

private theorem lt_false_rad_zero {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true) (ha_R : a.R = 0) (hb_R : b.R = 0)
    (hlt : B.lt a b = false) : b.mid ≤ a.mid := by
  unfold B.lt at hlt
  rw [ha_ok, hb_ok, ha_R, hb_R] at hlt
  simp only [band, Nat.add_eq, Nat.add_zero] at hlt
  have hleM : b.M ≤ a.M := Nat.le_of_not_lt fun h => by
    rw [Nat.blt_eq.mpr h] at hlt; cases hlt
  unfold B.mid
  have hleR : (b.M : ℝ) ≤ (a.M : ℝ) := by exact_mod_cast hleM
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem Bmem_h2Ball {p : B} {x : ℝ} (hp : Bmem p x) : Bmem (B.h2Ball p) (h2Real x) := by
  unfold B.h2Ball
  dsimp only []
  cases hdom : band (B.nonneg p) (B.le p B.one)
  · rw [bsel_false]; exact Bmem_false _
  · rw [bsel_true]
    obtain ⟨hnn, hle1⟩ := band_eq_true_iff.mp hdom
    obtain ⟨hp_ok, hnn_blt⟩ := band_eq_true_iff.mp hnn
    have hge : B.cO + p.R ≤ p.M := by
      cases hblt : Nat.blt p.M (Nat.add B.cO p.R)
      · exact Nat.le_of_not_lt fun h => by
          change Nat.blt p.M (B.cO + p.R) = false at hblt
          rw [Nat.blt_eq.mpr h] at hblt; cases hblt
      · rw [hblt] at hnn_blt; cases hnn_blt
    have hloR0 : p.lowerBall.R = 0 := by unfold B.lowerBall; simp only [Nat.sub_eq]; omega
    have hhiR0 : p.upperBall.R = 0 := rfl
    have hlo_ok : p.lowerBall.ok = true := by rw [(B.lowerBall_spec p).1, hp_ok]
    have hhi_ok : p.upperBall.ok = true := by rw [(B.upperBall_spec p).1, hp_ok]
    have hrad0 : 0 ≤ p.rad := by unfold B.rad; positivity
    have hlb_le_ub : p.lbOf ≤ p.ubOf := by unfold B.lbOf B.ubOf; linarith
    have hlo0 : 0 ≤ p.lbOf := B.nonneg_sound hnn (Bmem_of_Bin (by rw [Bin_iff_Icc]; exact ⟨le_rfl, hlb_le_ub⟩))
    have hhi1 : p.ubOf ≤ 1 := B.le_sound hle1 (Bmem_of_Bin (by rw [Bin_iff_Icc]; exact ⟨hlb_le_ub, le_rfl⟩)) Bmem_one
    have hxp := (Bin_iff_Icc p x).mp (hp hp_ok)
    cases heq : B.exactEq p.lowerBall p.upperBall
    · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
      have hvLo := Bmem_h2Pt (Bmem_lowerBall_lbOf p)
      have hvHi := Bmem_h2Pt (Bmem_upperBall_ubOf p)
      have hmin_le : min (h2Real p.lbOf) (h2Real p.ubOf) ≤ h2Real x := by
        rcases le_total x (1 / 2) with hx_half | hx_half
        · exact le_trans (min_le_left _ _) (monotoneOn_h2Real ⟨hlo0, by linarith⟩ ⟨by linarith, hx_half⟩ hxp.1)
        · exact le_trans (min_le_right _ _) (antitoneOn_h2Real ⟨hx_half, by linarith⟩ ⟨by linarith, hhi1⟩ hxp.2)
      cases hstrad : band (B.lt p.lowerBall B.half) (B.lt B.half p.upperBall)
      · rw [bsel_false]
        have hside : (1 / 2 : ℝ) ≤ p.lbOf ∨ p.ubOf ≤ 1 / 2 := by
          cases h1 : B.lt p.lowerBall B.half
          · left
            have hm := lt_false_rad_zero hlo_ok rfl hloR0 rfl h1
            have hlb_eq : p.lowerBall.mid = p.lbOf := by
              rw [← (B.lowerBall_spec p).2.1]
              unfold B.lbOf B.rad; rw [hloR0]; simp
            have hhalf_eq : B.half.mid = 1 / 2 := by
              rw [← B.half_exact.2.1]; unfold B.lbOf B.rad; simp [B.half]
            linarith
          · right
            have h2 : B.lt B.half p.upperBall = false := by
              cases h2' : B.lt B.half p.upperBall
              · rfl
              · rw [h1, h2'] at hstrad; cases hstrad
            have hm := lt_false_rad_zero rfl hhi_ok rfl hhiR0 h2
            have hub_eq : p.upperBall.mid = p.ubOf := by
              rw [← (B.upperBall_spec p).2.2]
              unfold B.ubOf B.rad; rw [hhiR0]; simp
            have hhalf_eq : B.half.mid = 1 / 2 := by
              rw [← B.half_exact.2.1]; unfold B.lbOf B.rad; simp [B.half]
            linarith
        have hle_max : h2Real x ≤ max (h2Real p.lbOf) (h2Real p.ubOf) := by
          rcases hside with hR | hL
          · exact le_trans (antitoneOn_h2Real ⟨hR, by linarith⟩ ⟨by linarith, by linarith⟩ hxp.1)
              (le_max_left _ _)
          · exact le_trans (monotoneOn_h2Real ⟨by linarith, by linarith⟩ ⟨by linarith, hL⟩ hxp.2)
              (le_max_right _ _)
        exact Bmem_hull (Bmem_min hvLo hvHi) (Bmem_max hvLo hvHi)
          ⟨le_trans (min_le_left _ _) hmin_le, le_trans hle_max (le_max_right _ _)⟩
      · rw [bsel_true]
        have hle_ln2 : h2Real x ≤ Real.log 2 := by
          rw [← h2Real_half]
          rcases le_total x (1 / 2) with hx_half | hx_half
          · exact monotoneOn_h2Real ⟨by linarith, hx_half⟩ ⟨by norm_num, le_rfl⟩ hx_half
          · exact antitoneOn_h2Real ⟨le_rfl, by norm_num⟩ ⟨hx_half, by linarith⟩ hx_half
        exact Bmem_hull (Bmem_min hvLo hvHi) Bmem_ln2Ball
          ⟨le_trans (min_le_left _ _) hmin_le, le_trans hle_ln2 (le_max_right _ _)⟩
    · rw [bsel_true]
      have hsame : p.lbOf = p.ubOf :=
        B.exactEq_sound heq (Bmem_lowerBall_lbOf p) (Bmem_upperBall_ubOf p)
      have hx : x = p.lbOf := by linarith [hxp.1, hxp.2, hsame]
      rw [hx]; exact Bmem_h2Pt (Bmem_lowerBall_lbOf p)

end YuHalf.Cert


