-- Prove2me | Definitions.hex_f2.hex_20.Def_CollatzR49PhaseOneCompilerProbeR2
-- name    : CollatzR49PhaseOneCompilerProbeR2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T15:27:59.803154+00:00
-- url     : https://prove2.me/theorems/f2200b19-4051-5084-9b59-a54f02896213
-- title:
--   Strict run words and centered limbs
-- statement:
--   Compiler probe for the phase-one algebra of a strict Collatz run decomposition. It checks word rotation, integral centered coordinates, and the join identities for positive alternating runs.
-- source:
--   https://github.com/xiangyazi24/collatz-frontier/tree/f049665ffc384a4c310aef1db852960c14733d83/research/dot/collatz-strict-core/r49/phase1

import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Choose

namespace CollatzR49PhaseOneCompilerProbeR2

namespace FrozenGap

/-- The two allowed gaps of the frozen-gap packet grammar. -/
inductive Gap where
  | one
  | two
  deriving DecidableEq

/-- The exponent of two in the denominator of a gap map. -/
def binaryLength : Gap → ℕ
  | .one => 11
  | .two => 16

/-- The exponent of three in the linear numerator of a gap map. -/
def oddLength : Gap → ℕ
  | .one => 7
  | .two => 10

/-- The linear numerator of a gap map. -/
def num : Gap → ℤ
  | .one => 2187
  | .two => 59049

/-- The denominator of a gap map. -/
def den : Gap → ℤ
  | .one => 2048
  | .two => 65536

/-- The translation numerator of a gap map. -/
def intercept : Gap → ℤ
  | .one => 189
  | .two => 5103

/-- The rational frozen-gap map, in normalized source coordinates. -/
def gapMap (g : Gap) (x : ℚ) : ℚ :=
  ((num g : ℚ) * x + (intercept g : ℚ)) / (den g : ℚ)

/-- The positive odd part of the normalized section modulo five. -/
def NativeSection (x : ℤ) : Prop :=
  0 < x ∧ x % 2 = 1 ∧ x % 5 = 4

/-- The valuation of (81x+7) is exactly the binary gap length. -/
def Guard (g : Gap) (x : ℤ) : Prop :=
  ∃ q : ℤ, 81 * x + 7 = den g * (2 * q + 1)

/-- The integer version of the cleared rational gap equation. -/
def GapStep (g : Gap) (x y : ℤ) : Prop :=
  den g * y = num g * x + intercept g

/-- A native transition, including its exact valuation guard. -/
def NativeStep (g : Gap) (x y : ℤ) : Prop :=
  NativeSection x ∧ NativeSection y ∧ Guard g x ∧ GapStep g x y

/-- A path of cleared gap equations in chronological order. -/
inductive Trajectory : List Gap → ℤ → ℤ → Prop where
  | nil (x : ℤ) : Trajectory [] x x
  | cons {g : Gap} {w : List Gap} {x y z : ℤ} :
      GapStep g x y → Trajectory w y z → Trajectory (g :: w) x z

/-- The integer coefficients of a rational affine map. -/
structure Affine where
  scale : ℤ
  shift : ℤ
  denominator : ℤ

/-- Chronological composition: first the left map, then the right map. -/
def Affine.followedBy (u v : Affine) : Affine :=
  ⟨v.scale * u.scale, v.scale * u.shift + v.shift * u.denominator,
    v.denominator * u.denominator⟩

/-- The affine coefficients in the native normalized coordinate. -/
def nativeAffine (g : Gap) : Affine :=
  ⟨num g, intercept g, den g⟩

/-- The coordinate in which the ascending gap is homogeneous. -/
def valleyAffine (g : Gap) : Affine :=
  ⟨num g, if g = .one then 0 else den g - num g, den g⟩

/-- The coordinate in which the descending gap is homogeneous. -/
def peakAffine (g : Gap) : Affine :=
  ⟨num g, if g = .two then 0 else num g - den g, den g⟩

/-- The affine coefficients of a gap word in chronological order. -/
def wordAffine (f : Gap → Affine) : List Gap → Affine
  | [] => ⟨1, 0, 1⟩
  | g :: w => (f g).followedBy (wordAffine f w)

/-- The total exponent of two of a word. -/
def binaryClock : List Gap → ℕ
  | [] => 0
  | g :: w => binaryLength g + binaryClock w

/-- The total exponent of three of a word. -/
def oddClock : List Gap → ℕ
  | [] => 0
  | g :: w => oddLength g + oddClock w

/-- The denominator minus the linear numerator of the closing equation. -/
def closingDivisor (w : List Gap) : ℤ :=
  (wordAffine nativeAffine w).denominator - (wordAffine nativeAffine w).scale

/-- The cleared affine fixed-point equation at an integer. -/
def Affine.Fixes (f : Affine) (x : ℤ) : Prop :=
  f.denominator * x = f.scale * x + f.shift

/-- The rational coordinate shared by adjacent ascending and descending runs. -/
def centeredCoordinate (x : ℚ) : ℚ := (901693 * x + 1226043) / 55296

/-- The numerator of the coordinate (Z) at a valley. -/
def valleyNumerator (x : ℤ) : ℤ := 901693 * x + 1226043

/-- The numerator of (Z-35) at a peak. -/
def peakNumerator (x : ℤ) : ℤ := 901693 * x - 709317

/-- Cleared conjugacy by the coordinate `(901693 * x + offset) / 1935360`. -/
def Affine.Conjugates (offset : ℤ) (u v : Affine) : Prop :=
  u.scale = v.scale ∧ u.denominator = v.denominator ∧
    901693 * u.shift + offset * (u.denominator - u.scale) = 1935360 * v.shift

/-- The valley closing numerator after removing the initial homogeneous run. -/
def valleyRemainder (rest : List Gap) : ℤ :=
  (wordAffine valleyAffine rest).shift

/-- The peak closing numerator after removing the initial homogeneous run. -/
def peakRemainder (rest : List Gap) : ℤ :=
  (wordAffine peakAffine rest).shift

end FrozenGap


namespace FrozenGap

/-- Both rational gap denominators are nonzero. -/
theorem denominator_cast_ne_zero (g : Gap) : (den g : ℚ) ≠ 0 := by
  cases g <;> norm_num [den]

/-- The cleared integer relation agrees with the rational affine map. -/
theorem gapStep_iff_gapMap (g : Gap) (x y : ℤ) :
    GapStep g x y ↔ (y : ℚ) = gapMap g (x : ℚ) := by
  unfold GapStep gapMap
  rw [eq_div_iff (denominator_cast_ne_zero g)]
  constructor
  · intro h
    have h' : y * den g = num g * x + intercept g := by
      simpa only [mul_comm y (den g)] using h
    exact_mod_cast h'
  · intro h
    have h' : y * den g = num g * x + intercept g := by
      exact_mod_cast h
    simpa only [mul_comm y (den g)] using h'


/-- Every gap has a nonzero cleared denominator. -/
theorem gap_denominator_ne_zero (g : Gap) : den g ≠ 0 := by
  cases g <;> norm_num [den]

/-- Division by two writes an odd integer as twice its quotient plus one. -/
theorem odd_integer_quotient {n : ℤ} (h : n % 2 = 1) : n = 2 * (n / 2) + 1 := by
  omega

/-- Division by two writes an even integer as twice its quotient. -/
theorem even_integer_quotient {n : ℤ} (h : n % 2 ≠ 1) : n = 2 * (n / 2) := by
  omega

/-- The odd-quotient guard is divisibility by this power of two but not the next. -/
theorem guard_iff_exact_divisibility (g : Gap) (x : ℤ) :
    Guard g x ↔ (den g ∣ 81 * x + 7) ∧ ¬ (2 * den g ∣ 81 * x + 7) := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨⟨2 * q + 1, hq⟩, ?_⟩
    rintro ⟨r, hr⟩
    have hr' : 81 * x + 7 = den g * (2 * r) := hr.trans (by ring)
    have hqr : 2 * q + 1 = 2 * r :=
      mul_left_cancel₀ (gap_denominator_ne_zero g) (hq.symm.trans hr')
    omega
  · rintro ⟨⟨q, hq⟩, hn⟩
    have hodd : q % 2 = 1 := by
      by_contra h
      apply hn
      refine ⟨q / 2, ?_⟩
      calc
        81 * x + 7 = den g * q := hq
        _ = den g * (2 * (q / 2)) :=
          congrArg (fun z : ℤ => den g * z) (even_integer_quotient h)
        _ = (2 * den g) * (q / 2) := by ring
    exact ⟨q / 2, hq.trans
      (congrArg (fun z : ℤ => den g * z) (odd_integer_quotient hodd))⟩

/-- Removing an odd factor from an odd product leaves an odd integer. -/
theorem odd_quotient_of_odd_product {a r y : ℤ}
    (ha : a % 2 = 1) (hy : y % 2 = 1) (h : y = a * r) : r % 2 = 1 := by
  rw [h, Int.mul_emod, ha, one_mul] at hy
  simpa using hy

/-- A coprime denominator can be pulled out of a cleared integer equation. -/
theorem odd_binary_factor {B A z y : ℤ} (hB : B ≠ 0)
    (hBA : IsCoprime B A) (ha : A % 2 = 1) (hy : y % 2 = 1)
    (h : B * y = A * z) : ∃ q : ℤ, z = B * (2 * q + 1) := by
  obtain ⟨r, hr⟩ := hBA.dvd_of_dvd_mul_left
    (show B ∣ A * z from ⟨y, h.symm⟩)
  have hprod : B * y = B * (A * r) := by
    calc
      B * y = A * z := h
      _ = B * (A * r) := by rw [hr]; ring
  have hry : y = A * r := mul_left_cancel₀ hB hprod
  have hp := odd_integer_quotient (odd_quotient_of_odd_product ha hy hry)
  exact ⟨r / 2, hr.trans (congrArg (fun t : ℤ => B * t) hp)⟩

/-- An odd endpoint enforces the exact binary valuation at its departure. -/
theorem guard_of_odd_endpoint {g : Gap} {x y : ℤ}
    (h : GapStep g x y) (hy : y % 2 = 1) : Guard g x := by
  cases g with
  | one =>
    change 2048 * y = 2187 * x + 189 at h
    change ∃ q : ℤ, 81 * x + 7 = 2048 * (2 * q + 1)
    apply odd_binary_factor (A := 27) (y := y)
    · norm_num
    · exact ⟨20, -1517, by norm_num⟩
    · norm_num
    · exact hy
    · linear_combination h
  | two =>
    change 65536 * y = 59049 * x + 5103 at h
    change ∃ q : ℤ, 81 * x + 7 = 65536 * (2 * q + 1)
    apply odd_binary_factor (A := 729) (y := y)
    · norm_num
    · exact ⟨463, -41623, by norm_num⟩
    · norm_num
    · exact hy
    · linear_combination h

/-- An invertible denominator in the residue ring determines the endpoint residue. -/
theorem residue_of_cleared (m : ℕ) {A B C x y r : ℤ} (inv : ZMod m)
    (h : B * y = A * x + C)
    (hinv : inv * (B : ZMod m) = 1)
    (hr : (A : ZMod m) * (x : ZMod m) + (C : ZMod m) =
      (B : ZMod m) * (r : ZMod m)) :
    y % (m : ℤ) = r % (m : ℤ) := by
  apply (ZMod.intCast_eq_intCast_iff' y r m).mp
  have hz := congrArg (fun z : ℤ => (z : ZMod m)) h
  simp only [Int.cast_mul, Int.cast_add] at hz
  have hz' := congrArg (fun z : ZMod m => inv * z) (hz.trans hr)
  simpa only [← mul_assoc, hinv, one_mul] using hz'

/-- The affine integer step preserves the section modulo five. -/
theorem section_mod_five {g : Gap} {x y : ℤ}
    (h : GapStep g x y) (hx : x % 5 = 4) : y % 5 = 4 := by
  have hx' : (x : ZMod 5) = ((4 : ℤ) : ZMod 5) :=
    (ZMod.intCast_eq_intCast_iff' x 4 5).mpr (by simpa using hx)
  cases g with
  | one =>
    change 2048 * y = 2187 * x + 189 at h
    have hy := residue_of_cleared 5 (r := 4) (2 : ZMod 5) h
      (by decide) (by rw [hx']; decide)
    simpa using hy
  | two =>
    change 65536 * y = 59049 * x + 5103 at h
    have hy := residue_of_cleared 5 (r := 4) (1 : ZMod 5) h
      (by decide) (by rw [hx']; decide)
    simpa using hy

/-- A letter-one output has ternary valuation three. -/
theorem one_endpoint_ternary {x y : ℤ} (h : GapStep .one x y) :
    y % 81 = 54 := by
  change 2048 * y = 2187 * x + 189 at h
  have hy := residue_of_cleared 81 (r := 54) (74 : ZMod 81) h
    (by decide) (by
      rw [show ((2187 : ℤ) : ZMod 81) = 0 by decide, zero_mul, zero_add]
      decide)
  simpa using hy

/-- A letter-two output has ternary valuation six. -/
theorem two_endpoint_ternary {x y : ℤ} (h : GapStep .two x y) :
    y % 2187 = 729 := by
  change 65536 * y = 59049 * x + 5103 at h
  have hy := residue_of_cleared 2187 (r := 729) (1921 : ZMod 2187) h
    (by decide) (by
      rw [show ((59049 : ℤ) : ZMod 2187) = 0 by decide, zero_mul, zero_add]
      decide)
  simpa using hy

end FrozenGap


namespace FrozenGap

/-- The affine denominator of a word is the power of two given by its clock. -/
theorem word_denominator (f : Gap → Affine)
    (hf : ∀ g, (f g).denominator = (2 : ℤ) ^ binaryLength g)
    (w : List Gap) :
    (wordAffine f w).denominator = (2 : ℤ) ^ binaryClock w := by
  induction w with
  | nil => simp [wordAffine, binaryClock]
  | cons g w ih =>
    simp only [wordAffine, Affine.followedBy, binaryClock, hf, ih, pow_add]
    ring

/-- The affine slope numerator of a word is the power of three given by its clock. -/
theorem word_scale (f : Gap → Affine)
    (hf : ∀ g, (f g).scale = (3 : ℤ) ^ oddLength g)
    (w : List Gap) :
    (wordAffine f w).scale = (3 : ℤ) ^ oddClock w := by
  induction w with
  | nil => simp [wordAffine, oddClock]
  | cons g w ih =>
    simp only [wordAffine, Affine.followedBy, oddClock, hf, ih, pow_add]
    ring

/-- The binary clock is positive on a nonempty word. -/
theorem binaryClock_pos {w : List Gap} (hw : w ≠ []) : 0 < binaryClock w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons g w =>
    cases g <;> simp only [binaryClock, binaryLength] <;> omega

/-- The odd clock is positive on a nonempty word. -/
theorem oddClock_pos {w : List Gap} (hw : w ≠ []) : 0 < oddClock w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons g w =>
    cases g <;> simp only [oddClock, oddLength] <;> omega

/-- The closing divisor is the difference of the two clock powers. -/
theorem closingDivisor_eq (w : List Gap) :
    closingDivisor w = (2 : ℤ) ^ binaryClock w - (3 : ℤ) ^ oddClock w := by
  unfold closingDivisor
  rw [word_denominator nativeAffine (by intro g; cases g <;>
    norm_num [nativeAffine, den, binaryLength]) w,
    word_scale nativeAffine (by intro g; cases g <;>
      norm_num [nativeAffine, num, oddLength]) w]

/-- Concatenating paths retains their actual common endpoint. -/
theorem Trajectory.append {u v : List Gap} {x y z : ℤ}
    (hu : Trajectory u x y) (hv : Trajectory v y z) :
    Trajectory (u ++ v) x z := by
  revert hv
  induction hu with
  | nil => intro hv; exact hv
  | cons h _ ih => intro hv; exact Trajectory.cons h (ih hv)

/-- A trajectory satisfies the affine equation of its full word. -/
theorem trajectory_affine {w : List Gap} {x y : ℤ} (h : Trajectory w x y) :
    (wordAffine nativeAffine w).denominator * y =
      (wordAffine nativeAffine w).scale * x + (wordAffine nativeAffine w).shift := by
  induction h with
  | nil => simp [wordAffine]
  | @cons g w x y z hxy _ ih =>
    simp only [wordAffine, Affine.followedBy, nativeAffine]
    unfold GapStep at hxy
    linear_combination
      (wordAffine nativeAffine w).scale * hxy + den g * ih

/-- Every ordered cut of a closed trajectory has the corresponding integral fixed point. -/
theorem rotated_trajectory_fixes {u v : List Gap} {x y : ℤ}
    (hu : Trajectory u x y) (hv : Trajectory v y x) :
    (wordAffine nativeAffine (v ++ u)).Fixes y :=
  trajectory_affine (hv.append hu)

/-- Cleared conjugacy is preserved by chronological composition. -/
theorem Affine.Conjugates.followedBy {c : ℤ} {u u' v v' : Affine}
    (hu : Affine.Conjugates c u u') (hv : Affine.Conjugates c v v') :
    Affine.Conjugates c (u.followedBy v) (u'.followedBy v') := by
  rcases hu with ⟨huA, huB, huS⟩
  rcases hv with ⟨hvA, hvB, hvS⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Affine.followedBy, hvA, huA]
  · simp only [Affine.followedBy, hvB, huB]
  · simp only [Affine.followedBy]
    rw [← hvA, ← huB]
    calc
      901693 * (v.scale * u.shift + v.shift * u.denominator) +
          c * (v.denominator * u.denominator - v.scale * u.scale) =
        v.scale * (901693 * u.shift + c * (u.denominator - u.scale)) +
          u.denominator * (901693 * v.shift + c * (v.denominator - v.scale)) := by ring
      _ = 1935360 * (v.scale * u'.shift + v'.shift * u.denominator) := by
        rw [huS, hvS]
        ring

/-- A word's native coefficients and centered coefficients obey the cleared conjugacy. -/
theorem word_conjugates {c : ℤ} (f : Gap → Affine)
    (hf : ∀ g, Affine.Conjugates c (nativeAffine g) (f g))
    (w : List Gap) : Affine.Conjugates c (wordAffine nativeAffine w) (wordAffine f w) := by
  induction w with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    simp [wordAffine]
  | cons g w ih =>
    exact (hf g).followedBy ih

/-- The cleared conjugacy to the valley coordinate for the full word. -/
theorem valley_word_conjugates (w : List Gap) :
    Affine.Conjugates 1226043 (wordAffine nativeAffine w) (wordAffine valleyAffine w) :=
  word_conjugates valleyAffine (by
    intro g
    cases g <;> norm_num [Affine.Conjugates, nativeAffine, valleyAffine, den, num, intercept]
    all_goals decide) w

/-- The cleared conjugacy to the peak coordinate for the full word. -/
theorem peak_word_conjugates (w : List Gap) :
    Affine.Conjugates (-709317) (wordAffine nativeAffine w) (wordAffine peakAffine w) :=
  word_conjugates peakAffine (by
    intro g
    cases g <;> norm_num [Affine.Conjugates, nativeAffine, peakAffine, den, num, intercept]
    all_goals decide) w

end FrozenGap


namespace FrozenGap

/-- Coprimality survives a power in the right argument. -/
theorem coprime_power_right {u v : ℤ} (h : IsCoprime u v) (n : ℕ) :
    IsCoprime u (v ^ n) := by
  induction n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul_right h

/-- Coprimality survives a power in the left argument. -/
theorem coprime_power_left {u v : ℤ} (h : IsCoprime u v) (n : ℕ) :
    IsCoprime (u ^ n) v :=
  (coprime_power_right h.symm n).symm

/-- A positive power is divisible by its base. -/
theorem base_divides_power (a : ℤ) {n : ℕ} (hn : 0 < n) : a ∣ a ^ n := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    refine ⟨a ^ n, ?_⟩
    exact (pow_succ a n).trans (mul_comm (a ^ n) a)

/-- The closing divisor of a nonempty word is coprime to both clock primes. -/
theorem closingDivisor_clock_coprime {w : List Gap} (hw : w ≠ []) :
    IsCoprime (closingDivisor w) 2 ∧ IsCoprime (closingDivisor w) 3 := by
  let H : ℤ := (2 : ℤ) ^ binaryClock w
  let A : ℤ := (3 : ℤ) ^ oddClock w
  have hD : closingDivisor w = H - A := closingDivisor_eq w
  have hbase : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hp : IsCoprime H A :=
    coprime_power_right (coprime_power_left hbase (binaryClock w)) (oddClock w)
  obtain ⟨r, s, hrs⟩ := hp
  have hH : IsCoprime (closingDivisor w) H := by
    refine ⟨-s, r + s, ?_⟩
    rw [hD]
    linear_combination hrs
  have hA : IsCoprime (closingDivisor w) A := by
    refine ⟨r, r + s, ?_⟩
    rw [hD]
    linear_combination hrs
  exact ⟨hH.of_isCoprime_of_dvd_right (base_divides_power 2 (binaryClock_pos hw)),
    hA.of_isCoprime_of_dvd_right (base_divides_power 3 (oddClock_pos hw))⟩

/-- The cleared centered closing equation at a fixed integer point. -/
theorem centered_fixed_equation {c : ℤ} {f : Gap → Affine} {w : List Gap} {x : ℤ}
    (hc : Affine.Conjugates c (wordAffine nativeAffine w) (wordAffine f w))
    (hx : (wordAffine nativeAffine w).Fixes x) :
    closingDivisor w * (901693 * x + c) = 1935360 * (wordAffine f w).shift := by
  have hs := hc.2.2
  unfold Affine.Fixes at hx
  unfold closingDivisor
  linear_combination 901693 * hx + hs

/-- A homogeneous ascending prefix contributes only its denominator to the valley translation. -/
theorem valley_translation_prefix (a : ℕ) (rest : List Gap) :
    (wordAffine valleyAffine (List.replicate a .one ++ rest)).shift =
      (2048 : ℤ) ^ a * valleyRemainder rest := by
  induction a with
  | zero => simp [valleyRemainder]
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append, wordAffine, Affine.followedBy,
      valleyAffine, if_true, mul_zero, zero_add, den, ih, pow_succ]
    ring

/-- A homogeneous descending prefix contributes only its denominator to the peak translation. -/
theorem peak_translation_prefix (c : ℕ) (rest : List Gap) :
    (wordAffine peakAffine (List.replicate c .two ++ rest)).shift =
      (65536 : ℤ) ^ c * peakRemainder rest := by
  induction c with
  | zero => simp [peakRemainder]
  | succ c ih =>
    simp only [List.replicate_succ, List.cons_append, wordAffine, Affine.followedBy,
      peakAffine, if_true, mul_zero, zero_add, den, ih, pow_succ]
    ring

/-- The power part of a centered prefix is coprime to the closing divisor. -/
theorem centered_power_coprime {w : List Gap} (hw : w ≠ []) (k : ℕ) :
    IsCoprime (closingDivisor w) (55296 * (2 : ℤ) ^ k) := by
  obtain ⟨h2, h3⟩ := closingDivisor_clock_coprime hw
  have hn : IsCoprime (closingDivisor w) (55296 : ℤ) := by
    rw [show (55296 : ℤ) = 2 ^ 11 * 3 ^ 3 by norm_num]
    exact (coprime_power_right h2 11).mul_right (coprime_power_right h3 3)
  exact hn.mul_right (coprime_power_right h2 k)

/-- A positive homogeneous prefix gives a nonempty word. -/
theorem prefix_ne_nil (g : Gap) {a : ℕ} (ha : 0 < a) (rest : List Gap) :
    List.replicate a g ++ rest ≠ [] := by
  cases a with
  | zero => exact (Nat.not_lt_zero _ ha).elim
  | succ a => simp [List.replicate_succ]

/-- At an ascending start, integral closure implies the valley divisibility (Dmid35R). -/
theorem valley_remainder_divisibility {a : ℕ} (ha : 0 < a)
    (rest : List Gap) {x : ℤ}
    (hx : (wordAffine nativeAffine (List.replicate a .one ++ rest)).Fixes x) :
    closingDivisor (List.replicate a .one ++ rest) ∣ 35 * valleyRemainder rest := by
  let w := List.replicate a .one ++ rest
  have hs := centered_fixed_equation (valley_word_conjugates w) hx
  change closingDivisor w * (901693 * x + 1226043) =
    1935360 * (wordAffine valleyAffine (List.replicate a .one ++ rest)).shift at hs
  rw [valley_translation_prefix, show (2048 : ℤ) = 2 ^ 11 by norm_num, ← pow_mul] at hs
  have hd : closingDivisor w ∣ (55296 * (2 : ℤ) ^ (11 * a)) *
      (35 * valleyRemainder rest) := by
    refine ⟨901693 * x + 1226043, ?_⟩
    rw [hs]
    ring
  exact (centered_power_coprime (prefix_ne_nil .one ha rest) (11 * a)).dvd_of_dvd_mul_left hd

/-- At a descending start, integral closure implies the peak divisibility (Dmid35Q). -/
theorem peak_remainder_divisibility {c : ℕ} (hc : 0 < c)
    (rest : List Gap) {x : ℤ}
    (hx : (wordAffine nativeAffine (List.replicate c .two ++ rest)).Fixes x) :
    closingDivisor (List.replicate c .two ++ rest) ∣ 35 * peakRemainder rest := by
  let w := List.replicate c .two ++ rest
  have hs := centered_fixed_equation (peak_word_conjugates w) hx
  change closingDivisor w * (901693 * x + (-709317)) =
    1935360 * (wordAffine peakAffine (List.replicate c .two ++ rest)).shift at hs
  rw [peak_translation_prefix, show (65536 : ℤ) = 2 ^ 16 by norm_num, ← pow_mul] at hs
  have hd : closingDivisor w ∣ (55296 * (2 : ℤ) ^ (16 * c)) *
      (35 * peakRemainder rest) := by
    refine ⟨901693 * x + (-709317), ?_⟩
    rw [hs]
    ring
  exact (centered_power_coprime (prefix_ne_nil .two hc rest) (16 * c)).dvd_of_dvd_mul_left hd

/-- The valley divisibility holds at an actual rotated cut of a closed trajectory. -/
theorem valley_remainder_at_cut {u v rest : List Gap} {a : ℕ} (ha : 0 < a)
    {x y : ℤ} (hu : Trajectory u x y) (hv : Trajectory v y x)
    (hword : v ++ u = List.replicate a .one ++ rest) :
    closingDivisor (List.replicate a .one ++ rest) ∣ 35 * valleyRemainder rest := by
  have hfix := rotated_trajectory_fixes hu hv
  rw [hword] at hfix
  exact valley_remainder_divisibility ha rest hfix

/-- The peak divisibility holds at an actual rotated cut of a closed trajectory. -/
theorem peak_remainder_at_cut {u v rest : List Gap} {c : ℕ} (hc : 0 < c)
    {x y : ℤ} (hu : Trajectory u x y) (hv : Trajectory v y x)
    (hword : v ++ u = List.replicate c .two ++ rest) :
    closingDivisor (List.replicate c .two ++ rest) ∣ 35 * peakRemainder rest := by
  have hfix := rotated_trajectory_fixes hu hv
  rw [hword] at hfix
  exact peak_remainder_divisibility hc rest hfix

end FrozenGap


namespace FrozenGap

/-- Coprimality between a gap denominator and a suffix numerator follows from the two clocks. -/
theorem gap_denominator_coprime_suffix (g : Gap) (w : List Gap) :
    IsCoprime (den g) (wordAffine nativeAffine w).scale := by
  rw [word_scale nativeAffine (by
    intro d
    cases d <;> norm_num [nativeAffine, num, oddLength]) w]
  rw [show den g = (2 : ℤ) ^ binaryLength g by
    cases g <;> norm_num [den, binaryLength]]
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  exact coprime_power_right (coprime_power_left hc (binaryLength g)) (oddClock w)

/-- A cleared word equation with integer endpoints gives a genuine integer trajectory.

The suffix numerator is coprime to the next dyadic denominator, so the next
integer is forced by the full endpoint equation rather than postulated. -/
theorem trajectory_of_affine {w : List Gap} {x z : ℤ}
    (h : (wordAffine nativeAffine w).denominator * z =
      (wordAffine nativeAffine w).scale * x + (wordAffine nativeAffine w).shift) :
    Trajectory w x z := by
  induction w generalizing x z with
  | nil =>
    have hz : z = x := by simpa [wordAffine] using h
    subst z
    exact Trajectory.nil x
  | cons g w ih =>
    let f := wordAffine nativeAffine w
    change (f.denominator * den g) * z =
      (f.scale * num g) * x + (f.scale * intercept g + f.shift * den g) at h
    have he : f.scale * (num g * x + intercept g) =
        den g * (f.denominator * z - f.shift) := by
      linear_combination -h
    have hd : den g ∣ f.scale * (num g * x + intercept g) :=
      ⟨f.denominator * z - f.shift, he⟩
    obtain ⟨y, hy⟩ :=
      (gap_denominator_coprime_suffix g w).dvd_of_dvd_mul_left hd
    have hstep : GapStep g x y := hy.symm
    have hne : den g ≠ 0 := by cases g <;> norm_num [den]
    have ht : f.denominator * z = f.scale * y + f.shift := by
      have hh : den g * (f.denominator * z - (f.scale * y + f.shift)) = 0 := by
        linear_combination h + f.scale * hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hne)
    exact Trajectory.cons hstep (ih ht)

/-- An integral fixed point gives a closed path of actual integer states. -/
theorem closed_trajectory_of_fixes {w : List Gap} {x : ℤ}
    (h : (wordAffine nativeAffine w).Fixes x) : Trajectory w x x :=
  trajectory_of_affine h

end FrozenGap


namespace FrozenGap

/-- A pair of positive runs is described by its two lengths. -/
def runClock (a c : ℕ) : ℕ := 11 * a + 16 * c

/-- Number of Syracuse odd advances in a pair of runs. -/
def runOddClock (a c : ℕ) : ℕ := 7 * a + 10 * c

/-- Positive closing modulus of a contracting alternating-run word. -/
def runClosing (a c : ℕ) : ℕ := 2 ^ runClock a c - 3 ^ runOddClock a c

/-- Numerator power of a run of the increasing gap map. -/
def ascendingNum (a : ℕ) : ℕ := 2187 ^ a

/-- Denominator power of a run of the increasing gap map. -/
def ascendingDen (a : ℕ) : ℕ := 2048 ^ a

/-- Numerator power of a run of the decreasing gap map. -/
def descendingNum (c : ℕ) : ℕ := 59049 ^ c

/-- Denominator power of a run of the decreasing gap map. -/
def descendingDen (c : ℕ) : ℕ := 65536 ^ c

/-- Increasing run difference. -/
def ascendingDiff (a : ℕ) : ℕ := ascendingNum a - ascendingDen a

/-- Decreasing run difference. -/
def descendingDiff (c : ℕ) : ℕ := descendingDen c - descendingNum c

/-- Centered numerator at the first ascending boundary of a two-pair word,
after division by the first ascending denominator. -/
def ascendingNumerator (_a c b d : ℕ) : ℕ :=
  descendingDiff c * ascendingNum b * descendingNum d +
    descendingDiff d * descendingDen c * ascendingDen b

/-- Centered numerator at the first descending boundary of a two-pair word,
after division by the first descending denominator. -/
def descendingNumerator (a _c b d : ℕ) : ℕ :=
  ascendingDiff b * ascendingNum a * descendingNum d +
    ascendingDiff a * ascendingDen b * descendingDen d

/-- The two centered divisibilities required by closure for one pair. -/
def twoRunDivisibilities (a c : ℕ) : Prop :=
  runClosing a c ∣ 35 * ascendingDiff a ∧
  runClosing a c ∣ 35 * descendingDiff c

/-- The four centered divisibilities required by closure for two pairs. -/
def fourRunDivisibilities (a c b d : ℕ) : Prop :=
  let D := runClosing (a + b) (c + d)
  D ∣ 35 * ascendingNumerator a c b d ∧
    D ∣ 35 * ascendingNumerator b d a c ∧
    D ∣ 35 * descendingNumerator a c b d ∧
    D ∣ 35 * descendingNumerator b d a c

/-- Same modulus in factored powers for the small exact certificates. -/
def runClosingFactored (a c : ℕ) : ℕ :=
  ascendingDen a * descendingDen c - ascendingNum a * descendingNum c

/-- Finite one-pair predicate, with the positive determinant branch only. -/
def shortTwoRunTest (a c : ℕ) : Bool :=
  let D := runClosingFactored a c
  if runClock a c < 153 ∧ 0 < D then
    decide ((35 * ascendingDiff a) % D ≠ 0 ∨
      (35 * descendingDiff c) % D ≠ 0)
  else true

/-- Finite two-pair predicate, with the positive determinant branch only. -/
def shortFourRunTest (a c b d : ℕ) : Bool :=
  let D := runClosingFactored (a + b) (c + d)
  if runClock (a + b) (c + d) < 300 ∧ 0 < D then
    decide ((35 * ascendingNumerator a c b d) % D ≠ 0 ∨
      (35 * ascendingNumerator b d a c) % D ≠ 0 ∨
      (35 * descendingNumerator a c b d) % D ≠ 0 ∨
      (35 * descendingNumerator b d a c) % D ≠ 0)
  else true

/-- A zero-based list represents the positive lengths after adding one. -/
def shortFourRunRow (a : ℕ) : Bool :=
  (List.range 17).all (fun c =>
    (List.range 25).all (fun b =>
      (List.range 17).all (fun d => shortFourRunTest a (c + 1) (b + 1) (d + 1))))

end FrozenGap


namespace FrozenGap

theorem followedBy_assoc_run (u v w : Affine) :
    (u.followedBy v).followedBy w = u.followedBy (v.followedBy w) := by
  cases u; cases v; cases w
  simp only [Affine.followedBy, Affine.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem wordAffine_run_append (f : Gap → Affine) (u v : List Gap) :
    wordAffine f (u ++ v) = (wordAffine f u).followedBy (wordAffine f v) := by
  induction u with
  | nil =>
    cases h : wordAffine f v
    simp [wordAffine, Affine.followedBy, h]
  | cons g u ih =>
    simp only [List.cons_append, wordAffine, ih, followedBy_assoc_run]

theorem clock_run_append (u v : List Gap) :
    binaryClock (u ++ v) = binaryClock u + binaryClock v ∧
      oddClock (u ++ v) = oddClock u + oddClock v := by
  induction u with
  | nil => simp [binaryClock, oddClock]
  | cons g u ih =>
    simp [binaryClock, oddClock, ih.1, ih.2, Nat.add_assoc]

theorem clock_run_replicate (g : Gap) (n : ℕ) :
    binaryClock (List.replicate n g) = binaryLength g * n ∧
      oddClock (List.replicate n g) = oddLength g * n := by
  induction n with
  | zero => simp [binaryClock, oddClock]
  | succ n ih =>
    simp [List.replicate_succ, binaryClock, oddClock, ih.1, ih.2,
      Nat.mul_succ, Nat.add_comm]

theorem binaryClock_run_append (u v : List Gap) :
    binaryClock (u ++ v) = binaryClock u + binaryClock v := (clock_run_append u v).1

theorem oddClock_run_append (u v : List Gap) :
    oddClock (u ++ v) = oddClock u + oddClock v := (clock_run_append u v).2

theorem binaryClock_run_replicate (g : Gap) (n : ℕ) :
    binaryClock (List.replicate n g) = binaryLength g * n := (clock_run_replicate g n).1

theorem oddClock_run_replicate (g : Gap) (n : ℕ) :
    oddClock (List.replicate n g) = oddLength g * n := (clock_run_replicate g n).2

/-- The closing modulus depends on the totals of the two symbols, not
on the order of the four runs. -/
theorem runModulus_cast {w : List Gap} {a c : ℕ}
    (hK : binaryClock w = runClock a c) (hp : oddClock w = runOddClock a c)
    (hC : 0 < closingDivisor w) :
    (runClosing a c : ℤ) = closingDivisor w := by
  rw [closingDivisor_eq, hK, hp] at hC ⊢
  have hn : (3 : ℕ)^runOddClock a c ≤ (2 : ℕ)^runClock a c := by
    exact_mod_cast (show (3 : ℤ)^runOddClock a c ≤ (2 : ℤ)^runClock a c by linarith)
  unfold runClosing
  push_cast [Nat.cast_sub hn]
  rfl

theorem native_shift_nonneg (w : List Gap) :
    0 ≤ (wordAffine nativeAffine w).shift := by
  induction w with
  | nil => simp [wordAffine]
  | cons g w ih =>
    have hp : 0 < (wordAffine nativeAffine w).scale := by
      rw [word_scale nativeAffine (by intro i; cases i <;> norm_num [nativeAffine,num,oddLength]) w]
      positivity
    simp only [wordAffine, Affine.followedBy]
    cases g <;> simp [nativeAffine, num, den, intercept] <;> positivity

theorem native_shift_pos {w : List Gap} (hw : w ≠ []) :
    0 < (wordAffine nativeAffine w).shift := by
  cases w with
  | nil => contradiction
  | cons g w =>
    have h := native_shift_nonneg w
    have hp : 0 < (wordAffine nativeAffine w).scale := by
      rw [word_scale nativeAffine (by intro i; cases i <;> norm_num [nativeAffine,num,oddLength]) w]
      positivity
    simp only [wordAffine, Affine.followedBy]
    cases g <;> simp [nativeAffine, num, den, intercept] <;> positivity

theorem closing_pos_of_fix {w : List Gap} (hw : w ≠ []) {x : ℤ}
    (hx : 0 < x) (hf : (wordAffine nativeAffine w).Fixes x) :
    0 < closingDivisor w := by
  have h := native_shift_pos hw
  unfold Affine.Fixes at hf
  unfold closingDivisor
  have hm : 0 < ((wordAffine nativeAffine w).denominator -
      (wordAffine nativeAffine w).scale) * x := by
    rw [sub_mul]
    linarith
  exact pos_of_mul_pos_left hm hx.le

theorem valley_one_run (a : ℕ) :
    wordAffine valleyAffine (List.replicate a .one) =
      ⟨ascendingNum a, 0, ascendingDen a⟩ := by
  induction a with
  | zero => simp [wordAffine, ascendingNum, ascendingDen]
  | succ a ih =>
    simp [List.replicate_succ, wordAffine, ih, Affine.followedBy, valleyAffine, num, den,
      ascendingNum, ascendingDen, pow_succ, Nat.cast_mul, mul_comm]

-- These scalar identities avoid normalizing the large gap constants
-- in a constructor-equality goal.
private theorem shiftedRunStepSub (N D U V : ℤ) :
    (Affine.mk U (V - U) V).followedBy (Affine.mk N (D - N) D) =
      Affine.mk (N * U) (D * V - N * U) (D * V) := by
  simp only [Affine.followedBy, Affine.mk.injEq]
  refine ⟨trivial, ?_, trivial⟩; ring

private theorem shiftedRunStepAdd (N D U V : ℤ) :
    (Affine.mk U (U - V) V).followedBy (Affine.mk N (N - D) D) =
      Affine.mk (N * U) (N * U - D * V) (D * V) := by
  simp only [Affine.followedBy, Affine.mk.injEq]
  refine ⟨trivial, ?_, trivial⟩; ring

theorem valley_two_run (c : ℕ) :
    wordAffine valleyAffine (List.replicate c .two) =
      ⟨descendingNum c, (descendingDen c : ℤ) - descendingNum c, descendingDen c⟩ := by
  induction c with
  | zero => simp [wordAffine, descendingNum, descendingDen]
  | succ c ih =>
    rw [List.replicate_succ, wordAffine, ih]
    have hN : (descendingNum (c + 1) : ℤ) = (descendingNum c : ℤ) * 59049 := by
      simp only [descendingNum, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hD : (descendingDen (c + 1) : ℤ) = (descendingDen c : ℤ) * 65536 := by
      simp only [descendingDen, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [hN, hD]
    change (Affine.mk 59049 (65536 - 59049) 65536).followedBy
      (Affine.mk (descendingNum c) ((descendingDen c : ℤ) - descendingNum c) (descendingDen c)) = _
    exact shiftedRunStepSub _ _ _ _

theorem peak_one_run (a : ℕ) :
    wordAffine peakAffine (List.replicate a .one) =
      ⟨ascendingNum a, (ascendingNum a : ℤ) - ascendingDen a, ascendingDen a⟩ := by
  induction a with
  | zero => simp [wordAffine, ascendingNum, ascendingDen]
  | succ a ih =>
    rw [List.replicate_succ, wordAffine, ih]
    have hN : (ascendingNum (a + 1) : ℤ) = (ascendingNum a : ℤ) * 2187 := by
      simp only [ascendingNum, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hD : (ascendingDen (a + 1) : ℤ) = (ascendingDen a : ℤ) * 2048 := by
      simp only [ascendingDen, Nat.pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    rw [hN, hD]
    change (Affine.mk 2187 (2187 - 2048) 2048).followedBy
      (Affine.mk (ascendingNum a) ((ascendingNum a : ℤ) - ascendingDen a) (ascendingDen a)) = _
    exact shiftedRunStepAdd _ _ _ _

theorem peak_two_run (c : ℕ) :
    wordAffine peakAffine (List.replicate c .two) =
      ⟨descendingNum c, 0, descendingDen c⟩ := by
  induction c with
  | zero => simp [wordAffine, descendingNum, descendingDen]
  | succ c ih =>
    simp [List.replicate_succ, wordAffine, ih, Affine.followedBy, peakAffine, num, den,
      descendingNum, descendingDen, pow_succ, Nat.cast_mul, mul_comm]

theorem ascendingDiff_cast_int (a : ℕ) :
    (ascendingDiff a : ℤ) = (ascendingNum a : ℤ) - ascendingDen a := by
  unfold ascendingDiff
  apply Nat.cast_sub
  unfold ascendingNum ascendingDen
  exact Nat.pow_le_pow_left (by decide) a

theorem descendingDiff_cast_int (c : ℕ) :
    (descendingDiff c : ℤ) = (descendingDen c : ℤ) - descendingNum c := by
  unfold descendingDiff
  apply Nat.cast_sub
  unfold descendingNum descendingDen
  exact Nat.pow_le_pow_left (by decide) c

theorem valleyRemainder_onePair (c : ℕ) :
    valleyRemainder (List.replicate c .two) = descendingDiff c := by
  rw [valleyRemainder, valley_two_run, descendingDiff_cast_int]

theorem peakRemainder_onePair (a : ℕ) :
    peakRemainder (List.replicate a .one) = ascendingDiff a := by
  rw [peakRemainder, peak_one_run, ascendingDiff_cast_int]

theorem valleyRemainder_twoPair (a c b d : ℕ) :
    valleyRemainder (List.replicate c .two ++
      (List.replicate b .one ++ List.replicate d .two)) =
      ascendingNumerator a c b d := by
  unfold valleyRemainder
  rw [wordAffine_run_append, wordAffine_run_append, valley_two_run, valley_one_run,
    valley_two_run]
  unfold ascendingNumerator Affine.followedBy
  push_cast [descendingDiff_cast_int]
  ring

theorem peakRemainder_twoPair (a c b d : ℕ) :
    peakRemainder (List.replicate b .one ++
      (List.replicate d .two ++ List.replicate a .one)) =
      descendingNumerator a c b d := by
  unfold peakRemainder
  rw [wordAffine_run_append, wordAffine_run_append, peak_one_run, peak_two_run,
    peak_one_run]
  unfold descendingNumerator Affine.followedBy
  push_cast [ascendingDiff_cast_int]
  ring

theorem twoRunTrajectoryDivisibilities {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    {x y : ℤ} (hx : 0 < x)
    (hu : Trajectory (List.replicate a .one) x y)
    (hv : Trajectory (List.replicate c .two) y x) :
    0 < runClosing a c ∧ twoRunDivisibilities a c := by
  let u := List.replicate a Gap.one
  let v := List.replicate c Gap.two
  have hpos : 0 < closingDivisor (u ++ v) :=
    closing_pos_of_fix (prefix_ne_nil .one ha v) hx (trajectory_affine (hu.append hv))
  have hrot : closingDivisor (v ++ u) = closingDivisor (u ++ v) := by
    simp only [closingDivisor_eq, binaryClock_run_append, oddClock_run_append]
    rw [Nat.add_comm (binaryClock v) (binaryClock u), Nat.add_comm (oddClock v) (oddClock u)]
  have eq₁ : (runClosing a c : ℤ) = closingDivisor (u ++ v) := by
    refine runModulus_cast ?_ ?_ hpos
    · simp [u, v, binaryClock_run_append, binaryClock_run_replicate, runClock, binaryLength]
    · simp [u, v, oddClock_run_append, oddClock_run_replicate, runOddClock, oddLength]
  have eq₂ : (runClosing a c : ℤ) = closingDivisor (v ++ u) := eq₁.trans hrot.symm
  have h₁ := valley_remainder_divisibility ha v (trajectory_affine (hu.append hv))
  have h₂ := peak_remainder_divisibility hc u (rotated_trajectory_fixes hu hv)
  change closingDivisor (u ++ v) ∣ 35 * valleyRemainder v at h₁
  change closingDivisor (v ++ u) ∣ 35 * peakRemainder u at h₂
  rw [← eq₁, show valleyRemainder v = (descendingDiff c : ℤ) from valleyRemainder_onePair c] at h₁
  rw [← eq₂, show peakRemainder u = (ascendingDiff a : ℤ) from peakRemainder_onePair a] at h₂
  constructor
  · have hInt : (0 : ℤ) < runClosing a c := by rw [eq₁]; exact hpos
    exact_mod_cast hInt
  · exact ⟨by exact_mod_cast h₂, by exact_mod_cast h₁⟩

end FrozenGap


open scoped BigOperators

namespace FrozenGap.StrictRunCount

inductive NativePath : List Gap → ℤ → ℤ → Prop
  | nil (x : ℤ) : NativePath [] x x
  | cons {g : Gap} {w : List Gap} {x y z : ℤ} :
      NativeStep g x y → NativePath w y z → NativePath (g :: w) x z

def NativeCycle (w : List Gap) : Prop :=
  w ≠ [] ∧ ∃ x : ℤ, NativePath w x x

def CyclicRep (w v : List Gap) : Prop :=
  ∃ l r : List Gap, w = l ++ r ∧ v = r ++ l

def runPairCount (w : List Gap) : ℕ :=
  (w.zip (w.drop 1 ++ w.take 1)).countP
    (fun p => decide (p.1 = Gap.one ∧ p.2 = Gap.two))

structure Runs (r : ℕ) where
  a : Fin r → ℕ
  c : Fin r → ℕ
  a_pos : ∀ i, 0 < a i
  c_pos : ∀ i, 0 < c i

def runBlock (a c : ℕ) : List Gap :=
  List.replicate a Gap.one ++ List.replicate c Gap.two

def Runs.word {r : ℕ} (b : Runs r) : List Gap :=
  (List.finRange r).flatMap (fun i => runBlock (b.a i) (b.c i))

def next {r : ℕ} (i : Fin r) : Fin r :=
  ⟨(i.val + 1) % r, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

structure CycleCuts {r : ℕ} (b : Runs r) where
  valley : Fin r → ℤ
  peak : Fin r → ℤ
  up : ∀ i, NativePath (List.replicate (b.a i) Gap.one) (valley i) (peak i)
  down : ∀ i, NativePath (List.replicate (b.c i) Gap.two)
    (peak i) (valley (next i))

theorem NativePath.toTrajectory {w : List Gap} {x z : ℤ}
    (h : NativePath w x z) : Trajectory w x z := by
  induction h with
  | nil x => exact Trajectory.nil x
  | cons hstep _ ih => exact Trajectory.cons hstep.2.2.2 ih

theorem NativePath.source {w : List Gap} {x z : ℤ}
    (h : NativePath w x z) (hw : w ≠ []) : NativeSection x := by
  cases h with
  | nil => exact (hw rfl).elim
  | cons hstep _ => exact hstep.1

theorem NativePath.append {l r : List Gap} {x y z : ℤ}
    (hl : NativePath l x y) (hr : NativePath r y z) :
    NativePath (l ++ r) x z := by
  revert hr
  induction hl with
  | nil => intro hr; exact hr
  | cons hs _ ih => intro hr; exact NativePath.cons hs (ih hr)

theorem NativePath.split {l r : List Gap} {x z : ℤ}
    (h : NativePath (l ++ r) x z) :
    ∃ y, NativePath l x y ∧ NativePath r y z := by
  induction l generalizing x with
  | nil =>
    exact ⟨x, NativePath.nil x, h⟩
  | cons g l ih =>
    change NativePath (g :: (l ++ r)) x z at h
    cases h with
    | cons hs ht =>
      obtain ⟨j, hj, hk⟩ := ih ht
      exact ⟨j, NativePath.cons hs hj, hk⟩

theorem rotate_native_cycle {w v : List Gap} (h : NativeCycle w)
    (hv : CyclicRep w v) : NativeCycle v := by
  obtain ⟨l, r, rfl, rfl⟩ := hv
  obtain ⟨hne, x, hx⟩ := h
  obtain ⟨y, hl, hr⟩ := hx.split
  refine ⟨?_, y, hr.append hl⟩
  intro hz
  rcases List.append_eq_nil_iff.mp hz with ⟨hr0, hl0⟩
  exact hne (by simp [hr0, hl0])

theorem rotate_preserves_binary {w v : List Gap} (h : CyclicRep w v) :
    binaryClock w = binaryClock v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  simpa only [binaryClock_run_append] using Nat.add_comm (binaryClock l) (binaryClock r)

theorem rotate_preserves_odd {w v : List Gap} (h : CyclicRep w v) :
    oddClock w = oddClock v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  simpa only [oddClock_run_append] using Nat.add_comm (oddClock l) (oddClock r)

theorem ascent_strict {x y : ℤ} (h : NativeStep Gap.one x y) :
    x < y := by
  have hx := h.1.1
  have eq := h.2.2.2
  change 2048 * y = 2187 * x + 189 at eq
  omega

theorem descent_strict {x y : ℤ} (h : NativeStep Gap.two x y) :
    y < x := by
  have hx := h.1.1
  have eq := h.2.2.2
  change 65536 * y = 59049 * x + 5103 at eq
  omega

theorem one_path_mono {w : List Gap} {x y : ℤ}
    (h : NativePath w x y) (ht : ∀ g ∈ w, g = Gap.one) : x ≤ y := by
  revert ht
  induction h with
  | nil => intro _; exact le_rfl
  | @cons g w x mid y hs _ ih =>
    intro ht
    have hg := ht g (by simp)
    subst g
    exact (ascent_strict hs).le.trans
      (ih (fun j hj => ht j (List.mem_cons_of_mem _ hj)))

theorem two_path_mono {w : List Gap} {x y : ℤ}
    (h : NativePath w x y) (ht : ∀ g ∈ w, g = Gap.two) : y ≤ x := by
  revert ht
  induction h with
  | nil => intro _; exact le_rfl
  | @cons g w x mid y hs _ ih =>
    intro ht
    have hg := ht g (by simp)
    subst g
    exact (ih (fun j hj => ht j (List.mem_cons_of_mem _ hj))).trans
      (descent_strict hs).le

theorem one_path_strict {w : List Gap} {x y : ℤ}
    (h : NativePath w x y) (hw : w ≠ [])
    (ht : ∀ g ∈ w, g = Gap.one) : x < y := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons g v =>
    cases h with
    | cons hs tail =>
      have hg := ht g (by simp)
      subst g
      exact lt_of_lt_of_le (ascent_strict hs)
        (one_path_mono tail (fun j hj => ht j (List.mem_cons_of_mem _ hj)))

theorem two_path_strict {w : List Gap} {x y : ℤ}
    (h : NativePath w x y) (hw : w ≠ [])
    (ht : ∀ g ∈ w, g = Gap.two) : y < x := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons g v =>
    cases h with
    | cons hs tail =>
      have hg := ht g (by simp)
      subst g
      exact lt_of_le_of_lt
        (two_path_mono tail (fun j hj => ht j (List.mem_cons_of_mem _ hj)))
        (descent_strict hs)

theorem cycle_has_both {w : List Gap} (h : NativeCycle w) :
    Gap.one ∈ w ∧ Gap.two ∈ w := by
  obtain ⟨hne, x, hx⟩ := h
  constructor
  · by_contra hn
    have honly : ∀ g ∈ w, g = Gap.two := by
      intro g hg
      cases g with
      | one => exact (hn hg).elim
      | two => rfl
    exact (lt_irrefl x) (two_path_strict hx hne honly)
  · by_contra hn
    have honly : ∀ g ∈ w, g = Gap.one := by
      intro g hg
      cases g with
      | one => rfl
      | two => exact (hn hg).elim
    exact (lt_irrefl x) (one_path_strict hx hne honly)

theorem clock_inequality (w : List Gap) :
    11 * oddClock w ≤ 7 * binaryClock w := by
  induction w with
  | nil => simp [oddClock, binaryClock]
  | cons g w ih =>
    cases g <;> simp only [oddClock, binaryClock, oddLength, binaryLength] <;> omega

theorem native_cycle_positive_closing {w : List Gap} (h : NativeCycle w) :
    0 < closingDivisor w := by
  obtain ⟨hw, q, hq⟩ := h
  exact closing_pos_of_fix hw (hq.source hw).1 (trajectory_affine hq.toTrajectory)

end FrozenGap.StrictRunCount


namespace FrozenGap

/-- Exact prime-power divisibility, expressed without a convention at zero. -/
def ExactPower (p : ℤ) (n : ℕ) (x : ℤ) : Prop :=
  p ^ n ∣ x ∧ ¬ p ^ (n + 1) ∣ x

/-- Cleared relation between a native extremum and the integer Z chart. -/
def IntegerCenter (x z : ℤ) : Prop := 55296 * z = valleyNumerator x

def AscentLimb (a : ℕ) (x y u : ℤ) : Prop :=
  x = 2 ^ (11 * a) * u ∧ y = 3 ^ (7 * a) * u

def DescentLimb (c : ℕ) (y z v : ℤ) : Prop :=
  y - 35 = 2 ^ (16 * c) * v ∧ z - 35 = 3 ^ (10 * c) * v

end FrozenGap


namespace FrozenGap

private theorem pair_coprime : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by norm_num⟩

private theorem scaleLimb {B A x y : ℤ} (hB : B ≠ 0)
    (hc : IsCoprime B A) (h : B * y = A * x) :
    ∃ u : ℤ, x = B * u ∧ y = A * u := by
  obtain ⟨u,hu⟩ := hc.dvd_of_dvd_mul_left (show B ∣ A * x from ⟨y,h.symm⟩)
  refine ⟨u,hu,mul_left_cancel₀ hB ?_⟩
  calc
    B * y = A * x := h
    _ = B * (A * u) := by rw [hu]; ring

private theorem exactPower_mul {p u : ℤ} (hp : p ≠ 0) (n : ℕ) (hu : ¬ p ∣ u) :
    ExactPower p n (p ^ n * u) := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  intro h
  rw [pow_succ] at h
  exact hu (Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ hp) h)

theorem normalizedLimbChain {a c b : ℕ} {x y z w : ℤ}
    (hc : 0 < c) (hb : 0 < b) (hx : 0 < x) (hy : 35 < y)
    (h3x : ¬ (3 : ℤ) ∣ x) (h3y : ¬ (3 : ℤ) ∣ y - 35)
    (haeq : (2 : ℤ) ^ (11 * a) * y = (3 : ℤ) ^ (7 * a) * x)
    (hceq : (2 : ℤ) ^ (16 * c) * (z - 35) = (3 : ℤ) ^ (10 * c) * (y - 35))
    (hbeq : (2 : ℤ) ^ (11 * b) * w = (3 : ℤ) ^ (7 * b) * z) :
    ∃ u v : ℤ, AscentLimb a x y u ∧ DescentLimb c y z v ∧
      0 < u ∧ 0 < v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
      ¬ (3 : ℤ) ∣ u ∧ ¬ (3 : ℤ) ∣ v ∧
      ExactPower 2 (11 * a) x ∧ ExactPower 3 (7 * a) y ∧
      ExactPower 2 (16 * c) (y - 35) ∧ ExactPower 3 (10 * c) (z - 35) := by
  have hp (n : ℕ) : 0 < (2 : ℤ)^n := pow_pos (by decide) _
  have cop (k l : ℕ) : IsCoprime ((2 : ℤ)^k) ((3 : ℤ)^l) :=
    coprime_power_right (coprime_power_left pair_coprime k) l
  obtain ⟨u,hxu,hyu⟩ := scaleLimb (hp _).ne' (cop _ _) haeq
  obtain ⟨v,hyv,hzv⟩ := scaleLimb (hp _).ne' (cop _ _) hceq
  obtain ⟨t,hzt,_⟩ := scaleLimb (hp _).ne' (cop _ _) hbeq
  have hy2 : (2 : ℤ) ∣ y - 35 := by
    rw [hyv]
    exact dvd_mul_of_dvd_left (base_divides_power 2 (by omega : 0 < 16*c)) v
  have hz2 : (2 : ℤ) ∣ z := by
    rw [hzt]
    exact dvd_mul_of_dvd_left (base_divides_power 2 (by omega : 0 < 11*b)) t
  have yodd : y % 2 = 1 := by
    obtain ⟨k,hk⟩ := hy2
    omega
  have zodd : (z - 35) % 2 = 1 := by
    obtain ⟨k,hk⟩ := hz2
    omega
  have op (n : ℕ) : (3 : ℤ)^n % 2 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Int.mul_emod]; norm_num [ih]
  have huo := odd_quotient_of_odd_product (op _) yodd hyu
  have hvo := odd_quotient_of_odd_product (op _) zodd hzv
  have hu2 : ¬ (2 : ℤ) ∣ u := by
    rintro ⟨k,hk⟩
    omega
  have hv2 : ¬ (2 : ℤ) ∣ v := by
    rintro ⟨k,hk⟩
    omega
  have hu3 : ¬ (3 : ℤ) ∣ u := by
    intro h
    apply h3x
    rw [hxu]
    exact dvd_mul_of_dvd_right h _
  have hv3 : ¬ (3 : ℤ) ∣ v := by
    intro h
    apply h3y
    rw [hyv]
    exact dvd_mul_of_dvd_right h _
  have hup : 0 < u := by
    rw [hxu] at hx
    exact pos_of_mul_pos_right hx (hp _).le
  have hvp : 0 < v := by
    have hh : 0 < y - 35 := sub_pos.mpr hy
    rw [hyv] at hh
    exact pos_of_mul_pos_right hh (hp _).le
  exact ⟨u,v,⟨hxu,hyu⟩,⟨hyv,hzv⟩,hup,hvp,huo,hvo,hu3,hv3,
    hxu.symm ▸ (exactPower_mul (by decide : (2 : ℤ) ≠ 0) _ hu2),
    hyu.symm ▸ (exactPower_mul (by decide : (3 : ℤ) ≠ 0) _ hu3),
    hyv.symm ▸ (exactPower_mul (by decide : (2 : ℤ) ≠ 0) _ hv2),
    hzv.symm ▸ (exactPower_mul (by decide : (3 : ℤ) ≠ 0) _ hv3)⟩

/-- Every positive-length constant-gap arm has a final literal gap. -/
theorem Trajectory.replicate_last {g : Gap} {n : ℕ} {x y : ℤ}
    (h : Trajectory (List.replicate n g) x y) (hn : 0 < n) :
    ∃ t, GapStep g t y := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons hfirst hrest =>
      cases n with
      | zero =>
        cases hrest
        exact ⟨x,hfirst⟩
      | succ n => exact ih hrest (Nat.zero_lt_succ n)

theorem valley_center_scale {a : ℕ} {x y : ℤ} (h : Trajectory (List.replicate a .one) x y) :
    (2 : ℤ) ^ (11 * a) * valleyNumerator y =
      (3 : ℤ) ^ (7 * a) * valleyNumerator x := by
  let w := List.replicate a Gap.one
  let f := wordAffine nativeAffine w
  have hf : f.denominator * y = f.scale * x + f.shift := trajectory_affine h
  have hcon := (valley_word_conjugates w).2.2
  change 901693 * f.shift + 1226043 * (f.denominator - f.scale) =
    1935360 * (wordAffine valleyAffine w).shift at hcon
  have hz : (wordAffine valleyAffine w).shift = 0 := by
    change (wordAffine valleyAffine (List.replicate a .one)).shift = 0
    rw [← List.append_nil (List.replicate a Gap.one)]
    rw [valley_translation_prefix]
    simp [valleyRemainder,wordAffine]
  rw [hz, mul_zero] at hcon
  have hd : f.denominator = (2 : ℤ) ^ (11 * a) := by
    change (wordAffine nativeAffine (List.replicate a .one)).denominator = _
    rw [word_denominator nativeAffine (by intro d; cases d <;> norm_num [nativeAffine,den,binaryLength]),
      binaryClock_run_replicate]
    rfl
  have hs : f.scale = (3 : ℤ) ^ (7 * a) := by
    change (wordAffine nativeAffine (List.replicate a .one)).scale = _
    rw [word_scale nativeAffine (by intro d; cases d <;> norm_num [nativeAffine,num,oddLength]),
      oddClock_run_replicate]
    rfl
  rw [← hd, ← hs]
  unfold valleyNumerator
  linear_combination 901693 * hf + hcon

theorem peak_center_scale {c : ℕ} {x y : ℤ} (h : Trajectory (List.replicate c .two) x y) :
    (2 : ℤ) ^ (16 * c) * peakNumerator y =
      (3 : ℤ) ^ (10 * c) * peakNumerator x := by
  let w := List.replicate c Gap.two
  let f := wordAffine nativeAffine w
  have hf : f.denominator * y = f.scale * x + f.shift := trajectory_affine h
  have hcon := (peak_word_conjugates w).2.2
  change 901693 * f.shift + (-709317) * (f.denominator - f.scale) =
    1935360 * (wordAffine peakAffine w).shift at hcon
  have hz : (wordAffine peakAffine w).shift = 0 := by
    change (wordAffine peakAffine (List.replicate c .two)).shift = 0
    rw [← List.append_nil (List.replicate c Gap.two)]
    rw [peak_translation_prefix]
    simp [peakRemainder,wordAffine]
  rw [hz, mul_zero] at hcon
  have hd : f.denominator = (2 : ℤ) ^ (16 * c) := by
    change (wordAffine nativeAffine (List.replicate c .two)).denominator = _
    rw [word_denominator nativeAffine (by intro d; cases d <;> norm_num [nativeAffine,den,binaryLength]),
      binaryClock_run_replicate]
    rfl
  have hs : f.scale = (3 : ℤ) ^ (10 * c) := by
    change (wordAffine nativeAffine (List.replicate c .two)).scale = _
    rw [word_scale nativeAffine (by intro d; cases d <;> norm_num [nativeAffine,num,oddLength]),
      oddClock_run_replicate]
    rfl
  rw [← hd, ← hs]
  unfold peakNumerator
  linear_combination 901693 * hf + hcon


private theorem pow_dvd_pow_le {x : ℤ} {j k : ℕ} (h : j ≤ k) : x ^ j ∣ x ^ k := by
  refine ⟨x ^ (k-j), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le h]

private theorem chartOfResidue {Y c : ℤ}
    (hd : (2 : ℤ)^11 ∣ Y) (hc : c % 3 ≠ 0)
    (hr : ∃ t : ℤ, Y = 81 * t + 27 * c) :
    ∃ z : ℤ, 55296 * z = Y ∧ ¬ (3 : ℤ) ∣ z := by
  obtain ⟨t, ht⟩ := hr
  have h27 : (27 : ℤ) ∣ Y := ⟨3*t+c, by linear_combination ht⟩
  have hcop : IsCoprime ((2 : ℤ)^11) 27 := ⟨20,-1517,by norm_num⟩
  obtain ⟨z,hz⟩ := hcop.mul_dvd hd h27
  have hz' : 55296*z = Y := by
    rw [show (55296 : ℤ) = 2^11*27 by norm_num]
    exact hz.symm
  refine ⟨z,hz',?_⟩
  rintro ⟨k,hk⟩
  have he : 27*c = 27*(3*(2048*k-t)) := by
    linear_combination -hz' - ht + 55296 * hk
  have hrel := mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by decide) he
  omega

theorem valley_integerCenter {c a : ℕ} {p x y : ℤ} (hc : 0 < c) (ha : 0 < a)
    (hi : Trajectory (List.replicate c .two) p x)
    (ho : Trajectory (List.replicate a .one) x y) :
    ∃ z : ℤ, IntegerCenter x z ∧ ¬ (3 : ℤ) ∣ z := by
  obtain ⟨_, hstep⟩ := hi.replicate_last hc
  have hm := two_endpoint_ternary hstep
  have hx : x = 2187*(x/2187) + 729 := by omega
  have hr : ∃ t : ℤ, valleyNumerator x = 81*t+27*1 := by
    refine ⟨24345711*(x/2187)+8130373, ?_⟩
    unfold valleyNumerator
    linear_combination 901693 * hx
  have cop : IsCoprime ((2 : ℤ)^(11*a)) ((3 : ℤ)^(7*a)) :=
    coprime_power_right (coprime_power_left pair_coprime _) _
  obtain ⟨r, hr' ,_⟩ := scaleLimb (pow_ne_zero _ (by decide)) cop (valley_center_scale ho)
  have hd := dvd_trans (pow_dvd_pow_le (x := (2 : ℤ)) (by omega : 11 ≤ 11*a))
    (show (2 : ℤ)^(11*a) ∣ valleyNumerator x from ⟨r,hr'⟩)
  exact chartOfResidue hd (by decide) hr

theorem peak_integerCenter {a c : ℕ} {p x y : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hi : Trajectory (List.replicate a .one) p x)
    (ho : Trajectory (List.replicate c .two) x y) :
    ∃ z : ℤ, IntegerCenter x z ∧ ¬ (3 : ℤ) ∣ z - 35 := by
  obtain ⟨_, hstep⟩ := hi.replicate_last ha
  have hm := one_endpoint_ternary hstep
  have hx : x = 81*(x/81) + 54 := by omega
  have hr : ∃ t : ℤ, peakNumerator x = 81*t+27*2 := by
    refine ⟨901693*(x/81)+592371, ?_⟩
    unfold peakNumerator
    linear_combination 901693 * hx
  have cop : IsCoprime ((2 : ℤ)^(16*c)) ((3 : ℤ)^(10*c)) :=
    coprime_power_right (coprime_power_left pair_coprime _) _
  obtain ⟨r, hr',_⟩ := scaleLimb (pow_ne_zero _ (by decide)) cop (peak_center_scale ho)
  have hd := dvd_trans (pow_dvd_pow_le (x := (2 : ℤ)) (by omega : 11 ≤ 16*c))
    (show (2 : ℤ)^(16*c) ∣ peakNumerator x from ⟨r,hr'⟩)
  obtain ⟨v,hv,hv3⟩ := chartOfResidue hd (by decide) hr
  refine ⟨v+35,?_,?_⟩
  · unfold IntegerCenter valleyNumerator
    unfold peakNumerator at hv
    linear_combination hv
  · simpa only [add_sub_cancel_right] using hv3

private theorem chartScale {B A X Y x y : ℤ}
    (hx : 55296*x = X) (hy : 55296*y = Y)
    (h : B*Y = A*X) : B*y = A*x := by
  apply mul_left_cancel₀ (show (55296 : ℤ) ≠ 0 by decide)
  linear_combination B*hy-A*hx+h

private theorem centered_sub_of_center {x z : ℤ} (h : IntegerCenter x z) :
    55296*(z-35) = peakNumerator x := by
  unfold IntegerCenter valleyNumerator at h
  unfold peakNumerator
  linear_combination h

/-- Adjacent literal runs yield compatible positive limbs and exact valuations
in one integer chart. The preceding and following runs identify the cuts. -/
theorem nativeLimbChain {d a c b e : ℕ} {p l h n k q : ℤ}
    (hd : 0 < d) (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (he : 0 < e)
    (hl : 0 < l) (hh : 0 < h)
    (h₀ : Trajectory (List.replicate d .two) p l)
    (h₁ : Trajectory (List.replicate a .one) l h)
    (h₂ : Trajectory (List.replicate c .two) h n)
    (h₃ : Trajectory (List.replicate b .one) n k)
    (h₄ : Trajectory (List.replicate e .two) k q) :
    ∃ x y z u v : ℤ, IntegerCenter l x ∧ IntegerCenter h y ∧ IntegerCenter n z ∧
      AscentLimb a x y u ∧ DescentLimb c y z v ∧
      0 < u ∧ 0 < v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
      ¬ (3 : ℤ) ∣ u ∧ ¬ (3 : ℤ) ∣ v ∧
      ExactPower 2 (11*a) x ∧ ExactPower 3 (7*a) y ∧
      ExactPower 2 (16*c) (y-35) ∧ ExactPower 3 (10*c) (z-35) := by
  obtain ⟨x,hx,hx3⟩ := valley_integerCenter hd ha h₀ h₁
  obtain ⟨y,hy,hy3⟩ := peak_integerCenter ha hc h₁ h₂
  obtain ⟨z,hz,_⟩ := valley_integerCenter hc hb h₂ h₃
  obtain ⟨w,hw,_⟩ := peak_integerCenter hb he h₃ h₄
  have hpq := centered_sub_of_center hy
  have hx0 : 0 < x := by
    unfold IntegerCenter valleyNumerator at hx
    omega
  have hy0 : 35 < y := by
    unfold peakNumerator at hpq
    omega
  obtain ⟨u,v,hA,hB,hup,hvp,hu2,hv2,hu3,hv3,h₂x,h₃y,h₂y,h₃z⟩ :=
    normalizedLimbChain hc hb hx0 hy0 hx3 hy3
      (chartScale hx hy (valley_center_scale h₁))
      (chartScale hpq (centered_sub_of_center hz) (peak_center_scale h₂))
      (chartScale hz hw (valley_center_scale h₃))
  exact ⟨x,y,z,u,v,hx,hy,hz,hA,hB,hup,hvp,hu2,hv2,hu3,hv3,h₂x,h₃y,h₂y,h₃z⟩

end FrozenGap


namespace FrozenGap

/-- Native section and the cleared chart fix the center and section factors. -/
theorem native_center_divisibilities {x z : ℤ}
    (hx : NativeSection x) (hz : IntegerCenter x z) :
    (6487 : ℤ) ∣ z ∧ (139 : ℤ) ∣ z - 35 ∧
      (5 : ℤ) ∣ z ∧ (5 : ℤ) ∣ z - 35 := by
  change 55296 * z = 901693 * x + 1226043 at hz
  have hA : 55296 * z = 6487 * (139*x+189) := by linear_combination hz
  have hD : 55296 * (z-35) = 139 * (6487*x-5103) := by linear_combination hz
  have h₁ : (6487 : ℤ) ∣ z :=
    (show IsCoprime (6487 : ℤ) 55296 from ⟨23143,-2715,by norm_num⟩).dvd_of_dvd_mul_left
      ⟨139*x+189,hA⟩
  have h₂ : (139 : ℤ) ∣ z-35 :=
    (show IsCoprime (139 : ℤ) 55296 from ⟨48931,-123,by norm_num⟩).dvd_of_dvd_mul_left
      ⟨6487*x-5103,hD⟩
  have hm := hx.2.2
  have h5 : (5 : ℤ) ∣ 139*x+189 := by
    have hxdiv : x = 5 * (x / 5) + 4 := by
      rw [← hm, Int.mul_ediv_add_emod]
    refine ⟨139 * (x / 5) + 149, ?_⟩
    linear_combination 139 * hxdiv
  have h₃ : (5 : ℤ) ∣ z := by
    apply (show IsCoprime (5 : ℤ) 55296 from ⟨44237,-4,by norm_num⟩).dvd_of_dvd_mul_left
    rw [hA]
    exact dvd_mul_of_dvd_right h5 _
  exact ⟨h₁,h₂,h₃,dvd_sub h₃ ⟨7,by norm_num⟩⟩

/-- Native ascending limb contains both section and ascending-center factors. -/
theorem native_ascent_limb_dvd {a : ℕ} {x z y u : ℤ}
    (hx : NativeSection x) (hz : IntegerCenter x z) (h : AscentLimb a z y u) :
    (32435 : ℤ) ∣ u := by
  obtain ⟨h₁,_,h₅,_⟩ := native_center_divisibilities hx hz
  have hd : (32435 : ℤ) ∣ z :=
    (show IsCoprime (6487 : ℤ) 5 from ⟨3,-3892,by norm_num⟩).mul_dvd h₁ h₅
  have hcop : IsCoprime (32435 : ℤ) 2 := ⟨1,-16217,by norm_num⟩
  rw [h.1] at hd
  exact (coprime_power_right hcop _).dvd_of_dvd_mul_left hd

/-- Native descending limb contains both section and descending-center factors. -/
theorem native_descent_limb_dvd {c : ℕ} {x y z v : ℤ}
    (hx : NativeSection x) (hy : IntegerCenter x y) (h : DescentLimb c y z v) :
    (695 : ℤ) ∣ v := by
  obtain ⟨_,h₁,_,h₅⟩ := native_center_divisibilities hx hy
  have hd : (695 : ℤ) ∣ y-35 :=
    (show IsCoprime (139 : ℤ) 5 from ⟨4,-111,by norm_num⟩).mul_dvd h₁ h₅
  have hcop : IsCoprime (695 : ℤ) 2 := ⟨1,-347,by norm_num⟩
  rw [h.1] at hd
  exact (coprime_power_right hcop _).dvd_of_dvd_mul_left hd

private theorem limb_power_dvd (p : ℤ) {k n : ℕ} (h : k ≤ n) : p^k ∣ p^n := by
  refine ⟨p^(n-k), ?_⟩
  rw [← pow_add, show k+(n-k)=n by omega]

private theorem three_descending_mod_eight (c : ℕ) : ((3 : ℤ)^(10*c)) % 8 = 1 := by
  rw [pow_mul]
  induction c with
  | zero => norm_num
  | succ c ih =>
    rw [pow_succ, Int.mul_emod, ih]
    norm_num

/-- The four necessary adjacent-join congruences in the phase sieve.
The hypotheses use a single literal limb at each shared junction. -/
theorem native_limb_adjacent_congruences {a b c d : ℕ} {u v vprev unext : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hleft : (2 : ℤ)^(11*a)*u - 35 = (3 : ℤ)^(10*d)*vprev)
    (hmid : (3 : ℤ)^(7*a)*u - 35 = (2 : ℤ)^(16*c)*v)
    (hright : (2 : ℤ)^(11*b)*unext - 35 = (3 : ℤ)^(10*c)*v) :
    ((3 : ℤ)^(7*a)*u) % 8 = 35 % 8 ∧
      ((2 : ℤ)^(11*a)*u) % 9 = 35 % 9 ∧
      v % 8 = (-35 : ℤ) % 8 ∧
      ((2 : ℤ)^(16*c)*v) % 9 = (-35 : ℤ) % 9 := by
  have h8mid : (8 : ℤ) ∣ (3 : ℤ)^(7*a)*u - 35 := by
    rw [hmid]
    exact dvd_mul_of_dvd_left (limb_power_dvd 2 (by omega : 3 ≤ 16*c)) _
  have h9left : (9 : ℤ) ∣ (2 : ℤ)^(11*a)*u - 35 := by
    rw [hleft]
    exact dvd_mul_of_dvd_left (limb_power_dvd 3 (by omega : 2 ≤ 10*d)) _
  have h8right : (8 : ℤ) ∣ (3 : ℤ)^(10*c)*v + 35 := by
    have hh : (3 : ℤ)^(10*c)*v+35 = (2 : ℤ)^(11*b)*unext := by
      linear_combination -hright
    rw [hh]
    exact dvd_mul_of_dvd_left (limb_power_dvd 2 (by omega : 3 ≤ 11*b)) _
  have h9mid : (9 : ℤ) ∣ (2 : ℤ)^(16*c)*v + 35 := by
    have hh : (2 : ℤ)^(16*c)*v+35 = (3 : ℤ)^(7*a)*u := by
      linear_combination -hmid
    rw [hh]
    exact dvd_mul_of_dvd_left (limb_power_dvd 3 (by omega : 2 ≤ 7*a)) _
  obtain ⟨r,hr⟩ := h8mid
  obtain ⟨s,hs⟩ := h9left
  obtain ⟨t,ht⟩ := h9mid
  have he : ((3 : ℤ)^(10*c)*v+35)%8=0 := by
    obtain ⟨j,hj⟩ := h8right
    omega
  rw [Int.add_emod, Int.mul_emod, three_descending_mod_eight, one_mul] at he
  exact ⟨by omega,by omega,by omega,by omega⟩

end FrozenGap


namespace FrozenGap.StrictRunCount

structure LimbData {r : ℕ} (b : Runs r) (z : CycleCuts b) where
  u : Fin r → ℤ
  v : Fin r → ℤ
  valley_eq : ∀ i, centeredCoordinate (z.valley i : ℚ) =
    (2 : ℚ)^(11 * b.a i) * (u i : ℚ)
  peak_eq : ∀ i, centeredCoordinate (z.peak i : ℚ) - 35 =
    (2 : ℚ)^(16 * b.c i) * (v i : ℚ)
  u_lower : ∀ i, 32435 ≤ u i
  v_lower : ∀ i, 695 ≤ v i

/-- The predecessor at a cyclic run cut, including the wrap at zero. -/
def prev {r : ℕ} (i : Fin r) : Fin r :=
  if i.val = 0 then ⟨r - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

theorem next_prev {r : ℕ} (hr : 0 < r) (i : Fin r) : next (prev i) = i := by
  have hlt := i.isLt
  apply Fin.ext
  change ((prev i).val + 1) % r = i.val
  by_cases h : i.val = 0
  · have hp : (prev i).val = r - 1 := by simp [prev, h]
    have hw : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.succ_le_of_lt hr)
    rw [hp, hw, Nat.mod_self, h]
  · have hp : (prev i).val = i.val - 1 := by simp [prev, h]
    rw [hp, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hlt]

theorem rational_center_of_integerCenter {x y : ℤ} (h : IntegerCenter x y) :
    centeredCoordinate (x : ℚ) = (y : ℚ) := by
  unfold IntegerCenter valleyNumerator at h
  unfold centeredCoordinate
  apply (div_eq_iff (by norm_num : (55296 : ℚ) ≠ 0)).2
  have hq : (55296 : ℚ) * (y : ℚ) = 901693 * (x : ℚ) + 1226043 := by
    exact_mod_cast h
  simpa only [mul_comm] using hq.symm

theorem integerCenter_of_rational_center {x y : ℤ}
    (h : centeredCoordinate (x : ℚ) = (y : ℚ)) :
    IntegerCenter x y := by
  unfold centeredCoordinate at h
  have hq := (div_eq_iff (by norm_num : (55296 : ℚ) ≠ 0)).1 h
  have eq : (55296 : ℚ) * (y : ℚ) = 901693 * (x : ℚ) + 1226043 := by
    simpa only [mul_comm] using hq.symm
  unfold IntegerCenter valleyNumerator
  exact_mod_cast eq

theorem positive_dvd_floor {a v : ℤ} (ha : 0 < a) (hv : 0 < v)
    (hd : a ∣ v) : a ≤ v := by
  obtain ⟨k, hk⟩ := hd
  have hprod : 0 < a * k := by rw [← hk]; exact hv
  have hkpos : 0 < k := pos_of_mul_pos_right hprod ha.le
  calc
    a = a * 1 := (mul_one a).symm
    _ ≤ a * k := mul_le_mul_of_nonneg_left (by omega) ha.le
    _ = v := hk.symm

theorem native_replicate_nonempty (g : Gap) {n : ℕ} (hn : 0 < n) :
    List.replicate n g ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_replicate, List.length_nil] at hlen
  omega

theorem native_limb_pair {r : ℕ} (hr : 0 < r) (b : Runs r) (z : CycleCuts b) (i : Fin r) :
    ∃ u v : ℤ,
    centeredCoordinate (z.valley i : ℚ) = (2 : ℚ)^(11 * b.a i) * (u : ℚ) ∧
    centeredCoordinate (z.peak i : ℚ) - 35 = (2 : ℚ)^(16 * b.c i) * (v : ℚ) ∧
    32435 ≤ u ∧ 695 ≤ v := by
  have hBefore := (z.down (prev i)).toTrajectory
  rw [next_prev hr i] at hBefore
  have hV : NativeSection (z.valley i) :=
    (z.up i).source (native_replicate_nonempty Gap.one (b.a_pos i))
  have hP : NativeSection (z.peak i) :=
    (z.down i).source (native_replicate_nonempty Gap.two (b.c_pos i))
  obtain ⟨X, Y, _, u, v, hX, hY, _, hU, hD, hu, hv, _⟩ :=
    FrozenGap.nativeLimbChain (b.c_pos (prev i)) (b.a_pos i) (b.c_pos i)
      (b.a_pos (next i)) (b.c_pos (next i)) hV.1 hP.1 hBefore
      (z.up i).toTrajectory (z.down i).toTrajectory
      (z.up (next i)).toTrajectory (z.down (next i)).toTrajectory
  refine ⟨u, v, ?_, ?_, positive_dvd_floor (by norm_num) hu
    (native_ascent_limb_dvd hV hX hU), positive_dvd_floor (by norm_num) hv
    (native_descent_limb_dvd hP hY hD)⟩
  · rw [rational_center_of_integerCenter hX]
    exact_mod_cast hU.1
  · rw [rational_center_of_integerCenter hY]
    exact_mod_cast hD.1

theorem native_limbs {r : ℕ} (hr : 0 < r) (b : Runs r) (z : CycleCuts b) :
    Nonempty (LimbData b z) := by
  choose u v hU hV hlowU hlowV using fun i => native_limb_pair hr b z i
  exact ⟨⟨u, v, hU, hV, hlowU, hlowV⟩⟩

theorem LimbData.valley_int {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    IntegerCenter (z.valley i) ((2 : ℤ)^(11 * b.a i) * l.u i) := by
  apply integerCenter_of_rational_center
  exact_mod_cast l.valley_eq i

theorem LimbData.peak_int {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    IntegerCenter (z.peak i) ((2 : ℤ)^(16 * b.c i) * l.v i + 35) := by
  apply integerCenter_of_rational_center
  have h := (sub_eq_iff_eq_add).1 (l.peak_eq i)
  exact_mod_cast h

/-- Difference of the positive ascent/descending limbs at each adjacent cut. -/
theorem limb_joins {r : ℕ} {b : Runs r} {z : CycleCuts b}
    (l : LimbData b z) (i : Fin r) :
    (3 : ℤ)^(7 * b.a i) * l.u i - (2 : ℤ)^(16 * b.c i) * l.v i = 35 ∧
    (2 : ℤ)^(11 * b.a (next i)) * l.u (next i) -
      (3 : ℤ)^(10 * b.c i) * l.v i = 35 := by
  have hV := l.valley_int i
  have hP := l.peak_int i
  have hN := l.valley_int (next i)
  unfold IntegerCenter at hV hP hN
  have hA := FrozenGap.valley_center_scale (z.up i).toTrajectory
  rw [← hV, ← hP] at hA
  have hdesc := FrozenGap.peak_center_scale (z.down i).toTrajectory
  have hc (x : ℤ) : peakNumerator x = valleyNumerator x - 1935360 := by
    unfold peakNumerator valleyNumerator
    ring
  rw [hc, hc, ← hP, ← hN] at hdesc
  have mne : (55296 : ℤ) ≠ 0 := by norm_num
  have h2 (n : ℕ) : (2 : ℤ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · have h' :
        (55296 : ℤ) * (2 : ℤ)^(11 * b.a i) *
          ((3 : ℤ)^(7 * b.a i) * l.u i -
            (2 : ℤ)^(16 * b.c i) * l.v i) =
        (55296 : ℤ) * (2 : ℤ)^(11 * b.a i) * 35 := by
      linear_combination -hA
    exact mul_left_cancel₀ (mul_ne_zero mne (h2 _)) h'
  · have h' :
        (55296 : ℤ) * (2 : ℤ)^(16 * b.c i) *
          ((2 : ℤ)^(11 * b.a (next i)) * l.u (next i) -
            (3 : ℤ)^(10 * b.c i) * l.v i) =
        (55296 : ℤ) * (2 : ℤ)^(16 * b.c i) * 35 := by
      linear_combination hdesc
    exact mul_left_cancel₀ (mul_ne_zero mne (h2 _)) h'

/-- Cleared normalized numerator at a valley, with the first homogeneous
run explicitly removed. No division in the integer conclusion. -/
theorem valley_limb_numerator_id {a : ℕ} {rest : List Gap} {x u : ℤ}
    (h : Trajectory (List.replicate a Gap.one ++ rest) x x)
    (hcenter : IntegerCenter x ((2 : ℤ)^(11*a) * u)) :
    closingDivisor (List.replicate a Gap.one ++ rest) * u =
      35 * valleyRemainder rest := by
  have h' := centered_fixed_equation
    (valley_word_conjugates (List.replicate a Gap.one ++ rest)) (trajectory_affine h)
  change 55296 * ((2 : ℤ)^(11*a) * u) = 901693*x + 1226043 at hcenter
  rw [← hcenter, valley_translation_prefix,
    show (2048 : ℤ)^a = (2 : ℤ)^(11*a) by rw [pow_mul]; norm_num] at h'
  have hmul :
      ((55296 : ℤ) * (2 : ℤ)^(11*a)) *
        (closingDivisor (List.replicate a Gap.one ++ rest) * u) =
      ((55296 : ℤ) * (2 : ℤ)^(11*a)) * (35 * valleyRemainder rest) := by
    linear_combination h'
  exact mul_left_cancel₀
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hmul

/-- Matching normalized numerator at the peak in the Z−35 chart. -/
theorem peak_limb_numerator_id {c : ℕ} {rest : List Gap} {x v : ℤ}
    (h : Trajectory (List.replicate c Gap.two ++ rest) x x)
    (hcenter : IntegerCenter x ((2 : ℤ)^(16*c) * v + 35)) :
    closingDivisor (List.replicate c Gap.two ++ rest) * v =
      35 * peakRemainder rest := by
  have h' := centered_fixed_equation
    (peak_word_conjugates (List.replicate c Gap.two ++ rest)) (trajectory_affine h)
  change 55296 * ((2 : ℤ)^(16*c) * v + 35) = 901693*x + 1226043 at hcenter
  have he : (901693 : ℤ)*x + (-709317) = 55296 * ((2 : ℤ)^(16*c) * v) := by
    linear_combination -hcenter
  rw [he, peak_translation_prefix,
    show (65536 : ℤ)^c = (2 : ℤ)^(16*c) by rw [pow_mul]; norm_num] at h'
  have hmul :
      ((55296 : ℤ) * (2 : ℤ)^(16*c)) *
        (closingDivisor (List.replicate c Gap.two ++ rest) * v) =
      ((55296 : ℤ) * (2 : ℤ)^(16*c)) * (35 * peakRemainder rest) := by
    linear_combination h'
  exact mul_left_cancel₀
    (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hmul

end FrozenGap.StrictRunCount


#print axioms FrozenGap.StrictRunCount.next_prev
#print axioms FrozenGap.StrictRunCount.rational_center_of_integerCenter
#print axioms FrozenGap.StrictRunCount.integerCenter_of_rational_center
#print axioms FrozenGap.StrictRunCount.positive_dvd_floor
#print axioms FrozenGap.StrictRunCount.native_replicate_nonempty
#print axioms FrozenGap.StrictRunCount.native_limb_pair
#print axioms FrozenGap.StrictRunCount.native_limbs
#print axioms FrozenGap.StrictRunCount.LimbData.valley_int
#print axioms FrozenGap.StrictRunCount.LimbData.peak_int
#print axioms FrozenGap.StrictRunCount.limb_joins
#print axioms FrozenGap.StrictRunCount.valley_limb_numerator_id
#print axioms FrozenGap.StrictRunCount.peak_limb_numerator_id

#print axioms FrozenGap.StrictRunCount.NativePath.split
#print axioms FrozenGap.StrictRunCount.rotate_native_cycle
#print axioms FrozenGap.StrictRunCount.cycle_has_both
#print axioms FrozenGap.StrictRunCount.clock_inequality
#print axioms FrozenGap.StrictRunCount.native_cycle_positive_closing
#print axioms FrozenGap.native_center_divisibilities

end CollatzR49PhaseOneCompilerProbeR2


