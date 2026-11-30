-- Prove2me | Definitions.hex_8c.hex_48.Def_ALMC_010
-- name    : ALMC_010
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:40:37.210858+00:00
-- url     : https://prove2.me/theorems/8c484b70-c531-5778-a419-7ba6f7a46004
-- title:
--   Almost-linear modular composition library, part 010
-- statement:
--   Part `ALMC_010` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.PrimePowerPadding`, `Solutions.DF.IntegerBezout`, `Solutions.DF.Recurrence`, `Solutions.DF.Precision`, `Solutions.DF.Polynomial.MonicDivisionBounds`, `Solutions.DF.Polynomial.NewtonCost`, `Solutions.DF.PrecisionTree`, `Solutions.DF.PrecisionCost`, `Solutions.DF.LinearProgram`, `Solutions.DF.LinearCompile`, `Solutions.DF.LinearStraightLine.Basic`, `Solutions.DF.LinearStraightLine.Prefix`, `Solutions.DF.LinearStraightLine.GateTranspose`, `Solutions.DF.LinearStraightLine.OutputTranspose`, `Solutions.DF.LinearStraightLine.Transpose` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace DivisionFree.Fourier
def paddedExponent (p n : ℕ) : ℕ := Nat.log p (2 * n) + 2
theorem paddedExponent_ge_two (p n : ℕ) : 2 ≤ paddedExponent p n := by
  simp [paddedExponent]
theorem paddedExponent_capacity {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    2 * n ≤ (p - 1) * p ^ (paddedExponent p n - 1) := by
  have hp' : 1 < p := by omega
  have hn' : 2 * n ≠ 0 := by omega
  have hlog := Nat.lt_pow_of_log_lt hp' (Nat.lt_succ_self (Nat.log p (2 * n)))
  have hexp : paddedExponent p n - 1 = Nat.log p (2 * n) + 1 := by
    simp [paddedExponent]
  rw [hexp]
  have hfactor : 1 ≤ p - 1 := by omega
  have hmul : p ^ (Nat.log p (2 * n) + 1) ≤
      (p - 1) * p ^ (Nat.log p (2 * n) + 1) := by
    simpa [Nat.mul_comm] using
      (Nat.le_mul_of_pos_right (p ^ (Nat.log p (2 * n) + 1)) (by omega))
  exact le_trans (Nat.le_of_lt hlog) hmul
theorem paddedExponent_total_length {p n : ℕ} (_hp : 2 ≤ p) (hn : 1 ≤ n) :
    p ^ paddedExponent p n ≤ 2 * p ^ 2 * n := by
  have hn' : 2 * n ≠ 0 := by omega
  have hlog := Nat.pow_log_le_self p hn'
  calc
    p ^ paddedExponent p n = p ^ 2 * p ^ Nat.log p (2 * n) := by
      simp [paddedExponent, pow_add, Nat.add_comm]
    _ ≤ p ^ 2 * (2 * n) := Nat.mul_le_mul_left _ hlog
    _ = 2 * p ^ 2 * n := by ring
theorem paddedExponent_total_length_small {p n : ℕ}
    (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3) (hn : 1 ≤ n) :
    p ^ paddedExponent p n ≤ 18 * n := by
  have h := paddedExponent_total_length hp₂ hn
  have hpSq : p ^ 2 ≤ 9 := by nlinarith
  calc
    p ^ paddedExponent p n ≤ 2 * p ^ 2 * n := h
    _ ≤ 18 * n := by nlinarith
theorem paddedExponent_logBound {p n : ℕ} (hp : 2 ≤ p) (_hn : 1 ≤ n) :
    max 1 (paddedExponent p n - 1) ≤ Nat.log 2 (2 * n) + 1 := by
  have hlog : Nat.log p (2 * n) ≤ Nat.log 2 (2 * n) :=
    Nat.log_mono (by omega) (by omega) le_rfl
  simp only [paddedExponent]
  omega
end DivisionFree.Fourier
end
section
namespace DivisionFree
def twoThreeBezout (a b : ℕ) : ℤ × ℤ :=
  (Nat.gcdA (2 ^ a) (3 ^ b), Nat.gcdB (2 ^ a) (3 ^ b))
def twoThreeBezoutU (a b : ℕ) : ℤ := (twoThreeBezout a b).1
def twoThreeBezoutV (a b : ℕ) : ℤ := (twoThreeBezout a b).2
theorem twoThreeBezout_identity (a b : ℕ) :
    twoThreeBezoutU a b * (2 : ℤ) ^ a +
      twoThreeBezoutV a b * (3 : ℤ) ^ b = 1 := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := by
    exact Nat.Coprime.pow a b (by decide)
  have hgcd := Nat.gcd_eq_gcd_ab (2 ^ a) (3 ^ b)
  rw [hcop.gcd_eq_one] at hgcd
  simp only [Int.natCast_pow] at hgcd
  dsimp [twoThreeBezoutU, twoThreeBezoutV, twoThreeBezout]
  calc
    (Nat.gcdA (2 ^ a) (3 ^ b)) * (2 : ℤ) ^ a +
        (Nat.gcdB (2 ^ a) (3 ^ b)) * (3 : ℤ) ^ b =
      ((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) (3 ^ b) +
        ((3 ^ b : ℕ) : ℤ) * Nat.gcdB (2 ^ a) (3 ^ b) := by
      simp only [Int.natCast_pow]
      ring
    _ = 1 := hgcd.symm
def boundedTwoThreeU (a b : ℕ) : ℤ :=
  twoThreeBezoutU a b % (3 : ℤ) ^ b
def boundedTwoThreeV (a b : ℕ) : ℤ :=
  twoThreeBezoutV a b +
    (twoThreeBezoutU a b / (3 : ℤ) ^ b) * (2 : ℤ) ^ a
abbrev twoThreeBoundedU := boundedTwoThreeU
abbrev twoThreeBoundedV := boundedTwoThreeV
theorem boundedTwoThree_identity (a b : ℕ) :
    boundedTwoThreeU a b * (2 : ℤ) ^ a +
      boundedTwoThreeV a b * (3 : ℤ) ^ b = 1 := by
  let u := twoThreeBezoutU a b
  let v := twoThreeBezoutV a b
  let A : ℤ := (2 : ℤ) ^ a
  let B : ℤ := (3 : ℤ) ^ b
  have hraw : u * A + v * B = 1 := by
    simpa [u, v, A, B] using twoThreeBezout_identity a b
  have heq : u % B + B * (u / B) = u := Int.emod_add_mul_ediv u B
  change (u % B) * A + (v + (u / B) * A) * B = 1
  calc
    (u % B) * A + (v + (u / B) * A) * B =
        (u % B + B * (u / B)) * A + v * B := by ring
    _ = u * A + v * B := by rw [heq]
    _ = 1 := hraw
theorem boundedTwoThreeU_nonneg (a b : ℕ) : 0 ≤ boundedTwoThreeU a b := by
  apply Int.emod_nonneg
  positivity
theorem boundedTwoThreeU_lt (a b : ℕ) :
    boundedTwoThreeU a b < (3 : ℤ) ^ b := by
  have h := Int.emod_lt (twoThreeBezoutU a b) (by positivity : (3 : ℤ) ^ b ≠ 0)
  simpa [boundedTwoThreeU, Int.natAbs_of_nonneg (by positivity : 0 ≤ (3 : ℤ) ^ b)]
    using h
theorem boundedTwoThreeV_abs_le (a b : ℕ) :
    |boundedTwoThreeV a b| ≤ (2 : ℤ) ^ a := by
  let u := boundedTwoThreeU a b
  let v := boundedTwoThreeV a b
  let A : ℤ := (2 : ℤ) ^ a
  let B : ℤ := (3 : ℤ) ^ b
  have hu0 : 0 ≤ u := by simpa [u] using boundedTwoThreeU_nonneg a b
  have huB : u < B := by simpa [u, B] using boundedTwoThreeU_lt a b
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hiden : u * A + v * B = 1 := by
    simpa [u, v, A, B] using boundedTwoThree_identity a b
  have hlow : -A ≤ v := by
    by_contra h
    have hv : v + A ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_right hv (le_of_lt hB)
    have hdelta : 0 < B - u := by omega
    have hsum : (v + A) * B = 1 + A * (B - u) := by nlinarith [hiden]
    nlinarith [mul_pos hA hdelta]
  have hhigh : v ≤ A := by
    by_contra h
    have hv : A + 1 ≤ v := by omega
    have hmul := mul_le_mul_of_nonneg_right hv (le_of_lt hB)
    have hUA : 0 ≤ u * A := mul_nonneg hu0 (le_of_lt hA)
    have hAB : 1 ≤ A * B := by nlinarith [mul_pos hA hB]
    nlinarith [hiden]
  exact abs_le.mpr ⟨hlow, hhigh⟩
theorem boundedTwoThreeU_natAbs_lt (a b : ℕ) :
    (boundedTwoThreeU a b).natAbs < 3 ^ b := by
  have hu0 := boundedTwoThreeU_nonneg a b
  have huB := boundedTwoThreeU_lt a b
  have hcast : ((boundedTwoThreeU a b).natAbs : ℤ) < (3 : ℤ) ^ b := by
    simpa [Int.natAbs_of_nonneg hu0] using huB
  exact Int.ofNat_lt.mp hcast
theorem boundedTwoThreeU_size_le (a b : ℕ) :
    (boundedTwoThreeU a b).natAbs.size ≤ 2 * b := by
  have hthree : 3 ^ b ≤ (2 ^ 2) ^ b :=
    Nat.pow_le_pow_left (by norm_num) b
  have hpow : (2 ^ 2) ^ b = 2 ^ (2 * b) := by rw [← Nat.pow_mul]
  exact (Nat.size_le).2 <| lt_of_lt_of_le (boundedTwoThreeU_natAbs_lt a b)
    (by rw [← hpow]; exact hthree)
theorem boundedTwoThreeV_natAbs_le (a b : ℕ) :
    (boundedTwoThreeV a b).natAbs ≤ 2 ^ a := by
  have habs := boundedTwoThreeV_abs_le a b
  have hcast : ((boundedTwoThreeV a b).natAbs : ℤ) ≤ (2 : ℤ) ^ a := by
    simpa [Int.natAbs_of_nonneg (abs_nonneg _)] using habs
  exact Int.ofNat_le.mp hcast
theorem boundedTwoThreeV_size_le (a b : ℕ) :
    (boundedTwoThreeV a b).natAbs.size ≤ a + 1 := by
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hlt : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    nlinarith
  exact (Nat.size_le).2 <| lt_of_le_of_lt (boundedTwoThreeV_natAbs_le a b) hlt
theorem boundedTwoThree_size_sum_le (a b : ℕ) :
    (boundedTwoThreeU a b).natAbs.size +
      (boundedTwoThreeV a b).natAbs.size ≤ a + 2 * b + 1 := by
  have hu := boundedTwoThreeU_size_le a b
  have hv := boundedTwoThreeV_size_le a b
  omega
theorem twoThreeBounded_identity (a b : ℕ) :
    twoThreeBoundedU a b * (2 : ℤ) ^ a +
      twoThreeBoundedV a b * (3 : ℤ) ^ b = 1 :=
  boundedTwoThree_identity a b
theorem twoThreeBoundedU_size_le (a b : ℕ) :
    (twoThreeBoundedU a b).natAbs.size ≤ 2 * b :=
  boundedTwoThreeU_size_le a b
theorem twoThreeBoundedV_size_le (a b : ℕ) :
    (twoThreeBoundedV a b).natAbs.size ≤ a + 1 :=
  boundedTwoThreeV_size_le a b
end DivisionFree
end
section
namespace DivisionFree.Recurrence
def work (base K ρ d : ℕ) : ℕ → ℕ
  | 0 => base
  | t + 1 => ρ * work base K ρ d t + K * d ^ t
@[simp] theorem work_zero (base K ρ d : ℕ) : work base K ρ d 0 = base := rfl
@[simp] theorem work_succ (base K ρ d t : ℕ) :
    work base K ρ d (t + 1) = ρ * work base K ρ d t + K * d ^ t := rfl
theorem recurrence_bound (C : ℕ → ℕ) (base K ρ d : ℕ)
    (hρ : 1 ≤ ρ) (hd : d ≤ ρ) (hzero : C 0 ≤ base)
    (hstep : ∀ t, C (t + 1) ≤ ρ * C t + K * d ^ t) (t : ℕ) :
    C t ≤ (base + K * t) * ρ ^ t := by
  induction t with
  | zero => simpa using hzero
  | succ t ih =>
    have hp : d ^ t ≤ ρ ^ t := Nat.pow_le_pow_left hd t
    calc
      C (t + 1) ≤ ρ * C t + K * d ^ t := hstep t
      _ ≤ ρ * ((base + K * t) * ρ ^ t) + K * ρ ^ t := by
        exact Nat.add_le_add (Nat.mul_le_mul_left ρ ih) (Nat.mul_le_mul_left K hp)
      _ = ((base + K * t) * ρ + K) * ρ ^ t := by ring
      _ ≤ ((base + K * (t + 1)) * ρ) * ρ ^ t := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (base + K * (t + 1)) * ρ ^ (t + 1) := by
        rw [pow_succ]
        ring
theorem recurrence_bound_linear (C : ℕ → ℕ) (base K ρ d : ℕ)
    (hρ : 1 ≤ ρ) (hd : d ≤ ρ) (hzero : C 0 ≤ base)
    (hstep : ∀ t, C (t + 1) ≤ ρ * C t + K * d ^ t) (t : ℕ) :
    C t ≤ (base + K) * (t + 1) * ρ ^ t := by
  apply (recurrence_bound C base K ρ d hρ hd hzero hstep t).trans
  apply Nat.mul_le_mul_right
  nlinarith
theorem work_bound (base K ρ d : ℕ) (hρ : 1 ≤ ρ) (hd : d ≤ ρ) (t : ℕ) :
    work base K ρ d t ≤ (base + K) * (t + 1) * ρ ^ t := by
  exact recurrence_bound_linear (work base K ρ d) base K ρ d hρ hd
    (by simp) (fun t => by simp) t
def blockVolume (a b c : ℕ) : ℕ := max (a * b) (max (b * c) (a * c))
theorem blockVolume_bounds (a b c : ℕ) :
    a * b ≤ blockVolume a b c ∧ b * c ≤ blockVolume a b c ∧
      a * c ≤ blockVolume a b c := by
  simp only [blockVolume]
  exact ⟨Nat.le_max_left _ _,
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _),
    (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)⟩
theorem rectangular_work_bound (base K ρ a b c : ℕ) (hρ : 1 ≤ ρ)
    (hvolume : blockVolume a b c ≤ ρ) (t : ℕ) :
    work base K ρ (blockVolume a b c) t ≤ (base + K) * (t + 1) * ρ ^ t :=
  work_bound base K ρ (blockVolume a b c) hρ hvolume t
open Filter Asymptotics
theorem linear_factor_absorbed (K q : ℝ) (hq : 1 < q) :
    ∀ᶠ t : ℕ in atTop, K * ((t : ℝ) + 1) ≤ q ^ t := by
  have h0 : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun t => q ^ t) := by
    simpa using (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 0 hq)
  have h1 : (fun t : ℕ => (t : ℝ)) =o[atTop] (fun t => q ^ t) :=
    isLittleO_coe_const_pow_of_one_lt hq
  have h := ((h1.add h0).const_mul_left K).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h] with t ht
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_pos (pow_pos (lt_trans zero_lt_one hq) t)] using
    (le_abs_self (K * ((t : ℝ) + 1))).trans ht
theorem work_eventually_exponential (base K ρ d : ℕ) (hρ : 1 ≤ ρ) (hd : d ≤ ρ)
    (q : ℝ) (hq : 1 < q) :
    ∀ᶠ t : ℕ in atTop, (work base K ρ d t : ℝ) ≤ ((ρ : ℝ) * q) ^ t := by
  filter_upwards [linear_factor_absorbed (base + K) q hq] with t ht
  have hc : (work base K ρ d t : ℝ) ≤
      ((base : ℝ) + K) * ((t : ℝ) + 1) * (ρ : ℝ) ^ t := by
    exact_mod_cast work_bound base K ρ d hρ hd t
  calc
    (work base K ρ d t : ℝ) ≤
        ((base : ℝ) + K) * ((t : ℝ) + 1) * (ρ : ℝ) ^ t := hc
    _ ≤ q ^ t * (ρ : ℝ) ^ t := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = ((ρ : ℝ) * q) ^ t := by rw [mul_pow]; ring
private theorem rpow_log_ratio (b q : ℝ) (hb : 1 < b) (hq : 0 < q) :
    b ^ (Real.log q / Real.log b) = q := by
  rw [Real.rpow_def_of_pos (lt_trans zero_lt_one hb)]
  have hbne : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  have heq : Real.log b * (Real.log q / Real.log b) = Real.log q := by field_simp
  rw [heq, Real.exp_log hq]
theorem work_eventually_rpow (base K ρ d b : ℕ) (hρ : 1 ≤ ρ) (hd : d ≤ ρ)
    (hb : 1 < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, (work base K ρ d t : ℝ) ≤
      ((b : ℝ) ^ t) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) := by
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb
  have hρR : 0 < (ρ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hρ)
  have h := work_eventually_exponential base K ρ d hρ hd
    ((b : ℝ) ^ ε) (Real.one_lt_rpow hbR hε)
  filter_upwards [h] with t ht
  rw [← Real.rpow_pow_comm (le_of_lt (lt_trans zero_lt_one hbR)),
    Real.rpow_add (lt_trans zero_lt_one hbR), rpow_log_ratio b ρ hbR hρR]
  exact ht
theorem padding_size_bounds (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    n ≤ b ^ (Nat.log b n + 1) ∧ b ^ (Nat.log b n + 1) ≤ b * n := by
  constructor
  · exact (Nat.lt_pow_succ_log_self hb n).le
  · rw [pow_succ, mul_comm b n]
    exact Nat.mul_le_mul_right b (Nat.pow_log_le_self b hn.ne')
def paddedWork (base K ρ d b n : ℕ) : ℕ :=
  work base K ρ d (Nat.log b n + 1)
theorem paddedWork_eventually_rpow (base K ρ d b : ℕ) (hρ : 1 ≤ ρ) (hd : d ≤ ρ)
    (hb : 1 < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (paddedWork base K ρ d b n : ℝ) ≤
      (b : ℝ) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) *
        (n : ℝ) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (work_eventually_rpow base K ρ d b hρ hd hb ε hε)
  have hbR : 1 < (b : ℝ) := by exact_mod_cast hb
  have hρR : 1 ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hθ : 0 ≤ Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε :=
    le_of_lt (add_pos_of_nonneg_of_pos
      (div_nonneg (Real.log_nonneg hρR) (Real.log_pos hbR).le) hε)
  filter_upwards [eventually_ge_atTop (max 1 (b ^ t₀))] with n hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((Nat.le_max_left _ _).trans hn)
  have hlog : t₀ ≤ Nat.log b n :=
    Nat.le_log_of_pow_le hb ((Nat.le_max_right _ _).trans hn)
  have ht : t₀ ≤ Nat.log b n + 1 := hlog.trans (Nat.le_add_right _ _)
  have hpad : (b : ℝ) ^ (Nat.log b n + 1) ≤ (b : ℝ) * n := by
    exact_mod_cast (padding_size_bounds b n hb hnpos).2
  calc
    (paddedWork base K ρ d b n : ℝ) ≤
        ((b : ℝ) ^ (Nat.log b n + 1)) ^
          (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) := ht₀ _ ht
    _ ≤ ((b : ℝ) * n) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) :=
      Real.rpow_le_rpow (by positivity) hpad hθ
    _ = (b : ℝ) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) *
        (n : ℝ) ^ (Real.log (ρ : ℝ) / Real.log (b : ℝ) + ε) :=
      Real.mul_rpow (by positivity) (by positivity)
end DivisionFree.Recurrence
end
section
namespace DivisionFree.Precision
open scoped BigOperators
theorem split_sum (q : ℕ) : q / 2 + (q - q / 2) = q :=
  Nat.add_sub_of_le (Nat.div_le_self q 2)
theorem split_bounds (q : ℕ) (hq : 2 ≤ q) :
    0 < q / 2 ∧ q / 2 < q ∧ 0 < q - q / 2 ∧ q - q / 2 < q := by
  omega
theorem split_balanced (q : ℕ) : q - q / 2 ≤ q / 2 + 1 := by omega
theorem split_linear_budget (K q : ℕ) :
    K * (q / 2) + K * (q - q / 2) = K * q := by
  rw [← Nat.mul_add, split_sum]
theorem dyadic_recurrence (C : ℕ → ℕ) (base K : ℕ)
    (hzero : C 0 ≤ base)
    (hstep : ∀ k, C (k + 1) ≤ 2 * C k + K * 2 ^ k) (k : ℕ) :
    C k ≤ (base + K * k) * 2 ^ k :=
  Recurrence.recurrence_bound C base K 2 2 (by decide) (by decide) hzero hstep k
theorem dyadic_level_sum (C toll : ℕ → ℕ) (base : ℕ)
    (hzero : C 0 ≤ base)
    (hstep : ∀ k, C (k + 1) ≤ 2 * C k + 2 ^ (k + 1) * toll k) (k : ℕ) :
    C k ≤ 2 ^ k * (base + ∑ i ∈ Finset.range k, toll i) := by
  induction k with
  | zero => simpa using hzero
  | succ k ih =>
    calc
      C (k + 1) ≤ 2 * C k + 2 ^ (k + 1) * toll k := hstep k
      _ ≤ 2 * (2 ^ k * (base + ∑ i ∈ Finset.range k, toll i)) +
          2 ^ (k + 1) * toll k := Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
      _ = 2 ^ (k + 1) * (base + ∑ i ∈ Finset.range (k + 1), toll i) := by
        rw [Finset.sum_range_succ, pow_succ]
        ring
end DivisionFree.Precision
end
section
namespace DivisionFree.PolynomialArithmetic
open Polynomial
theorem monicDivision_degree_bounds {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) (F h : Polynomial R)
    (hFmonic : F.Monic) (hFdegree : F.degree = (n : WithBot ℕ))
    (hh : h.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    (h /ₘ F).natDegree ≤ n - 1 ∧ (h %ₘ F).degree < (n : WithBot ℕ) := by
  have hFne : F ≠ 0 := hFmonic.ne_zero
  have hFnd : F.natDegree = n := by
    exact_mod_cast (show (F.natDegree : WithBot ℕ) = (n : WithBot ℕ) by
      rw [← Polynomial.degree_eq_natDegree hFne, hFdegree])
  have hhnat : h.natDegree < 2 * n := by
    by_cases hh0 : h = 0
    · simp [hh0, hn]
    · exact Polynomial.natDegree_lt_iff_degree_lt hh0 |>.2 hh
  have hq : (h /ₘ F).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_divByMonic h hFmonic, hFnd]
    omega
  have hr : (h %ₘ F).degree < (n : WithBot ℕ) := by
    simpa [hFdegree] using Polynomial.degree_modByMonic_lt h hFmonic
  exact ⟨hq, hr⟩
theorem reflect_monicRemainder_dvd {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) (F h : Polynomial R)
    (hFmonic : F.Monic) (hFdegree : F.degree = (n : WithBot ℕ))
    (hh : h.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    X ^ n ∣ Polynomial.reflect (2 * n - 1) (h %ₘ F) := by
  have hr := (monicDivision_degree_bounds hn F h hFmonic hFdegree hh).2
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  have hdle : d ≤ 2 * n - 1 := by omega
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le hdle]
  have hrev : n ≤ 2 * n - 1 - d := by omega
  apply Polynomial.coeff_eq_zero_of_degree_lt
  exact hr.trans_le (by exact_mod_cast hrev)
theorem reflect_monicDivision_congruence {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 0 < n) (F h : Polynomial R)
    (hFmonic : F.Monic) (hFdegree : F.degree = (n : WithBot ℕ))
    (hh : h.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    X ^ n ∣ Polynomial.reflect (2 * n - 1) h -
      Polynomial.reflect n F * Polynomial.reflect (n - 1) (h /ₘ F) := by
  have hbounds := monicDivision_degree_bounds hn F h hFmonic hFdegree hh
  have hFnd : F.natDegree = n := by
    have hFne : F ≠ 0 := hFmonic.ne_zero
    exact_mod_cast (show (F.natDegree : WithBot ℕ) = (n : WithBot ℕ) by
      rw [← Polynomial.degree_eq_natDegree hFne, hFdegree])
  have hdecomp : h = h %ₘ F + F * (h /ₘ F) :=
    (Polynomial.modByMonic_add_div h F).symm
  have hreflect := congrArg (Polynomial.reflect (2 * n - 1)) hdecomp
  rw [Polynomial.reflect_add] at hreflect
  have hexp : n + (n - 1) = 2 * n - 1 := by omega
  have hmul := Polynomial.reflect_mul F (h /ₘ F)
    (by rw [hFnd]) hbounds.1
  rw [hexp] at hmul
  have hcong : Polynomial.reflect (2 * n - 1) h -
      Polynomial.reflect n F * Polynomial.reflect (n - 1) (h /ₘ F) =
        Polynomial.reflect (2 * n - 1) (h %ₘ F) := by
    rw [hreflect, hmul]
    ring
  rw [hcong]
  exact reflect_monicRemainder_dvd hn F h hFmonic hFdegree hh
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PolynomialArithmetic
theorem newtonBits_recurrence_bound (B : ℕ → ℕ)
    (hzero : B 0 ≤ 2)
    (hstep : ∀ k, B (k + 1) ≤ B k + 60 * 2 ^ (k + 1) * (k + 3) + 3) :
    ∀ k, B k ≤ 120 * 2 ^ k * (k + 2) := by
  intro k
  induction k with
  | zero => exact hzero.trans (by norm_num)
  | succ k ih =>
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hrec := hstep k
      rw [pow_succ] at hrec
      calc
        B (k + 1) ≤ B k + 60 * (2 ^ k * 2) * (k + 3) + 3 := hrec
        _ ≤ 120 * 2 ^ k * (k + 2) + 60 * (2 ^ k * 2) * (k + 3) + 3 :=
          Nat.add_le_add_right (Nat.add_le_add_right ih _) 3
        _ ≤ 120 * 2 ^ (k + 1) * (k + 3) := by
          rw [pow_succ]
          nlinarith [hp]
theorem dyadicPadding_bounds {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hbase : 1 < 2 := by omega
  have hlow : n ≤ 2 ^ Nat.clog 2 n :=
    (Nat.clog_le_iff_le_pow hbase).mp le_rfl
  have hhigh : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    by_cases hk : Nat.clog 2 n = 0
    · have hn1 : n = 1 := by
        have := (Nat.clog_le_iff_le_pow hbase).mp (by simp [hk] : Nat.clog 2 n ≤ 0)
        omega
      simp [hn1]
    · have hkpos : 0 < Nat.clog 2 n := Nat.pos_of_ne_zero hk
      have hprev : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
        (Nat.lt_clog_iff_pow_lt hbase).mp hprev
      have heq : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      rw [heq, pow_succ]
      nlinarith
  exact ⟨hlow, hhigh⟩
theorem dyadicPadding_levels_bound {n : ℕ} (_hn : 1 ≤ n) :
    Nat.clog 2 n ≤ Nat.log 2 (n + 1) + 1 := by
  apply (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2
  have hpow := (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1)).le
  omega
theorem newtonBits_dyadic_bound (B : ℕ → ℕ)
    (hzero : B 0 ≤ 2)
    (hstep : ∀ k, B (k + 1) ≤ B k + 60 * 2 ^ (k + 1) * (k + 3) + 3)
    {n : ℕ} (hn : 1 ≤ n) :
    B (Nat.clog 2 n) ≤ 240 * n * (Nat.log 2 (n + 1) + 3) := by
  have hB := newtonBits_recurrence_bound B hzero hstep (Nat.clog 2 n)
  have hpad := (dyadicPadding_bounds hn).2
  have hlev := dyadicPadding_levels_bound hn
  have hprod : 2 ^ Nat.clog 2 n * (Nat.clog 2 n + 2) ≤
      (2 * n) * (Nat.log 2 (n + 1) + 3) := by
    exact Nat.mul_le_mul hpad (by omega)
  calc
    B (Nat.clog 2 n) ≤ 120 * 2 ^ Nat.clog 2 n * (Nat.clog 2 n + 2) := hB
    _ ≤ 120 * ((2 * n) * (Nat.log 2 (n + 1) + 3)) :=
      by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 120 hprod
    _ = 240 * n * (Nat.log 2 (n + 1) + 3) := by ring
end DivisionFree.PolynomialArithmetic
end
section
namespace DivisionFree.PrecisionTree
def splitNode (q : ℕ) : List ℕ :=
  if q ≤ 1 then [q] else [q / 2, q - q / 2]
def nextLevel (leaves : List ℕ) : List ℕ :=
  leaves.flatMap splitNode
def levels (q : ℕ) : ℕ → List ℕ
  | 0 => [q]
  | n + 1 => nextLevel (levels q n)
private theorem splitNode_sum (q : ℕ) : (splitNode q).sum = q := by
  unfold splitNode
  split
  · simp
  · simp [DivisionFree.Precision.split_sum]
private theorem nextLevel_sum (leaves : List ℕ) :
    (nextLevel leaves).sum = leaves.sum := by
  induction leaves with
  | nil => rfl
  | cons q qs ih =>
    simp only [nextLevel, List.flatMap_cons, List.sum_append, splitNode_sum]
    simpa [nextLevel] using congrArg (fun n : ℕ => q + n) ih
theorem level_sum (q depth : ℕ) : (levels q depth).sum = q := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    simp only [levels]
    rw [nextLevel_sum, ih]
end DivisionFree.PrecisionTree
end
section
namespace DivisionFree.PrecisionTree
def costRecurrence (base toll q : ℕ) : ℕ :=
  if q ≤ 1 then base * q
  else costRecurrence base toll (q / 2) +
      costRecurrence base toll (q - q / 2) + toll * q
termination_by q
decreasing_by
  all_goals
    have hq : 2 ≤ q := by omega
    have hs := DivisionFree.Precision.split_bounds q hq
    omega
theorem split_clog_lt (q : ℕ) (hq : 2 ≤ q) :
    Nat.clog 2 (q / 2) < Nat.clog 2 q ∧
      Nat.clog 2 (q - q / 2) < Nat.clog 2 q := by
  let d := Nat.clog 2 q
  have hdpos : 1 ≤ d := by
    dsimp [d]
    exact Nat.clog_pos (by decide) (by omega)
  have hqpow : q ≤ 2 ^ d := by
    dsimp [d]
    exact Nat.le_pow_clog (by decide) q
  have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
    calc
      2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
      _ = 2 ^ (d - 1) * 2 := by rw [Nat.pow_succ]
  have hdiv : q = 2 * (q / 2) + q % 2 := by omega
  have hmod : q % 2 ≤ 1 := by omega
  have hleft : q / 2 ≤ 2 ^ (d - 1) := by omega
  have hright : q - q / 2 ≤ 2 ^ (d - 1) := by omega
  have hlc : Nat.clog 2 (q / 2) ≤ d - 1 :=
    Nat.clog_le_of_le_pow hleft
  have hrc : Nat.clog 2 (q - q / 2) ≤ d - 1 :=
    Nat.clog_le_of_le_pow hright
  constructor <;> dsimp [d] at * <;> omega
theorem level_linear_toll (q depth toll : ℕ) :
    ((levels q depth).map (fun x => toll * x)).sum = toll * q := by
  have mapSum (xs : List ℕ) : (xs.map (fun x => toll * x)).sum = toll * xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [mapSum, level_sum]
def levelTollCost (q depth toll : ℕ) : ℕ :=
  ∑ d ∈ Finset.range depth, ((levels q d).map (fun x => toll * x)).sum
theorem levelTollCost_eq (q depth toll : ℕ) :
    levelTollCost q depth toll = depth * toll * q := by
  simp [levelTollCost, level_linear_toll, Nat.mul_assoc, Finset.sum_const]
private theorem nextLevel_eq_of_le_one (leaves : List ℕ)
    (h : ∀ q ∈ leaves, q ≤ 1) : nextLevel leaves = leaves := by
  induction leaves with
  | nil => rfl
  | cons q qs ih =>
      have hq := h q (by simp)
      have hqs : ∀ r ∈ qs, r ≤ 1 := by
        intro r hr
        exact h r (by simp [hr])
      simp only [nextLevel, List.flatMap_cons]
      rw [splitNode, if_pos hq]
      change [q] ++ nextLevel qs = q :: qs
      rw [ih hqs]
      rfl
private theorem nextLevel_append (xs ys : List ℕ) :
    nextLevel (xs ++ ys) = nextLevel xs ++ nextLevel ys := by
  simp [nextLevel, List.flatMap_append]
theorem levels_split (q : ℕ) (hq : 2 ≤ q) (depth : ℕ) :
    levels q (depth + 1) =
      levels (q / 2) depth ++ levels (q - q / 2) depth := by
  induction depth with
  | zero =>
      have hnot : ¬ q ≤ 1 := by omega
      simp [levels, nextLevel, splitNode, hnot]
  | succ depth ih =>
      change nextLevel (levels q (depth + 1)) =
        nextLevel (levels (q / 2) depth) ++ nextLevel (levels (q - q / 2) depth)
      rw [ih, nextLevel_append]
theorem levels_le_one_of {q start finish : ℕ}
    (hstart : ∀ x ∈ levels q start, x ≤ 1) (hdepth : start ≤ finish) :
    ∀ x ∈ levels q finish, x ≤ 1 := by
  induction finish, hdepth using Nat.le_induction with
  | base => exact hstart
  | succ finish hle ih =>
      have hfix := nextLevel_eq_of_le_one (levels q finish) ih
      simpa [levels, hfix] using ih
theorem levels_le_one_at_clog (q : ℕ) :
    ∀ x ∈ levels q (Nat.clog 2 q), x ≤ 1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
      by_cases hleaf : q ≤ 1
      · have hclog : Nat.clog 2 q = 0 := Nat.clog_of_right_le_one hleaf 2
        simp [hclog, levels, hleaf]
      · have hq : 2 ≤ q := by omega
        have hcpos : 0 < Nat.clog 2 q :=
          Nat.clog_pos (b := 2) (n := q) (by omega) (by omega)
        have hdepth : 1 ≤ Nat.clog 2 q := by omega
        have hsplit := split_clog_lt q hq
        have hleft := ih (q / 2) (by omega)
        have hright := ih (q - q / 2) (by omega)
        have hleftdepth : Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 := by omega
        have hrightdepth : Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by omega
        have hleft' := levels_le_one_of hleft hleftdepth
        have hright' := levels_le_one_of hright hrightdepth
        have hd : Nat.clog 2 q = (Nat.clog 2 q - 1) + 1 := by omega
        have hlevel : levels q (Nat.clog 2 q) =
            levels (q / 2) (Nat.clog 2 q - 1) ++
              levels (q - q / 2) (Nat.clog 2 q - 1) := by
          rw [hd]
          exact levels_split q hq (Nat.clog 2 q - 1)
        intro x hx
        rw [hlevel] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hleft' x hx
        · exact hright' x hx
def treeDepth (q : ℕ) : ℕ := Nat.clog 2 q
theorem completeTree_leaves (q : ℕ) :
    ∀ x ∈ levels q (treeDepth q), x ≤ 1 := by
  simpa [treeDepth] using levels_le_one_at_clog q
theorem fullLevelToll_eq (q depth toll : ℕ) :
    ((levels q depth).map (fun x => toll * x)).sum = toll * q :=
  level_linear_toll q depth toll
theorem completeTreeToll_eq (q toll : ℕ) :
    levelTollCost q (treeDepth q) toll = treeDepth q * toll * q := by
  simpa [treeDepth] using levelTollCost_eq q (Nat.clog 2 q) toll
theorem costRecurrence_le (base toll q : ℕ) :
    costRecurrence base toll q ≤ q * (base + toll * Nat.clog 2 q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
      by_cases hleaf : q ≤ 1
      · have hclog : Nat.clog 2 q = 0 := Nat.clog_of_right_le_one hleaf 2
        simp [costRecurrence, hleaf, hclog, Nat.mul_comm]
      · have hq : 2 ≤ q := by omega
        have hsplit := split_clog_lt q hq
        have hleft : q / 2 < q := by omega
        have hright : q - q / 2 < q := by omega
        have ihleft := ih (q / 2) hleft
        have ihright := ih (q - q / 2) hright
        rw [costRecurrence, if_neg hleaf]
        have hsum := DivisionFree.Precision.split_sum q
        have hleftlog : Nat.clog 2 (q / 2) ≤ Nat.clog 2 q - 1 := by
          have h := hsplit.1
          omega
        have hrightlog : Nat.clog 2 (q - q / 2) ≤ Nat.clog 2 q - 1 := by
          have h := hsplit.2
          omega
        calc
          costRecurrence base toll (q / 2) +
              costRecurrence base toll (q - q / 2) + toll * q ≤
              (q / 2) * (base + toll * (Nat.clog 2 q - 1)) +
              (q - q / 2) * (base + toll * (Nat.clog 2 q - 1)) + toll * q := by
            have hl := ihleft.trans (Nat.mul_le_mul_left (q / 2)
              (Nat.add_le_add_left (Nat.mul_le_mul_left toll hleftlog) base))
            have hr := ihright.trans (Nat.mul_le_mul_left (q - q / 2)
              (Nat.add_le_add_left (Nat.mul_le_mul_left toll hrightlog) base))
            exact Nat.add_le_add_right (Nat.add_le_add hl hr) _
          _ = q * (base + toll * Nat.clog 2 q) := by
            rw [← Nat.add_mul, hsum]
            have hd : Nat.clog 2 q - 1 + 1 = Nat.clog 2 q := by omega
            calc
              _ = q * (base + toll * (Nat.clog 2 q - 1 + 1)) := by ring
              _ = _ := by rw [hd]
theorem costRecurrence_log_le (base toll q : ℕ) :
    costRecurrence base toll q ≤
      q * (base + toll * (Nat.log 2 q + 1)) := by
  have hpow : q ≤ 2 ^ (Nat.log 2 q + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by omega) q
    omega
  have hclog : Nat.clog 2 q ≤ Nat.log 2 q + 1 :=
    Nat.clog_le_of_le_pow hpow
  calc
    costRecurrence base toll q ≤ q * (base + toll * Nat.clog 2 q) :=
      costRecurrence_le base toll q
    _ ≤ q * (base + toll * (Nat.log 2 q + 1)) := by
      apply Nat.mul_le_mul_left
      exact Nat.add_le_add_left (Nat.mul_le_mul_left toll hclog) base
end DivisionFree.PrecisionTree
end
section
namespace DivisionFree.LinearProgram
open scoped BigOperators
inductive Instruction (registers parameters : ℕ) where
  | add (dst src : Fin registers)
  | neg (dst : Fin registers)
  | scale (dst : Fin registers) (parameter : Fin parameters)
  deriving DecidableEq
variable {n k : ℕ} {R : Type*} [CommRing R]
def Instruction.eval (p : Fin k → R) : Instruction n k → (Fin n → R) → Fin n → R
  | .add dst src, x => Function.update x dst (x dst + x src)
  | .neg dst, x => Function.update x dst (-x dst)
  | .scale dst c, x => Function.update x dst (p c * x dst)
def Instruction.transpose : Instruction n k → Instruction n k
  | .add dst src => .add src dst
  | .neg dst => .neg dst
  | .scale dst c => .scale dst c
@[simp] theorem Instruction.transpose_transpose (g : Instruction n k) :
    g.transpose.transpose = g := by cases g <;> rfl
private theorem dot_update (x y : Fin n → R) (i : Fin n) (v : R) :
    (Function.update x i v) ⬝ᵥ y = x ⬝ᵥ y + (v - x i) * y i := by
  have he : Function.update x i v = x + Pi.single i (v - x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
  rw [he, add_dotProduct, single_dotProduct]
private theorem dot_update_right (x y : Fin n → R) (i : Fin n) (v : R) :
    x ⬝ᵥ (Function.update y i v) = x ⬝ᵥ y + x i * (v - y i) := by
  rw [dotProduct_comm x, dot_update, dotProduct_comm y x]
  ring
theorem Instruction.adjoint (p : Fin k → R) (g : Instruction n k)
    (x y : Fin n → R) : g.eval p x ⬝ᵥ y = x ⬝ᵥ g.transpose.eval p y := by
  cases g with
  | add dst src =>
    simp only [eval, transpose]
    rw [dot_update, dot_update_right]
    ring
  | neg dst =>
    simp only [eval, transpose]
    rw [dot_update, dot_update_right]
    ring
  | scale dst c =>
    simp only [eval, transpose]
    rw [dot_update, dot_update_right]
    ring
abbrev Program (n k : ℕ) := List (Instruction n k)
def eval (p : Fin k → R) : Program n k → (Fin n → R) → Fin n → R
  | [], x => x
  | g :: gs, x => eval p gs (g.eval p x)
def transpose (P : Program n k) : Program n k := P.reverse.map Instruction.transpose
def cost (P : Program n k) : ℕ := P.length
theorem eval_append (p : Fin k → R) (P Q : Program n k) (x : Fin n → R) :
    eval p (P ++ Q) x = eval p Q (eval p P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih _
@[simp] theorem transpose_cost (P : Program n k) : cost (transpose P) = cost P := by
  simp [cost, transpose]
@[simp] theorem transpose_transpose (P : Program n k) : transpose (transpose P) = P := by
  simp [transpose, List.map_reverse, List.map_map, Function.comp_def]
theorem adjoint (p : Fin k → R) (P : Program n k) (x y : Fin n → R) :
    eval p P x ⬝ᵥ y = x ⬝ᵥ eval p (transpose P) y := by
  induction P generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    rw [eval, ih, Instruction.adjoint]
    simp [transpose, eval_append, eval]
end DivisionFree.LinearProgram
end
section
namespace DivisionFree.LinearProgram
variable {n k : ℕ} {R : Type*} [CommRing R]
def Instruction.destination : Instruction n k → Fin n
  | .add dst _ => dst
  | .neg dst => dst
  | .scale dst _ => dst
def Instruction.operation : Instruction n k → Circuit (Fin k ⊕ Fin n) PUnit
  | .add dst src => .comp (.wire (fun b : Bool => Sum.inr (if b then src else dst))) .add
  | .neg dst => .comp (.wire (fun _ => Sum.inr dst)) .neg
  | .scale dst c => .comp (.wire (fun b : Bool =>
      if b then Sum.inr dst else Sum.inl c)) .mul
def Instruction.compile (g : Instruction n k) : Circuit (Fin k ⊕ Fin n) (Fin k ⊕ Fin n) :=
  .comp (.pair (.wire id) g.operation) (.wire (fun s => match s with
    | .inl c => .inl (.inl c)
    | .inr i => if i = g.destination then .inr PUnit.unit else .inl (.inr i)))
@[simp] theorem Instruction.compile_cost (g : Instruction n k) : g.compile.cost = 1 := by
  cases g <;> simp [compile, operation]
theorem Instruction.compile_eval (g : Instruction n k) (p : Fin k → R) (x : Fin n → R) :
    g.compile.eval (Sum.elim p x) = Sum.elim p (g.eval p x) := by
  funext s
  cases g <;> cases s with
  | inl c => simp [compile, operation]
  | inr i =>
    simp only [compile, Circuit.eval_comp, Circuit.eval_wire, destination,
      eval]
    split_ifs <;> simp_all [operation]
def compile : Program n k → Circuit (Fin k ⊕ Fin n) (Fin k ⊕ Fin n)
  | [] => .wire id
  | g :: gs => .comp g.compile (compile gs)
@[simp] theorem compile_cost (P : Program n k) : (compile P).cost = cost P := by
  induction P with
  | nil => rfl
  | cons g gs ih => simp [compile, ih, cost, Nat.add_comm]
theorem compile_eval (P : Program n k) (p : Fin k → R) (x : Fin n → R) :
    (compile P).eval (Sum.elim p x) = Sum.elim p (eval p P x) := by
  induction P generalizing x with
  | nil => rfl
  | cons g gs ih =>
    funext s
    simp only [compile, Circuit.eval_comp]
    rw [Instruction.compile_eval, ih]
    rfl
theorem compiled_transpose_cost (P : Program n k) :
    (compile (transpose P)).cost = (compile P).cost := by simp
theorem compiled_transpose_adjoint (P : Program n k) (p : Fin k → R) (x y : Fin n → R) :
    (fun i => (compile P).eval (Sum.elim p x) (.inr i)) ⬝ᵥ y =
    x ⬝ᵥ (fun i => (compile (transpose P)).eval (Sum.elim p y) (.inr i)) := by
  simp only [compile_eval, Sum.elim_inr]
  exact adjoint p P x y
end DivisionFree.LinearProgram
end
section
namespace DivisionFree.LinearStraightLine
inductive Gate (n k : ℕ) where
  | zero
  | add (a b : Fin n)
  | sub (a b : Fin n)
  | neg (a : Fin n)
  | scale (c : Fin k) (a : Fin n)
variable {n m k : ℕ} {R : Type*} [CommRing R]
def Gate.eval (p : Fin k → R) (x : Fin n → R) : Gate n k → R
  | .zero => 0
  | .add a b => x a + x b
  | .sub a b => x a - x b
  | .neg a => -x a
  | .scale c a => p c * x a
def Gate.circuit : Gate n k → Circuit (Fin k ⊕ Fin n) PUnit
  | .zero => .zero
  | .add a b => .comp (.wire (fun j : Bool => .inr (if j then b else a))) .add
  | .sub a b => Circuit.sum (.wire (fun _ => .inr a))
      (Circuit.negative (.wire (fun _ => .inr b)))
  | .neg a => .comp (.wire (fun _ => .inr a)) .neg
  | .scale c a => .comp (.wire (fun j : Bool => if j then .inr a else .inl c)) .mul
def Gate.cost : Gate n k → ℕ
  | .zero => 0
  | .sub _ _ => 2
  | _ => 1
def Gate.operations : Gate n k → ℕ
  | .zero => 0
  | _ => 1
theorem Gate.cost_le_two_operations (g : Gate n k) : g.cost ≤ 2 * g.operations := by
  cases g <;> simp [cost, operations]
@[simp] theorem Gate.circuit_cost (g : Gate n k) : g.circuit.cost = g.cost := by
  cases g <;> simp [circuit, cost]
@[simp] theorem Gate.circuit_eval (g : Gate n k) (p : Fin k → R) (x : Fin n → R) :
    g.circuit.eval (Sum.elim p x) PUnit.unit = g.eval p x := by
  cases g <;> simp [circuit, eval, sub_eq_add_neg]
def Gate.extend (g : Gate n k) : Circuit (Fin k ⊕ Fin n) (Fin k ⊕ Fin (n + 1)) :=
  .comp (.pair (.wire id) g.circuit) (.wire (fun s => match s with
    | .inl c => .inl (.inl c)
    | .inr i => Fin.lastCases (.inr PUnit.unit) (fun j => .inl (.inr j)) i))
@[simp] theorem Gate.extend_cost (g : Gate n k) : g.extend.cost = g.cost := by
  simp [extend]
theorem Gate.extend_eval (g : Gate n k) (p : Fin k → R) (x : Fin n → R) :
    g.extend.eval (Sum.elim p x) = Sum.elim p (Fin.snoc x (g.eval p x)) := by
  funext s
  cases s with
  | inl c => simp [extend]
  | inr i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extend]
    · simp [extend]
def outputValue (w : Fin m → Option (Fin n)) (x : Fin n → R) (j : Fin m) : R :=
  (w j).elim 0 x
def outputCircuit (w : Fin m → Option (Fin n)) : Circuit (Fin k ⊕ Fin n) (Fin m) :=
  .comp (.pair (.wire (fun i : Fin n => Sum.inr i)) (.zero : Circuit _ PUnit))
    (.wire (fun j => (w j).elim (.inr PUnit.unit) Sum.inl))
@[simp] theorem outputCircuit_cost (w : Fin m → Option (Fin n)) :
    (outputCircuit (k := k) w).cost = 0 := by simp [outputCircuit]
@[simp] theorem outputCircuit_eval (w : Fin m → Option (Fin n))
    (p : Fin k → R) (x : Fin n → R) (j : Fin m) :
    (outputCircuit w).eval (Sum.elim p x) j = outputValue w x j := by
  cases h : w j <;> simp [outputCircuit, outputValue, h]
inductive Program (k : ℕ) : ℕ → ℕ → Type where
  | output {n m : ℕ} (select : Fin m → Option (Fin n)) : Program k n m
  | letGate {n m : ℕ} (gate : Gate n k) (body : Program k (n + 1) m) : Program k n m
def Program.eval (p : Fin k → R) : {n m : ℕ} → Program k n m → (Fin n → R) → Fin m → R
  | _, _, .output w, x => outputValue w x
  | _, _, .letGate g body, x => body.eval p (Fin.snoc x (g.eval p x))
def Program.cost : {n m : ℕ} → Program k n m → ℕ
  | _, _, .output _ => 0
  | _, _, .letGate g body => g.cost + body.cost
def Program.operations : {n m : ℕ} → Program k n m → ℕ
  | _, _, .output _ => 0
  | _, _, .letGate g body => g.operations + body.operations
theorem Program.cost_le_two_operations (P : Program k n m) : P.cost ≤ 2 * P.operations := by
  induction P with
  | output w => rfl
  | letGate g body ih =>
    have hg := g.cost_le_two_operations
    simp only [cost, operations]
    omega
def Program.compile : {n m : ℕ} → Program k n m → Circuit (Fin k ⊕ Fin n) (Fin m)
  | _, _, .output w => outputCircuit w
  | _, _, .letGate g body => .comp g.extend body.compile
@[simp] theorem Program.compile_cost (P : Program k n m) : P.compile.cost = P.cost := by
  induction P with
  | output w => simp [compile, cost]
  | letGate g body ih => simp [compile, cost, ih]
theorem Program.compile_eval (P : Program k n m) (p : Fin k → R) (x : Fin n → R) :
    P.compile.eval (Sum.elim p x) = P.eval p x := by
  induction P with
  | output w => funext j; simp [compile, eval]
  | letGate g body ih =>
    funext j
    simp only [compile, Circuit.eval_comp]
    rw [Gate.extend_eval, ih]
    rfl
end DivisionFree.LinearStraightLine
end
section
namespace DivisionFree.LinearStraightLine
inductive Prefix (k : ℕ) : ℕ → ℕ → Type where
  | nil {n : ℕ} : Prefix k n n
  | step {n m : ℕ} (gate : Gate n k) (body : Prefix k (n + 1) m) : Prefix k n m
namespace Prefix
variable {k n m l r : ℕ}
theorem le : {n m : ℕ} → Prefix k n m → n ≤ m
  | _, _, .nil => le_rfl
  | _, _, .step _ body => Nat.le_trans (Nat.le_succ _) body.le
def eval {R : Type*} [CommRing R] (p : Fin k → R) :
    {n m : ℕ} → Prefix k n m → (Fin n → R) → Fin m → R
  | _, _, .nil, x => x
  | _, _, .step g body, x => body.eval p (Fin.snoc x (g.eval p x))
def cost : {n m : ℕ} → Prefix k n m → ℕ
  | _, _, .nil => 0
  | _, _, .step g body => g.cost + body.cost
def multiplications : {n m : ℕ} → Prefix k n m → ℕ
  | _, _, .nil => 0
  | _, _, .step g body => g.circuit.multiplications + body.multiplications
def length : {n m : ℕ} → Prefix k n m → ℕ
  | _, _, .nil => 0
  | _, _, .step _ body => body.length + 1
def append : {n m : ℕ} → Prefix k n m → Prefix k m l → Prefix k n l
  | _, _, .nil, Q => Q
  | _, _, .step g body, Q => .step g (body.append Q)
def finish : {n m : ℕ} → Prefix k n m →
    (Fin r → Option (Fin m)) → Program k n r
  | _, _, .nil, w => .output w
  | _, _, .step g body, w => .letGate g (body.finish w)
@[simp] theorem append_cost (P : Prefix k n m) (Q : Prefix k m l) :
    (P.append Q).cost = P.cost + Q.cost := by
  induction P with
  | nil => simp [append, cost]
  | step g body ih => simp [append, cost, ih, Nat.add_assoc]
@[simp] theorem append_multiplications (P : Prefix k n m) (Q : Prefix k m l) :
    (P.append Q).multiplications = P.multiplications + Q.multiplications := by
  induction P with
  | nil => simp [append, multiplications]
  | step g body ih => simp [append, multiplications, ih, Nat.add_assoc]
@[simp] theorem append_length (P : Prefix k n m) (Q : Prefix k m l) :
    (P.append Q).length = P.length + Q.length := by
  induction P with
  | nil => simp [append, length]
  | step g body ih => simp only [append, length, ih]; omega
theorem dimension (P : Prefix k n m) : m = n + P.length := by
  induction P with
  | nil => simp [length]
  | step g body ih => simp only [length]; omega
@[simp] theorem finish_cost (P : Prefix k n m) (w : Fin r → Option (Fin m)) :
    (P.finish w).cost = P.cost := by
  induction P with
  | nil => rfl
  | step g body ih => simp [finish, Program.cost, cost, ih]
@[simp] theorem finish_multiplications (P : Prefix k n m)
    (w : Fin r → Option (Fin m)) :
    (P.finish w).compile.multiplications = P.multiplications := by
  induction P with
  | nil => simp [finish, Program.compile, outputCircuit, multiplications]
  | step g body ih =>
      simp [finish, Program.compile, Gate.extend, Circuit.multiplications,
        multiplications, ih]
theorem append_eval {R : Type*} [CommRing R]
    (P : Prefix k n m) (Q : Prefix k m l) (p : Fin k → R) (x : Fin n → R) :
    (P.append Q).eval p x = Q.eval p (P.eval p x) := by
  induction P with
  | nil => rfl
  | step g body ih => exact ih Q _
theorem finish_eval {R : Type*} [CommRing R]
    (P : Prefix k n m) (w : Fin r → Option (Fin m))
    (p : Fin k → R) (x : Fin n → R) :
    (P.finish w).eval p x = outputValue w (P.eval p x) := by
  induction P with
  | nil => rfl
  | step g body ih => exact ih w _
theorem eval_old {R : Type*} [CommRing R] (P : Prefix k n m)
    (p : Fin k → R) (x : Fin n → R) (i : Fin n) :
    P.eval p x (Fin.castLE P.le i) = x i := by
  induction P with
  | nil => rfl
  | @step n m g body ih =>
    change body.eval p (Fin.snoc x (g.eval p x))
      (Fin.castLE body.le i.castSucc) = x i
    rw [ih]
    simp
end Prefix
end DivisionFree.LinearStraightLine
end
section
namespace DivisionFree.LinearStraightLine
variable {n k : ℕ} {R : Type*} [CommRing R]
def Gate.initialProgram : Gate n k → LinearProgram.Program (n + 1) k
  | .zero => []
  | .add a b => [.add (Fin.last n) a.castSucc, .add (Fin.last n) b.castSucc]
  | .sub a b => [.add (Fin.last n) a.castSucc, .neg (Fin.last n),
      .add (Fin.last n) b.castSucc, .neg (Fin.last n)]
  | .neg a => [.add (Fin.last n) a.castSucc, .neg (Fin.last n)]
  | .scale c a => [.add (Fin.last n) a.castSucc, .scale (Fin.last n) c]
theorem Gate.initialProgram_eval (g : Gate n k) (p : Fin k → R) (x : Fin n → R) :
    LinearProgram.eval p g.initialProgram (Fin.snoc x 0) = Fin.snoc x (g.eval p x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases g <;> simp [initialProgram, LinearProgram.eval, LinearProgram.Instruction.eval,
      eval, sub_eq_add_neg, add_comm]
  · cases g <;> simp [initialProgram, LinearProgram.eval, LinearProgram.Instruction.eval]
def Gate.pullback (g : Gate n k) (p : Fin k → R) (y : Fin (n + 1) → R) : Fin n → R :=
  fun i => LinearProgram.eval p (LinearProgram.transpose g.initialProgram) y i.castSucc
theorem Gate.pullback_adjoint (g : Gate n k) (p : Fin k → R)
    (x : Fin n → R) (y : Fin (n + 1) → R) :
    Fin.snoc x (g.eval p x) ⬝ᵥ y = x ⬝ᵥ g.pullback p y := by
  have h := LinearProgram.adjoint p g.initialProgram (Fin.snoc x 0) y
  rw [g.initialProgram_eval] at h
  rw [h]
  simp [dotProduct, Fin.sum_univ_castSucc, pullback]
def Gate.reverseProgram : Gate n k → LinearProgram.Program (n + 1) k
  | .sub a b => [.add a.castSucc (Fin.last n), .neg (Fin.last n),
      .add b.castSucc (Fin.last n)]
  | g => LinearProgram.transpose g.initialProgram
def Gate.pullbackCircuit (g : Gate n k) : Circuit (Fin k ⊕ Fin (n + 1)) (Fin n) :=
  .comp (LinearProgram.compile g.reverseProgram)
    (.wire (fun i => Sum.inr i.castSucc))
theorem Gate.pullbackCircuit_cost (g : Gate n k) :
    g.pullbackCircuit.cost ≤ 2 * g.cost := by
  cases g <;> simp [pullbackCircuit, reverseProgram, initialProgram, cost,
    LinearProgram.cost, LinearProgram.transpose]
theorem Gate.pullbackCircuit_cost_le_operations (g : Gate n k) :
    g.pullbackCircuit.cost ≤ 3 * g.operations := by
  cases g <;> simp [pullbackCircuit, reverseProgram, initialProgram, operations,
    LinearProgram.cost, LinearProgram.transpose]
theorem Gate.pullbackCircuit_eval (g : Gate n k) (p : Fin k → R) (y : Fin (n + 1) → R) :
    g.pullbackCircuit.eval (Sum.elim p y) = g.pullback p y := by
  funext i
  cases g with
  | sub a b =>
    simp only [pullbackCircuit, Circuit.eval_comp, Circuit.eval_wire,
      LinearProgram.compile_eval, Sum.elim_inr, pullback,
      reverseProgram, initialProgram, LinearProgram.transpose, List.reverse_cons,
      List.reverse_nil, List.nil_append]
    simp only [List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, LinearProgram.Instruction.transpose, LinearProgram.eval,
      LinearProgram.Instruction.eval]
    have ha : Fin.last n ≠ a.castSucc := Ne.symm (Fin.castSucc_ne_last a)
    have hb : Fin.last n ≠ b.castSucc := Ne.symm (Fin.castSucc_ne_last b)
    by_cases hab : a = b
    · subst b
      by_cases hia : i = a <;>
        simp [Fin.castSucc_inj, hia, ha]
    · by_cases hia : i = a <;> by_cases hib : i = b <;>
        simp [Fin.castSucc_inj, hia, hib, hab, Ne.symm hab, ha, hb]
  | zero => simp [pullbackCircuit, reverseProgram, LinearProgram.compile_eval, pullback]
  | add a b => simp [pullbackCircuit, reverseProgram, LinearProgram.compile_eval, pullback]
  | neg a => simp [pullbackCircuit, reverseProgram, LinearProgram.compile_eval, pullback]
  | scale c a => simp [pullbackCircuit, reverseProgram, LinearProgram.compile_eval, pullback]
end DivisionFree.LinearStraightLine
end
section
namespace DivisionFree.LinearStraightLine
open scoped BigOperators
variable {n m k : ℕ} {R : Type*} [CommRing R]
noncomputable def fiberCircuit (w : Fin m → Option (Fin n)) (i : Fin n) :
    Circuit (Fin k ⊕ Fin m) PUnit :=
  Circuit.sumList (((Finset.univ.filter (fun j => w j = some i)).toList).map
    (fun j => Circuit.wire (fun _ => Sum.inr j)))
theorem fiberCircuit_eval (w : Fin m → Option (Fin n)) (i : Fin n)
    (p : Fin k → R) (y : Fin m → R) :
    (fiberCircuit w i).eval (Sum.elim p y) PUnit.unit =
      ∑ j : Fin m, if w j = some i then y j else 0 := by
  simp [fiberCircuit, Circuit.sumList_eval, List.map_map, Function.comp_def, Finset.sum_filter]
theorem fiberCircuit_cost (w : Fin m → Option (Fin n)) (i : Fin n) :
    (fiberCircuit (k := k) w i).cost = (Finset.univ.filter (fun j => w j = some i)).card := by
  simp [fiberCircuit, Circuit.sumList_cost, List.map_map, Function.comp_def]
noncomputable def outputTranspose (w : Fin m → Option (Fin n)) :
    Circuit (Fin k ⊕ Fin m) (Fin n) :=
  .comp (.bundle (fiberCircuit w)) (.wire (fun i => (i, PUnit.unit)))
theorem outputTranspose_eval (w : Fin m → Option (Fin n))
    (p : Fin k → R) (y : Fin m → R) (i : Fin n) :
    (outputTranspose w).eval (Sum.elim p y) i =
      ∑ j : Fin m, if w j = some i then y j else 0 := by
  simp [outputTranspose, fiberCircuit_eval]
theorem outputTranspose_cost (w : Fin m → Option (Fin n)) :
    (outputTranspose (k := k) w).cost ≤ m := by
  simp only [outputTranspose, Circuit.comp_cost, Circuit.bundle_cost,
    Circuit.wire_cost, Nat.add_zero, fiberCircuit_cost]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin m, ∑ i : Fin n, if w j = some i then (1 : ℕ) else 0) ≤
        ∑ _ : Fin m, 1 := by
      apply Finset.sum_le_sum
      intro j _
      cases w j <;> simp
    _ = m := by simp
theorem outputTranspose_adjoint (w : Fin m → Option (Fin n))
    (p : Fin k → R) (x : Fin n → R) (y : Fin m → R) :
    outputValue w x ⬝ᵥ y = x ⬝ᵥ (outputTranspose w).eval (Sum.elim p y) := by
  simp only [dotProduct, outputTranspose_eval, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  cases h : w j <;> simp [outputValue, h, mul_ite]
end DivisionFree.LinearStraightLine
end
section
namespace DivisionFree.LinearStraightLine
open Matrix
variable {n m k : ℕ} {R : Type*} [CommRing R]
noncomputable def Program.transposeCircuit : {n m : ℕ} → Program k n m →
    Circuit (Fin k ⊕ Fin m) (Fin n)
  | _, _, .output w => outputTranspose w
  | _, _, .letGate g body =>
      .comp (.pair (.wire (fun c : Fin k => Sum.inl c)) body.transposeCircuit) g.pullbackCircuit
theorem Program.transposeCircuit_let_eval (g : Gate n k) (body : Program k (n + 1) m)
    (p : Fin k → R) (y : Fin m → R) :
    (Program.letGate g body).transposeCircuit.eval (Sum.elim p y) =
      g.pullback p (body.transposeCircuit.eval (Sum.elim p y)) := by
  funext i
  simp only [transposeCircuit, Circuit.eval_comp]
  change g.pullbackCircuit.eval
    (Sum.elim p (body.transposeCircuit.eval (Sum.elim p y))) i = _
  rw [Gate.pullbackCircuit_eval]
theorem Program.transposeCircuit_cost (P : Program k n m) :
    P.transposeCircuit.cost ≤ 2 * P.cost + m := by
  induction P with
  | output w => simpa [transposeCircuit, cost] using outputTranspose_cost (k := k) w
  | letGate g body ih =>
    simp only [transposeCircuit, Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost,
      Nat.zero_add, cost]
    have hg := g.pullbackCircuit_cost
    omega
theorem Program.transposeCircuit_adjoint (P : Program k n m)
    (p : Fin k → R) (x : Fin n → R) (y : Fin m → R) :
    P.eval p x ⬝ᵥ y = x ⬝ᵥ P.transposeCircuit.eval (Sum.elim p y) := by
  induction P with
  | output w => exact outputTranspose_adjoint w p x y
  | letGate g body ih =>
    rw [transposeCircuit_let_eval]
    exact (ih (Fin.snoc x (g.eval p x)) y).trans
      (g.pullback_adjoint p x (body.transposeCircuit.eval (Sum.elim p y)))
theorem Program.transposeCircuit_cost_le_compile (P : Program k n m) :
    P.transposeCircuit.cost ≤ 2 * P.compile.cost + m := by
  simpa using P.transposeCircuit_cost
theorem Program.transposeCircuit_cost_le_operations (P : Program k n m) :
    P.transposeCircuit.cost ≤ 3 * P.operations + m := by
  induction P with
  | output w => simpa [transposeCircuit, operations] using outputTranspose_cost (k := k) w
  | letGate g body ih =>
    simp only [transposeCircuit, Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost,
      Nat.zero_add, operations]
    have hg := g.pullbackCircuit_cost_le_operations
    omega
theorem Program.transposeCircuit_eq_mulVec (P : Program k n m) (p : Fin k → R)
    (A : Matrix (Fin m) (Fin n) R)
    (hA : ∀ x, P.eval p x = A *ᵥ x) (y : Fin m → R) :
    P.transposeCircuit.eval (Sum.elim p y) = A.transpose *ᵥ y := by
  apply dotProduct_eq
  intro x
  calc
    P.transposeCircuit.eval (Sum.elim p y) ⬝ᵥ x =
        x ⬝ᵥ P.transposeCircuit.eval (Sum.elim p y) := dotProduct_comm _ _
    _ = P.eval p x ⬝ᵥ y := (P.transposeCircuit_adjoint p x y).symm
    _ = (A *ᵥ x) ⬝ᵥ y := by rw [hA]
    _ = y ⬝ᵥ (A *ᵥ x) := dotProduct_comm _ _
    _ = x ⬝ᵥ (A.transpose *ᵥ y) := (Matrix.dotProduct_transpose_mulVec A x y).symm
    _ = (A.transpose *ᵥ y) ⬝ᵥ x := dotProduct_comm _ _
end DivisionFree.LinearStraightLine
end


