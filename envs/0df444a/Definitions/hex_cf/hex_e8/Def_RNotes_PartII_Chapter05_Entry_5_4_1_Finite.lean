-- Prove2me | Definitions.hex_cf.hex_e8.Def_RNotes_PartII_Chapter05_Entry_5_4_1_Finite
-- name    : RNotes_PartII_Chapter05_Entry_5_4_1_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:17:34.0908+00:00
-- url     : https://prove2.me/theorems/cfe8441f-dd43-506a-bb62-f81a57bd5e33
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_1_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_1_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_1_Finite of the rnote repository at 10f18208.

import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.4.1: finite odd Bailey pair

This module isolates the finite producer for Entry 5.4.1.  Its Gaussian row
has odd top index `2 * N + 1`, and its Bailey kernel is relative to `1` in
base `q`.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_1

open RNotes

noncomputable section

/-! ## An odd-centered finite Jacobi triple product -/

private noncomputable def oddFiniteJTPSummand
    (q z : ℂ) (N k : ℕ) : ℂ :=
  let l : ℤ := (k : ℤ) - (N : ℤ)
  Upstream.gaussianBinomial q (2 * N + 1) k *
    q ^ ((l * (l - 1) / 2).toNat) *
    (-z) ^ l

private noncomputable def oddFiniteJTPRHS
    (q z : ℂ) (N : ℕ) : ℂ :=
  RNotesQseries.natSum (oddFiniteJTPSummand q z N) (2 * N + 1)

private theorem intQuadratic_nonneg (l : ℤ) :
    0 ≤ l * (l - 1) / 2 := by
  apply Int.ediv_nonneg _ (by omega)
  nlinarith [sq_nonneg (2 * l - 1)]

private theorem intTwo_dvd_quadratic (l : ℤ) :
    (2 : ℤ) ∣ l * (l - 1) := by
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (l - 1), by rw [hm]; ring⟩
  · exact ⟨l * m, by rw [hm]; ring⟩

private theorem oddFiniteJTP_exponent_shift (N k : ℕ) :
    ((((k : ℤ) - (N : ℤ)) * (((k : ℤ) - (N : ℤ)) - 1) / 2).toNat) +
        N * k =
      k * (k - 1) / 2 + RNotesQseries.triangular N := by
  set l : ℤ := (k : ℤ) - (N : ℤ)
  have hl : 0 ≤ l * (l - 1) / 2 := intQuadratic_nonneg l
  apply Nat.cast_injective (R := ℚ)
  have hquad :
      (((((l * (l - 1) / 2 : ℤ).toNat) : ℕ) : ℚ) =
        (l : ℚ) * ((l : ℚ) - 1) / 2) := by
    have htoInt : (((l * (l - 1) / 2 : ℤ).toNat : ℤ) =
        l * (l - 1) / 2) := Int.toNat_of_nonneg hl
    have htoRat :
        (((((l * (l - 1) / 2 : ℤ).toNat) : ℕ) : ℚ) =
          ((l * (l - 1) / 2 : ℤ) : ℚ)) := by
      exact_mod_cast htoInt
    rw [htoRat]
    rw [Int.cast_div (intTwo_dvd_quadratic l)
      (by norm_num : ((2 : ℤ) : ℚ) ≠ 0)]
    push_cast
    ring
  have hk :
      (((k * (k - 1) / 2 : ℕ) : ℚ) =
        (k : ℚ) * ((k : ℚ) - 1) / 2) := by
    rw [← Nat.choose_two_right k, Nat.cast_choose_two ℚ k]
  have htri :
      ((RNotesQseries.triangular N : ℕ) : ℚ) =
        (N : ℚ) * ((N : ℚ) + 1) / 2 := by
    rw [show RNotesQseries.triangular N = Nat.choose (N + 1) 2 by
      rw [Nat.choose_two_right]
      simp [RNotesQseries.triangular, Nat.mul_comm]]
    rw [Nat.cast_choose_two ℚ (N + 1)]
    push_cast
    ring
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hquad, hk, htri]
  subst l
  push_cast
  ring

private theorem negPow_mul_zpow_shift
    (z : ℂ) (hz : z ≠ 0) (N k : ℕ) :
    (-z) ^ N * (-z) ^ ((k : ℤ) - (N : ℤ)) = (-z) ^ k := by
  have hnz : (-z : ℂ) ≠ 0 := neg_ne_zero.mpr hz
  rw [← zpow_natCast (-z) N, ← zpow_natCast (-z) k,
    ← zpow_add₀ hnz]
  congr 1
  ring

private theorem oddFiniteJTPSummand_shift
    (q z : ℂ) (hz : z ≠ 0) (hq0 : q ≠ 0) (N k : ℕ) :
    (-z) ^ N * oddFiniteJTPSummand q z N k =
      Upstream.gaussianBinomial q (2 * N + 1) k *
        q ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k *
        (z / q ^ N) ^ k * q ^ RNotesQseries.triangular N := by
  simp only [oddFiniteJTPSummand]
  set l : ℤ := (k : ℤ) - (N : ℤ)
  have hqN : q ^ N ≠ 0 := pow_ne_zero _ hq0
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hqtri : q ^ RNotesQseries.triangular N ≠ 0 :=
    pow_ne_zero _ hq0
  have hzpow := negPow_mul_zpow_shift z hz N k
  have hneg : (-z : ℂ) ^ k = (-1 : ℂ) ^ k * z ^ k := by
    rw [show (-z : ℂ) = (-1 : ℂ) * z by ring, mul_pow]
  have hdiv : (z / q ^ N) ^ k = z ^ k / q ^ (N * k) := by
    rw [div_pow, ← pow_mul]
  have hexp := oddFiniteJTP_exponent_shift N k
  rw [hdiv]
  field_simp [hqN, hqNk, hqtri]
  calc
    (-z) ^ N * Upstream.gaussianBinomial q (2 * N + 1) k *
          q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (N * k) =
        Upstream.gaussianBinomial q (2 * N + 1) k *
          ((-1 : ℂ) ^ k * z ^ k) *
          (q ^ (l * (l - 1) / 2).toNat * q ^ (N * k)) := by
      rw [show
        (-z) ^ N * Upstream.gaussianBinomial q (2 * N + 1) k *
              q ^ (l * (l - 1) / 2).toNat * (-z) ^ l * q ^ (N * k) =
            Upstream.gaussianBinomial q (2 * N + 1) k *
              q ^ (l * (l - 1) / 2).toNat *
              ((-z) ^ N * (-z) ^ l) * q ^ (N * k) by ring]
      rw [hzpow, hneg]
      ring
    _ = Upstream.gaussianBinomial q (2 * N + 1) k *
          ((-1 : ℂ) ^ k * z ^ k) *
          q ^ ((l * (l - 1) / 2).toNat + N * k) := by rw [pow_add]
    _ = Upstream.gaussianBinomial q (2 * N + 1) k *
          ((-1 : ℂ) ^ k * z ^ k) *
          q ^ (k * (k - 1) / 2 + RNotesQseries.triangular N) := by
      rw [show (l * (l - 1) / 2).toNat + N * k =
        k * (k - 1) / 2 + RNotesQseries.triangular N from by
          simpa [l] using hexp]
    _ = Upstream.gaussianBinomial q (2 * N + 1) k *
          q ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ k * z ^ k *
          q ^ RNotesQseries.triangular N := by
      rw [pow_add]
      ring

private theorem oddFiniteJTPRHS_mul_negPow
    (q z : ℂ) (hz : z ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    (-z) ^ N * oddFiniteJTPRHS q z N =
      Upstream.finiteQPoch (z / q ^ N) q (2 * N + 1) *
        q ^ RNotesQseries.triangular N := by
  rw [Upstream.finiteQPoch_qBinomialExpansion]
  simp only [oddFiniteJTPRHS, RNotesQseries.PartI.Ch03.natSum_eq_sum_range,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  exact oddFiniteJTPSummand_shift q z hz hq0 N k

/-- Odd-centered finite Jacobi triple product. -/
private theorem oddFiniteJacobiTripleProduct
    (q z : ℂ) (hz : z ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    Upstream.finiteQPoch z q (N + 1) *
        Upstream.finiteQPoch (z⁻¹ * q) q N =
      oddFiniteJTPRHS q z N := by
  have hqN : q ^ N ≠ 0 := pow_ne_zero _ hq0
  have harg : (z / q ^ N) * q ^ N = z := by field_simp [hqN]
  have hsub := RNotesQseries.PartI.Ch03.qPoch_substitute_div_qpow
    q z hz hq0 N
  have hsub' :
      Upstream.finiteQPoch (z / q ^ N) q N =
        (-z) ^ N * (q ^ RNotesQseries.triangular N)⁻¹ *
          Upstream.finiteQPoch (z⁻¹ * q) q N := hsub
  have hrefl :
      Upstream.finiteQPoch (z / q ^ N) q (2 * N + 1) *
          q ^ RNotesQseries.triangular N =
        (-z) ^ N * Upstream.finiteQPoch (z⁻¹ * q) q N *
          Upstream.finiteQPoch z q (N + 1) := by
    rw [show 2 * N + 1 = N + (N + 1) by omega, finiteQPoch_add,
      harg]
    rw [hsub']
    field_simp [hq0]
  have hsum := oddFiniteJTPRHS_mul_negPow q z hz hq0 N
  have hnz : (-z) ^ N ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hz)
  have h :
      (-z) ^ N * oddFiniteJTPRHS q z N =
        (-z) ^ N *
          (Upstream.finiteQPoch z q (N + 1) *
            Upstream.finiteQPoch (z⁻¹ * q) q N) := by
    rw [hsum, hrefl]
    ring
  exact (mul_left_cancel₀ hnz h).symm

private theorem oddExponent_negative (n : ℕ) :
    ((-((n : ℕ) : ℤ)) * (-((n : ℕ) : ℤ) - 1) / 2).toNat =
      RNotesQseries.triangular n := by
  have h := oddFiniteJTP_exponent_shift n 0
  simpa using h

private theorem oddExponent_positive (n : ℕ) :
    ((((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2).toNat) =
      RNotesQseries.triangular n := by
  have harg :
      ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2 =
        (-((n : ℕ) : ℤ)) * (-((n : ℕ) : ℤ) - 1) / 2 := by
    push_cast
    ring
  rw [harg, oddExponent_negative]

/-- The odd Gaussian row obtained after clearing the common Euler product. -/
noncomputable def oddGaussianSum (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    Upstream.gaussianBinomial q (2 * N + 1) (N - n) *
      (a ^ (n + 1) + (a⁻¹) ^ n) *
      q ^ RNotesQseries.triangular n

private theorem oddFiniteJTPRHS_neg_eq_oddGaussianSum
    (a q : ℂ) (N : ℕ) :
    oddFiniteJTPRHS q (-a) N = oddGaussianSum a q N := by
  simp only [oddFiniteJTPRHS,
    RNotesQseries.PartI.Ch03.natSum_eq_sum_range]
  rw [show 2 * N + 1 + 1 = (N + 1) + (N + 1) by omega,
    Finset.sum_range_add]
  rw [← Finset.sum_range_reflect (oddFiniteJTPSummand q (-a) N) (N + 1)]
  rw [oddGaussianSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n ≤ N := by
    have := Finset.mem_range.mp hn
    omega
  have hnegIdx : N + 1 - 1 - n = N - n := by omega
  have hnegCast : ((N - n : ℕ) : ℤ) - (N : ℤ) = -((n : ℕ) : ℤ) := by
    omega
  have hposCast : (((N + 1 + n : ℕ) : ℤ) - (N : ℤ)) =
      ((n + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have hsymm := Upstream.gaussianBinomial_symm
    q (2 * N + 1) (N + 1 + n) (by omega)
  have hcomp : 2 * N + 1 - (N + 1 + n) = N - n := by omega
  rw [hcomp] at hsymm
  have haNeg : a ^ (-((n : ℕ) : ℤ)) = (a⁻¹) ^ n := by
    rw [zpow_neg, zpow_natCast]
    exact (inv_pow a n).symm
  have haPos : a ^ ((n + 1 : ℕ) : ℤ) = a ^ (n + 1) :=
    zpow_natCast a (n + 1)
  simp only [oddFiniteJTPSummand, neg_neg]
  rw [hnegIdx, hnegCast, hposCast, hsymm, haNeg, haPos,
    oddExponent_negative, oddExponent_positive]
  ring

/-- The asymmetric odd finite-JTP evaluation needed by Entry 5.4.1. -/
theorem oddFiniteJTP_pair
    (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    (1 + a) * Upstream.finiteQPoch (-a * q) q N *
        Upstream.finiteQPoch (-q / a) q N =
      ∑ n ∈ Finset.range (N + 1),
        Upstream.gaussianBinomial q (2 * N + 1) (N - n) *
          (a ^ (n + 1) + (a⁻¹) ^ n) *
          q ^ RNotesQseries.triangular n := by
  have h := oddFiniteJacobiTripleProduct q (-a)
    (neg_ne_zero.mpr ha) hq0 N
  have hparam : (-a)⁻¹ * q = -q / a := by field_simp [ha]
  rw [hparam, finiteQPoch_succ_head,
    oddFiniteJTPRHS_neg_eq_oddGaussianSum a q N] at h
  simpa [oddGaussianSum] using h

/-- The denominator-free alpha sequence used by the odd finite producer. -/
noncomputable def rawAlpha (a q : ℂ) (n : ℕ) : ℂ :=
  (a ^ (n + 1) + (a⁻¹) ^ n) *
    q ^ RNotesQseries.triangular n

/-- The product side of the raw finite Bailey pair. -/
noncomputable def rawBeta (a q : ℂ) (N : ℕ) : ℂ :=
  (1 + a) * (1 - q) *
    (Upstream.finiteQPoch (-a * q) q N *
      Upstream.finiteQPoch (-q / a) q N /
        Upstream.finiteQPoch q q (2 * N + 1))

/-- The finite Bailey sum relative to `1` in base `q`. -/
noncomputable def rawBaileySum (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    rawAlpha a q n /
      (Upstream.finiteQPoch q q (N - n) *
        Upstream.finiteQPoch (q ^ 2) q (N + n))

/-- Every denominator in the odd finite Bailey kernel is nonzero on the
chapter disk. -/
theorem oddFiniteBaileyDenominators
    (q : ℂ) (hq : ‖q‖ < 1) (N n : ℕ) :
    Upstream.finiteQPoch q q (N - n) ≠ 0 ∧
      Upstream.finiteQPoch (q ^ 2) q (N + n) ≠ 0 := by
  refine ⟨finiteEulerPochhammer_ne_zero q hq (N - n), ?_⟩
  apply RNotes.PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  · exact hq

/-- Dividing the odd Euler row by the Bailey denominator gives the odd
Gaussian coefficient together with the initial factor `1-q`. -/
theorem oddFiniteBaileyCoefficient
    (q : ℂ) (hq : ‖q‖ < 1) (N n : ℕ) (hn : n ≤ N) :
    Upstream.finiteQPoch q q (2 * N + 1) /
        (Upstream.finiteQPoch q q (N - n) *
          Upstream.finiteQPoch (q ^ 2) q (N + n)) =
      (1 - q) * Upstream.gaussianBinomial q (2 * N + 1) (N - n) := by
  have hden := oddFiniteBaileyDenominators q hq N n
  have hgauss := Upstream.gaussianBinomial_mul_finiteQPochhammer
    q (2 * N + 1) (N - n) (by omega)
  have hsub : 2 * N + 1 - (N - n) = N + n + 1 := by omega
  rw [hsub] at hgauss
  have hgauss' :
      Upstream.gaussianBinomial q (2 * N + 1) (N - n) *
          Upstream.finiteQPoch q q (N - n) *
          Upstream.finiteQPoch q q (N + n + 1) =
        Upstream.finiteQPoch q q (2 * N + 1) := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hshift := finiteQPoch_succ_head q q (N + n)
  rw [show q * q = q ^ 2 by ring] at hshift
  rw [div_eq_iff (mul_ne_zero hden.1 hden.2)]
  rw [hshift] at hgauss'
  calc
    Upstream.finiteQPoch q q (2 * N + 1) =
        Upstream.gaussianBinomial q (2 * N + 1) (N - n) *
          Upstream.finiteQPoch q q (N - n) *
          ((1 - q) * Upstream.finiteQPoch (q ^ 2) q (N + n)) := hgauss'.symm
    _ = (1 - q) * Upstream.gaussianBinomial q (2 * N + 1) (N - n) *
          (Upstream.finiteQPoch q q (N - n) *
            Upstream.finiteQPoch (q ^ 2) q (N + n)) := by ring

/-- Clearing the common odd Euler product turns the finite Bailey sum into
the odd Gaussian row. -/
theorem cleared_rawBaileySum_eq_oddGaussianSum
    (a q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Upstream.finiteQPoch q q (2 * N + 1) * rawBaileySum a q N =
      (1 - q) * oddGaussianSum a q N := by
  simp only [rawBaileySum, oddGaussianSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n ≤ N := by
    have := Finset.mem_range.mp hn
    omega
  have hcoef := oddFiniteBaileyCoefficient q hq N n hnN
  rw [show
    Upstream.finiteQPoch q q (2 * N + 1) *
        (rawAlpha a q n /
          (Upstream.finiteQPoch q q (N - n) *
            Upstream.finiteQPoch (q ^ 2) q (N + n))) =
      (Upstream.finiteQPoch q q (2 * N + 1) /
        (Upstream.finiteQPoch q q (N - n) *
          Upstream.finiteQPoch (q ^ 2) q (N + n))) *
        rawAlpha a q n by ring,
    hcoef]
  simp only [rawAlpha]
  ring

/-- The raw odd product and alpha row form the finite Bailey pair consumed by
the homogeneous limiting theorem. -/
theorem rawBeta_eq_rawBaileySum_of_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    rawBeta a q N = rawBaileySum a q N := by
  have hP : Upstream.finiteQPoch q q (2 * N + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (2 * N + 1)
  have hodd := oddFiniteJTP_pair a q ha hq0 N
  have hodd' :
      (1 + a) * Upstream.finiteQPoch (-a * q) q N *
          Upstream.finiteQPoch (-q / a) q N =
        oddGaussianSum a q N := by
    simpa [oddGaussianSum] using hodd
  have hclear := cleared_rawBaileySum_eq_oddGaussianSum a q hq N
  rw [show rawBeta a q N =
      (((1 + a) * Upstream.finiteQPoch (-a * q) q N *
        Upstream.finiteQPoch (-q / a) q N) * (1 - q)) /
          Upstream.finiteQPoch q q (2 * N + 1) by
    simp only [rawBeta]
    ring]
  rw [div_eq_iff hP]
  calc
    ((1 + a) * Upstream.finiteQPoch (-a * q) q N *
          Upstream.finiteQPoch (-q / a) q N) * (1 - q) =
        oddGaussianSum a q N * (1 - q) := by rw [hodd']
    _ = Upstream.finiteQPoch q q (2 * N + 1) * rawBaileySum a q N := by
      rw [hclear]
      ring
    _ = rawBaileySum a q N * Upstream.finiteQPoch q q (2 * N + 1) := by ring

end

end RNotes.PartII.Chapter05.Entry_5_4_1


