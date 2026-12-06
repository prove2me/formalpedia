-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_2_2_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:52:10.806795+00:00
-- url     : https://prove2.me/submissions/8d0ff476-1210-41cb-bc16-45e3548d1d4e

import Definitions.hex_7b.hex_b4.Def_RamanujanLostNotebook_PartI_ch01_ch1P
import Definitions.hex_c7.hex_eb.Def_RamanujanLostNotebook_PartI_ch01_ch1Q
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cf.hex_03.Def_RNotes_PartI_Chapter01_Entry_1_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_2_2_p01`

Title: Reconstructed P,Q identity 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.2, p. 13, eq. (1.2.1).
Follows from: rnote theorem `RNotes.PartI.Chapter01.Entry_1_2_2.identity_121` (cleared core `RNotes.PartI.Chapter01.Entry_1_2_2.firstCleared`, definitions `P`, `Q`, `A`, `T`, `regularLocus`, `sourceDomain` in `RNotes.PartI.Chapter01.Entry_1_2_2_First`, same namespace); statement: none in `RNotes/PartI/Chapter01/Statements.lean` (source locators only).
Difference: the node uses `t` with `q = Complex.exp t` and `q^(1/5) = Complex.exp (t / 5)`; rnote uses `r` with `q = r ^ 5`. Take `r = Complex.exp (t / 5)`; then `r ^ 5 = Complex.exp t`, powers like `Complex.exp (7 * t)` in `ch1P`/`ch1Q` become `(r ^ 5) ^ 7`, and `r ≠ 0` (the first half of rnote's `regularLocus`) is automatic.
Difference: node hypothesis `‖l ^ 5 * Complex.exp (3 * t)‖ < 1` versus rnote `sourceDomain lambda r : ‖lambda * r ^ 3‖ < 1`; equivalent, the former is the fifth power of the latter's norm. Node `hden1` is the second half of rnote `regularLocus` (`A lambda (r ^ 5) ≠ 0`).
Difference: platform `ch1P l t`, `ch1Q l t` versus rnote `RNotes.PartI.Chapter01.Entry_1_2_2.P lambda r = NP lambda (r ^ 5) / (r * A lambda (r ^ 5))` and `Q lambda r = NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r)`; same numerators; `ch1Q` has denominator `Complex.exp (-t / 5) * A` where rnote has `A / r` (equal because `Complex.exp (-t / 5) = r⁻¹`).
Difference: rnote right side `1 + T lambda r / (r * A lambda (r ^ 5))` with `T lambda r = f(-r, -(lambda * r ^ 2))`; the node writes `f(-(exp(t/5)), (-l) * exp(t/5) ^ 2)` and `A` with `(Complex.exp t) ^ 5` in place of `(r ^ 5) ^ 5`.
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` (tsum of `ramanujanThetaTerm` with `thetaForwardExponent`/`thetaBackwardExponent`) and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); after unfolding they are the same bilateral series and the same product.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1_2_2_p01_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (l : ℂ) (hl : ‖l ^ 5 * Complex.exp (3 * t)‖ < 1) (hden1 : (ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10)))) ≠ 0) :
    ((ch1P (l) (t)) - (ch1Q (l) (t))) = (1 + ((ramanujanTheta ((-(Complex.exp ((t / 5))))) (((-l) * ((Complex.exp ((t / 5))) ^ 2)))) / ((Complex.exp ((t / 5))) * (ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10))))))) := by
  let r : ℂ := Complex.exp (t / 5)
  have hr5 : r ^ 5 = Complex.exp t := by
    calc
      r ^ 5 = Complex.exp (5 * (t / 5)) := by
        simpa [r] using (Complex.exp_nat_mul (t / 5) 5).symm
      _ = Complex.exp t := by
        congr 1
        ring
  have h2 : Complex.exp (2 * t) = Complex.exp t ^ 2 := by
    simpa using Complex.exp_nat_mul t 2
  have h3 : Complex.exp (3 * t) = Complex.exp t ^ 3 := by
    simpa using Complex.exp_nat_mul t 3
  have h4 : Complex.exp (4 * t) = Complex.exp t ^ 4 := by
    simpa using Complex.exp_nat_mul t 4
  have h5 : Complex.exp (5 * t) = Complex.exp t ^ 5 := by
    simpa using Complex.exp_nat_mul t 5
  have h7 : Complex.exp (7 * t) = Complex.exp t ^ 7 := by
    simpa using Complex.exp_nat_mul t 7
  have h8 : Complex.exp (8 * t) = Complex.exp t ^ 8 := by
    simpa using Complex.exp_nat_mul t 8
  have h10 : Complex.exp (10 * t) = Complex.exp t ^ 10 := by
    simpa using Complex.exp_nat_mul t 10
  have h11 : Complex.exp (11 * t) = Complex.exp t ^ 11 := by
    simpa using Complex.exp_nat_mul t 11
  have h13 : Complex.exp (13 * t) = Complex.exp t ^ 13 := by
    simpa using Complex.exp_nat_mul t 13
  have h14 : Complex.exp (14 * t) = Complex.exp t ^ 14 := by
    simpa using Complex.exp_nat_mul t 14
  have hinv : Complex.exp (-t / 5) = r⁻¹ := by
    change Complex.exp (-t / 5) = (Complex.exp (t / 5))⁻¹
    rw [show -t / 5 = -(t / 5) by ring, Complex.exp_neg]
  have hdom : RNotes.PartI.Chapter01.Entry_1_2_2.sourceDomain l r := by
    change ‖l * r ^ 3‖ < 1
    have hp : ‖l * r ^ 3‖ ^ 5 < 1 := by
      rw [← norm_pow, show (l * r ^ 3) ^ 5 = l ^ 5 * (r ^ 5) ^ 3 by ring,
        hr5, ← h3]
      exact hl
    by_contra hn
    have hle : 1 ≤ ‖l * r ^ 3‖ := le_of_not_gt hn
    have hpow : (1 : ℝ) ^ 5 ≤ ‖l * r ^ 3‖ ^ 5 := by
      gcongr
    simp only [one_pow] at hpow
    exact (not_lt_of_ge hpow) hp
  have hreg : RNotes.PartI.Chapter01.Entry_1_2_2.regularLocus l r := by
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, entry1_2_2_p01_theta, neg_mul] using hden1
  have hP : ch1P l t = RNotes.PartI.Chapter01.Entry_1_2_2.P l r := by
    simp only [ch1P, RNotes.PartI.Chapter01.Entry_1_2_2.P,
      RNotes.PartI.Chapter01.Entry_1_2_2.NP,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, h2, h5, h7, h8, h10, h13, entry1_2_2_p01_theta, neg_mul] <;> rfl
  have hQ : ch1Q l t = RNotes.PartI.Chapter01.Entry_1_2_2.Q l r := by
    simp only [ch1Q, RNotes.PartI.Chapter01.Entry_1_2_2.Q,
      RNotes.PartI.Chapter01.Entry_1_2_2.NQ,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      hr5, h4, h5, h10, h11, h14, hinv, entry1_2_2_p01_theta, neg_mul] <;>
      simp only [div_eq_mul_inv, mul_comm]
  rw [hP, hQ]
  simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.T,
    RNotes.PartI.Chapter01.Entry_1_2_2.A,
    hr5, entry1_2_2_p01_theta, neg_mul] using
    RNotes.PartI.Chapter01.Entry_1_2_2.identity_121 l r hdom hreg
