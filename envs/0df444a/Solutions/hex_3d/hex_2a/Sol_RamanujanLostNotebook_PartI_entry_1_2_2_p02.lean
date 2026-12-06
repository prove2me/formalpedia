-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_2_2_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:53:02.199187+00:00
-- url     : https://prove2.me/submissions/c26d8cac-7fd5-46db-8c64-08686fe4abc5

import Definitions.hex_7b.hex_b4.Def_RamanujanLostNotebook_PartI_ch01_ch1P
import Definitions.hex_c7.hex_eb.Def_RamanujanLostNotebook_PartI_ch01_ch1Q
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cf.hex_03.Def_RNotes_PartI_Chapter01_Entry_1_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_2_2_p02`

Title: Reconstructed P,Q identity 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.2, p. 13, eq. (1.2.2).
Follows from: rnote theorem `RNotes.PartI.Chapter01.Entry_1_2_2.identity_122` (cleared core `RNotes.PartI.Chapter01.Entry_1_2_2.secondCleared`, with `S lambda q` the theta product of (1.2.2)); statement: none in `RNotes/PartI/Chapter01/Statements.lean` (source locators only).
Difference: the node uses `t` with `q = Complex.exp t` and `q^(1/5) = Complex.exp (t / 5)`; rnote uses `r` with `q = r ^ 5`. Take `r = Complex.exp (t / 5)`; then `r ^ 5 = Complex.exp t`, powers like `Complex.exp (7 * t)` in `ch1P`/`ch1Q` become `(r ^ 5) ^ 7`, and `r ≠ 0` (the first half of rnote's `regularLocus`) is automatic.
Difference: node hypothesis `‖l ^ 5 * Complex.exp (3 * t)‖ < 1` versus rnote `sourceDomain lambda r : ‖lambda * r ^ 3‖ < 1`; equivalent, the former is the fifth power of the latter's norm. Node `hden1` is the second half of rnote `regularLocus` (`A lambda (r ^ 5) ≠ 0`).
Difference: platform `ch1P l t`, `ch1Q l t` versus rnote `RNotes.PartI.Chapter01.Entry_1_2_2.P lambda r = NP lambda (r ^ 5) / (r * A lambda (r ^ 5))` and `Q lambda r = NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r)`; same numerators; `ch1Q` has denominator `Complex.exp (-t / 5) * A` where rnote has `A / r` (equal because `Complex.exp (-t / 5) = r⁻¹`).
Difference: rnote right side `1 - S lambda (r ^ 5) / A lambda (r ^ 5) ^ 2`; the node expands `S` as a product of two `ramanujanTheta` values with `Complex.exp t` for `r ^ 5`.
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` (tsum of `ramanujanThetaTerm` with `thetaForwardExponent`/`thetaBackwardExponent`) and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); after unfolding they are the same bilateral series and the same product.
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1_2_2_p02_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (l : ℂ) (hl : ‖l ^ 5 * Complex.exp (3 * t)‖ < 1) (hden1 : (ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10)))) ≠ 0) :
    ((ch1P (l) (t)) * (ch1Q (l) (t))) = (1 - (((ramanujanTheta ((-l)) (((-(l ^ 4)) * ((Complex.exp (t)) ^ 3)))) * (ramanujanTheta (((-(l ^ 2)) * (Complex.exp (t)))) (((-(l ^ 3)) * ((Complex.exp (t)) ^ 2))))) / ((ramanujanTheta (((-(l ^ 10)) * ((Complex.exp (t)) ^ 5))) (((-(l ^ 15)) * ((Complex.exp (t)) ^ 10)))) ^ 2))) := by
  let q : ℂ := Complex.exp t
  let r : ℂ := Complex.exp (t / 5)
  have h2 : Complex.exp (2 * t) = q ^ 2 := by
    simpa [q] using Complex.exp_nat_mul t 2
  have h3 : Complex.exp (3 * t) = q ^ 3 := by
    simpa [q] using Complex.exp_nat_mul t 3
  have h4 : Complex.exp (4 * t) = q ^ 4 := by
    simpa [q] using Complex.exp_nat_mul t 4
  have h5 : Complex.exp (5 * t) = q ^ 5 := by
    simpa [q] using Complex.exp_nat_mul t 5
  have h7 : Complex.exp (7 * t) = q ^ 7 := by
    simpa [q] using Complex.exp_nat_mul t 7
  have h8 : Complex.exp (8 * t) = q ^ 8 := by
    simpa [q] using Complex.exp_nat_mul t 8
  have h10 : Complex.exp (10 * t) = q ^ 10 := by
    simpa [q] using Complex.exp_nat_mul t 10
  have h11 : Complex.exp (11 * t) = q ^ 11 := by
    simpa [q] using Complex.exp_nat_mul t 11
  have h13 : Complex.exp (13 * t) = q ^ 13 := by
    simpa [q] using Complex.exp_nat_mul t 13
  have h14 : Complex.exp (14 * t) = q ^ 14 := by
    simpa [q] using Complex.exp_nat_mul t 14
  have hinv : Complex.exp (-t / 5) = r⁻¹ := by
    change Complex.exp (-t / 5) = (Complex.exp (t / 5))⁻¹
    rw [show -t / 5 = -(t / 5) by ring, Complex.exp_neg]
  have hr : r ≠ 0 := Complex.exp_ne_zero _
  have hdom : ‖l ^ 5 * q ^ 3‖ < 1 := by
    rw [← h3]
    exact hl
  have hd : RNotes.PartI.Chapter01.Entry_1_2_2.A l q ≠ 0 := by
    simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.A, q,
      entry1_2_2_p02_theta, neg_mul] using hden1
  have hP : ch1P l t =
      RNotes.PartI.Chapter01.Entry_1_2_2.NP l q /
        (r * RNotes.PartI.Chapter01.Entry_1_2_2.A l q) := by
    simp only [ch1P, RNotes.PartI.Chapter01.Entry_1_2_2.NP,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      h2, h5, h7, h8, h10, h13, entry1_2_2_p02_theta, neg_mul, q, r]
  have hQ : ch1Q l t =
      RNotes.PartI.Chapter01.Entry_1_2_2.NQ l q /
        (r⁻¹ * RNotes.PartI.Chapter01.Entry_1_2_2.A l q) := by
    simp only [ch1Q, RNotes.PartI.Chapter01.Entry_1_2_2.NQ,
      RNotes.PartI.Chapter01.Entry_1_2_2.A,
      h4, h5, h10, h11, h14, hinv, entry1_2_2_p02_theta, neg_mul, q]
  have hc := RNotes.PartI.Chapter01.Entry_1_2_2.secondCleared l q hdom
  have hmain :
      (RNotes.PartI.Chapter01.Entry_1_2_2.NP l q /
        (r * RNotes.PartI.Chapter01.Entry_1_2_2.A l q)) *
      (RNotes.PartI.Chapter01.Entry_1_2_2.NQ l q /
        (r⁻¹ * RNotes.PartI.Chapter01.Entry_1_2_2.A l q)) =
      1 - RNotes.PartI.Chapter01.Entry_1_2_2.S l q /
        RNotes.PartI.Chapter01.Entry_1_2_2.A l q ^ 2 := by
    calc
      _ = (RNotes.PartI.Chapter01.Entry_1_2_2.NP l q *
          RNotes.PartI.Chapter01.Entry_1_2_2.NQ l q) /
          RNotes.PartI.Chapter01.Entry_1_2_2.A l q ^ 2 := by
        field_simp [hr, hd] <;> ring
      _ = _ := by
        rw [hc]
        field_simp [hd] <;> ring
  rw [hP, hQ]
  simpa only [RNotes.PartI.Chapter01.Entry_1_2_2.S,
    RNotes.PartI.Chapter01.Entry_1_2_2.A, q,
    entry1_2_2_p02_theta, neg_mul] using hmain
