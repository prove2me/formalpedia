-- Prove2me | Definitions.hex_07.hex_59.Def_RNotes_P2M_PartI_entry_1_8_1_p01_aux
-- name    : RNotes_P2M_PartI_entry_1_8_1_p01_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T19:55:14.668067+00:00
-- url     : https://prove2.me/theorems/07596014-6f7b-5c30-9e8f-6a32bfd57e95
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_8_1_p01_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_8_1_p01_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_8_1_p01_aux of the rnote repository at 4dec592b.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemma for Entry 1.8.1 (i)

The cross-multiplied product form of the theta ratio `f(q^3,q^7)/f(q,q^9)`.
It follows from the Jacobi triple product (`p71_jtpPos`) and the base-5/base-10
splits (`p71_splitPow`, `p71_negAtom`): after splitting, both sides become the
same product `P_2 P_4 P_6 P_8 P_12 P_14 P_16 P_18` (base `q^20`).
-/
namespace RamanujanLostNotebook.PartI

theorem p81_prod_ratio (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta (q ^ 3) (q ^ 7) *
        (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
          qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) =
      ramanujanTheta q (q ^ 9) *
        (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) *
          qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
  have h37 : ramanujanTheta (q ^ 3) (q ^ 7) =
      qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (-(q ^ 7)) (q ^ 10) *
        qPochInf (q ^ 10) (q ^ 10) := by
    have h := p71_jtpPos q hq0 hq 3 7 (by norm_num)
    simp only [← p71_ramanujanTheta_eq, ← p71_qPochInf_eq] at h
    simpa using h
  have h19 : ramanujanTheta q (q ^ 9) =
      qPochInf (-q) (q ^ 10) * qPochInf (-(q ^ 9)) (q ^ 10) *
        qPochInf (q ^ 10) (q ^ 10) := by
    have h := p71_jtpPos q hq0 hq 1 9 (by norm_num)
    simp only [← p71_ramanujanTheta_eq, ← p71_qPochInf_eq] at h
    simpa using h
  have hA1 : qPochInf q (q ^ 10) =
      qPochInf q (q ^ 20) * qPochInf (q ^ 11) (q ^ 20) := by
    have h := p71_splitPow q hq 1 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA2 : qPochInf (q ^ 2) (q ^ 10) =
      qPochInf (q ^ 2) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20) := by
    have h := p71_splitPow q hq 2 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA3 : qPochInf (q ^ 3) (q ^ 10) =
      qPochInf (q ^ 3) (q ^ 20) * qPochInf (q ^ 13) (q ^ 20) := by
    have h := p71_splitPow q hq 3 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA4 : qPochInf (q ^ 4) (q ^ 10) =
      qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 14) (q ^ 20) := by
    have h := p71_splitPow q hq 4 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA6 : qPochInf (q ^ 6) (q ^ 10) =
      qPochInf (q ^ 6) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) := by
    have h := p71_splitPow q hq 6 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA7 : qPochInf (q ^ 7) (q ^ 10) =
      qPochInf (q ^ 7) (q ^ 20) * qPochInf (q ^ 17) (q ^ 20) := by
    have h := p71_splitPow q hq 7 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA8 : qPochInf (q ^ 8) (q ^ 10) =
      qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 18) (q ^ 20) := by
    have h := p71_splitPow q hq 8 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hA9 : qPochInf (q ^ 9) (q ^ 10) =
      qPochInf (q ^ 9) (q ^ 20) * qPochInf (q ^ 19) (q ^ 20) := by
    have h := p71_splitPow q hq 9 10 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hQ1 : qPochInf q (q ^ 5) =
      qPochInf q (q ^ 10) * qPochInf (q ^ 6) (q ^ 10) := by
    have h := p71_splitPow q hq 1 5 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hQ2 : qPochInf (q ^ 2) (q ^ 5) =
      qPochInf (q ^ 2) (q ^ 10) * qPochInf (q ^ 7) (q ^ 10) := by
    have h := p71_splitPow q hq 2 5 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hQ3 : qPochInf (q ^ 3) (q ^ 5) =
      qPochInf (q ^ 3) (q ^ 10) * qPochInf (q ^ 8) (q ^ 10) := by
    have h := p71_splitPow q hq 3 5 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hQ4 : qPochInf (q ^ 4) (q ^ 5) =
      qPochInf (q ^ 4) (q ^ 10) * qPochInf (q ^ 9) (q ^ 10) := by
    have h := p71_splitPow q hq 4 5 2 (by norm_num) (by norm_num)
    simp only [← p71_qPochInf_eq] at h
    simpa [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
      Nat.reduceMul, Nat.add_zero] using h
  have hN1 : qPochInf (-q) (q ^ 10) * qPochInf q (q ^ 10) =
      qPochInf (q ^ 2) (q ^ 20) := by
    have h := p71_negAtom q hq 1
    simp only [← p71_qPochInf_eq] at h
    rw [show q ^ (1 + 10) = q ^ 11 by norm_num,
      show q ^ (2 * 1) = q ^ 2 by norm_num] at h
    simp only [pow_one] at h
    rw [← hA1] at h
    exact h
  have hN3 : qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (q ^ 3) (q ^ 10) =
      qPochInf (q ^ 6) (q ^ 20) := by
    have h := p71_negAtom q hq 3
    simp only [← p71_qPochInf_eq] at h
    rw [show q ^ (3 + 10) = q ^ 13 by norm_num,
      show q ^ (2 * 3) = q ^ 6 by norm_num] at h
    rw [← hA3] at h
    exact h
  have hN7 : qPochInf (-(q ^ 7)) (q ^ 10) * qPochInf (q ^ 7) (q ^ 10) =
      qPochInf (q ^ 14) (q ^ 20) := by
    have h := p71_negAtom q hq 7
    simp only [← p71_qPochInf_eq] at h
    rw [show q ^ (7 + 10) = q ^ 17 by norm_num,
      show q ^ (2 * 7) = q ^ 14 by norm_num] at h
    rw [← hA7] at h
    exact h
  have hN9 : qPochInf (-(q ^ 9)) (q ^ 10) * qPochInf (q ^ 9) (q ^ 10) =
      qPochInf (q ^ 18) (q ^ 20) := by
    have h := p71_negAtom q hq 9
    simp only [← p71_qPochInf_eq] at h
    rw [show q ^ (9 + 10) = q ^ 19 by norm_num,
      show q ^ (2 * 9) = q ^ 18 by norm_num] at h
    rw [← hA9] at h
    exact h
  have hkey : qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (-(q ^ 7)) (q ^ 10) *
        (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
          qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) =
      qPochInf (-q) (q ^ 10) * qPochInf (-(q ^ 9)) (q ^ 10) *
        (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) *
          qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
    rw [hQ2, hQ3, hQ4, hQ1]
    calc
      qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (-(q ^ 7)) (q ^ 10) *
          ((qPochInf (q ^ 2) (q ^ 10) * qPochInf (q ^ 7) (q ^ 10)) *
            (qPochInf (q ^ 3) (q ^ 10) * qPochInf (q ^ 8) (q ^ 10)) *
            qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20))
          = (qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (q ^ 3) (q ^ 10)) *
              (qPochInf (-(q ^ 7)) (q ^ 10) * qPochInf (q ^ 7) (q ^ 10)) *
              qPochInf (q ^ 2) (q ^ 10) * qPochInf (q ^ 8) (q ^ 10) *
              qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) := by ring
      _ = qPochInf (q ^ 6) (q ^ 20) * qPochInf (q ^ 14) (q ^ 20) *
              qPochInf (q ^ 2) (q ^ 10) * qPochInf (q ^ 8) (q ^ 10) *
              qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) := by
            rw [hN3, hN7]
      _ = qPochInf (q ^ 6) (q ^ 20) * qPochInf (q ^ 14) (q ^ 20) *
              (qPochInf (q ^ 2) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 18) (q ^ 20)) *
              qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) := by
            rw [hA2, hA8]
      _ = qPochInf (q ^ 2) (q ^ 20) * qPochInf (q ^ 4) (q ^ 20) *
              qPochInf (q ^ 6) (q ^ 20) * qPochInf (q ^ 8) (q ^ 20) *
              qPochInf (q ^ 12) (q ^ 20) * qPochInf (q ^ 14) (q ^ 20) *
              qPochInf (q ^ 16) (q ^ 20) * qPochInf (q ^ 18) (q ^ 20) := by ring
      _ = (qPochInf (-q) (q ^ 10) * qPochInf q (q ^ 10)) *
              (qPochInf (-(q ^ 9)) (q ^ 10) * qPochInf (q ^ 9) (q ^ 10)) *
              qPochInf (q ^ 6) (q ^ 10) * qPochInf (q ^ 4) (q ^ 10) *
              qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20) := by
            rw [hN1, hN9, hA6, hA4]
            ring
      _ = qPochInf (-q) (q ^ 10) * qPochInf (-(q ^ 9)) (q ^ 10) *
          ((qPochInf q (q ^ 10) * qPochInf (q ^ 6) (q ^ 10)) *
            (qPochInf (q ^ 4) (q ^ 10) * qPochInf (q ^ 9) (q ^ 10)) *
            qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by ring
  rw [h37, h19]
  calc
    (qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (-(q ^ 7)) (q ^ 10) *
          qPochInf (q ^ 10) (q ^ 10)) *
        (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
          qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20))
        = (qPochInf (-(q ^ 3)) (q ^ 10) * qPochInf (-(q ^ 7)) (q ^ 10) *
            (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
              qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20))) *
            qPochInf (q ^ 10) (q ^ 10) := by ring
    _ = (qPochInf (-q) (q ^ 10) * qPochInf (-(q ^ 9)) (q ^ 10) *
            (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) *
              qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))) *
            qPochInf (q ^ 10) (q ^ 10) := by rw [hkey]
    _ = (qPochInf (-q) (q ^ 10) * qPochInf (-(q ^ 9)) (q ^ 10) *
          qPochInf (q ^ 10) (q ^ 10)) *
        (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) *
          qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by ring

end RamanujanLostNotebook.PartI


