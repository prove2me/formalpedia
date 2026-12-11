-- Prove2me | Definitions.hex_97.hex_90.Def_RNotes_P2M_PartI_entry_1_7_1_p02
-- name    : RNotes_P2M_PartI_entry_1_7_1_p02
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:44:29.477331+00:00
-- url     : https://prove2.me/theorems/97900b34-d251-5613-a484-0e8e11fc9eca
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_1_p02
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_1_p02` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_1_p02 of the rnote repository at latest.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_2d.hex_55.Def_RNotes_PartI_Chapter01_Probe_class_sum
import Definitions.hex_ad.hex_70.Def_RNotes_PartI_Chapter02_Euler251Lattice
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_1_p02`

Title: Theta refinement 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.1, p. 28, eq. (ii).
Follows from: the square-difference identity `φ(q)^2 - φ(q^5)^2 = 4 q f(q,q^9) f(q^3,q^7)`
(the `minus_lanes` dissection of `Euler251Lattice` at `-q`) divided by the Entry 1.7.1 (i)
factorization `p71_factorization`, together with the product form (1.1.2) of `ch1R`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes
open RNotes.PartI.Chapter02.Euler251Lattice

/-- The square-difference identity
`φ(q)^2 - φ(q^5)^2 = 4 q f(q,q^9) f(q^3,q^7)`. -/
private theorem sqDiff (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q ^ 2 - thetaPhi (q ^ 5) ^ 2 =
      4 * q * ramanujanTheta q (q ^ 9) * ramanujanTheta (q ^ 3) (q ^ 7) := by
  have h := minus_lanes (-q) (neg_ne_zero.2 hq0) (by rwa [norm_neg])
  rw [S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 1 0 1 1
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 0 5 5
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 4 9 1
        (by norm_num) (by norm_num),
      S_eq_theta (-q) (-1) (neg_ne_zero.2 hq0) (Or.inr rfl) 5 (-2) 3 7
        (by norm_num) (by norm_num)] at h
  have h1 : (-1 : ℂ) * (-q) ^ 1 = q := by ring
  have h3 : (-1 : ℂ) * (-q) ^ 3 = q ^ 3 := by ring
  have h5 : (-1 : ℂ) * (-q) ^ 5 = q ^ 5 := by ring
  have h7 : (-1 : ℂ) * (-q) ^ 7 = q ^ 7 := by ring
  have h9 : (-1 : ℂ) * (-q) ^ 9 = q ^ 9 := by ring
  rw [h1, h3, h5, h7, h9] at h
  simp only [neg_mul_neg, neg_neg] at h
  rw [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (q ^ 9) q] at h
  rw [← p71_thetaPhi_eq q, ← p71_thetaPhi_eq (q ^ 5),
    ← p71_ramanujanTheta_eq q (q ^ 9), ← p71_ramanujanTheta_eq (q ^ 3) (q ^ 7)] at h
  convert h using 1 <;> ring

/-- `f(q,q^9) ≠ 0` for `q ≠ 0` and `‖q‖ < 1`. -/
private theorem f_one_nine_ne (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 9) ≠ 0 := by
  have h := p71_jtpPos q hq0 hq 1 9 (by norm_num)
  simp only [pow_one, Nat.reduceAdd] at h
  rw [p71_ramanujanTheta_eq, h]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (by rwa [norm_neg]) (p71_normPow q hq 10 (by norm_num))
    · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
        (p71_normPow q hq 10 (by norm_num))
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 10 (by norm_num)) (p71_normPow q hq 10 (by norm_num))

/-- The product form of Entry 1.7.1 (ii):
`φ(q) - φ(q^5) = 2 q f(q^3,q^7) P_4 P_16 / (P_8 P_12)`. -/
private theorem diffId (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPhi q - thetaPhi (q ^ 5) =
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) *
        qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
  have hsq := sqDiff q hq0 hq
  have hf := p71_factorization q hq0 hq
  have hFne : ramanujanTheta q (q ^ 9) ≠ 0 := f_one_nine_ne q hq0 hq
  have hP4 : qPochInf (q ^ 4) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 4 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP16 : qPochInf (q ^ 16) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 16 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP8 : qPochInf (q ^ 8) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 8 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hP12 : qPochInf (q ^ 12) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 12 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hsum : thetaPhi q + thetaPhi (q ^ 5) ≠ 0 := by
    rw [hf]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hFne) hP8) hP12
    · exact mul_ne_zero hP4 hP16
  -- Cross-multiply: (θ-θ5)·P8·P12 = 2q f37 ·P4·P16, proved by multiplying
  -- by (θ+θ5) and cancelling it.
  have hmain : (thetaPhi q - thetaPhi (q ^ 5)) *
      (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) =
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) * qPochInf (q ^ 4) (q ^ 20) *
        qPochInf (q ^ 16) (q ^ 20) := by
    apply mul_left_cancel₀ hsum
    calc
      (thetaPhi q + thetaPhi (q ^ 5)) *
          ((thetaPhi q - thetaPhi (q ^ 5)) *
            (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))
          = (thetaPhi q ^ 2 - thetaPhi (q ^ 5) ^ 2) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by ring
      _ = (4 * q * ramanujanTheta q (q ^ 9) * ramanujanTheta (q ^ 3) (q ^ 7)) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by rw [hsq]
      _ = (thetaPhi q + thetaPhi (q ^ 5)) *
            (2 * q * ramanujanTheta (q ^ 3) (q ^ 7) * qPochInf (q ^ 4) (q ^ 20) *
              qPochInf (q ^ 16) (q ^ 20)) := by
            rw [hf]
            field_simp [hFne, hP4, hP16]
            ring
  rw [eq_div_iff (mul_ne_zero hP8 hP12)]
  exact hmain

theorem entry_1_7_1_p02 (t : ℂ) (ht : t.re < 0) :
    ((thetaPhi ((Complex.exp (t)))) - (thetaPhi (((Complex.exp (t)) ^ 5)))) = (((2 * (Complex.exp ((t / 5)))) * (ramanujanTheta (((Complex.exp (t)) ^ 3)) (((Complex.exp (t)) ^ 7)))) * (ch1R ((4 * t)))) := by
  let q : ℂ := Complex.exp t
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hexp (n : ℕ) : Complex.exp ((n : ℂ) * t) = q ^ n := by
    dsimp [q]
    rw [Complex.exp_nat_mul]
  have h4t : Complex.exp (4 * t) = q ^ 4 := by simpa using hexp 4
  have h8t : Complex.exp (8 * t) = q ^ 8 := by simpa using hexp 8
  have h12t : Complex.exp (12 * t) = q ^ 12 := by simpa using hexp 12
  have h16t : Complex.exp (16 * t) = q ^ 16 := by simpa using hexp 16
  have e20 : Complex.exp (5 * (4 * t)) = q ^ 20 := by
    rw [show 5 * (4 * t) = (20 : ℂ) * t by ring]
    exact hexp 20
  have e16 : Complex.exp (4 * (4 * t)) = q ^ 16 := by
    rw [show 4 * (4 * t) = (16 : ℂ) * t by ring]
    exact h16t
  have e8 : Complex.exp (2 * (4 * t)) = q ^ 8 := by
    rw [show 2 * (4 * t) = (8 : ℂ) * t by ring]
    exact h8t
  have e12 : Complex.exp (3 * (4 * t)) = q ^ 12 := by
    rw [show 3 * (4 * t) = (12 : ℂ) * t by ring]
    exact h12t
  have hR : ch1R (4 * t) =
      Complex.exp (4 * t / 5) *
        (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
    unfold ch1R
    rw [h4t, e16, e20, e8, e12]
  have hqexp : q = Complex.exp (t / 5) * Complex.exp (t * 4 / 5) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [q]
    ring
  have hA : qPochInf (q ^ 4) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 4) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 4 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hB : qPochInf (q ^ 8) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 8) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 8 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hC : qPochInf (q ^ 12) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 12) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 12 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hD : qPochInf (q ^ 16) (q ^ 20) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 16) (q ^ 20) ≠ 0
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (p71_normPow q hq 16 (by norm_num)) (p71_normPow q hq 20 (by norm_num))
  have hf := diffId q (Complex.exp_ne_zero t) hq
  change thetaPhi q - thetaPhi (q ^ 5) =
    2 * Complex.exp (t / 5) * ramanujanTheta (q ^ 3) (q ^ 7) * ch1R (4 * t)
  rw [hR]
  rw [hf]
  field_simp [hA, hB, hC, hD]
  rw [hqexp]
  ring

end RamanujanLostNotebook.PartI


