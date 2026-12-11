-- Prove2me | Definitions.hex_14.hex_43.Def_RNotes_P2M_PartI_entry_1_8_1_p01
-- name    : RNotes_P2M_PartI_entry_1_8_1_p01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:45:43.282291+00:00
-- url     : https://prove2.me/theorems/14431e12-421b-5b04-89e3-56b8398536b1
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_8_1_p01
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_8_1_p01` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_8_1_p01 of the rnote repository at latest.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_07.hex_59.Def_RNotes_P2M_PartI_entry_1_8_1_p01_aux
import Definitions.hex_fe.hex_a2.Def_RNotes_P2M_PartI_entry_1_7_1_p01
import Definitions.hex_97.hex_90.Def_RNotes_P2M_PartI_entry_1_7_1_p02
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_8_1_p01`

Title: Phi ratio in mu.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.1, p. 33, eq. (i).
Follows from: Entry 1.7.1 (i) and (ii) (`p71_factorization` and `entry_1_7_1_p02`),
the product form of `ch1R` (`p71_ch1R_prod`), and the cross-multiplied product ratio
`p81_prod_ratio` from `entry_1_8_1_p01_aux`.
-/
namespace RamanujanLostNotebook.PartI

theorem entry_1_8_1_p01 (t : ℂ) (ht : t.re < 0) (hden1 : (thetaPhi (((Complex.exp (t)) ^ 5))) ≠ 0) (hden2 : (1 - ((ch1R (t)) * (ch1R ((4 * t))))) ≠ 0) :
    ((thetaPhi ((Complex.exp (t)))) / (thetaPhi (((Complex.exp (t)) ^ 5)))) = ((1 + ((ch1R (t)) * (ch1R ((4 * t))))) / (1 - ((ch1R (t)) * (ch1R ((4 * t)))))) := by
  let q : ℂ := Complex.exp t
  have hq0 : q ≠ 0 := Complex.exp_ne_zero t
  have hq : ‖q‖ < 1 := by
    change ‖Complex.exp t‖ < 1
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hqeq : q = Complex.exp t := rfl
  have hqexp : Complex.exp (t / 5) * Complex.exp (4 * t / 5) = q := by
    rw [← Complex.exp_add]
    congr 1
    ring
  -- Non-vanishing of the base-5 and base-20 products.
  have hQ1 : qPochInf q (q ^ 5) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 1 5 (by norm_num) (by norm_num)
  have hQ2 : qPochInf (q ^ 2) (q ^ 5) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 2 5 (by norm_num) (by norm_num)
  have hQ3 : qPochInf (q ^ 3) (q ^ 5) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 3 5 (by norm_num) (by norm_num)
  have hQ4 : qPochInf (q ^ 4) (q ^ 5) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 4 5 (by norm_num) (by norm_num)
  have hP4 : qPochInf (q ^ 4) (q ^ 20) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 4 20 (by norm_num) (by norm_num)
  have hP8 : qPochInf (q ^ 8) (q ^ 20) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 8 20 (by norm_num) (by norm_num)
  have hP12 : qPochInf (q ^ 12) (q ^ 20) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 12 20 (by norm_num) (by norm_num)
  have hP16 : qPochInf (q ^ 16) (q ^ 20) ≠ 0 := by
    rw [p71_qPochInf_eq]; simpa using p71_qPoch_ne q hq0 hq 16 20 (by norm_num) (by norm_num)
  -- The product form of `ch1R t`.
  have hR1 : ch1R t =
      Complex.exp (t / 5) *
        (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
          (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5)) := by
    have h1t : Complex.exp t = q := rfl
    have h2t : Complex.exp (2 * t) = q ^ 2 := by simpa [q] using p71_exp_nat t 2
    have h3t : Complex.exp (3 * t) = q ^ 3 := by simpa [q] using p71_exp_nat t 3
    have h4t : Complex.exp (4 * t) = q ^ 4 := by simpa [q] using p71_exp_nat t 4
    have h5t : Complex.exp (5 * t) = q ^ 5 := by
      rw [show 5 * t = (5 : ℂ) * t by ring]
      simpa [q] using p71_exp_nat t 5
    unfold ch1R
    rw [h1t, h2t, h3t, h4t, h5t]
  -- The product form of `ch1R (4 t)`.
  have hR4 : ch1R (4 * t) =
      Complex.exp (4 * t / 5) *
        (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
    have h4t : Complex.exp (4 * t) = q ^ 4 := by simpa [q] using p71_exp_nat t 4
    have e16 : Complex.exp (4 * (4 * t)) = q ^ 16 := by
      rw [show 4 * (4 * t) = (16 : ℂ) * t by ring]
      simpa [q] using p71_exp_nat t 16
    have e20 : Complex.exp (5 * (4 * t)) = q ^ 20 := by
      rw [show 5 * (4 * t) = (20 : ℂ) * t by ring]
      simpa [q] using p71_exp_nat t 20
    have e8 : Complex.exp (2 * (4 * t)) = q ^ 8 := by
      rw [show 2 * (4 * t) = (8 : ℂ) * t by ring]
      simpa [q] using p71_exp_nat t 8
    have e12 : Complex.exp (3 * (4 * t)) = q ^ 12 := by
      rw [show 3 * (4 * t) = (12 : ℂ) * t by ring]
      simpa [q] using p71_exp_nat t 12
    unfold ch1R
    rw [h4t, e16, e20, e8, e12]
  -- Entry 1.7.1 (i): the sum form.
  have hS : thetaPhi q + thetaPhi (q ^ 5) =
      2 * ramanujanTheta q (q ^ 9) *
        (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) /
          (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) := by
    simpa only [mul_assoc] using p71_factorization q hq0 hq
  -- Entry 1.7.1 (ii): the difference form.
  have hDform : thetaPhi q - thetaPhi (q ^ 5) =
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) *
        (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
    have h := entry_1_7_1_p02 t ht
    rw [hR4] at h
    rw [← hqeq] at h
    calc
      thetaPhi q - thetaPhi (q ^ 5)
          = 2 * Complex.exp (t / 5) * ramanujanTheta (q ^ 3) (q ^ 7) *
              ((Complex.exp (4 * t / 5) *
                (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20))) /
                  (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))) := h
      _ = (2 * ramanujanTheta (q ^ 3) (q ^ 7) *
              ((qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
                (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))) *
              (Complex.exp (t / 5) * Complex.exp (4 * t / 5)) := by ring
      _ = 2 * q * ramanujanTheta (q ^ 3) (q ^ 7) *
              (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
                (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) := by
                rw [hqexp]; ring
  -- The product `ch1R t * ch1R (4 t)`.
  have hRprod : ch1R t * ch1R (4 * t) =
      q * ((qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
            (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) *
        ((qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))) := by
    rw [hR1, hR4]
    calc
      (Complex.exp (t / 5) * (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
            (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) *
        (Complex.exp (4 * t / 5) *
          (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
            (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))
          = (Complex.exp (t / 5) * Complex.exp (4 * t / 5)) *
              (((qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
                (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) *
               ((qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
                (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))) := by ring
      _ = q * ((qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
                (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) *
            ((qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))) := by
              rw [hqexp]; ring
  -- The ratio `f(q^3,q^7)/f(q,q^9)` in product form.
  have hkey : ramanujanTheta (q ^ 3) (q ^ 7) *
        (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
          (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) =
      ramanujanTheta q (q ^ 9) *
        (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
          (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5)) := by
    have hp := p81_prod_ratio q hq0 hq
    field_simp [hQ1, hQ2, hQ3, hQ4, hP4, hP8, hP12, hP16]
    linear_combination hp
  -- Hence `θ(q) - θ(q^5) = μ (θ(q) + θ(q^5))`.
  have hrel : thetaPhi q - thetaPhi (q ^ 5) =
      (ch1R t * ch1R (4 * t)) * (thetaPhi q + thetaPhi (q ^ 5)) := by
    rw [hDform, hS, hRprod]
    calc
      2 * q * ramanujanTheta (q ^ 3) (q ^ 7) *
          (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
            (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))
          = 2 * q * (ramanujanTheta (q ^ 3) (q ^ 7) *
              (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
                (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20))) := by ring
      _ = 2 * q * (ramanujanTheta q (q ^ 9) *
              (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
                (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by rw [hkey]
      _ = (q * ((qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5)) /
                (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) *
              ((qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20)) /
                (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)))) *
            (2 * ramanujanTheta q (q ^ 9) *
              (qPochInf (q ^ 8) (q ^ 20) * qPochInf (q ^ 12) (q ^ 20)) /
                (qPochInf (q ^ 4) (q ^ 20) * qPochInf (q ^ 16) (q ^ 20))) := by
              field_simp [hQ1, hQ2, hQ3, hQ4, hP4, hP8, hP12, hP16]
  -- Solve for the ratio.
  have hrel' : thetaPhi q * (1 - ch1R t * ch1R (4 * t)) =
      thetaPhi (q ^ 5) * (1 + ch1R t * ch1R (4 * t)) := by
    linear_combination hrel
  rw [div_eq_div_iff hden1 hden2]
  rw [hrel']
  ring

end RamanujanLostNotebook.PartI


