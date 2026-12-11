-- Prove2me | Definitions.hex_f9.hex_d0.Def_RNotes_P2M_PartI_entry_1_9_1_p05
-- name    : RNotes_P2M_PartI_entry_1_9_1_p05
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T01:44:37.803502+00:00
-- url     : https://prove2.me/theorems/f9d02b89-1e90-5cbd-bcdf-d95740aa101c
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_9_1_p05
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_9_1_p05` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_9_1_p05 of the rnote repository at latest.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_1_p05`

Title: U1, V1 dissection component 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.1, p. 40, eq. (1.9.5).
Follows from: the factorization `p71_factorization_rn` (rnote's Entry 1.7.1(i)) and the product
form `p71_ch1R_prod` of `ch1R`, both from `entry_1_7_1_p05_aux` / `entry_1_7_1_p03_aux`.
-/
namespace RamanujanLostNotebook.PartI
theorem entry_1_9_1_p05 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (((2 * ((Complex.exp (((Real.log q : ℂ) / 5))) ^ 4)) * (ramanujanTheta ((-(q : ℂ))) ((-((q : ℂ) ^ 9))))) / (thetaPhi ((-((q : ℂ) ^ 5))))) = ((((thetaPhi ((-(q : ℂ)))) / (thetaPhi ((-((q : ℂ) ^ 5))))) + 1) * (ch1R ((4 * (Real.log q : ℂ))))) := by
  have hQ0 : (q:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h0)
  have hQnorm : ‖(q:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  have ht : (4 * (Real.log q : ℂ)).re < 0 := by
    have h := Real.log_neg h0 h1
    have h4 : ((4:ℂ) * (Real.log q : ℂ)).re = 4 * Real.log q := by
      rw [Complex.mul_re]; simp
    rw [show 4 * (Real.log q : ℂ) = (4:ℂ) * (Real.log q : ℂ) by ring, h4]
    nlinarith
  have hbase : Complex.exp ((Real.log q : ℂ)) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  -- The factorization (rnote Entry 1.7.1(i)) at `-q`.
  have hkey : thetaPhi (-(q:ℂ)) + thetaPhi (-((q:ℂ)^5)) =
      2 * ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9)) *
        (qPochInf ((q:ℂ)^8) ((q:ℂ)^20) * qPochInf ((q:ℂ)^12) ((q:ℂ)^20)) /
        (qPochInf ((q:ℂ)^4) ((q:ℂ)^20) * qPochInf ((q:ℂ)^16) ((q:ℂ)^20)) := by
    have hfac := p71_factorization_rn (-(q:ℂ)) (neg_ne_zero.mpr hQ0) (by rwa [norm_neg])
    rw [show (-(q:ℂ))^5 = -((q:ℂ)^5) by ring, show (-(q:ℂ))^9 = -((q:ℂ)^9) by ring,
        show (-(q:ℂ))^8 = (q:ℂ)^8 by ring, show (-(q:ℂ))^12 = (q:ℂ)^12 by ring,
        show (-(q:ℂ))^20 = (q:ℂ)^20 by ring, show (-(q:ℂ))^4 = (q:ℂ)^4 by ring,
        show (-(q:ℂ))^16 = (q:ℂ)^16 by ring] at hfac
    rw [← p71_thetaPhi_eq, ← p71_thetaPhi_eq, ← p71_ramanujanTheta_eq] at hfac
    rw [← p71_qPochInf_eq, ← p71_qPochInf_eq, ← p71_qPochInf_eq, ← p71_qPochInf_eq] at hfac
    simpa only [mul_assoc] using hfac
  -- The product form of `ch1R (4 log q)`.
  have he4 : Complex.exp (4 * (Real.log q : ℂ)) = (q:ℂ)^4 := by
    have h := p71_exp_nat (Real.log q : ℂ) 4
    rw [hbase] at h
    simpa using h
  have hR : ch1R (4 * (Real.log q : ℂ)) =
      Complex.exp (4 * (Real.log q : ℂ) / 5) *
        (qPochInf ((q:ℂ)^4) ((q:ℂ)^20) * qPochInf ((q:ℂ)^16) ((q:ℂ)^20)) /
        (qPochInf ((q:ℂ)^8) ((q:ℂ)^20) * qPochInf ((q:ℂ)^12) ((q:ℂ)^20)) := by
    have h := p71_ch1R_prod (4 * (Real.log q : ℂ)) ht
    rw [he4, show ((q:ℂ)^4)^5 = (q:ℂ)^20 by ring, show ((q:ℂ)^4)^4 = (q:ℂ)^16 by ring,
        show ((q:ℂ)^4)^2 = (q:ℂ)^8 by ring, show ((q:ℂ)^4)^3 = (q:ℂ)^12 by ring] at h
    rw [← p71_qPochInf_eq, ← p71_qPochInf_eq, ← p71_qPochInf_eq, ← p71_qPochInf_eq] at h
    exact h
  -- Non-vanishing of the theta denominator and of the base-20 products.
  have hP5 : thetaPhi (-((q:ℂ)^5)) ≠ 0 := by
    rw [p71_thetaPhi_eq]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.phiNeg_ne_zero ((q:ℂ)^5) (by
      change ‖(q:ℂ)^5‖ < 1
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hQnorm (by norm_num))
  have hAD : qPochInf ((q:ℂ)^4) ((q:ℂ)^20) * qPochInf ((q:ℂ)^16) ((q:ℂ)^20) ≠ 0 :=
    mul_ne_zero (p71_qPoch_ne (q:ℂ) hQ0 hQnorm 4 20 (by norm_num) (by norm_num))
      (p71_qPoch_ne (q:ℂ) hQ0 hQnorm 16 20 (by norm_num) (by norm_num))
  have hBC : qPochInf ((q:ℂ)^8) ((q:ℂ)^20) * qPochInf ((q:ℂ)^12) ((q:ℂ)^20) ≠ 0 :=
    mul_ne_zero (p71_qPoch_ne (q:ℂ) hQ0 hQnorm 8 20 (by norm_num) (by norm_num))
      (p71_qPoch_ne (q:ℂ) hQ0 hQnorm 12 20 (by norm_num) (by norm_num))
  have hE : (Complex.exp (((Real.log q : ℂ) / 5)))^4 = Complex.exp (4 * (Real.log q : ℂ) / 5) :=
    p71_r_pow_four (Real.log q : ℂ)
  rw [hE, hR]
  have h2F : 2 * ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9)) =
      (thetaPhi (-(q:ℂ)) + thetaPhi (-((q:ℂ)^5))) *
        (qPochInf ((q:ℂ)^4) ((q:ℂ)^20) * qPochInf ((q:ℂ)^16) ((q:ℂ)^20)) /
        (qPochInf ((q:ℂ)^8) ((q:ℂ)^20) * qPochInf ((q:ℂ)^12) ((q:ℂ)^20)) := by
    have h1 : (thetaPhi (-(q:ℂ)) + thetaPhi (-((q:ℂ)^5))) *
        (qPochInf ((q:ℂ)^4) ((q:ℂ)^20) * qPochInf ((q:ℂ)^16) ((q:ℂ)^20)) =
        2 * ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9)) *
          (qPochInf ((q:ℂ)^8) ((q:ℂ)^20) * qPochInf ((q:ℂ)^12) ((q:ℂ)^20)) := by
      have h := hkey
      rwa [eq_div_iff hAD] at h
    rw [eq_div_iff hBC]
    exact h1.symm
  rw [show 2 * Complex.exp (4 * (Real.log q : ℂ) / 5) *
        ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9))
      = Complex.exp (4 * (Real.log q : ℂ) / 5) *
        (2 * ramanujanTheta (-(q:ℂ)) (-((q:ℂ)^9))) by ring]
  rw [h2F]
  field_simp [hP5, hBC]

end RamanujanLostNotebook.PartI


