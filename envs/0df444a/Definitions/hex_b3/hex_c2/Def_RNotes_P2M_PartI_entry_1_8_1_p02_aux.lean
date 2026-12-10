-- Prove2me | Definitions.hex_b3.hex_c2.Def_RNotes_P2M_PartI_entry_1_8_1_p02_aux
-- name    : RNotes_P2M_PartI_entry_1_8_1_p02_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:18:19.301304+00:00
-- url     : https://prove2.me/theorems/b3c2c650-876c-5dc5-b162-3456e81e711f
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_8_1_p02_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_8_1_p02_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_8_1_p02_aux of the rnote repository at 2f29395f.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_44.hex_21.Def_RNotes_P2M_PartI_entry_1_7_1_p03
import Definitions.hex_bf.hex_64.Def_RNotes_P2M_PartI_entry_1_7_1_p04
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for `entry_1_8_1_p02`

The ratio `R(t)/R(2t)` in product form, and the final combination with
Entry 1.7.1 (iii) and (iv) at `t/2`.
-/
open scoped BigOperators Topology
namespace RamanujanLostNotebook.PartI

/-- `ch1R t ≠ 0` for `t.re < 0`, from the product form. -/
theorem e181_ch1R_ne (t : ℂ) (ht : t.re < 0) : ch1R t ≠ 0 := by
  obtain ⟨hq0, hq, hpow⟩ := p71_disk_data t ht
  rw [p71_ch1R_prod t ht]
  apply div_ne_zero
  · apply mul_ne_zero (Complex.exp_ne_zero _)
    apply mul_ne_zero
    · simpa using p71_qPoch_ne (Complex.exp t) hq0 hq 1 5 (by norm_num) (by norm_num)
    · exact p71_qPoch_ne (Complex.exp t) hq0 hq 4 5 (by norm_num) (by norm_num)
  · apply mul_ne_zero
    · exact p71_qPoch_ne (Complex.exp t) hq0 hq 2 5 (by norm_num) (by norm_num)
    · exact p71_qPoch_ne (Complex.exp t) hq0 hq 3 5 (by norm_num) (by norm_num)

/-- `f(q,q^4) ≠ 0` for `q` in the disk, from the product form. -/
theorem e181_theta_qq4_ne (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 4) ≠ 0 := by
  rw [p93_theta_qq4 q hq0 hq]
  apply div_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · exact p71_qPoch_ne q hq0 hq 2 10 (by norm_num) (by norm_num)
        · exact p71_qPoch_ne q hq0 hq 8 10 (by norm_num) (by norm_num)
      · exact p71_qPoch_ne q hq0 hq 5 10 (by norm_num) (by norm_num)
    · exact p71_qPoch_ne q hq0 hq 10 10 (by norm_num) (by norm_num)
  · exact mul_ne_zero
      (by simpa using p71_qPoch_ne q hq0 hq 1 5 (by norm_num) (by norm_num))
      (p71_qPoch_ne q hq0 hq 4 5 (by norm_num) (by norm_num))

/-- The ratio `ch1R t / ch1R (2*t)` equals
`f(q^2,q^3) / (exp(t/5) * f(q,q^4))`, with `q = exp t`. -/
theorem e181_Rratio (t : ℂ) (ht : t.re < 0) :
    ch1R t / ch1R (2 * t) =
      ramanujanTheta ((Complex.exp t)^2) ((Complex.exp t)^3) /
        (Complex.exp (t/5) * ramanujanTheta (Complex.exp t) ((Complex.exp t)^4)) := by
  let q : ℂ := Complex.exp t
  obtain ⟨hq0, hq, hpow⟩ := p71_disk_data t ht
  have ht2 : (2 * t).re < 0 := by
    have h : (2 * t).re = 2 * t.re := by simp [Complex.mul_re]
    linarith
  -- the exponential arguments, rewritten to powers of `q`
  have e2 : Complex.exp (2 * t) = q ^ 2 := by simpa [q] using p71_exp_nat t 2
  have e10 : Complex.exp (5 * (2 * t)) = q ^ 10 := by
    rw [show (5:ℂ) * (2 * t) = (10:ℂ) * t by ring]
    simpa [q] using p71_exp_nat t 10
  have e8 : Complex.exp (4 * (2 * t)) = q ^ 8 := by
    rw [show (4:ℂ) * (2 * t) = (8:ℂ) * t by ring]
    simpa [q] using p71_exp_nat t 8
  have e4 : Complex.exp (2 * (2 * t)) = q ^ 4 := by
    rw [show (2:ℂ) * (2 * t) = (4:ℂ) * t by ring]
    simpa [q] using p71_exp_nat t 4
  have e6 : Complex.exp (3 * (2 * t)) = q ^ 6 := by
    rw [show (3:ℂ) * (2 * t) = (6:ℂ) * t by ring]
    simpa [q] using p71_exp_nat t 6
  have e1 : Complex.exp ((2 * t) / 5) = (Complex.exp (t/5))^2 := by
    rw [show (2 * t) / 5 = (2:ℂ) * (t/5) by ring]
    simpa using p71_exp_nat (t/5) 2
  have hR1 : ch1R t = Complex.exp (t/5) *
      (RNotes.qPochhammerInfinity q (q^5) * RNotes.qPochhammerInfinity (q^4) (q^5)) /
      (RNotes.qPochhammerInfinity (q^2) (q^5) * RNotes.qPochhammerInfinity (q^3) (q^5)) := by
    have h := p71_ch1R_prod t ht
    simpa [q] using h
  have hR2 : ch1R (2 * t) = (Complex.exp (t/5))^2 *
      (RNotes.qPochhammerInfinity (q^2) (q^10) * RNotes.qPochhammerInfinity (q^8) (q^10)) /
      (RNotes.qPochhammerInfinity (q^4) (q^10) * RNotes.qPochhammerInfinity (q^6) (q^10)) := by
    have h := p71_ch1R_prod (2 * t) ht2
    rw [e1, e2] at h
    rw [show (q^2)^5 = q^10 by ring, show (q^2)^4 = q^8 by ring,
        show (q^2)^2 = q^4 by ring, show (q^2)^3 = q^6 by ring] at h
    simpa using h
  have hf1 : ramanujanTheta (q^2) (q^3) =
      RNotes.qPochhammerInfinity (q^4) (q^10) *
        RNotes.qPochhammerInfinity (q^6) (q^10) *
          RNotes.qPochhammerInfinity (q^5) (q^10) *
            RNotes.qPochhammerInfinity (q^10) (q^10) /
        (RNotes.qPochhammerInfinity (q^2) (q^5) *
          RNotes.qPochhammerInfinity (q^3) (q^5)) := p93_theta_q2q3 q hq0 hq
  have hf2 : ramanujanTheta q (q^4) =
      RNotes.qPochhammerInfinity (q^2) (q^10) *
        RNotes.qPochhammerInfinity (q^8) (q^10) *
          RNotes.qPochhammerInfinity (q^5) (q^10) *
            RNotes.qPochhammerInfinity (q^10) (q^10) /
        (RNotes.qPochhammerInfinity q (q^5) *
          RNotes.qPochhammerInfinity (q^4) (q^5)) := p93_theta_qq4 q hq0 hq
  have hp (a : ℕ) (b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      RNotes.qPochhammerInfinity (q^a) (q^b) ≠ 0 := p71_qPoch_ne q hq0 hq a b ha hb
  have h1 : RNotes.qPochhammerInfinity q (q^5) ≠ 0 := by
    simpa using hp 1 5 (by norm_num) (by norm_num)
  have h2 : RNotes.qPochhammerInfinity (q^2) (q^5) ≠ 0 := hp 2 5 (by norm_num) (by norm_num)
  have h3 : RNotes.qPochhammerInfinity (q^3) (q^5) ≠ 0 := hp 3 5 (by norm_num) (by norm_num)
  have h4 : RNotes.qPochhammerInfinity (q^4) (q^5) ≠ 0 := hp 4 5 (by norm_num) (by norm_num)
  have h5 : RNotes.qPochhammerInfinity (q^5) (q^10) ≠ 0 := hp 5 10 (by norm_num) (by norm_num)
  have h6 : RNotes.qPochhammerInfinity (q^6) (q^10) ≠ 0 := hp 6 10 (by norm_num) (by norm_num)
  have h8 : RNotes.qPochhammerInfinity (q^8) (q^10) ≠ 0 := hp 8 10 (by norm_num) (by norm_num)
  have h10 : RNotes.qPochhammerInfinity (q^10) (q^10) ≠ 0 := hp 10 10 (by norm_num) (by norm_num)
  have hr : Complex.exp (t/5) ≠ 0 := Complex.exp_ne_zero _
  change ch1R t / ch1R (2 * t) =
    ramanujanTheta (q^2) (q^3) / (Complex.exp (t/5) * ramanujanTheta q (q^4))
  rw [hR1, hR2, hf1, hf2]
  field_simp [h1, h2, h3, h4, h5, h6, h8, h10, hr]

/-- Entry 1.8.1 (ii). -/
theorem e181_main (t : ℂ) (ht : t.re < 0)
    (hden1 : thetaPsi ((Complex.exp t)^5) ≠ 0)
    (hden2 : 1 - ((ch1R (t/2))^2 * ch1R t / ch1R (2*t)) ≠ 0) :
    thetaPsi (Complex.exp t) / (Complex.exp (t/2) * thetaPsi ((Complex.exp t)^5)) =
      (1 + ((ch1R (t/2))^2 * ch1R t / ch1R (2*t))) /
        (1 - ((ch1R (t/2))^2 * ch1R t / ch1R (2*t))) := by
  let q : ℂ := Complex.exp t
  let E : ℂ := Complex.exp (t/10)
  let F23 : ℂ := ramanujanTheta (q^2) (q^3)
  let F14 : ℂ := ramanujanTheta q (q^4)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero t
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have ht2 : (t/2).re < 0 := by
    have h : (t/2).re = t.re / 2 := by
      rw [div_eq_mul_inv, Complex.mul_re]
      simp
      ring
    linarith
  have hE0 : E ≠ 0 := by dsimp [E]; exact Complex.exp_ne_zero _
  have hR20 : ch1R (t/2) ≠ 0 := e181_ch1R_ne (t/2) ht2
  have hF140 : F14 ≠ 0 := by dsimp [F14]; exact e181_theta_qq4_ne q hq0 hq
  have hq2 : (Complex.exp (t/2))^2 = q := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [q]
    ring
  have hq4 : (Complex.exp (t/2))^4 = q^2 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((4:ℕ):ℂ)*(t/2) = (2:ℂ)*t by push_cast; ring]
    simpa [q] using p71_exp_nat t 2
  have hq6 : (Complex.exp (t/2))^6 = q^3 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((6:ℕ):ℂ)*(t/2) = (3:ℂ)*t by push_cast; ring]
    simpa [q] using p71_exp_nat t 3
  have hq8 : (Complex.exp (t/2))^8 = q^4 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((8:ℕ):ℂ)*(t/2) = (4:ℂ)*t by push_cast; ring]
    simpa [q] using p71_exp_nat t 4
  have hq10 : (Complex.exp (t/2))^10 = q^5 := by
    rw [← Complex.exp_nat_mul]
    rw [show ((10:ℕ):ℂ)*(t/2) = (5:ℂ)*t by push_cast; ring]
    simpa [q] using p71_exp_nat t 5
  have hE : Complex.exp ((t/2)/5) = E := by
    dsimp [E]
    congr 1
    ring
  have hE2 : Complex.exp (t/5) = E^2 := by
    dsimp [E]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hminus : thetaPsi q - Complex.exp (t/2) * thetaPsi (q^5) =
      F23 * ch1R (t/2) / E := by
    have h := entry_1_7_1_p04 (t/2) ht2
    rw [hq2, hq10, hq4, hq6, hE] at h
    simpa [F23] using h
  have hplus : thetaPsi q + Complex.exp (t/2) * thetaPsi (q^5) =
      E * F14 / ch1R (t/2) := by
    have h := entry_1_7_1_p03 (t/2) ht2
    rw [hq2, hq10, hq8, hE] at h
    simpa [F14] using h
  have hR : ch1R t / ch1R (2*t) = F23 / (E^2 * F14) := by
    have h := e181_Rratio t ht
    rw [hE2] at h
    simpa [q, F23, F14] using h
  have hratio : (ch1R (t/2))^2 * ch1R t / ch1R (2*t) =
      (ch1R (t/2))^2 * (F23 / (E^2 * F14)) := by
    rw [mul_div_assoc, hR]
  have hcross : thetaPsi q - Complex.exp (t/2) * thetaPsi (q^5) =
      ((ch1R (t/2))^2 * ch1R t / ch1R (2*t)) *
        (thetaPsi q + Complex.exp (t/2) * thetaPsi (q^5)) := by
    rw [hminus, hplus, hratio]
    field_simp [hE0, hR20, hF140]
  have hS0 : Complex.exp (t/2) * thetaPsi (q^5) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (by simpa [q] using hden1)
  have hnu0 : 1 - ((ch1R (t/2))^2 * ch1R t / ch1R (2*t)) ≠ 0 := hden2
  change thetaPsi q / (Complex.exp (t/2) * thetaPsi (q^5)) =
    (1 + ((ch1R (t/2))^2 * ch1R t / ch1R (2*t))) /
      (1 - ((ch1R (t/2))^2 * ch1R t / ch1R (2*t)))
  rw [div_eq_div_iff hS0 hnu0]
  linear_combination hcross

end RamanujanLostNotebook.PartI


