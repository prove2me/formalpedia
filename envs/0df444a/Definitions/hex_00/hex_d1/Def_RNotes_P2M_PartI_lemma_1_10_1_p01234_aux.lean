-- Prove2me | Definitions.hex_00.hex_d1.Def_RNotes_P2M_PartI_lemma_1_10_1_p01234_aux
-- name    : RNotes_P2M_PartI_lemma_1_10_1_p01234_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:00:00.095074+00:00
-- url     : https://prove2.me/theorems/00d11233-4e0e-5196-8002-c902ea25dd65
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_1_10_1_p01234_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_1_10_1_p01234_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_1_10_1_p01234_aux of the rnote repository at d8d674d3.

import Definitions.hex_d1.hex_2c.Def_RNotes_P2M_PartI_lemma_1_10_1_p05
import Definitions.hex_1e.hex_92.Def_RNotes_P2M_PartI_lemma_1_10_1_p06
import Definitions.hex_f1.hex_13.Def_RNotes_P2M_PartI_entry_1_10_1_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Shared lemmas for `lemma_1_10_1_p01`–`p04` (the conjugate radical identities at
`v = ch1R (3 log q)`, `rho = eulerF(q^3)^2/(q eulerF(q^15)^2)`).
No node header: this is a helper module.
-/
namespace RamanujanLostNotebook.PartI
namespace Lemma1101P01234Aux

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open Entry1101Aux
open scoped ComplexConjugate

noncomputable section

/-- `ch1R (3 log q)` is the cast of the real `R (q^3)`. -/
lemma v_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (3*(Real.log q:ℂ)) = (R (q^3) : ℂ) := by
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hlog : (3:ℂ)*(Real.log q:ℂ) = (Real.log (q^3):ℂ) := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog]
  exact e182_R_bridge (q^3) h30 h31

/-- The `rho` factor is the cast of the real `E(q^3)^2/(q E(q^15)^2)`. -/
lemma rho_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    eulerF ((q:ℂ)^3)^2 / ((q:ℂ) * eulerF ((q:ℂ)^15)^2) =
      ((E (q^3)^2/(q*E (q^15)^2) : ℝ) : ℂ) := by
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have h150 : 0 < q^15 := pow_pos h0 15
  have h151 : q^15 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq3 : ((q:ℂ)^3) = ((q^3:ℝ):ℂ) := by push_cast; ring
  have hq15 : ((q:ℂ)^15) = ((q^15:ℝ):ℂ) := by push_cast; ring
  rw [hq3, hq15, E_bridge (q^3) h30 h31, E_bridge (q^15) h150 h151]
  push_cast
  ring

/-- `omega + omega^2 = -1`. -/
lemma omega_add_sq :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 = -1 := by
  rw [omega_value]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im] <;>
    ring_nf <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

/-- `omega^3 = 1`. -/
lemma omega_cube :
    (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^3 = 1 := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I 1 using 2
  ring

/-- `conj omega = omega^2`. -/
lemma omega_conj :
    conj (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)) =
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 := by
  rw [omega_value]
  apply Complex.ext <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.conj_ofNat] <;>
    ring_nf <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

/-- `A2 = conj A1`, where
`A1 = 1/v^6 - (8+4*rho*omega)/v`, `A2 = 1/v^6 - (8+4*rho*omega^2)/v`. -/
lemma conj_eq (v rho : ℝ) :
    (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))/(v:ℂ)) =
      conj (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)) := by
  simp only [map_sub, map_div₀, map_add, map_mul, map_pow, map_one, map_ofNat,
    Complex.conj_ofReal]
  rw [omega_conj]

/-- `A1.im < 0` for positive real `v, rho`. -/
lemma im_neg (v rho : ℝ) (hv : 0 < v) (hrho : 0 < rho) :
    (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)).im < 0 := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hdecomp : (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ))
      = ((1/v^6 - 8/v : ℝ):ℂ) - ((4*rho/v : ℝ):ℂ) *
          Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) := by
    push_cast
    field_simp [hv0]
    ring
  have hA1form : (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ))
      = ((1/v^6 - 8/v + 2*rho/v : ℝ):ℂ) + ((-2*rho*Real.sqrt 3/v : ℝ):ℂ) * Complex.I := by
    rw [hdecomp, omega_value]
    push_cast
    field_simp [hv0]
    ring
  rw [hA1form, Complex.add_im]
  have h1 : (((1/v^6 - 8/v + 2*rho/v : ℝ):ℂ)).im = 0 := Complex.ofReal_im _
  have h2 : ((((-2*rho*Real.sqrt 3/v : ℝ):ℂ) * Complex.I).im)
      = -(2*rho*Real.sqrt 3/v) := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h1, h2]
  have hpos : 0 < 2*rho*Real.sqrt 3/v := by positivity
  linarith

/-- `A1 + A2 = B`, where `B = 2/v^6 - 16/v + 4*rho/v`. -/
lemma sum_eq (v rho : ℝ) (hv : 0 < v) :
    (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)) +
      (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))/(v:ℂ))
      = 2/(v:ℂ)^6 - 16/(v:ℂ) + 4*(rho:ℂ)/(v:ℂ) := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hAB : (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))) +
      (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))
      = 16 - 4*(rho:ℂ) := by
    have hw := omega_add_sq
    have h1 : Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
        (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 + 1 = 0 := by rw [hw]; ring
    have h : (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))) +
        (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))
        - (16 - 4*(rho:ℂ)) =
        4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
          (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 + 1) := by ring
    have hz : (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))) +
        (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))
        - (16 - 4*(rho:ℂ)) = 0 := by rw [h, h1]; ring
    exact sub_eq_zero.mp hz
  calc (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)) +
        (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))/(v:ℂ))
      = 2/(v:ℂ)^6 - ((8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))) +
          (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2)))/(v:ℂ) := by
        field_simp [hv0]; ring
    _ = 2/(v:ℂ)^6 - (16 - 4*(rho:ℂ))/(v:ℂ) := by rw [hAB]
    _ = 2/(v:ℂ)^6 - 16/(v:ℂ) + 4*(rho:ℂ)/(v:ℂ) := by
        field_simp [hv0]; ring

/-- `A1 * A2 = a^2 + a*(4*rho/v) + 16*rho^2/v^2`, where `a = 1/v^6 - 8/v`. -/
lemma prod_eq (v rho : ℝ) (hv : 0 < v) :
    (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)) *
      (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))/(v:ℂ))
      = (1/(v:ℂ)^6 - 8/(v:ℂ))^2 + (1/(v:ℂ)^6 - 8/(v:ℂ))*(4*(rho:ℂ)/(v:ℂ)) +
        16*(rho:ℂ)^2/(v:ℂ)^2 := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have h1 : (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)))/(v:ℂ)) =
      (1/(v:ℂ)^6 - 8/(v:ℂ)) - (4*(rho:ℂ)/(v:ℂ))*
        Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) := by
    field_simp [hv0]; ring
  have h2 : (1/(v:ℂ)^6 - (8+4*(rho:ℂ)*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2))/(v:ℂ)) =
      (1/(v:ℂ)^6 - 8/(v:ℂ)) - (4*(rho:ℂ)/(v:ℂ))*
        (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 := by
    field_simp [hv0]; ring
  rw [h1, h2]
  set a : ℂ := 1/(v:ℂ)^6 - 8/(v:ℂ) with ha
  set b : ℂ := 4*(rho:ℂ)/(v:ℂ) with hb
  have hkey : (a - b*Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)) *
      (a - b*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2) =
      a^2 + a*b + b^2 - a*b*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
        (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 + 1) +
        b^2*((Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^3 - 1) := by ring
  rw [hkey]
  have hsum0 : Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 + 1 = 0 := by
    rw [omega_add_sq]; ring
  have hcube0 : (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^3 - 1 = 0 := by
    rw [omega_cube]; ring
  rw [hsum0, hcube0]
  rw [ha, hb]
  field_simp [hv0]
  ring

end
end Lemma1101P01234Aux
end RamanujanLostNotebook.PartI


