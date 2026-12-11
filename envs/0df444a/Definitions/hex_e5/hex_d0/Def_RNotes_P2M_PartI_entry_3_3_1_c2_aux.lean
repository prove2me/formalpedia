-- Prove2me | Definitions.hex_e5.hex_d0.Def_RNotes_P2M_PartI_entry_3_3_1_c2_aux
-- name    : RNotes_P2M_PartI_entry_3_3_1_c2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:39:56.235268+00:00
-- url     : https://prove2.me/theorems/e5d08a24-5f8b-5092-9448-4fe31b2bc354
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_3_1_c2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_3_1_c2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_3_1_c2_aux of the rnote repository at latest.

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for Entry 3.3.1(c2) (real cube form).

The twisted Euler/phi product identities and the key identity
`(1 - 8 G(x)^3) phi(-x^9)^4 = phi(-x^3)^4`, copied from the proof of
Theorem 3.3.1(c) (whose local `have`s are not citable).
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter03.RRDegreeThreeTheta

set_option maxHeartbeats 2000000

noncomputable section

/-- The primitive cube root of unity `ω = (-1 + i√3)/2`. -/
noncomputable def e331c2_omega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma e331c2_omega_pow3 : e331c2_omega^3 = 1 := by
  have hsqrt : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hs : e331c2_omega^2 + e331c2_omega + 1 = 0 := by
    dsimp [e331c2_omega]
    calc
      _ = (Complex.I^2*((Real.sqrt 3 : ℝ) : ℂ)^2+3)/4 := by ring
      _ = 0 := by rw [Complex.I_sq,hsqrt]; norm_num
  linear_combination (e331c2_omega-1)*hs

lemma e331c2_omega_sq_add : e331c2_omega^2 + e331c2_omega + 1 = 0 := by
  have hsqrt : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  dsimp [e331c2_omega]
  calc
    _ = (Complex.I^2*((Real.sqrt 3 : ℝ) : ℂ)^2+3)/4 := by ring
    _ = 0 := by rw [Complex.I_sq,hsqrt]; norm_num

lemma e331c2_omega_ne : e331c2_omega ≠ 0 := by
  intro h
  have h3 := e331c2_omega_pow3
  rw [h] at h3
  norm_num at h3

lemma e331c2_omega_norm : ‖e331c2_omega‖ = 1 := by
  have h : ‖e331c2_omega‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    dsimp [e331c2_omega]
    rw [show ((-1 + Complex.I * Real.sqrt 3) / 2 : ℂ) = ((-1/2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    rw [Complex.normSq_add_mul_I]
    have hsq : ((Real.sqrt 3 / 2 : ℝ))^2 = 3/4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    rw [hsq]
    norm_num
  have hnonneg : 0 ≤ ‖e331c2_omega‖ := norm_nonneg _
  nlinarith [h, hnonneg]

/-- Gauss form of `φ(-y)`: `φ(-y) E(y²) = E(y)²`. -/
lemma e331c2_phi_mul_eulerF_sq (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
    phi (-y) * eulerF (y^2) = eulerF y ^ 2 := by
  have hphi : phi (-y) = (RNotes.qPochhammerInfinity y (y^2))^2 *
      RNotes.qPochhammerInfinity (y^2) (y^2) := by
    rw [phi_eq_theta (-y) (neg_ne_zero.mpr hy0)]
    have hjtp := p71_jtpNeg y hy0 hy 1 1 (by norm_num)
    rw [show y^1 = y by ring, show y^(1+1) = y^2 by norm_num] at hjtp
    rw [hjtp]
    ring
  have hE : eulerF y = RNotes.qPochhammerInfinity y (y^2) *
      RNotes.qPochhammerInfinity (y^2) (y^2) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity, RNotes.qPochhammerInfinity_even_odd y y hy]
    rw [show y * y = y^2 by ring]
  have hE2 : eulerF (y^2) = RNotes.qPochhammerInfinity (y^2) (y^2) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
  rw [hphi, hE, hE2]
  ring

/-- Twisted Euler product: `E(x)E(ωx)E(ω²x)E(x^9) = E(x^3)^4`. -/
lemma e331c2_hC4gen (x : ℂ) (hx : ‖x‖ < 1) :
    eulerF x * eulerF (e331c2_omega*x) * eulerF (e331c2_omega^2*x) * eulerF (x^9) = eulerF (x^3)^4 := by
  have hx3 : ‖x^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hE (y : ℂ) : eulerF y = RNotes.qPochhammerInfinity y y := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
  have hsplit (y : ℂ) (hy : ‖y‖ < 1) :
      RNotes.qPochhammerInfinity y y =
        RNotes.qPochhammerInfinity y (y^3) *
        RNotes.qPochhammerInfinity (y^2) (y^3) *
        RNotes.qPochhammerInfinity (y^3) (y^3) := by
    have h := qp_split3 y y hy
    rw [show y*y = y^2 by ring, show y*y^2 = y^3 by ring] at h
    exact h
  have h1 : RNotes.qPochhammerInfinity x x =
      RNotes.qPochhammerInfinity x (x^3) *
      RNotes.qPochhammerInfinity (x^2) (x^3) *
      RNotes.qPochhammerInfinity (x^3) (x^3) := hsplit x hx
  have h2 : RNotes.qPochhammerInfinity (e331c2_omega*x) (e331c2_omega*x) =
      RNotes.qPochhammerInfinity (e331c2_omega*x) (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega^2*x^2) (x^3) *
      RNotes.qPochhammerInfinity (x^3) (x^3) := by
    have h := hsplit (e331c2_omega*x) (by rw [norm_mul, e331c2_omega_norm]; simpa using hx)
    rw [show (e331c2_omega*x)^3 = x^3 by rw [mul_pow, e331c2_omega_pow3, one_mul],
      show (e331c2_omega*x)^2 = e331c2_omega^2*x^2 by rw [mul_pow]] at h
    exact h
  have h3 : RNotes.qPochhammerInfinity (e331c2_omega^2*x) (e331c2_omega^2*x) =
      RNotes.qPochhammerInfinity (e331c2_omega^2*x) (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega*x^2) (x^3) *
      RNotes.qPochhammerInfinity (x^3) (x^3) := by
    have hω2norm : ‖e331c2_omega^2‖ = 1 := by
      rw [norm_pow, e331c2_omega_norm]; norm_num
    have hω6 : e331c2_omega^6 = 1 := by
      rw [show e331c2_omega^6 = (e331c2_omega^3)^2 by ring, e331c2_omega_pow3, one_pow]
    have hω4 : e331c2_omega^4 = e331c2_omega := by
      rw [show e331c2_omega^4 = e331c2_omega^3 * e331c2_omega by ring, e331c2_omega_pow3, one_mul]
    have h3cube : (e331c2_omega^2*x)^3 = x^3 := by
      rw [mul_pow, show (e331c2_omega^2)^3 = 1 by
        rw [← pow_mul, show 2*3 = 6 by norm_num, hω6], one_mul]
    have h3sq : (e331c2_omega^2*x)^2 = e331c2_omega*x^2 := by
      rw [mul_pow, show (e331c2_omega^2)^2 = e331c2_omega by
        rw [← pow_mul, show 2*2 = 4 by norm_num, hω4]]
    have h := hsplit (e331c2_omega^2*x) (by rw [norm_mul, hω2norm]; simpa using hx)
    rw [h3cube, h3sq] at h
    exact h
  have hc1 : RNotes.qPochhammerInfinity x (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega*x) (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega^2*x) (x^3) =
      RNotes.qPochhammerInfinity (x^3) (x^9) := by
    have h := qp_cube x (x^3) e331c2_omega hx3 e331c2_omega_pow3 e331c2_omega_sq_add
    rw [show (x^3)^3 = x^9 by ring] at h
    exact h
  have hc2 : RNotes.qPochhammerInfinity (x^2) (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega^2*x^2) (x^3) *
      RNotes.qPochhammerInfinity (e331c2_omega*x^2) (x^3) =
      RNotes.qPochhammerInfinity (x^6) (x^9) := by
    have h := qp_cube (x^2) (x^3) e331c2_omega hx3 e331c2_omega_pow3 e331c2_omega_sq_add
    rw [show (x^2)^3 = x^6 by ring, show (x^3)^3 = x^9 by ring,
      show e331c2_omega*(x^2) = e331c2_omega*x^2 by ring, show e331c2_omega^2*(x^2) = e331c2_omega^2*x^2 by ring] at h
    calc
      RNotes.qPochhammerInfinity (x^2) (x^3) *
          RNotes.qPochhammerInfinity (e331c2_omega^2*x^2) (x^3) *
          RNotes.qPochhammerInfinity (e331c2_omega*x^2) (x^3)
          = RNotes.qPochhammerInfinity (x^2) (x^3) *
            RNotes.qPochhammerInfinity (e331c2_omega*x^2) (x^3) *
            RNotes.qPochhammerInfinity (e331c2_omega^2*x^2) (x^3) := by ring
      _ = RNotes.qPochhammerInfinity (x^6) (x^9) := h
  have hs3 : RNotes.qPochhammerInfinity (x^3) (x^3) =
      RNotes.qPochhammerInfinity (x^3) (x^9) *
      RNotes.qPochhammerInfinity (x^6) (x^9) *
      RNotes.qPochhammerInfinity (x^9) (x^9) := by
    have h := qp_split3 (x^3) (x^3) hx3
    rw [show x^3*x^3 = x^6 by ring, show x^3*(x^3)^2 = x^9 by ring,
      show (x^3)^3 = x^9 by ring] at h
    exact h
  rw [hE x, hE (e331c2_omega*x), hE (e331c2_omega^2*x), hE (x^9), hE (x^3)]
  rw [h1, h2, h3, hs3]
  linear_combination
    (RNotes.qPochhammerInfinity (x^2) (x^3) *
        RNotes.qPochhammerInfinity (e331c2_omega^2*x^2) (x^3) *
        RNotes.qPochhammerInfinity (e331c2_omega*x^2) (x^3) *
        (RNotes.qPochhammerInfinity (x^3) (x^9) *
          RNotes.qPochhammerInfinity (x^6) (x^9) *
          RNotes.qPochhammerInfinity (x^9) (x^9))^3 *
        RNotes.qPochhammerInfinity (x^9) (x^9)) * hc1 +
    (RNotes.qPochhammerInfinity (x^3) (x^9) *
        (RNotes.qPochhammerInfinity (x^3) (x^9) *
          RNotes.qPochhammerInfinity (x^6) (x^9) *
          RNotes.qPochhammerInfinity (x^9) (x^9))^3 *
        RNotes.qPochhammerInfinity (x^9) (x^9)) * hc2

/-- Twisted phi product: `φ(-x)φ(-ωx)φ(-ω²x)φ(-x^9) = φ(-x^3)^4`. -/
lemma e331c2_hC5gen (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    phi (-x) * phi (-(e331c2_omega*x)) * phi (-(e331c2_omega^2*x)) * phi (-(x^9)) = phi (-(x^3))^4 := by
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hωx : ‖e331c2_omega*x‖ < 1 := by rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have hω2norm : ‖e331c2_omega^2‖ = 1 := by
    rw [norm_pow, e331c2_omega_norm]; norm_num
  have hω2x : ‖e331c2_omega^2*x‖ < 1 := by rw [norm_mul, hω2norm, one_mul]; exact hx
  have hEne (y : ℂ) (hy : ‖y‖ < 1) : eulerF y ≠ 0 := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]; exact b331_qpi_ne_zero y y hy hy
  have h1 := e331c2_phi_mul_eulerF_sq x hx hx0
  have h2 := e331c2_phi_mul_eulerF_sq (e331c2_omega*x) hωx (mul_ne_zero e331c2_omega_ne hx0)
  have h3 := e331c2_phi_mul_eulerF_sq (e331c2_omega^2*x) hω2x (mul_ne_zero (pow_ne_zero 2 e331c2_omega_ne) hx0)
  have h4 := e331c2_phi_mul_eulerF_sq (x^3) (hpow x hx 3 (by norm_num)) (pow_ne_zero 3 hx0)
  have h5 := e331c2_phi_mul_eulerF_sq (x^9) (hpow x hx 9 (by norm_num)) (pow_ne_zero 9 hx0)
  rw [show (e331c2_omega*x)^2 = e331c2_omega^2*x^2 by ring] at h2
  rw [show (e331c2_omega^2*x)^2 = e331c2_omega*x^2 by linear_combination e331c2_omega * x^2 * e331c2_omega_pow3] at h3
  rw [show (x^3)^2 = x^6 by ring] at h4
  rw [show (x^9)^2 = x^18 by ring] at h5
  have hA := e331c2_hC4gen x hx
  have hB := e331c2_hC4gen (x^2) (hpow x hx 2 (by norm_num))
  rw [show (x^2)^3 = x^6 by ring, show (x^2)^9 = x^18 by ring] at hB
  apply mul_right_cancel₀ (pow_ne_zero 4 (hEne (x^6) (hpow x hx 6 (by norm_num))))
  linear_combination
    (-(phi (-x) * phi (-(e331c2_omega*x)) * phi (-(e331c2_omega^2*x)) * phi (-(x^9)))) * hB
    + (phi (-(e331c2_omega*x)) * eulerF (e331c2_omega^2*x^2) * (phi (-(e331c2_omega^2*x)) * eulerF (e331c2_omega*x^2))
        * (phi (-(x^9)) * eulerF (x^18))) * h1
    + (eulerF x ^ 2 * (phi (-(e331c2_omega^2*x)) * eulerF (e331c2_omega*x^2))
        * (phi (-(x^9)) * eulerF (x^18))) * h2
    + (eulerF x ^ 2 * eulerF (e331c2_omega*x) ^ 2 * (phi (-(x^9)) * eulerF (x^18))) * h3
    + (eulerF x ^ 2 * eulerF (e331c2_omega*x) ^ 2 * eulerF (e331c2_omega^2*x) ^ 2) * h5
    + (eulerF x * eulerF (e331c2_omega*x) * eulerF (e331c2_omega^2*x) * eulerF (x^9) + eulerF (x^3)^4) * hA
    - (phi (-(x^3)) * eulerF (x^6) + eulerF (x^3)^2)
        * ((phi (-(x^3)) * eulerF (x^6))^2 + (eulerF (x^3)^2)^2) * h4

/-- The c1 identity: `1 - 2 G(x) = φ(-x)/φ(-x^9)`. -/
lemma e331c2_hC1gen (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    1 - 2 * ch03Cubic x = phi (-x) / phi (-(x^9)) := by
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hne : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hxn : ‖-x‖ < 1 := by rw [norm_neg]; exact hx
  have hN : phi (-(x^9)) ≠ 0 := by
    rw [phi_eq_theta (-(x^9)) (neg_ne_zero.mpr (pow_ne_zero 9 hx0))]
    have hjtp := p71_jtpNeg (x^9) (pow_ne_zero 9 hx0) (hpow x hx 9 (by norm_num)) 1 1 (by norm_num)
    rw [show (x^9)^1 = x^9 by ring, show (x^9)^(1+1) = (x^9)^2 by norm_num] at hjtp
    rw [hjtp]
    have hx9_2 : ‖(x^9)^2‖ < 1 := hpow (x^9) (hpow x hx 9 (by norm_num)) 2 (by norm_num)
    exact mul_ne_zero (mul_ne_zero (b331_qpi_ne_zero (x^9) ((x^9)^2) (hpow x hx 9 (by norm_num)) hx9_2)
      (b331_qpi_ne_zero (x^9) ((x^9)^2) (hpow x hx 9 (by norm_num)) hx9_2))
      (b331_qpi_ne_zero ((x^9)^2) ((x^9)^2) hx9_2 hx9_2)
  have hphi := phi_three_dissection (-x) hne hxn
  have hratio := S_ratio (-x) hne hxn
  rw [show (-x)^9 = -(x^9) by ring] at hphi
  rw [show (-x)^9 = -(x^9) by ring] at hratio
  rw [show -((-x)^3) = x^3 by ring] at hratio
  rw [div_eq_iff hN] at hratio
  rw [ch03Cubic_eq x hx, eq_div_iff hN, hphi, hratio]
  ring

/-- The ω-twist: `G(ωx) = ω G(x)`. -/
lemma e331c2_hC2 (x : ℂ) (hx : ‖x‖ < 1) :
    ch03Cubic (e331c2_omega*x) = e331c2_omega * ch03Cubic x := by
  rw [ch03Cubic_eq (e331c2_omega*x) (by rw [norm_mul, e331c2_omega_norm]; simpa using hx), ch03Cubic_eq x hx]
  rw [show (e331c2_omega*x)^3 = x^3 by rw [mul_pow, e331c2_omega_pow3, one_mul]]
  ring

/-- The key identity: `(1 - 8 G(x)^3) φ(-x^9)^4 = φ(-x^3)^4`. -/
lemma e331c2_hL (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 - 8 * ch03Cubic x ^ 3) * phi (-(x^9)) ^ 4 = phi (-(x^3)) ^ 4 := by
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hωx : ‖e331c2_omega*x‖ < 1 := by rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have hω2norm : ‖e331c2_omega^2‖ = 1 := by
    rw [norm_pow, e331c2_omega_norm]; norm_num
  have hω2x : ‖e331c2_omega^2*x‖ < 1 := by rw [norm_mul, hω2norm, one_mul]; exact hx
  have hN : phi (-(x^9)) ≠ 0 := by
    rw [phi_eq_theta (-(x^9)) (neg_ne_zero.mpr (pow_ne_zero 9 hx0))]
    have hjtp := p71_jtpNeg (x^9) (pow_ne_zero 9 hx0) (hpow x hx 9 (by norm_num)) 1 1 (by norm_num)
    rw [show (x^9)^1 = x^9 by ring, show (x^9)^(1+1) = (x^9)^2 by norm_num] at hjtp
    rw [hjtp]
    have hx9_2 : ‖(x^9)^2‖ < 1 := hpow (x^9) (hpow x hx 9 (by norm_num)) 2 (by norm_num)
    exact mul_ne_zero (mul_ne_zero (b331_qpi_ne_zero (x^9) ((x^9)^2) (hpow x hx 9 (by norm_num)) hx9_2)
      (b331_qpi_ne_zero (x^9) ((x^9)^2) (hpow x hx 9 (by norm_num)) hx9_2))
      (b331_qpi_ne_zero ((x^9)^2) ((x^9)^2) hx9_2 hx9_2)
  have hc2 : ch03Cubic (e331c2_omega^2*x) = e331c2_omega^2 * ch03Cubic x := by
    rw [show e331c2_omega^2*x = e331c2_omega*(e331c2_omega*x) by ring, e331c2_hC2 (e331c2_omega*x) hωx, e331c2_hC2 x hx]; ring
  have e1 : (1 - 2 * ch03Cubic x) * phi (-(x^9)) = phi (-x) :=
    (eq_div_iff hN).mp (e331c2_hC1gen x hx hx0)
  have e2 : (1 - 2 * (e331c2_omega * ch03Cubic x)) * phi (-(x^9)) = phi (-(e331c2_omega*x)) := by
    have h := e331c2_hC1gen (e331c2_omega*x) hωx (mul_ne_zero e331c2_omega_ne hx0)
    rw [show (e331c2_omega*x)^9 = x^9 by linear_combination x^9 * (e331c2_omega^6 + e331c2_omega^3 + 1) * e331c2_omega_pow3,
      e331c2_hC2 x hx, eq_div_iff hN] at h
    exact h
  have e3 : (1 - 2 * (e331c2_omega^2 * ch03Cubic x)) * phi (-(x^9)) = phi (-(e331c2_omega^2*x)) := by
    have h := e331c2_hC1gen (e331c2_omega^2*x) hω2x (mul_ne_zero (pow_ne_zero 2 e331c2_omega_ne) hx0)
    rw [show (e331c2_omega^2*x)^9 = x^9 by
        linear_combination x^9 * (e331c2_omega^15 + e331c2_omega^12 + e331c2_omega^9 + e331c2_omega^6 + e331c2_omega^3 + 1) * e331c2_omega_pow3,
      hc2, eq_div_iff hN] at h
    exact h
  have hprod : (1 - 2 * ch03Cubic x) * (1 - 2 * (e331c2_omega * ch03Cubic x))
      * (1 - 2 * (e331c2_omega^2 * ch03Cubic x)) = 1 - 8 * ch03Cubic x ^ 3 := by
    linear_combination (-2 * ch03Cubic x + 4 * ch03Cubic x ^ 2 * e331c2_omega) * e331c2_omega_sq_add
      - 8 * ch03Cubic x ^ 3 * e331c2_omega_pow3
  have h5 := e331c2_hC5gen x hx hx0
  set c := ch03Cubic x
  set N := phi (-(x^9))
  linear_combination (-N^4) * hprod
    + (N * ((1 - 2 * (e331c2_omega * c)) * N) * ((1 - 2 * (e331c2_omega^2 * c)) * N)) * e1
    + (N * phi (-x) * ((1 - 2 * (e331c2_omega^2 * c)) * N)) * e2
    + (N * phi (-x) * phi (-(e331c2_omega*x))) * e3 + h5

end
end RamanujanLostNotebook.PartI


