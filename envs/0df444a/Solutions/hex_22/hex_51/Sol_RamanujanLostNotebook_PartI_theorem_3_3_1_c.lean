-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:47.053077+00:00
-- url     : https://prove2.me/submissions/3280e081-9f63-41cd-9535-c12965b85d6d

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_1_c`

Title: Cubic modular relation c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.1, p. 95, eq. (3.3.5).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter03.RRDegreeThreeTheta

set_option maxHeartbeats 2000000

/-- The primitive cube root of unity `ω = (-1 + i√3)/2`. -/
private lemma c_omega :
    let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    ω^3 = 1 ∧ ω^2 + ω + 1 = 0 ∧ ω ≠ 0 ∧ ‖ω‖ = 1 := by
  dsimp only
  let ω : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  have hsqrt : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  have hs : ω^2 + ω + 1 = 0 := by
    dsimp [ω]
    calc
      _ = (Complex.I^2*((Real.sqrt 3 : ℝ) : ℂ)^2+3)/4 := by ring
      _ = 0 := by rw [Complex.I_sq,hsqrt]; norm_num
  have h3 : ω^3 = 1 := by
    linear_combination (ω-1)*hs
  have hw : ω ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  have hnorm : ‖ω‖ = 1 := by
    have h : ‖ω‖^2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      dsimp [ω]
      rw [show ((-1 + Complex.I * Real.sqrt 3) / 2 : ℂ) = ((-1/2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I by
        push_cast
        ring]
      rw [Complex.normSq_add_mul_I]
      have hsq : ((Real.sqrt 3 / 2 : ℝ))^2 = 3/4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
        norm_num
      rw [hsq]
      norm_num
    have hnonneg : 0 ≤ ‖ω‖ := norm_nonneg _
    nlinarith [h, hnonneg]
  exact ⟨h3, hs, hw, hnorm⟩

/-- Gauss form of `φ(-y)`: `φ(-y) E(y²) = E(y)²`. -/
private lemma c_phi_mul_eulerF_sq (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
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

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter03.RRDegreeThreeTheta
set_option maxHeartbeats 2000000
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    (((1 + (2 * (ch03Cubic (r ^ 3)))) + (4 * ((ch03Cubic (r ^ 3)) ^ 2))) ≠ 0) ∧
    (ch03CubicConverges (r ^ 3)) ∧
    (ch03Cubic r ^ 3 = ch03Cubic (r ^ 3) * (1 - ch03Cubic (r ^ 3) + ch03Cubic (r ^ 3) ^ 2) / (1 + 2 * ch03Cubic (r ^ 3) + 4 * ch03Cubic (r ^ 3) ^ 2)) := by
  have hconv : ch03CubicConverges r := (entry_3_3_1_a r hr).1
  have hr3 : ‖r^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
  have hconv3 : ch03CubicConverges (r^3) := (entry_3_3_1_a (r^3) hr3).1
  refine ⟨hconv, ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨by simp [ch03Cubic], hconv3, by simp [ch03Cubic]⟩
  -- ω as an opaque variable: only its four properties are used
  obtain ⟨ω, hω3, hωs, hωne, hωnorm⟩ :
      ∃ ω : ℂ, ω^3 = 1 ∧ ω^2 + ω + 1 = 0 ∧ ω ≠ 0 ∧ ‖ω‖ = 1 :=
    ⟨(-1 + Complex.I * Real.sqrt 3) / 2, c_omega⟩
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hr9 : ‖r^9‖ < 1 := hpow r hr 9 (by norm_num)
  have hphi_ne_of (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) : phi (-y) ≠ 0 := by
    rw [phi_eq_theta (-y) (neg_ne_zero.mpr hy0)]
    have hjtp := p71_jtpNeg y hy0 hy 1 1 (by norm_num)
    rw [show y^1 = y by ring, show y^(1+1) = y^2 by norm_num] at hjtp
    rw [hjtp]
    have hy2 : ‖y^2‖ < 1 := hpow y hy 2 (by norm_num)
    exact mul_ne_zero (mul_ne_zero (b331_qpi_ne_zero y (y^2) hy hy2)
      (b331_qpi_ne_zero y (y^2) hy hy2)) (b331_qpi_ne_zero (y^2) (y^2) hy2 hy2)
  have hEne (y : ℂ) (hy : ‖y‖ < 1) : eulerF y ≠ 0 := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]; exact b331_qpi_ne_zero y y hy hy
  -- C1, general x
  have hC1gen (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
      1 - 2 * ch03Cubic x = phi (-x) / phi (-(x^9)) := by
    have hne : -x ≠ 0 := neg_ne_zero.mpr hx0
    have hxn : ‖-x‖ < 1 := by rw [norm_neg]; exact hx
    have hN : phi (-(x^9)) ≠ 0 := hphi_ne_of (x^9) (hpow x hx 9 (by norm_num)) (pow_ne_zero 9 hx0)
    have hphi := phi_three_dissection (-x) hne hxn
    have hratio := S_ratio (-x) hne hxn
    rw [show (-x)^9 = -(x^9) by ring] at hphi
    rw [show (-x)^9 = -(x^9) by ring] at hratio
    rw [show -((-x)^3) = x^3 by ring] at hratio
    rw [div_eq_iff hN] at hratio
    rw [ch03Cubic_eq x hx, eq_div_iff hN, hphi, hratio]
    ring
  -- C2: the ω-twist.
  have hC2 (x : ℂ) (hx : ‖x‖ < 1) : ch03Cubic (ω*x) = ω * ch03Cubic x := by
    rw [ch03Cubic_eq (ω*x) (by rw [norm_mul, hωnorm]; simpa using hx), ch03Cubic_eq x hx]
    rw [show (ω*x)^3 = x^3 by rw [mul_pow, hω3, one_mul]]
    ring
  have hω4 : ω^4 = ω := by
    calc ω^4 = ω^3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hω6 : ω^6 = 1 := by
    calc ω^6 = (ω^3)^2 := by ring
      _ = 1 := by rw [hω3, one_pow]
  have hω2norm : ‖ω^2‖ = 1 := by
    rw [norm_pow, hωnorm]; norm_num
  -- C4: twisted Euler (general).
  have hC4gen (x : ℂ) (hx : ‖x‖ < 1) :
      eulerF x * eulerF (ω*x) * eulerF (ω^2*x) * eulerF (x^9) = eulerF (x^3)^4 := by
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
    have h2 : RNotes.qPochhammerInfinity (ω*x) (ω*x) =
        RNotes.qPochhammerInfinity (ω*x) (x^3) *
        RNotes.qPochhammerInfinity (ω^2*x^2) (x^3) *
        RNotes.qPochhammerInfinity (x^3) (x^3) := by
      have h := hsplit (ω*x) (by rw [norm_mul, hωnorm]; simpa using hx)
      rw [show (ω*x)^3 = x^3 by rw [mul_pow, hω3, one_mul],
        show (ω*x)^2 = ω^2*x^2 by rw [mul_pow]] at h
      exact h
    have h3 : RNotes.qPochhammerInfinity (ω^2*x) (ω^2*x) =
        RNotes.qPochhammerInfinity (ω^2*x) (x^3) *
        RNotes.qPochhammerInfinity (ω*x^2) (x^3) *
        RNotes.qPochhammerInfinity (x^3) (x^3) := by
      have h := hsplit (ω^2*x) (by rw [norm_mul, hω2norm]; simpa using hx)
      rw [show (ω^2*x)^3 = x^3 by
            rw [mul_pow, show (ω^2)^3 = 1 by
              rw [← pow_mul, show 2*3 = 6 by norm_num, hω6], one_mul],
        show (ω^2*x)^2 = ω*x^2 by
            rw [mul_pow, show (ω^2)^2 = ω by
              rw [← pow_mul, show 2*2 = 4 by norm_num, hω4]]] at h
      exact h
    have hc1 : RNotes.qPochhammerInfinity x (x^3) *
        RNotes.qPochhammerInfinity (ω*x) (x^3) *
        RNotes.qPochhammerInfinity (ω^2*x) (x^3) =
        RNotes.qPochhammerInfinity (x^3) (x^9) := by
      have h := qp_cube x (x^3) ω hx3 hω3 hωs
      rw [show (x^3)^3 = x^9 by ring] at h
      exact h
    have hc2 : RNotes.qPochhammerInfinity (x^2) (x^3) *
        RNotes.qPochhammerInfinity (ω^2*x^2) (x^3) *
        RNotes.qPochhammerInfinity (ω*x^2) (x^3) =
        RNotes.qPochhammerInfinity (x^6) (x^9) := by
      have h := qp_cube (x^2) (x^3) ω hx3 hω3 hωs
      rw [show (x^2)^3 = x^6 by ring, show (x^3)^3 = x^9 by ring,
        show ω*(x^2) = ω*x^2 by ring, show ω^2*(x^2) = ω^2*x^2 by ring] at h
      calc
        RNotes.qPochhammerInfinity (x^2) (x^3) *
            RNotes.qPochhammerInfinity (ω^2*x^2) (x^3) *
            RNotes.qPochhammerInfinity (ω*x^2) (x^3)
            = RNotes.qPochhammerInfinity (x^2) (x^3) *
              RNotes.qPochhammerInfinity (ω*x^2) (x^3) *
              RNotes.qPochhammerInfinity (ω^2*x^2) (x^3) := by ring
        _ = RNotes.qPochhammerInfinity (x^6) (x^9) := h
    have hs3 : RNotes.qPochhammerInfinity (x^3) (x^3) =
        RNotes.qPochhammerInfinity (x^3) (x^9) *
        RNotes.qPochhammerInfinity (x^6) (x^9) *
        RNotes.qPochhammerInfinity (x^9) (x^9) := by
      have h := qp_split3 (x^3) (x^3) hx3
      rw [show x^3*x^3 = x^6 by ring, show x^3*(x^3)^2 = x^9 by ring,
        show (x^3)^3 = x^9 by ring] at h
      exact h
    rw [hE x, hE (ω*x), hE (ω^2*x), hE (x^9), hE (x^3)]
    rw [h1, h2, h3, hs3]
    linear_combination
      (RNotes.qPochhammerInfinity (x^2) (x^3) *
          RNotes.qPochhammerInfinity (ω^2*x^2) (x^3) *
          RNotes.qPochhammerInfinity (ω*x^2) (x^3) *
          (RNotes.qPochhammerInfinity (x^3) (x^9) *
            RNotes.qPochhammerInfinity (x^6) (x^9) *
            RNotes.qPochhammerInfinity (x^9) (x^9))^3 *
          RNotes.qPochhammerInfinity (x^9) (x^9)) * hc1 +
      (RNotes.qPochhammerInfinity (x^3) (x^9) *
          (RNotes.qPochhammerInfinity (x^3) (x^9) *
            RNotes.qPochhammerInfinity (x^6) (x^9) *
            RNotes.qPochhammerInfinity (x^9) (x^9))^3 *
          RNotes.qPochhammerInfinity (x^9) (x^9)) * hc2
  -- C5: twisted φ (general).
  have hC5gen (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
      phi (-x) * phi (-(ω*x)) * phi (-(ω^2*x)) * phi (-(x^9)) = phi (-(x^3))^4 := by
    have hωx : ‖ω*x‖ < 1 := by rw [norm_mul, hωnorm, one_mul]; exact hx
    have hω2x : ‖ω^2*x‖ < 1 := by rw [norm_mul, hω2norm, one_mul]; exact hx
    have h1 := c_phi_mul_eulerF_sq x hx hx0
    have h2 := c_phi_mul_eulerF_sq (ω*x) hωx (mul_ne_zero hωne hx0)
    have h3 := c_phi_mul_eulerF_sq (ω^2*x) hω2x (mul_ne_zero (pow_ne_zero 2 hωne) hx0)
    have h4 := c_phi_mul_eulerF_sq (x^3) (hpow x hx 3 (by norm_num)) (pow_ne_zero 3 hx0)
    have h5 := c_phi_mul_eulerF_sq (x^9) (hpow x hx 9 (by norm_num)) (pow_ne_zero 9 hx0)
    rw [show (ω*x)^2 = ω^2*x^2 by ring] at h2
    rw [show (ω^2*x)^2 = ω*x^2 by linear_combination ω * x^2 * hω3] at h3
    rw [show (x^3)^2 = x^6 by ring] at h4
    rw [show (x^9)^2 = x^18 by ring] at h5
    have hA := hC4gen x hx
    have hB := hC4gen (x^2) (hpow x hx 2 (by norm_num))
    rw [show (x^2)^3 = x^6 by ring, show (x^2)^9 = x^18 by ring] at hB
    apply mul_right_cancel₀ (pow_ne_zero 4 (hEne (x^6) (hpow x hx 6 (by norm_num))))
    linear_combination
      (-(phi (-x) * phi (-(ω*x)) * phi (-(ω^2*x)) * phi (-(x^9)))) * hB
      + (phi (-(ω*x)) * eulerF (ω^2*x^2) * (phi (-(ω^2*x)) * eulerF (ω*x^2))
          * (phi (-(x^9)) * eulerF (x^18))) * h1
      + (eulerF x ^ 2 * (phi (-(ω^2*x)) * eulerF (ω*x^2))
          * (phi (-(x^9)) * eulerF (x^18))) * h2
      + (eulerF x ^ 2 * eulerF (ω*x) ^ 2 * (phi (-(x^9)) * eulerF (x^18))) * h3
      + (eulerF x ^ 2 * eulerF (ω*x) ^ 2 * eulerF (ω^2*x) ^ 2) * h5
      + (eulerF x * eulerF (ω*x) * eulerF (ω^2*x) * eulerF (x^9) + eulerF (x^3)^4) * hA
      - (phi (-(x^3)) * eulerF (x^6) + eulerF (x^3)^2)
          * ((phi (-(x^3)) * eulerF (x^6))^2 + (eulerF (x^3)^2)^2) * h4
  -- the key lemma: (1 - 8c(x)^3) φ(-x^9)^4 = φ(-x^3)^4
  have hL (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
      (1 - 8 * ch03Cubic x ^ 3) * phi (-(x^9)) ^ 4 = phi (-(x^3)) ^ 4 := by
    have hωx : ‖ω*x‖ < 1 := by rw [norm_mul, hωnorm, one_mul]; exact hx
    have hω2x : ‖ω^2*x‖ < 1 := by rw [norm_mul, hω2norm, one_mul]; exact hx
    have hN : phi (-(x^9)) ≠ 0 := hphi_ne_of (x^9) (hpow x hx 9 (by norm_num)) (pow_ne_zero 9 hx0)
    have hc2 : ch03Cubic (ω^2*x) = ω^2 * ch03Cubic x := by
      rw [show ω^2*x = ω*(ω*x) by ring, hC2 (ω*x) hωx, hC2 x hx]; ring
    have e1 : (1 - 2 * ch03Cubic x) * phi (-(x^9)) = phi (-x) :=
      (eq_div_iff hN).mp (hC1gen x hx hx0)
    have e2 : (1 - 2 * (ω * ch03Cubic x)) * phi (-(x^9)) = phi (-(ω*x)) := by
      have h := hC1gen (ω*x) hωx (mul_ne_zero hωne hx0)
      rw [show (ω*x)^9 = x^9 by linear_combination x^9 * (ω^6 + ω^3 + 1) * hω3,
        hC2 x hx, eq_div_iff hN] at h
      exact h
    have e3 : (1 - 2 * (ω^2 * ch03Cubic x)) * phi (-(x^9)) = phi (-(ω^2*x)) := by
      have h := hC1gen (ω^2*x) hω2x (mul_ne_zero (pow_ne_zero 2 hωne) hx0)
      rw [show (ω^2*x)^9 = x^9 by
          linear_combination x^9 * (ω^15 + ω^12 + ω^9 + ω^6 + ω^3 + 1) * hω3,
        hc2, eq_div_iff hN] at h
      exact h
    have hprod : (1 - 2 * ch03Cubic x) * (1 - 2 * (ω * ch03Cubic x))
        * (1 - 2 * (ω^2 * ch03Cubic x)) = 1 - 8 * ch03Cubic x ^ 3 := by
      linear_combination (-2 * ch03Cubic x + 4 * ch03Cubic x ^ 2 * ω) * hωs
        - 8 * ch03Cubic x ^ 3 * hω3
    have h5 := hC5gen x hx hx0
    set c := ch03Cubic x
    set N := phi (-(x^9))
    linear_combination (-N^4) * hprod
      + (N * ((1 - 2 * (ω * c)) * N) * ((1 - 2 * (ω^2 * c)) * N)) * e1
      + (N * phi (-x) * ((1 - 2 * (ω^2 * c)) * N)) * e2
      + (N * phi (-x) * phi (-(ω*x))) * e3 + h5
  -- main argument
  have hL1 := hL r hr hr0
  have hL3 := hL (r^3) hr3 (pow_ne_zero 3 hr0)
  rw [show (r^3)^3 = r^9 by ring] at hL3
  have hA_ne : phi (-(r^3)) ≠ 0 := hphi_ne_of (r^3) hr3 (pow_ne_zero 3 hr0)
  have hB_ne : phi (-(r^9)) ≠ 0 := hphi_ne_of (r^9) hr9 (pow_ne_zero 9 hr0)
  have hC9 : phi (-((r^3)^9)) ≠ 0 :=
    hphi_ne_of ((r^3)^9) (hpow (r^3) hr3 9 (by norm_num)) (pow_ne_zero 9 (pow_ne_zero 3 hr0))
  have e : (1 - 2 * ch03Cubic (r^3)) * phi (-((r^3)^9)) = phi (-(r^3)) :=
    (eq_div_iff hC9).mp (hC1gen (r^3) hr3 (pow_ne_zero 3 hr0))
  set u := ch03Cubic r
  set v := ch03Cubic (r^3)
  set A := phi (-(r^3))
  set B := phi (-(r^9))
  set C := phi (-((r^3)^9))
  have hD : 1 + 2 * v + 4 * v ^ 2 ≠ 0 := by
    intro h
    exact pow_ne_zero 4 hB_ne (by linear_combination (1 - 2 * v) * C ^ 4 * h - hL3)
  have h12 : 1 - 2 * v ≠ 0 := by
    intro h; apply hA_ne; rw [← e, h, zero_mul]
  have key : (1 - 8 * u ^ 3) * (1 + 2 * v + 4 * v ^ 2) = (1 - 2 * v) ^ 3 := by
    apply mul_left_cancel₀ (mul_ne_zero h12 (pow_ne_zero 4 hC9))
    linear_combination (1 - 8 * u ^ 3) * hL3 + hL1
      - ((1 - 2 * v) * C + A) * (((1 - 2 * v) * C) ^ 2 + A ^ 2) * e
  refine ⟨hD, hconv3, ?_⟩
  rw [eq_div_iff hD]
  linear_combination (-1/8 : ℂ) * key
