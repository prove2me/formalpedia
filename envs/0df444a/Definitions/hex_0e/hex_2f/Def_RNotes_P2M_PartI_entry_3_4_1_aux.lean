-- Prove2me | Definitions.hex_0e.hex_2f.Def_RNotes_P2M_PartI_entry_3_4_1_aux
-- name    : RNotes_P2M_PartI_entry_3_4_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T22:18:44.416823+00:00
-- url     : https://prove2.me/theorems/0e2f1d78-406a-580b-9afa-ed283ccc0532
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_4_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_4_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_4_1_aux of the rnote repository at 2a95003b.

import Definitions.hex_e8.hex_7e.Def_RNotes_P2M_PartI_entry_3_3_1_b2_aux
import Definitions.hex_e5.hex_d0.Def_RNotes_P2M_PartI_entry_3_3_1_c2_aux
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
import Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Auxiliary lemmas for Entry 3.4.1 (the cubic value at `exp(-π√10)`).

The `K` identity and the `χ3` product formula are complex and general; the
CM-point data (V1--V6) is real. -/
namespace RamanujanLostNotebook.PartI

noncomputable section
open Filter

/-- `qPochInf` is the raw infinite q-Pochhammer product. -/
lemma e341_qPochInf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- `θψ` never vanishes on the unit disk. -/
lemma e341_thetaPsi_ne_zero (y : ℂ) (hy : ‖y‖ < 1) : thetaPsi y ≠ 0 := by
  rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct y hy]
  have hy2 : ‖y^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
  exact mul_ne_zero (b331_qpi_ne_zero (y^2) (y^2) hy2 hy2)
    (b331_qpi_ne_zero (-y) y (by simpa using hy) hy)

/-- χ3: `φ(-y) = (y;y²)_∞³ ψ(y)`. -/
lemma e341_chi3 (y : ℂ) (hy : ‖y‖ < 1) (hy0 : y ≠ 0) :
    phi (-y) = qPochInf y (y^2)^3 * thetaPsi y := by
  have hphi : phi (-y) = RNotes.ramanujanTheta (-y) (-y) :=
    phi_eq_theta (-y) (neg_ne_zero.mpr hy0)
  have hprod : RNotes.ramanujanTheta (-y) (-y) =
      qPochInf y (y^2) * qPochInf y (y^2) * qPochInf (y^2) (y^2) := by
    rw [RNotes.ramanujanTheta_eq_thetaProduct (-y) (-y) (neg_ne_zero.mpr hy0)
      (neg_ne_zero.mpr hy0) (by
        rw [show (-y)*(-y) = y^2 by ring, norm_pow]
        exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num))]
    simp only [RNotes.ramanujanThetaProduct]
    rw [show (-y)*(-y) = y^2 by ring]
    simp only [e341_qPochInf_eq]
    ring
  have hpsi : thetaPsi y = qPochInf (y^2) (y^2) * qPochInf (-y) y := by
    rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct y hy]
    simp only [e341_qPochInf_eq]
  have heuler : qPochInf (-y) y * qPochInf y (y^2) = 1 := by
    simp only [e341_qPochInf_eq]
    exact b331_euler y hy
  rw [hphi, hprod, hpsi]
  linear_combination (-(qPochInf y (y^2))^2 * qPochInf (y^2) (y^2)) * heuler

/-- K: `x(1 - 8G³) = G(1+G³)a⁸` for `a = (x³;x⁶)_∞`. -/
lemma e341_K (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    x * (1 - 8 * ch03Cubic x^3) =
      ch03Cubic x * (1 + ch03Cubic x^3) * qPochInf (x^3) (x^6)^8 := by
  set G := ch03Cubic x with hG
  set a := qPochInf (x^3) (x^6) with ha
  set b := qPochInf (x^9) (x^18) with hb
  set P3 := thetaPsi (x^3) with hP3
  set P9 := thetaPsi (x^9) with hP9
  have hx3norm : ‖x^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hx9norm : ‖x^9‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  have hx30 : x^3 ≠ 0 := pow_ne_zero 3 hx0
  have hx90 : x^9 ≠ 0 := pow_ne_zero 9 hx0
  have hχ3 : phi (-(x^3)) = a^3 * P3 := by
    rw [e341_chi3 (x^3) hx3norm hx30]
    rw [show (x^3)^2 = x^6 by ring]
  have hχ9 : phi (-(x^9)) = b^3 * P9 := by
    rw [e341_chi3 (x^9) hx9norm hx90]
    rw [show (x^9)^2 = x^18 by ring]
  have hC6 := e331c2_hL x hx hx0
  rw [hχ9, hχ3] at hC6
  have hC6' : (1 - 8 * G^3) * b^12 * P9^4 = a^12 * P3^4 := by
    rw [← hG] at hC6
    linear_combination hC6
  have hB2 := b2_B2 x hx hx0
  rw [← hG, ← hP3, ← hP9] at hB2
  have hbne : b ≠ 0 := by
    rw [hb]
    exact fun h => (entry_3_3_1_a x hx).2.1 (by rw [h]; ring)
  have hprod : G * b^3 = x * a := by
    have hqpi_ne : qPochInf (x^9) (x^18) ≠ 0 := by
      rw [← hb]; exact hbne
    have h := (entry_3_3_1_a x hx).2.2.2.2
    rw [eq_div_iff (pow_ne_zero 3 hqpi_ne)] at h
    rw [hG, ha, hb]
    exact h
  have hP9ne : P9 ≠ 0 := by
    rw [hP9]; exact e341_thetaPsi_ne_zero (x^9) hx9norm
  have hP3ne : P3 ≠ 0 := by
    rw [hP3]; exact e341_thetaPsi_ne_zero (x^3) hx3norm
  have hne : x^3 * b^12 * P9^4 ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (pow_ne_zero 3 hx0) (pow_ne_zero 12 hbne)
    · exact pow_ne_zero 4 hP9ne
  apply mul_left_cancel₀ hne
  have h1 : x^4 * (1 - 8*G^3) * b^12 * P9^4 = x^4 * a^12 * P3^4 := by
    linear_combination x^4 * hC6'
  have h2 : G * a^8 * b^12 * (1+G^3) * x^3 * P9^4 = G^4 * b^12 * a^8 * P3^4 := by
    linear_combination (G * a^8 * b^12) * hB2
  have hprod4 : G^4 * b^12 = x^4 * a^4 := by
    calc G^4 * b^12 = (G * b^3)^4 := by ring
      _ = (x * a)^4 := by rw [hprod]
      _ = x^4 * a^4 := by ring
  have h3 : G^4 * b^12 * a^8 * P3^4 = x^4 * a^12 * P3^4 := by
    rw [hprod4]; ring
  have hL : x^3 * b^12 * P9^4 * (x * (1 - 8*G^3)) =
      x^4 * (1 - 8*G^3) * b^12 * P9^4 := by ring
  have hR : x^3 * b^12 * P9^4 * (G * (1+G^3) * a^8) =
      G * a^8 * b^12 * (1+G^3) * x^3 * P9^4 := by ring
  rw [hL, hR]
  calc x^4 * (1 - 8*G^3) * b^12 * P9^4 = x^4 * a^12 * P3^4 := h1
    _ = G^4 * b^12 * a^8 * P3^4 := h3.symm
    _ = G * a^8 * b^12 * (1+G^3) * x^3 * P9^4 := h2.symm

/-! ## CM-point data (V1--V6) -/

/-- `1/s = 10 s` for `s = 1/√10`. -/
lemma e341_s_inv (s : ℝ) (hs : s = 1 / Real.sqrt 10) : 1/s = 10*s := by
  rw [hs]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]

/-- `1/(2s) = 5 s` for `s = 1/√10`. -/
lemma e341_2s_inv (s : ℝ) (hs : s = 1 / Real.sqrt 10) : 1/(2*s) = 5*s := by
  have h := e341_s_inv s hs
  calc 1/(2*s) = (1/s)/2 := by ring
    _ = 5*s := by rw [h]; ring

/-- V1: the two inversion identities. -/
lemma e341_V1 (s e t p m f n : ℝ)
    (hs : s = 1 / Real.sqrt 10) (he : e = Real.exp (-Real.pi * s / 12))
    (ht : t = e^24) (hp : p = RNotes.PartI.Chapter02.qPochR t t)
    (hm : m = RNotes.PartI.Chapter02.qPochR (t^2) (t^2))
    (hf : f = RNotes.PartI.Chapter02.qPochR (t^5) (t^5))
    (hn : n = RNotes.PartI.Chapter02.qPochR (t^10) (t^10)) :
    e^10 * n = Real.sqrt s * e * p ∧ e^5 * f = Real.sqrt (2*s) * e^2 * m := by
  have hs_pos : 0 < s := by rw [hs]; positivity
  have hInv1 := RNotes.PartI.Chapter02.AlgebraicReciprocity.H_inversion s hs_pos
  have hInv2 := RNotes.PartI.Chapter02.AlgebraicReciprocity.H_inversion (2*s) (by positivity)
  simp only [RNotes.PartI.Chapter02.AlgebraicReciprocity.H,
    RNotes.PartI.Chapter02.AlgebraicReciprocity.q] at hInv1 hInv2
  have h10 : Real.exp (-Real.pi * s / 12)^10 = Real.exp (-Real.pi * (1/s) / 12) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [e341_s_inv s hs]; ring
  have h24 : Real.exp (-Real.pi * s / 12)^24 = Real.exp (-Real.pi * (2*s)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h240 : (Real.exp (-Real.pi * s / 12)^24)^10 = Real.exp (-Real.pi * (2*(1/s))) := by
    rw [h24, ← Real.exp_nat_mul]; congr 1; rw [e341_s_inv s hs]; ring
  have h5 : Real.exp (-Real.pi * s / 12)^5 = Real.exp (-Real.pi * (1/(2*s)) / 12) := by
    rw [← Real.exp_nat_mul]; congr 1; rw [e341_2s_inv s hs]; ring
  have h245 : (Real.exp (-Real.pi * s / 12)^24)^5
      = Real.exp (-Real.pi * (2*(1/(2*s)))) := by
    rw [h24, ← Real.exp_nat_mul]; congr 1; rw [e341_2s_inv s hs]; ring
  have h2 : Real.exp (-Real.pi * s / 12)^2 = Real.exp (-Real.pi * (2*s) / 12) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h242 : (Real.exp (-Real.pi * s / 12)^24)^2 = Real.exp (-Real.pi * (2*(2*s))) := by
    rw [h24, ← Real.exp_nat_mul]; congr 1; ring
  rw [hp, hm, hf, hn, ht, he]
  constructor
  · rw [h10, h240, h24]
    linear_combination hInv1
  · rw [h5, h245, h242, h2]
    linear_combination hInv2

/-- V2: the even/odd splits `p = c1·m` and `f = c5·n`. -/
lemma e341_V2 (t p m f n c1 c5 : ℝ)
    (hp : p = RNotes.PartI.Chapter02.qPochR t t)
    (hm : m = RNotes.PartI.Chapter02.qPochR (t^2) (t^2))
    (hf : f = RNotes.PartI.Chapter02.qPochR (t^5) (t^5))
    (hn : n = RNotes.PartI.Chapter02.qPochR (t^10) (t^10))
    (hc1 : c1 = RNotes.PartI.Chapter02.qPochR t (t^2))
    (hc5 : c5 = RNotes.PartI.Chapter02.qPochR (t^5) (t^10))
    (ht0 : 0 < t) (ht1 : t < 1) :
    p = c1 * m ∧ f = c5 * n := by
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have ht2_abs : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht5_abs : |t^5| < 1 := by
    rw [abs_of_pos (pow_pos ht0 5)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht10_abs : |t^10| < 1 := by
    rw [abs_of_pos (pow_pos ht0 10)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  constructor
  · have h := RNotes.qPochhammerInfinity_even_odd (t:ℂ) (t:ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_abs)
    rw [show (t:ℂ)^2 = ((t^2:ℝ):ℂ) by push_cast; ring,
      show (t:ℂ)*(t:ℂ) = ((t^2:ℝ):ℂ) by push_cast; ring] at h
    have hc1' : RNotes.qPochhammerInfinity (t:ℂ) (t:ℂ) = (RNotes.PartI.Chapter02.qPochR t t : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast t t ht_abs).symm
    have hc2' : RNotes.qPochhammerInfinity (t:ℂ) ((t^2:ℝ):ℂ) =
        (RNotes.PartI.Chapter02.qPochR t (t^2) : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast t (t^2) ht2_abs).symm
    have hc3' : RNotes.qPochhammerInfinity ((t^2:ℝ):ℂ) ((t^2:ℝ):ℂ) =
        (RNotes.PartI.Chapter02.qPochR (t^2) (t^2) : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^2) (t^2) ht2_abs).symm
    rw [hc1', hc2', hc3'] at h
    rw [← Complex.ofReal_mul] at h
    rw [hp, hm, hc1]
    exact Complex.ofReal_inj.mp h
  · have h := RNotes.qPochhammerInfinity_even_odd ((t^5:ℝ):ℂ) ((t^5:ℝ):ℂ) (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht5_abs)
    rw [show ((t^5:ℝ):ℂ)^2 = ((t^10:ℝ):ℂ) by push_cast; ring,
      show ((t^5:ℝ):ℂ)*((t^5:ℝ):ℂ) = ((t^10:ℝ):ℂ) by push_cast; ring] at h
    have hc1' : RNotes.qPochhammerInfinity ((t^5:ℝ):ℂ) ((t^5:ℝ):ℂ) =
        (RNotes.PartI.Chapter02.qPochR (t^5) (t^5) : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^5) (t^5) ht5_abs).symm
    have hc2' : RNotes.qPochhammerInfinity ((t^5:ℝ):ℂ) ((t^10:ℝ):ℂ) =
        (RNotes.PartI.Chapter02.qPochR (t^5) (t^10) : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^5) (t^10) ht10_abs).symm
    have hc3' : RNotes.qPochhammerInfinity ((t^10:ℝ):ℂ) ((t^10:ℝ):ℂ) =
        (RNotes.PartI.Chapter02.qPochR (t^10) (t^10) : ℂ) := by
      simpa only [RNotes.PartI.Chapter03.poch] using
        (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^10) (t^10) ht10_abs).symm
    rw [hc1', hc2', hc3'] at h
    rw [← Complex.ofReal_mul] at h
    rw [hf, hn, hc5]
    exact Complex.ofReal_inj.mp h

/-- V3: the degree-five relation. -/
lemma e341_V3 (t p m f n c1 c5 : ℝ)
    (hp : p = RNotes.PartI.Chapter02.qPochR t t)
    (hm : m = RNotes.PartI.Chapter02.qPochR (t^2) (t^2))
    (hf : f = RNotes.PartI.Chapter02.qPochR (t^5) (t^5))
    (hn : n = RNotes.PartI.Chapter02.qPochR (t^10) (t^10))
    (hc1 : c1 = RNotes.PartI.Chapter02.qPochR t (t^2))
    (hc5 : c5 = RNotes.PartI.Chapter02.qPochR (t^5) (t^10))
    (ht0 : 0 < t) (ht1 : t < 1)
    (hp_eq : p = c1 * m) (hf_eq : f = c5 * n) :
    p^4*m^4*f^2*n^2 - m^6*f^6 - t*p^6*n^6 + 5*t*p^2*m^2*f^4*n^4 = 0 := by
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have ht2_abs : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht5_abs : |t^5| < 1 := by
    rw [abs_of_pos (pow_pos ht0 5)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht10_abs : |t^10| < 1 := by
    rw [abs_of_pos (pow_pos ht0 10)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have hp0 : 0 < p := by rw [hp]; exact RNotes.PartI.Chapter02.qPochR_pos t t ht_abs ht_abs
  have hm0 : 0 < m := by rw [hm]; exact RNotes.PartI.Chapter02.qPochR_pos (t^2) (t^2) ht2_abs ht2_abs
  have hf0 : 0 < f := by rw [hf]; exact RNotes.PartI.Chapter02.qPochR_pos (t^5) (t^5) ht5_abs ht5_abs
  have hn0 : 0 < n := by rw [hn]; exact RNotes.PartI.Chapter02.qPochR_pos (t^10) (t^10) ht10_abs ht10_abs
  have hz : ‖(-(t:ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact ht_abs
  have hz0 : (-(t:ℂ)) ≠ 0 := by
    simp [Complex.ofReal_eq_zero, ne_of_gt ht0]
  have hmod := RNotes.PartI.Chapter02.RRClassInvariantCore.mod5_product_complex (-(t:ℂ)) hz hz0
  simp only [RNotes.PartI.Chapter02.RRClassInvariantCore.uc,
    RNotes.PartI.Chapter02.RRClassInvariantCore.vc,
    RNotes.PartI.Chapter02.RRClassInvariantCore.Bc,
    RNotes.PartI.Chapter02.RRClassInvariantCore.Cc] at hmod
  have hz2 : (-(t:ℂ))^2 = ((t^2:ℝ):ℂ) := by push_cast; ring
  have hz5 : (-(t:ℂ))^5 = -((t^5:ℝ):ℂ) := by push_cast; ring
  have hz5sq : (-((t^5:ℝ):ℂ))^2 = ((t^10:ℝ):ℂ) := by push_cast; ring
  have hzneg5 : -(-((t^5:ℝ):ℂ)) = ((t^5:ℝ):ℂ) := by ring
  simp only [neg_neg] at hmod
  rw [hz2, hz5, hz5sq, hzneg5] at hmod
  have hc1' : RNotes.qPochhammerInfinity ((t^2:ℝ):ℂ) ((t^2:ℝ):ℂ) =
      (RNotes.PartI.Chapter02.qPochR (t^2) (t^2) : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using
      (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^2) (t^2) ht2_abs).symm
  have hc2' : RNotes.qPochhammerInfinity ((t^10:ℝ):ℂ) ((t^10:ℝ):ℂ) =
      (RNotes.PartI.Chapter02.qPochR (t^10) (t^10) : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using
      (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^10) (t^10) ht10_abs).symm
  have hc3' : RNotes.qPochhammerInfinity (t:ℂ) ((t^2:ℝ):ℂ) =
      (RNotes.PartI.Chapter02.qPochR t (t^2) : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using
      (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast t (t^2) ht2_abs).symm
  have hc4' : RNotes.qPochhammerInfinity ((t^5:ℝ):ℂ) ((t^10:ℝ):ℂ) =
      (RNotes.PartI.Chapter02.qPochR (t^5) (t^10) : ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch] using
      (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^5) (t^10) ht10_abs).symm
  rw [hc1', hc2', hc3', hc4'] at hmod
  rw [← hm, ← hn, ← hc1, ← hc5] at hmod
  have hc1C : (c1:ℂ) = (p:ℂ)/(m:ℂ) := by
    rw [hp_eq]; push_cast; field_simp [ne_of_gt hm0]
  have hc5C : (c5:ℂ) = (f:ℂ)/(n:ℂ) := by
    rw [hf_eq]; push_cast; field_simp [ne_of_gt hn0]
  rw [hc1C, hc5C] at hmod
  have hmod_real : (m/n)^4 * ((p/m)/(f/n))^4 - (m/n)^2 -
      t*(m/n)^2*((p/m)/(f/n))^6 + 5*t*((p/m)/(f/n))^2 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination hmod
  field_simp [ne_of_gt hp0, ne_of_gt hm0, ne_of_gt hf0, ne_of_gt hn0] at hmod_real
  linear_combination hmod_real

/-- V4: the Y equation. -/
lemma e341_V4 (s e t p m f n : ℝ)
    (hs : s = 1/Real.sqrt 10) (ht : t = e^24)
    (hp0 : 0 < p) (hm0 : 0 < m) (he0 : 0 < e)
    (hV3 : p^4*m^4*f^2*n^2 - m^6*f^6 - t*p^6*n^6 + 5*t*p^2*m^2*f^4*n^4 = 0)
    (hI1 : e^10*n = Real.sqrt s * e * p)
    (hI2 : e^5*f = Real.sqrt (2*s) * e^2 * m) :
    4*(e*m/p)^6 = s*(8*(e*m/p)^12 + 1) := by
  have hspos : 0 < s := by rw [hs]; positivity
  have hs2 : s^2 = 1/10 := by
    rw [hs]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have hsq : (Real.sqrt s)^2 = s := Real.sq_sqrt hspos.le
  have hsq2 : (Real.sqrt (2*s))^2 = 2*s := Real.sq_sqrt (by positivity)
  have hf2 : f^2 = 2*s*m^2/e^6 := by
    have h := congrArg (fun x : ℝ => x^2) hI2
    simp only [mul_pow, hsq2] at h
    field_simp [ne_of_gt he0] at h ⊢
    ring_nf at h ⊢
    linarith
  have hn2 : n^2 = s*p^2/e^18 := by
    have h := congrArg (fun x : ℝ => x^2) hI1
    simp only [mul_pow, hsq] at h
    field_simp [ne_of_gt he0] at h ⊢
    ring_nf at h ⊢
    linarith
  have hf4 : f^4 = (2*s*m^2/e^6)^2 := by rw [show f^4 = (f^2)^2 by ring, hf2]
  have hf6 : f^6 = (2*s*m^2/e^6)^3 := by rw [show f^6 = (f^2)^3 by ring, hf2]
  have hn4 : n^4 = (s*p^2/e^18)^2 := by rw [show n^4 = (n^2)^2 by ring, hn2]
  have hn6 : n^6 = (s*p^2/e^18)^3 := by rw [show n^6 = (n^2)^3 by ring, hn2]
  have hV3sub : p^4*m^4*f^2*n^2 - m^6*f^6 - t*p^6*n^6 + 5*t*p^2*m^2*f^4*n^4
      = 2*s^2*p^6*m^6/e^24 - 8*s^3*m^12/e^18 - t*s^3*p^12/e^54 + 20*s^4*t*p^6*m^6/e^48 := by
    rw [hf2, hn2, hf4, hf6, hn4, hn6]
    ring_nf
  have hV3' : 2*s^2*p^6*m^6/e^24 - 8*s^3*m^12/e^18 - t*s^3*p^12/e^54 + 20*s^4*t*p^6*m^6/e^48 = 0 := by
    rw [← hV3sub]; exact hV3
  rw [ht] at hV3'
  have hV3e : e^30 * (2*s^2*p^6*m^6/e^24 - 8*s^3*m^12/e^18 - e^24*s^3*p^12/e^54 + 20*s^4*e^24*p^6*m^6/e^48) = 0 := by
    rw [hV3', mul_zero]
  have hV3e' : 2*s^2*e^6*p^6*m^6 - 8*s^3*e^12*m^12 - s^3*p^12 + 20*s^4*e^6*p^6*m^6 = 0 := by
    have h := hV3e
    field_simp [ne_of_gt he0] at h
    ring_nf at h
    linear_combination h
  have hclear : 4*e^6*p^6*m^6 = s*(8*e^12*m^12 + p^12) := by
    linear_combination 10 * hV3e' +
      ((-200*s^2 - 40) * e^6 * p^6 * m^6 + 80*s*e^12*m^12 + 10*s*p^12) * hs2
  field_simp [ne_of_gt hp0]
  linear_combination hclear

/-- V5: the value of Y^2. -/
lemma e341_V5 (s e t p m c1 : ℝ)
    (hs : s = 1/Real.sqrt 10) (he : e = Real.exp (-Real.pi*s/12))
    (hp : p = RNotes.PartI.Chapter02.qPochR t t)
    (hm : m = RNotes.PartI.Chapter02.qPochR (t^2) (t^2))
    (hc1 : c1 = RNotes.PartI.Chapter02.qPochR t (t^2))
    (ht0 : 0 < t) (ht1 : t < 1)
    (hp_eq : p = c1 * m)
    (hV4 : 4*(e*m/p)^6 = s*(8*(e*m/p)^12 + 1)) :
    (e*m/p)^12 = (9 + 4*Real.sqrt 5)/8 := by
  have hspos : 0 < s := by rw [hs]; positivity
  have hs2 : s^2 = 1/10 := by
    rw [hs]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have ht2_abs : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have hp0 : 0 < p := by rw [hp]; exact RNotes.PartI.Chapter02.qPochR_pos t t ht_abs ht_abs
  have hm0 : 0 < m := by rw [hm]; exact RNotes.PartI.Chapter02.qPochR_pos (t^2) (t^2) ht2_abs ht2_abs
  have he0 : 0 < e := by rw [he]; positivity
  have hc1_le : c1 ≤ 1 := by
    rw [hc1]
    have ht2_le : t^2 ≤ 1 := pow_le_one₀ (n := 2) ht0.le ht1.le
    have hfac0 : ∀ N : ℕ, 0 ≤ 1 - t*(t^2)^N := by
      intro N
      have hlt : t*(t^2)^N < 1 := by
        calc t*(t^2)^N ≤ t*1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (n := N) (sq_nonneg t) ht2_le) ht0.le
          _ < 1 := by simpa using ht1
      linarith
    have hfin : ∀ N : ℕ, (∏ k ∈ Finset.range N, (1 - t*(t^2)^k)) ≤ 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ]
        calc (∏ k ∈ Finset.range N, (1 - t*(t^2)^k)) * (1 - t*(t^2)^N)
            ≤ 1 * (1 - t*(t^2)^N) := mul_le_mul_of_nonneg_right ih (hfac0 N)
          _ ≤ 1 * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1)
              have hnn : 0 ≤ t*(t^2)^N := mul_nonneg ht0.le (pow_nonneg (sq_nonneg t) _)
              linarith
          _ = 1 := by norm_num
    have htend : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - t*(t^2)^k))
        atTop (nhds (RNotes.PartI.Chapter02.qPochR t (t^2))) :=
      (RNotes.PartI.Chapter02.qPochR_multipliable t (t^2) ht2_abs).hasProd.tendsto_prod_nat
    exact le_of_tendsto_of_tendsto' htend tendsto_const_nhds hfin
  have hp_le_m : p ≤ m := by rw [hp_eq]; nlinarith [hc1_le, hm0]
  have hratio : 1 ≤ m/p := by
    rw [le_div_iff₀ hp0]; linarith
  have hX_ge : e ≤ e*m/p := by
    calc e = e*1 := by rw [mul_one]
      _ ≤ e*(m/p) := mul_le_mul_of_nonneg_left hratio he0.le
      _ = e*m/p := by ring
  set Y : ℝ := (e*m/p)^6 with hY
  have hY_ge : e^6 ≤ Y := by
    rw [hY]; exact pow_le_pow_left₀ he0.le hX_ge 6
  have hY2_ge : e^12 ≤ Y^2 := by
    have h := pow_le_pow_left₀ (pow_nonneg he0.le 6) hY_ge 2
    rwa [← pow_mul] at h
  have he12 : e^12 = Real.exp (-Real.pi*s) := by
    rw [he, ← Real.exp_nat_mul]; ring
  have hpi_s_lt : Real.pi*s < 1 := by
    rw [hs]
    have hpi : Real.pi < Real.sqrt 10 := by
      have h315 : Real.pi < 3.15 := Real.pi_lt_d2
      have hsqrt : (3.15:ℝ) < Real.sqrt 10 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
      linarith
    have hsqrt_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
    rw [show Real.pi * (1/Real.sqrt 10) = Real.pi / Real.sqrt 10 by ring]
    rw [div_lt_one hsqrt_pos]
    exact hpi
  have hexp_gt : (9 - 4*Real.sqrt 5)/8 < Real.exp (-Real.pi*s) := by
    have h1 : Real.exp (-1) < Real.exp (-Real.pi*s) := by
      apply Real.exp_lt_exp.mpr; linarith
    have h2 : (9 - 4*Real.sqrt 5)/8 < Real.exp (-1) := by
      have hsqrt5 : 2 < Real.sqrt 5 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
      have hexp : (73/200:ℝ) < Real.exp (-1) := by linarith [Real.exp_neg_one_gt_d9]
      nlinarith
    linarith
  have hY2_gt : (9 - 4*Real.sqrt 5)/8 < Y^2 := by
    linarith [hY2_ge, he12, hexp_gt]
  have h12 : (e*m/p)^12 = Y^2 := by rw [hY]; ring
  have hYeq : 4*Y = s*(8*Y^2+1) := by
    linear_combination hV4 + 8*s*h12
  have hquartic : 64*Y^4 - 144*Y^2 + 1 = 0 := by
    have h2 := congrArg (fun x : ℝ => x^2) hYeq
    linear_combination -10 * h2 - 10 * (8*Y^2+1)^2 * hs2
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  set a : ℝ := (9 + 4*Real.sqrt 5)/8 with ha
  set b : ℝ := (9 - 4*Real.sqrt 5)/8 with hb
  have hfac : 64*(Y^2 - a)*(Y^2 - b) = 64*Y^4 - 144*Y^2 + 1 := by
    linear_combination -16 * h5
  have hprod : (Y^2 - a)*(Y^2 - b) = 0 := by
    linear_combination (hfac + hquartic)/64
  rcases mul_eq_zero.mp hprod with h | h
  · have : Y^2 = a := by linarith
    rw [h12]; exact this
  · exfalso
    have : Y^2 = b := by linarith
    linarith [hY2_gt]

/-- V6: the value of 16X^8. -/
lemma e341_V6 (e p m : ℝ)
    (he0 : 0 < e) (hp0 : 0 < p)
    (hY2 : (e*m/p)^12 = (9 + 4*Real.sqrt 5)/8) :
    16*(e*m/p)^8 = 14 + 6*Real.sqrt 5 := by
  have h5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hcube : ((e*m/p)^4)^3 = ((3+Real.sqrt 5)/4)^3 := by
    rw [← pow_mul, show 4*3 = 12 by norm_num, hY2]
    linear_combination -(Real.sqrt 5 + 9)/64 * h5
  have hX4_eq : (e*m/p)^4 = (3+Real.sqrt 5)/4 :=
    (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0)).mp hcube
  have hX8 : (e*m/p)^8 = ((3+Real.sqrt 5)/4)^2 := by
    rw [show (e*m/p)^8 = ((e*m/p)^4)^2 by ring, hX4_eq]
  rw [hX8]
  linear_combination h5

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
lemma e341_ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- V7: the quartic for `u = ch03CubicReal (exp(-π√10))`. -/
lemma e341_V7 (u : ℝ)
    (hu : u = ch03CubicReal (Real.exp (-Real.pi * Real.sqrt 10))) :
    (14 + 6*Real.sqrt 5)*u^4 + 8*u^3 + (14 + 6*Real.sqrt 5)*u - 1 = 0 := by
  set s : ℝ := 1/Real.sqrt 10 with hs
  set e : ℝ := Real.exp (-Real.pi*s/12) with he
  set t : ℝ := e^24 with ht
  set p : ℝ := RNotes.PartI.Chapter02.qPochR t t with hp
  set m : ℝ := RNotes.PartI.Chapter02.qPochR (t^2) (t^2) with hm
  set f : ℝ := RNotes.PartI.Chapter02.qPochR (t^5) (t^5) with hf
  set n : ℝ := RNotes.PartI.Chapter02.qPochR (t^10) (t^10) with hn
  set c1 : ℝ := RNotes.PartI.Chapter02.qPochR t (t^2) with hc1
  set c5 : ℝ := RNotes.PartI.Chapter02.qPochR (t^5) (t^10) with hc5
  have hspos : 0 < s := by rw [hs]; positivity
  have he0 : 0 < e := by rw [he]; positivity
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t < 1 := by
    rw [ht, he, ← Real.exp_nat_mul, Real.exp_lt_one_iff]
    have hneg : -Real.pi * s / 12 < 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hspos, hpi]
    exact mul_neg_of_pos_of_neg (by norm_num) hneg
  have ht_abs : |t| < 1 := by rw [abs_of_pos ht0]; exact ht1
  have ht2_abs : |t^2| < 1 := by
    rw [abs_of_pos (pow_pos ht0 2)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht5_abs : |t^5| < 1 := by
    rw [abs_of_pos (pow_pos ht0 5)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have ht10_abs : |t^10| < 1 := by
    rw [abs_of_pos (pow_pos ht0 10)]
    exact pow_lt_one₀ ht0.le ht1 (by norm_num)
  have hp0 : 0 < p := by rw [hp]; exact RNotes.PartI.Chapter02.qPochR_pos t t ht_abs ht_abs
  have hm0 : 0 < m := by rw [hm]; exact RNotes.PartI.Chapter02.qPochR_pos (t^2) (t^2) ht2_abs ht2_abs
  have hn0 : 0 < n := by rw [hn]; exact RNotes.PartI.Chapter02.qPochR_pos (t^10) (t^10) ht10_abs ht10_abs
  have hV1 := e341_V1 s e t p m f n hs he ht hp hm hf hn
  have hV2 := e341_V2 t p m f n c1 c5 hp hm hf hn hc1 hc5 ht0 ht1
  have hV3 := e341_V3 t p m f n c1 c5 hp hm hf hn hc1 hc5 ht0 ht1 hV2.1 hV2.2
  have hV4 := e341_V4 s e t p m f n hs ht hp0 hm0 he0 hV3 hV1.1 hV1.2
  have hV5 := e341_V5 s e t p m c1 hs he hp hm hc1 ht0 ht1 hV2.1 hV4
  have hV6 := e341_V6 e p m he0 hp0 hV5
  set r0 : ℝ := ch03SignedRoot (Real.exp (-Real.pi * Real.sqrt 10)) with hr0def
  have h10s : 10*s = Real.sqrt 10 := by
    rw [hs]; field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  have hr0_eq : r0 = e^40 := by
    rw [hr0def]
    rw [show -Real.pi * Real.sqrt 10 = -(Real.pi * Real.sqrt 10) by ring]
    rw [(signed_root_exp (c := Real.pi * Real.sqrt 10) (by positivity)).1]
    rw [he, ← Real.exp_nat_mul]
    congr 1
    rw [← h10s]
    ring
  have hr0pos : 0 < r0 := by rw [hr0_eq]; positivity
  have hr0_lt1 : r0 < 1 := by
    rw [hr0_eq, ← Real.exp_nat_mul, Real.exp_lt_one_iff]
    have hneg : -Real.pi * s / 12 < 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith [hspos, hpi]
    exact mul_neg_of_pos_of_neg (by norm_num) hneg
  have hr0norm : ‖(r0 : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0pos]
    exact hr0_lt1
  have hr0ne : (r0 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr0pos
  have hK := e341_K (r0 : ℂ) hr0norm hr0ne
  have hG : ch03Cubic (r0 : ℂ) = (u : ℂ) := by
    rw [hu]
    unfold ch03CubicReal
    rw [hr0def]
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]
      exact e341_ch03Cubic_im_zero hr0pos hr0_lt1
  have hr0cube : ((r0 : ℂ)^3) = ((t^5 : ℝ) : ℂ) := by
    rw [hr0_eq, ht]
    push_cast
    ring
  have hr0six : ((r0 : ℂ)^6) = ((t^10 : ℝ) : ℂ) := by
    rw [hr0_eq, ht]
    push_cast
    ring
  have ha : qPochInf ((r0:ℂ)^3) ((r0:ℂ)^6) = (c5 : ℂ) := by
    rw [hr0cube, hr0six, hc5, e341_qPochInf_eq]
    exact (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (t^5) (t^10) ht10_abs).symm
  rw [hG, ha] at hK
  have hK_real : r0 * (1 - 8*u^3) = u * (1 + u^3) * c5^8 := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination hK
  set X : ℝ := e*m/p with hX
  have hc5_eq : c5 = Real.sqrt 2 * e^5 * X := by
    have hf' : f = Real.sqrt (2*s) * e^2 * m / e^5 := by
      rw [← hV1.2]; field_simp [ne_of_gt he0]
    have hn' : n = Real.sqrt s * e * p / e^10 := by
      rw [← hV1.1]; field_simp [ne_of_gt he0]
    have hsqrt : Real.sqrt (2*s) = Real.sqrt 2 * Real.sqrt s := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [show c5 = f/n by rw [hV2.2]; field_simp [ne_of_gt hn0]]
    rw [hf', hn', hX, hsqrt]
    field_simp [ne_of_gt he0, ne_of_gt hp0, ne_of_gt hspos]
  have hc5pow : c5^8 = 16*r0*X^8 := by
    have hsqrt2_8 : (Real.sqrt 2)^8 = 16 := by
      rw [show (Real.sqrt 2)^8 = ((Real.sqrt 2)^2)^4 by ring,
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [hc5_eq, hr0_eq]
    rw [show (Real.sqrt 2 * e^5 * X)^8 = (Real.sqrt 2)^8 * e^40 * X^8 by ring]
    rw [hsqrt2_8]
  rw [hc5pow] at hK_real
  have hcancel : 1 - 8*u^3 = 16*u*(1+u^3)*X^8 := by
    have h' : r0 * (1 - 8*u^3) = r0 * (16*u*(1+u^3)*X^8) := by
      linear_combination hK_real
    exact mul_left_cancel₀ (ne_of_gt hr0pos) h'
  have hcancel' : 1 - 8*u^3 = u*(1+u^3)*(16*X^8) := by
    linear_combination hcancel
  rw [hV6] at hcancel'
  linear_combination -hcancel'

end
end RamanujanLostNotebook.PartI


