-- Prove2me | Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
-- name    : RNotes_P2M_PartI_theorem_2_3_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:00:21.328753+00:00
-- url     : https://prove2.me/theorems/9d97f40c-2da2-58de-b3a7-bab74293e163
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_2_3_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_2_3_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_2_3_2_aux of the rnote repository at 4d5ddaa8.

import Definitions.hex_15.hex_3d.Def_RamanujanLostNotebook_PartI_ch02_ch02A
import Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
import Definitions.hex_4c.hex_75.Def_RamanujanLostNotebook_PartI_ch02_ch02Aprime
import Definitions.hex_8b.hex_e8.Def_RamanujanLostNotebook_PartI_ch02_ch02A1prime
import Definitions.hex_3b.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassG__3b3349
import Definitions.hex_5f.hex_fe.Def_RamanujanLostNotebook_PartI_ch02_ch02Classg
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_7b.hex_c6.Def_RNotes_PartI_Chapter02_RRClassInvariantCore
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Class invariants of Chapter 2 as real products

For a positive real `m` put `q = exp(-π √m)` and `y = exp(π √m / 24)`, so `y^24 q = 1`.
This module rewrites the platform quantities `ch02FReal`, `ch02ClassG`, `ch02Classg`,
`ch02Aprime`, `ch02A1prime` as real infinite products in `q`, and transports the generic
degree-five product relation `RRClassInvariantCore.mod5_product_complex`
(with `u = f(-z^2)/f(-z^10)`, `v = χ(z)/χ(z^5)`:
`u^4 v^4 - u^2 + z u^2 v^6 - 5 z v^2 = 0`) to every real `z` with `0 < |z| < 1`,
in particular to `z = -q`, which the `g`-invariants need.  These are the inputs of
Theorem 2.3.2 (Andrews–Berndt, Part I, p. 70).
-/

namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02

noncomputable section

/-- The platform infinite product at real arguments is the real infinite product. -/
theorem classInv_qPochInf_ofReal (a x : ℝ) (hx : |x| < 1) :
    qPochInf (a : ℂ) (x : ℂ) = ((qPochR a x : ℝ) : ℂ) := by
  have h := (qPochR_multipliable a x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  simpa only [qPochR, qPochInf, Complex.ofRealHom_eq_coe,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow] using h.symm

lemma classInv_abs_sq_lt (x : ℝ) (hx : |x| < 1) : |x ^ 2| < 1 := by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)

/-- `ch02FReal x = (x;x)_∞` for real `|x| < 1`. -/
theorem classInv_FReal (x : ℝ) (hx : |x| < 1) : ch02FReal x = qPochR x x := by
  unfold ch02FReal eulerF
  rw [classInv_qPochInf_ofReal x x hx, Complex.ofReal_re]

/-- `Re χ(x) = (-x;x^2)_∞` for real `|x| < 1`. -/
theorem classInv_chi (x : ℝ) (hx : |x| < 1) : (thetaChi (x : ℂ)).re = chi x := by
  unfold thetaChi chi
  have h : qPochInf (-(x : ℂ)) ((x : ℂ) ^ 2) = qPochInf ((-x : ℝ) : ℂ) ((x ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, classInv_qPochInf_ofReal _ _ (classInv_abs_sq_lt x hx), Complex.ofReal_re]

theorem classInv_chi_neg (x : ℝ) (hx : |x| < 1) :
    (thetaChi (-(x : ℂ))).re = chi (-x) := by
  have h := classInv_chi (-x) (by rwa [abs_neg])
  rwa [Complex.ofReal_neg] at h

theorem classInv_chi_pos (x : ℝ) (hx : |x| < 1) : 0 < chi x :=
  qPochR_pos _ _ (by rwa [abs_neg]) (classInv_abs_sq_lt x hx)

theorem classInv_qPochR_self_pos (x : ℝ) (hx : |x| < 1) : 0 < qPochR x x :=
  qPochR_pos _ _ hx hx

/-- `f(x) = χ(x) f(-x^2)`: `(-x;-x)_∞ = (-x;x^2)_∞ (x^2;x^2)_∞`. -/
theorem classInv_f_pos_arg (x : ℝ) (hx : |x| < 1) :
    qPochR (-x) (-x) = chi x * qPochR (x ^ 2) (x ^ 2) := by
  have h := qPochR_self_even_odd (-x) (by rwa [abs_neg])
  rw [neg_sq] at h
  rw [h]; rfl

/-- The degree-five product relation for every real `z` with `0 < |z| < 1`. -/
theorem classInv_mod5_real (z : ℝ) (hz0 : z ≠ 0) (hz : |z| < 1) :
    (qPochR (z ^ 2) (z ^ 2) / qPochR (z ^ 10) (z ^ 10)) ^ 4 * (chi z / chi (z ^ 5)) ^ 4 -
      (qPochR (z ^ 2) (z ^ 2) / qPochR (z ^ 10) (z ^ 10)) ^ 2 +
      z * (qPochR (z ^ 2) (z ^ 2) / qPochR (z ^ 10) (z ^ 10)) ^ 2 * (chi z / chi (z ^ 5)) ^ 6 -
      5 * z * (chi z / chi (z ^ 5)) ^ 2 = 0 := by
  have hn : ‖(z : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hc0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz0
  have h2 := classInv_abs_sq_lt z hz
  have h10 : |z ^ 10| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by norm_num)
  have h5 : |z ^ 5| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz (by norm_num)
  have h52 := classInv_abs_sq_lt (z ^ 5) h5
  have hcast (a x : ℝ) (hx : |x| < 1) :
      ((qPochR a x : ℝ) : ℂ) = RNotes.qPochhammerInfinity (a : ℂ) (x : ℂ) := by
    rw [← classInv_qPochInf_ofReal a x hx]; rfl
  have hu : (((qPochR (z ^ 2) (z ^ 2) / qPochR (z ^ 10) (z ^ 10) : ℝ)) : ℂ) =
      RRClassInvariantCore.uc (z : ℂ) := by
    unfold RRClassInvariantCore.uc RRClassInvariantCore.Bc
    rw [Complex.ofReal_div, hcast _ _ h2, hcast _ _ h10]
    push_cast
    rw [show ((z : ℂ) ^ 5) ^ 2 = (z : ℂ) ^ 10 by ring]
  have hv : (((chi z / chi (z ^ 5) : ℝ)) : ℂ) = RRClassInvariantCore.vc (z : ℂ) := by
    unfold RRClassInvariantCore.vc RRClassInvariantCore.Cc chi
    rw [Complex.ofReal_div, hcast _ _ h2, hcast _ _ h52]
    push_cast
    rfl
  have h := RRClassInvariantCore.mod5_product_complex (z : ℂ) hn hc0
  rw [← hu, ← hv] at h
  exact_mod_cast h

lemma classInv_sqrt_mul (k m : ℝ) (hk : 0 ≤ k) : Real.sqrt (k ^ 2 * m) = k * Real.sqrt m := by
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

lemma classInv_exp_pow (x c : ℝ) (k : ℕ) (h : c = k * x) : Real.exp c = Real.exp x ^ k := by
  rw [h, Real.exp_nat_mul]

/-- `ch02ClassG` as a real product. -/
theorem classInv_ClassG (m : ℝ) (hm : 0 < m) :
    ch02ClassG m = Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt m / 24) *
      chi (Real.exp (-Real.pi * Real.sqrt m)) := by
  have hs := Real.sqrt_pos.2 hm
  have hq : |Real.exp (-Real.pi * Real.sqrt m)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos hs]
  unfold ch02ClassG
  rw [classInv_chi _ hq]

/-- `ch02Classg` as a real product. -/
theorem classInv_Classg (m : ℝ) (hm : 0 < m) :
    ch02Classg m = Real.rpow 2 (-1 / 4 : ℝ) * Real.exp (Real.pi * Real.sqrt m / 24) *
      chi (-Real.exp (-Real.pi * Real.sqrt m)) := by
  have hs := Real.sqrt_pos.2 hm
  have hq : |Real.exp (-Real.pi * Real.sqrt m)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    nlinarith [mul_pos Real.pi_pos hs]
  unfold ch02Classg
  rw [classInv_chi_neg _ hq]

/-- The real data of Theorem 2.3.2 at a positive real `m`: with `q = exp(-π√m)` and
`y = exp(π√m/24)`, `u = f(-q^2)/f(-q^10)`, `v = χ(q)/χ(q^5)`, `w = χ(-q)/χ(-q^5)`, one has
`A' = y^8 u`, `A₁' = y^4 u v`, `G_{25m}/G_m = y^4/v`, `g_{25m}/g_m = y^4/w`, and the
degree-five product relation at `q` and at `-q`. -/
theorem classInv_degree_five_data (m : ℝ) (hm : 0 < m) :
    ∃ y q u v w : ℝ, 0 < y ∧ 0 < q ∧ q < 1 ∧ y ^ 24 * q = 1 ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
      ch02Aprime m = y ^ 8 * u ∧ ch02A1prime m = y ^ 4 * (u * v) ∧
      ch02ClassG (25 * m) / ch02ClassG m = y ^ 4 / v ∧
      ch02Classg (25 * m) / ch02Classg m = y ^ 4 / w ∧
      0 < ch02ClassG m ∧ 0 < ch02Classg m ∧
      0 < ch02FReal (Real.exp (-10 * (Real.sqrt m * Real.pi))) ∧
      0 < ch02FReal (-Real.exp (-5 * (Real.sqrt m * Real.pi))) ∧
      u ^ 4 * v ^ 4 - u ^ 2 + q * u ^ 2 * v ^ 6 - 5 * q * v ^ 2 = 0 ∧
      u ^ 4 * w ^ 4 - u ^ 2 - q * u ^ 2 * w ^ 6 + 5 * q * w ^ 2 = 0 := by
  have hs := Real.sqrt_pos.2 hm
  have hπs := mul_pos Real.pi_pos hs
  set s := Real.sqrt m with hs_def
  set q := Real.exp (-Real.pi * s) with hq_def
  set y := Real.exp (Real.pi * s / 24) with hy_def
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq_def, Real.exp_lt_one_iff]; linarith
  have hqa : |q| < 1 := by rwa [abs_of_pos hq0]
  have hy0 : 0 < y := Real.exp_pos _
  have hyq : y ^ 24 * q = 1 := by
    rw [hy_def, hq_def, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1; push_cast; ring
  have hpow (k : ℕ) (hk : k ≠ 0) : |q ^ k| < 1 := by
    rw [abs_pow, abs_of_pos hq0]; exact pow_lt_one₀ hq0.le hq1 hk
  have hpowneg (k : ℕ) (hk : k ≠ 0) : |-(q ^ k)| < 1 := by
    rw [abs_neg]; exact hpow k hk
  have hneg : |-q| < 1 := by rwa [abs_neg]
  -- exponentials
  have e2 : Real.exp (-2 * Real.pi * s) = q ^ 2 := classInv_exp_pow _ _ 2 (by push_cast; ring)
  have e10 : Real.exp (-10 * Real.pi * s) = q ^ 10 := classInv_exp_pow _ _ 10 (by push_cast; ring)
  have e10' : Real.exp (-10 * (s * Real.pi)) = q ^ 10 := classInv_exp_pow _ _ 10 (by push_cast; ring)
  have e5 : Real.exp (-5 * Real.pi * s) = q ^ 5 := classInv_exp_pow _ _ 5 (by push_cast; ring)
  have e5' : Real.exp (-5 * (s * Real.pi)) = q ^ 5 := classInv_exp_pow _ _ 5 (by push_cast; ring)
  have e8 : Real.exp (Real.pi * s / 3) = y ^ 8 := classInv_exp_pow _ _ 8 (by push_cast; ring)
  have e4 : Real.exp (Real.pi * s / 6) = y ^ 4 := classInv_exp_pow _ _ 4 (by push_cast; ring)
  have h25 : Real.sqrt (25 * m) = 5 * s := by
    rw [show (25 : ℝ) * m = 5 ^ 2 * m by norm_num, classInv_sqrt_mul 5 m (by norm_num)]
  have e25q : Real.exp (-Real.pi * Real.sqrt (25 * m)) = q ^ 5 := by
    rw [h25]; exact classInv_exp_pow _ _ 5 (by push_cast; ring)
  have e25y : Real.exp (Real.pi * Real.sqrt (25 * m) / 24) = y * y ^ 4 := by
    rw [h25, ← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
  -- products
  set B := qPochR (q ^ 2) (q ^ 2)
  set B5 := qPochR (q ^ 10) (q ^ 10)
  have hB : 0 < B := qPochR_pos _ _ (hpow 2 (by norm_num)) (hpow 2 (by norm_num))
  have hB5 : 0 < B5 := qPochR_pos _ _ (hpow 10 (by norm_num)) (hpow 10 (by norm_num))
  have hc : 0 < chi q := classInv_chi_pos q hqa
  have hc5 : 0 < chi (q ^ 5) := classInv_chi_pos _ (hpow 5 (by norm_num))
  have hcn : 0 < chi (-q) := classInv_chi_pos _ hneg
  have hcn5 : 0 < chi (-(q ^ 5)) := classInv_chi_pos _ (hpowneg 5 (by norm_num))
  have hcR : 0 < Real.rpow 2 (-1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨y, q, B / B5, chi q / chi (q ^ 5), chi (-q) / chi (-(q ^ 5)), hy0, hq0, hq1, hyq,
    div_pos hB hB5, div_pos hc hc5, div_pos hcn hcn5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ch02Aprime
    rw [e8, e2, e10, classInv_FReal _ (hpow 2 (by norm_num)),
      classInv_FReal _ (hpow 10 (by norm_num))]
    ring
  · unfold ch02A1prime
    rw [e4, show Real.exp (-Real.pi * s) = q from rfl, e5,
      classInv_FReal _ hneg, classInv_FReal _ (hpowneg 5 (by norm_num)),
      classInv_f_pos_arg q hqa, classInv_f_pos_arg (q ^ 5) (hpow 5 (by norm_num)),
      show (q ^ 5) ^ 2 = q ^ 10 by ring, show qPochR (q ^ 2) (q ^ 2) = B from rfl,
      show qPochR (q ^ 10) (q ^ 10) = B5 from rfl]
    field_simp
  · rw [classInv_ClassG _ (by positivity), classInv_ClassG m hm, e25q, e25y,
      show Real.exp (-Real.pi * Real.sqrt m) = q from rfl,
      show Real.exp (Real.pi * Real.sqrt m / 24) = y from rfl]
    field_simp
  · rw [classInv_Classg _ (by positivity), classInv_Classg m hm, e25q, e25y,
      show Real.exp (-Real.pi * Real.sqrt m) = q from rfl,
      show Real.exp (Real.pi * Real.sqrt m / 24) = y from rfl]
    field_simp
  · rw [classInv_ClassG m hm]; positivity
  · rw [classInv_Classg m hm]; positivity
  · rw [e10', classInv_FReal _ (hpow 10 (by norm_num))]; exact hB5
  · rw [e5', classInv_FReal _ (hpowneg 5 (by norm_num))]
    exact classInv_qPochR_self_pos _ (hpowneg 5 (by norm_num))
  · exact classInv_mod5_real q hq0.ne' hqa
  · have h := classInv_mod5_real (-q) (neg_ne_zero.mpr hq0.ne') hneg
    rw [show (-q) ^ 2 = q ^ 2 by ring, show (-q) ^ 10 = q ^ 10 by ring,
      show (-q) ^ 5 = -(q ^ 5) by ring] at h
    linear_combination h

/-- Clearing denominators in the minus form `A/(√5 V) - √5 V/A = (V^3 - V^{-3})/√5`. -/
theorem classInv_minus_form (A V : ℝ) (hA : A ≠ 0) (hV : V ≠ 0)
    (hkey : A ^ 2 * V ^ 2 - 5 * V ^ 4 = A * (V ^ 6 - 1)) :
    A / (Real.sqrt 5 * V) - Real.sqrt 5 * V / A = (V ^ 3 - 1 / V ^ 3) / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : Real.sqrt 5 ≠ 0 := by positivity
  have e : A / (Real.sqrt 5 * V) - Real.sqrt 5 * V / A - (V ^ 3 - 1 / V ^ 3) / Real.sqrt 5 =
      (A ^ 2 * V ^ 2 - Real.sqrt 5 ^ 2 * V ^ 4 - A * (V ^ 6 - 1)) / (Real.sqrt 5 * V ^ 3 * A) := by
    field_simp
  rw [h5, hkey, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

/-- Clearing denominators in the plus form `A/(√5 U) + √5 U/A = (U^3 + U^{-3})/√5`. -/
theorem classInv_plus_form (A U : ℝ) (hA : A ≠ 0) (hU : U ≠ 0)
    (hkey : A ^ 2 * U ^ 2 + 5 * U ^ 4 = A * (U ^ 6 + 1)) :
    A / (Real.sqrt 5 * U) + Real.sqrt 5 * U / A = (U ^ 3 + 1 / U ^ 3) / Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : Real.sqrt 5 ≠ 0 := by positivity
  have e : A / (Real.sqrt 5 * U) + Real.sqrt 5 * U / A - (U ^ 3 + 1 / U ^ 3) / Real.sqrt 5 =
      (A ^ 2 * U ^ 2 + Real.sqrt 5 ^ 2 * U ^ 4 - A * (U ^ 6 + 1)) / (Real.sqrt 5 * U ^ 3 * A) := by
    field_simp
  rw [h5, hkey, sub_self, zero_div] at e
  exact sub_eq_zero.mp e

end

end RamanujanLostNotebook.PartI


