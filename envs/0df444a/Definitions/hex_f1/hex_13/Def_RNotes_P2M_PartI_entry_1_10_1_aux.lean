-- Prove2me | Definitions.hex_f1.hex_13.Def_RNotes_P2M_PartI_entry_1_10_1_aux
-- name    : RNotes_P2M_PartI_entry_1_10_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T04:58:59.888355+00:00
-- url     : https://prove2.me/theorems/f11323e0-0c7d-565a-b998-e088becff3ba
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_10_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_10_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_10_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
import Definitions.hex_8d.hex_ad.Def_RNotes_P2M_PartI_lemma_1_10_3_p01
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Shared lemmas for the Cardano entries 1.10.1 (p01, p02).
No node header: this is a helper module.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1101Aux

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open scoped Topology

noncomputable section

/-- The primitive cube root of unity `ω = exp(2πi/3)`. -/
lemma omega_value :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) =
      (-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I := by
  have harg : 2*(Real.pi:ℂ)*Complex.I/3 =
      ((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hc : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three] <;> ring
  have hs : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.sin_pi_sub,Real.sin_pi_div_three]
  rw [harg]
  calc
    _ = ((-1/2:ℝ):ℂ)+((Real.sqrt 3/2:ℝ):ℂ)*Complex.I := by
      apply Complex.ext
      · simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,hc]
      · simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,hs]
    _ = _ := by push_cast <;> ring

/-- `ω^2`, where `ω = exp(2πi/3)`. -/
lemma omega_sq :
    (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 =
      (-1/2:ℂ)-(Real.sqrt 3:ℂ)/2*Complex.I := by
  have hw := omega_value
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h3C : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast h3
  rw [hw]
  linear_combination ((Real.sqrt 3:ℂ)^2/4)*Complex.I_sq-(1/4:ℂ)*h3C

/-- `eulerF` at a real argument is the cast of the real `E`. -/
lemma E_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    eulerF (q:ℂ) = (E q:ℂ) := by
  have h := (poch_cast q q (by simpa only [abs_of_pos h0] using h1)).symm
  exact h

/-- The principal complex cube root cubed is the input. -/
lemma cube_root_pow (z : ℂ) : ch1CubeRoot z ^ 3 = z := by
  unfold ch1CubeRoot
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 3

/-- The principal cube root of `x + iy` with `y < 0` has positive real part
and negative imaginary part. -/
lemma cube_root_lower (x y : ℝ) (hy : y < 0) :
    0 < (ch1CubeRoot ((x:ℂ) + (y:ℂ)*Complex.I)).re ∧
      (ch1CubeRoot ((x:ℂ) + (y:ℂ)*Complex.I)).im < 0 := by
  set z : ℂ := (x:ℂ) + (y:ℂ)*Complex.I with hz
  have hz0 : z ≠ 0 := by
    intro h
    have : z.im = 0 := by rw [h]; simp
    simp [hz] at this
    linarith
  have harg_neg : z.arg < 0 := by
    rw [Complex.arg_neg_iff]
    simpa [hz] using hy
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have htheta_neg : z.arg/3 < 0 := by linarith
  have htheta_gt : -Real.pi/2 < z.arg/3 := by linarith
  have hcos : 0 < Real.cos (z.arg/3) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : Real.sin (z.arg/3) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt htheta_neg (by linarith)
  have hre : (Complex.log z * 3⁻¹).re = Real.log ‖z‖ / 3 := by
    rw [Complex.mul_re, Complex.log_re]
    norm_num
    ring
  have him : (Complex.log z * 3⁻¹).im = z.arg/3 := by
    rw [Complex.mul_im, Complex.log_im]
    norm_num
    ring
  rw [ch1CubeRoot, one_div, Complex.cpow_def_of_ne_zero hz0]
  constructor
  · rw [Complex.exp_re, hre, him]
    exact mul_pos (Real.exp_pos _) hcos
  · rw [Complex.exp_im, hre, him]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin

/-- The real and imaginary parts of `(a+bi)^3`. -/
lemma cube_parts (a b x y : ℝ)
    (h : ((a:ℂ) + (b:ℂ)*Complex.I)^3 = (x:ℂ) + (y:ℂ)*Complex.I) :
    a^3 - 3*a*b^2 = x ∧ 3*a^2*b - b^3 = y := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.mul_re, Complex.mul_im, pow_succ] at hre him
  constructor <;> nlinarith

/-- If `a^3-3ab^2 = x`, `3a^2b-b^3 = y` and `x^2+y^2 = m^3` with `m>0`,
then `a^2+b^2 = m`. -/
lemma modulus (a b x y m : ℝ) (hm : 0 < m)
    (hx : a^3-3*a*b^2 = x) (hy : 3*a^2*b-b^3 = y)
    (hxy : x^2+y^2 = m^3) :
    a^2+b^2 = m := by
  have hC4 : (a^2+b^2)^3 = (a^3-3*a*b^2)^2 + (3*a^2*b-b^3)^2 := by ring
  have hpow : (a^2+b^2)^3 = m^3 := by
    rw [hC4, hx, hy, hxy]
  exact (pow_left_inj₀ (by positivity : 0 ≤ a^2+b^2) hm.le
    (by norm_num : (3:ℕ) ≠ 0)).mp hpow

/-- The cubic `X^3-3mX-2P` factors through the three Cardano roots. -/
lemma cubic_roots (a b m P X : ℝ) (hm : a^2+b^2 = m)
    (hP : a^3-3*a*b^2 = P) :
    (X - 2*a)*(X + a + Real.sqrt 3*b)*(X + a - Real.sqrt 3*b) =
      X^3 - 3*m*X - 2*P := by
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (-3*X)*hm + (-2)*hP + (b^2*(2*a-X))*h3

/-- `ω(a+bi) + ω^2(a-bi) = -a - √3 b`. -/
lemma omega_conj_sum (a b : ℝ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) * ((a:ℂ)+(b:ℂ)*Complex.I) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 *
        ((a:ℂ)-(b:ℂ)*Complex.I) = ((-a - Real.sqrt 3*b : ℝ):ℂ) := by
  have hw := omega_value
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h3C : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast h3
  have hw2 : (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 =
      (-1/2:ℂ)-(Real.sqrt 3:ℂ)/2*Complex.I := by
    rw [hw]
    linear_combination ((Real.sqrt 3:ℂ)^2/4)*Complex.I_sq-(1/4:ℂ)*h3C
  rw [hw2, hw]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- The cubic satisfied by `v = R (q^2)` with coefficients in `u = R q`. -/
lemma v_cubic (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    R q * R (q^2)^3 + R q^3 * R (q^2)^2 - R (q^2) + R q^2 = 0 := by
  have hv : 0 < R (q^2) :=
    R_pos _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hu : 0 < R q := R_pos q h0 h1
  have h := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
  have hden : R (q^2) + R q^2 ≠ 0 := by positivity
  have hh := (div_eq_iff hden).mp h
  linear_combination -hh

/-- The positive `T` appearing in the Cardano formula. -/
lemma T_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < E q ^ 3 / (Real.exp (Real.log q/2) * E (q^5)^3) := by
  have hq50 : 0 < q^5 := pow_pos h0 _
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hE1 : 0 < E q := E_pos q h0 h1
  have hE2 : 0 < E (q^5) := E_pos (q^5) hq50 hq51
  have he : 0 < Real.exp (Real.log q/2) := Real.exp_pos _
  positivity

/-- `T^2 = 1/u^5 - u^5 - 11`. -/
lemma T_sq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (E q ^ 3 / (Real.exp (Real.log q/2) * E (q^5)^3))^2 =
      1/(R q)^5 - (R q)^5 - 11 := by
  have hrr := rr_fifth_real q h0 h1
  have hexp : (Real.exp (Real.log q/2))^2 = q := by
    rw [← Real.exp_nat_mul]
    have h2 : (2:ℕ) * (Real.log q/2) = Real.log q := by ring
    rw [h2, Real.exp_log h0]
  rw [div_pow, mul_pow, hexp, hrr]
  ring

/-- The complex exponential `exp(log q / 2)` is the cast of the real one. -/
lemma exp_log_half (q : ℝ) :
    Complex.exp ((Real.log q:ℂ)/2) = ((Real.exp (Real.log q/2):ℝ):ℂ) := by
  have h : (Real.log q:ℂ)/2 = ((Real.log q/2:ℝ):ℂ) := by push_cast; ring
  rw [h, ← Complex.ofReal_exp]

/-- The golden bound `u^2 + u - 1 < 0` from `1/u^5 - u^5 - 11 > 0`. -/
lemma u_golden (u : ℝ) (hu : 0 < u) (h : 0 < 1/u^5 - u^5 - 11) :
    u^2 + u - 1 < 0 := by
  have h' : 0 < 1 - u^10 - 11*u^5 := by
    have hu5 : 0 < u^5 := pow_pos hu 5
    have hm := mul_pos hu5 h
    field_simp [hu.ne'] at hm
    linarith
  have hu1 : u < 1 := by
    by_contra hge
    push Not at hge
    have h10 : 1 ≤ u^10 := one_le_pow₀ hge
    have h5 : 1 ≤ u^5 := one_le_pow₀ hge
    nlinarith
  have hfac : u^10 + 11*u^5 - 1 =
      (u^2+u-1)*(u^8-u^7+2*u^6-3*u^5+5*u^4+3*u^3+2*u^2+u+1) := by ring
  have hK : 0 < u^8-u^7+2*u^6-3*u^5+5*u^4+3*u^3+2*u^2+u+1 := by
    have hu5le : u^5 ≤ u^4 := by
      calc u^5 = u^4*u := by ring
        _ ≤ u^4*1 := mul_le_mul_of_nonneg_left hu1.le (pow_nonneg hu.le 4)
        _ = u^4 := by ring
    have hu7le : u^7 ≤ u^4 := by
      calc u^7 = u^4*u^3 := by ring
        _ ≤ u^4*1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ hu.le hu1.le) (pow_nonneg hu.le 4)
        _ = u^4 := by ring
    have hKlow : u^8+2*u^6+u^4+3*u^3+2*u^2+u+1 ≤
        u^8-u^7+2*u^6-3*u^5+5*u^4+3*u^3+2*u^2+u+1 := by
      nlinarith [hu5le, hu7le]
    have hKpos2 : 0 < u^8+2*u^6+u^4+3*u^3+2*u^2+u+1 := by positivity
    linarith
  by_contra hnonneg
  push Not at hnonneg
  have hnon : 0 ≤ u^10 + 11*u^5 - 1 := by
    rw [hfac]
    exact mul_nonneg hnonneg hK.le
  linarith

/-- `v = R(q^2) < R q = u` on the whole positive unit interval. -/
lemma v_lt_u (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : R (q^2) < R q := by
  have hu := R_pos q h0 h1
  have hv := R_pos (q^2) (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  obtain ⟨hk0, hk1, hu5, hv5⟩ := k_parameterization q h0 h1
  set kk : ℝ := R q * R (q^2)^2 with hkk
  have hk0' : 0 < kk := by rw [hkk]; exact hk0
  have hk1' : kk < 1 := by rw [hkk]; exact hk1
  have hu5' : R q^5 = kk * ((1-kk)/(1+kk))^2 := by rw [hkk]; exact hu5
  have hv5' : R (q^2)^5 = kk^2 / ((1-kk)/(1+kk)) := by rw [hkk]; exact hv5
  have hkq : k q = kk := by rw [hkk]; rfl
  have hden : 0 < 1 - kk^2 := by nlinarith
  have hnum : 0 < 1 - 4*kk - kk^2 := by
    have hE1 := e182_s_ratio q h0 h1
    rw [hkq] at hE1
    have hs1 := RNotes.PartI.Chapter02.Entry_2_5_1.s1_pos251 q h0 h1
    have hpos : 0 < (1 - 4*kk - kk^2)/(1 - kk^2) := by
      rw [← hE1]
      exact sq_pos_of_ne_zero (ne_of_gt hs1)
    have hm := mul_pos hpos hden
    field_simp [hden.ne'] at hm
    linarith
  have hv5'' : R (q^2)^5 = kk^2 * (1+kk)/(1-kk) := by
    rw [hv5', div_div_eq_mul_div]
  have hu5'' : (R q)^5 = kk * (1-kk)^2/(1+kk)^2 := by
    rw [hu5', div_pow, ← mul_div_assoc]
  have hpowlt : R (q^2)^5 < (R q)^5 := by
    rw [hv5'', hu5'']
    have h1m : 0 < 1 - kk := by linarith
    have h1p2 : 0 < (1 + kk)^2 := by positivity
    rw [div_lt_div_iff₀ h1m h1p2]
    have key : kk*(1-kk)^2*(1-kk) - kk^2*(1+kk)*(1+kk)^2 =
        kk*(1 - 4*kk - kk^2)*(1+kk^2) := by ring
    have hprod : 0 < kk*(1 - 4*kk - kk^2)*(1+kk^2) :=
      mul_pos (mul_pos hk0' hnum) (by positivity)
    linarith [key, hprod]
  exact lt_of_pow_lt_pow_left₀ 5 hu.le hpowlt

/-- Root selection for the Cardano cubic in v. -/
lemma cardano_select (u v A B m P : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (hB : 0 < B) (hvu : v < u)
    (hmod : A^2 + B^2 = m) (hP : A^3 - 3*A*B^2 = P)
    (hmu : m = u^4 + 3/u) (hPu : P = u^6 + 18*u)
    (hf : u*v^3 + u^3*v^2 - v + u^2 = 0)
    (hg : u^2 + u - 1 < 0) :
    -3*v = u^2 + (-A + Real.sqrt 3*B) := by
  have hr3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hZv : (-3*v-u^2)^3 - 3*m*(-3*v-u^2) - 2*P = 0 := by
    have hrel : u*((-3*v-u^2)^3 - 3*m*(-3*v-u^2) - 2*P) =
        -27*(u*v^3+u^3*v^2-v+u^2) := by
      rw [hmu, hPu]; field_simp [hu.ne']; ring
    have hz : u*((-3*v-u^2)^3 - 3*m*(-3*v-u^2) - 2*P) = 0 := by
      rw [hrel, hf]; ring
    exact (mul_eq_zero.mp hz).resolve_left hu.ne'
  have hXlo : 0 < (-3*u-u^2)^3 - 3*m*(-3*u-u^2) - 2*P := by
    have hrel : u*((-3*u-u^2)^3 - 3*m*(-3*u-u^2) - 2*P) =
        -27*u*(u^2+1)*(u^2+u-1) := by
      rw [hmu, hPu]; field_simp [hu.ne']; ring
    have hpos : 0 < u*((-3*u-u^2)^3 - 3*m*(-3*u-u^2) - 2*P) := by
      rw [hrel]
      have hneg : u*(u^2+1)*(u^2+u-1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hu (by positivity)) hg
      nlinarith [hneg]
    exact pos_of_mul_pos_right hpos hu.le
  set Z1 : ℝ := -A + Real.sqrt 3*B with hZ1def
  set Z2 : ℝ := -A - Real.sqrt 3*B with hZ2def
  have hZ2ltZ1 : Z2 < Z1 := by rw [hZ1def, hZ2def]; nlinarith
  have hmod' : A^2 + (-B)^2 = m := by simpa using hmod
  have hP' : A^3 - 3*A*(-B)^2 = P := by simpa using hP
  have hfac_lo := cubic_roots A (-B) m P (-3*u-u^2) hmod' hP'
  have hfac_lo' : ((-3*u-u^2) - 2*A)*((-3*u-u^2) - Z1)*((-3*u-u^2) - Z2) > 0 := by
    have e1 : (-3*u-u^2) + A + Real.sqrt 3*(-B) = (-3*u-u^2) - Z1 := by rw [hZ1def]; ring
    have e2 : (-3*u-u^2) + A - Real.sqrt 3*(-B) = (-3*u-u^2) - Z2 := by rw [hZ2def]; ring
    rw [e1, e2] at hfac_lo
    rw [hfac_lo]; exact hXlo
  have hprod_neg : ((-3*u-u^2) - Z1)*((-3*u-u^2) - Z2) < 0 := by
    by_contra h
    push Not at h
    have hneg : -3*u-u^2 - 2*A < 0 := by
      have : 0 < u^2 := sq_pos_of_ne_zero (ne_of_gt hu)
      linarith
    have hm := mul_nonpos_of_nonpos_of_nonneg hneg.le h
    nlinarith [hfac_lo']
  have hbetween : Z2 < -3*u-u^2 ∧ -3*u-u^2 < Z1 := by
    constructor
    · by_contra h
      push Not at h
      have h1 : -3*u-u^2 - Z1 ≤ 0 := by linarith
      have h2 : -3*u-u^2 - Z2 ≤ 0 := by linarith
      have hm := mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)
      nlinarith [hprod_neg]
    · by_contra h
      push Not at h
      have h1 : 0 ≤ -3*u-u^2 - Z1 := by linarith
      have h2 : 0 ≤ -3*u-u^2 - Z2 := by linarith
      have hm := mul_nonneg h1 h2
      nlinarith [hprod_neg]
  have hfac_v := cubic_roots A (-B) m P (-3*v-u^2) hmod' hP'
  have hfac_v' : ((-3*v-u^2) - 2*A)*((-3*v-u^2) - Z1)*((-3*v-u^2) - Z2) = 0 := by
    have e1 : (-3*v-u^2) + A + Real.sqrt 3*(-B) = (-3*v-u^2) - Z1 := by rw [hZ1def]; ring
    have e2 : (-3*v-u^2) + A - Real.sqrt 3*(-B) = (-3*v-u^2) - Z2 := by rw [hZ2def]; ring
    rw [e1, e2] at hfac_v
    rw [hfac_v]; exact hZv
  have hZv_gt_Xlo : -3*u-u^2 < -3*v-u^2 := by linarith
  rcases mul_eq_zero.mp hfac_v' with h0 | h2
  · rcases mul_eq_zero.mp h0 with h0 | h1
    · have hneg : -3*v-u^2 < 0 := by
        have : 0 < u^2 := sq_pos_of_ne_zero (ne_of_gt hu)
        linarith
      linarith
    · rw [hZ1def] at h1
      linarith
  · exfalso
    linarith [h2, hbetween.1, hZv_gt_Xlo]

/-- Cardano formula for v = R(q^2) as a function of u = R(q). -/
lemma cardano_v (u v T : ℝ) (hu : 0 < u) (hv : 0 < v) (hT : 0 < T)
    (hT5 : u^5*T^2 = 1 - u^10 - 11*u^5)
    (hf : u*v^3 + u^3*v^2 - v + u^2 = 0) (hvu : v < u)
    (hg : u^2 + u - 1 < 0) :
    ((-3*v : ℝ):ℂ) = (u:ℂ)^2 +
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) *
        ch1CubeRoot (((u^6+18*u:ℝ):ℂ) + ((-(3*Real.sqrt 3*u*T):ℝ):ℂ)*Complex.I) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 *
        ch1CubeRoot (((u^6+18*u:ℝ):ℂ) - ((-(3*Real.sqrt 3*u*T):ℝ):ℂ)*Complex.I) := by
  set P : ℝ := u^6 + 18*u with hPdef
  set S : ℝ := 3*Real.sqrt 3*u*T with hSdef
  set m : ℝ := u^4 + 3/u with hmdef
  have hSpos : 0 < S := by rw [hSdef]; positivity
  have hSneg : -S < 0 := by linarith
  have hSnz : -S ≠ 0 := by linarith
  have hmpos : 0 < m := by rw [hmdef]; positivity
  set γ : ℂ := ch1CubeRoot ((P:ℂ) + ((-S:ℝ):ℂ)*Complex.I) with hγdef
  have hγ := cube_root_lower P (-S) hSneg
  have hA : 0 < γ.re := hγ.1
  have hB : 0 < -γ.im := by linarith [hγ.2]
  set B : ℝ := -γ.im with hBdef
  have hBpos : 0 < B := hB
  have hγform : γ = (γ.re:ℂ) + ((-B:ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · simp
    · simp
      rw [hBdef]
      ring
  have hγcube : γ^3 = (P:ℂ) + ((-S:ℝ):ℂ)*Complex.I := by
    rw [hγdef]; exact cube_root_pow _
  have hparts := cube_parts γ.re γ.im P (-S) (by
    have h : (γ.re:ℂ) + (γ.im:ℂ)*Complex.I = γ := Complex.re_add_im γ
    rw [h]
    exact hγcube)
  obtain ⟨hA3, hB3⟩ := hparts
  have himB : γ.im = -B := by rw [hBdef]; ring
  have hA3' : γ.re^3 - 3*γ.re*(-B)^2 = P := by
    rw [himB] at hA3
    exact hA3
  have hB3' : 3*γ.re^2*(-B) - (-B)^3 = -S := by
    rw [himB] at hB3
    exact hB3
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hC3 : P^2 + S^2 = m^3 := by
    have hmain : u^3*(P^2+S^2) = (u^5+3)^3 := by
      rw [hPdef, hSdef]
      linear_combination (9*u^5*T^2)*h3 + 27*hT5
    have hm3 : m^3 = (u^5+3)^3/u^3 := by
      rw [hmdef]; field_simp [hu.ne']
    rw [hm3]
    field_simp [hu.ne']
    linarith [hmain]
  have hmod : γ.re^2 + B^2 = m := by
    have hmod' := modulus γ.re (-B) P (-S) m hmpos hA3' hB3'
      (by
        have hs : (-S)^2 = S^2 := by ring
        rw [hs, hC3])
    simpa using hmod'
  have hconj : ch1CubeRoot ((P:ℂ) - ((-S:ℝ):ℂ)*Complex.I) =
      (γ.re:ℂ) - ((-B:ℝ):ℂ)*Complex.I :=
    lemma_1_10_3_p01 P (-S) γ.re (-B) (Or.inl hSnz) hγform
  have hA3B : γ.re^3 - 3*γ.re*B^2 = P := by linear_combination hA3'
  have hsel := cardano_select u v γ.re B m P hu hv hA hBpos hvu hmod hA3B
    hmdef hPdef hf hg
  have hω := omega_conj_sum γ.re (-B)
  have key : Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) * γ =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) *
        ((γ.re:ℂ) + ((-B:ℝ):ℂ)*Complex.I) := by
    rw [← hγform]
  rw [hconj, key]
  calc ((-3*v:ℝ):ℂ)
      = (u:ℂ)^2 + ((-γ.re - Real.sqrt 3*(-B):ℝ):ℂ) := by
        rw [hsel]; push_cast; ring
    _ = _ := by linear_combination -hω

/-- The cubic satisfied by `u = R q` with coefficients in `v = R(q^2)`. -/
lemma u_cubic (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    R (q^2)^2 * R q^3 + R q^2 + R (q^2)^3 * R q - R (q^2) = 0 := by
  have h := v_cubic q h0 h1
  linear_combination h

/-- The positive `T2` appearing in the Cardano formula for `R q`. -/
lemma T2_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < E (q^2)^3 / (q * E (q^10)^3) := by
  have hq20 : 0 < q^2 := pow_pos h0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq100 : 0 < q^10 := pow_pos h0 _
  have hq101 : q^10 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hE1 : 0 < E (q^2) := E_pos (q^2) hq20 hq21
  have hE2 : 0 < E (q^10) := E_pos (q^10) hq100 hq101
  positivity

/-- `T2^2 = 1/v^5 - v^5 - 11`. -/
lemma T2_sq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (E (q^2)^3 / (q * E (q^10)^3))^2 =
      1/(R (q^2))^5 - (R (q^2))^5 - 11 := by
  have hq20 : 0 < q^2 := pow_pos h0 _
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq100 : 0 < q^10 := pow_pos h0 _
  have hq101 : q^10 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hfr := rr_fifth_real (q^2) hq20 hq21
  have hq10 : (q^2)^5 = q^10 := by ring
  rw [hq10] at hfr
  rw [hfr]
  have hE10 : E (q^10) ≠ 0 := (E_pos (q^10) hq100 hq101).ne'
  field_simp [h0.ne', hE10]

/-- Cardano formula for `u = R q` as a function of `v = R(q^2)`. -/
lemma cardano_u (u v T : ℝ) (hu : 0 < u) (hv : 0 < v) (hT : 0 < T)
    (hT5 : v^5*T^2 = 1 - v^10 - 11*v^5)
    (hh : v^2*u^3 + u^2 + v^3*u - v = 0) :
    ((-3*u : ℝ):ℂ) = 1/(v:ℂ)^2 +
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) *
        ch1CubeRoot (((1/v^6 - 18/v:ℝ):ℂ) -
          ((-(3*Real.sqrt 3*T/v):ℝ):ℂ)*Complex.I) +
      (Complex.exp (2*(Real.pi:ℂ)*Complex.I/3))^2 *
        ch1CubeRoot (((1/v^6 - 18/v:ℝ):ℂ) +
          ((-(3*Real.sqrt 3*T/v):ℝ):ℂ)*Complex.I) := by
  set P : ℝ := 1/v^6 - 18/v with hPdef
  set S : ℝ := 3*Real.sqrt 3*T/v with hSdef
  set m : ℝ := 1/v^4 - 3*v with hmdef
  have hSpos : 0 < S := by rw [hSdef]; positivity
  have hSneg : -S < 0 := by linarith
  have hSnz : -S ≠ 0 := by linarith
  have hT5pos : 0 < 1 - v^10 - 11*v^5 := by rw [← hT5]; positivity
  have hmpos : 0 < m := by
    rw [hmdef]
    have h3 : 0 < 1 - 3*v^5 := by nlinarith [hT5pos, pow_pos hv 5]
    have hfrac : 1/v^4 - 3*v = (1 - 3*v^5)/v^4 := by
      field_simp [hv.ne']
    rw [hfrac]
    positivity
  set γ : ℂ := ch1CubeRoot ((P:ℂ) + ((-S:ℝ):ℂ)*Complex.I) with hγdef
  have hγ := cube_root_lower P (-S) hSneg
  have hA : 0 < γ.re := hγ.1
  have hB : 0 < -γ.im := by linarith [hγ.2]
  set B : ℝ := -γ.im with hBdef
  have hBpos : 0 < B := hB
  have hγform : γ = (γ.re:ℂ) + ((-B:ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · simp
    · simp
      rw [hBdef]
      ring
  have hγcube : γ^3 = (P:ℂ) + ((-S:ℝ):ℂ)*Complex.I := by
    rw [hγdef]; exact cube_root_pow _
  have hparts := cube_parts γ.re γ.im P (-S) (by
    have h : (γ.re:ℂ) + (γ.im:ℂ)*Complex.I = γ := Complex.re_add_im γ
    rw [h]
    exact hγcube)
  obtain ⟨hA3, hB3⟩ := hparts
  have himB : γ.im = -B := by rw [hBdef]; ring
  have hA3' : γ.re^3 - 3*γ.re*(-B)^2 = P := by
    rw [himB] at hA3
    exact hA3
  have hB3' : 3*γ.re^2*(-B) - (-B)^3 = -S := by
    rw [himB] at hB3
    exact hB3
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hC3 : P^2 + S^2 = m^3 := by
    have hmain : v^12*(P^2+S^2) = (1-3*v^5)^3 := by
      rw [hPdef, hSdef]
      field_simp [hv.ne']
      linear_combination (27*v^5)*hT5 + (9*v^10*T^2)*h3
    have hm3 : m^3 = (1-3*v^5)^3/v^12 := by
      rw [hmdef]; field_simp [hv.ne']
    rw [hm3]
    field_simp [hv.ne']
    linarith [hmain]
  have hmod : γ.re^2 + B^2 = m := by
    have hmod' := modulus γ.re (-B) P (-S) m hmpos hA3' hB3'
      (by
        have hs : (-S)^2 = S^2 := by ring
        rw [hs, hC3])
    simpa using hmod'
  have hconj : ch1CubeRoot ((P:ℂ) - ((-S:ℝ):ℂ)*Complex.I) =
      (γ.re:ℂ) - ((-B:ℝ):ℂ)*Complex.I :=
    lemma_1_10_3_p01 P (-S) γ.re (-B) (Or.inl hSnz) hγform
  have hA3B : γ.re^3 - 3*γ.re*B^2 = P := by linear_combination hA3'
  set Z1 : ℝ := -γ.re - Real.sqrt 3*B with hZ1def
  set Z2 : ℝ := -γ.re + Real.sqrt 3*B with hZ2def
  have hZ2gtZ1 : Z1 < Z2 := by
    rw [hZ1def, hZ2def]
    nlinarith [hBpos, Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)]
  have hZu : (-3*u - 1/v^2)^3 - 3*m*(-3*u - 1/v^2) - 2*P = 0 := by
    have hrel : v^6*((-3*u-1/v^2)^3 - 3*m*(-3*u-1/v^2) - 2*P) =
        -27*v^4*(v^2*u^3+u^2+v^3*u-v) := by
      rw [hmdef, hPdef]; field_simp [hv.ne']; ring
    have hz : v^6*((-3*u-1/v^2)^3 - 3*m*(-3*u-1/v^2) - 2*P) = 0 := by
      rw [hrel, hh]; ring
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 6 hv.ne')
  have hfac := cubic_roots γ.re B m P (-3*u - 1/v^2) hmod hA3B
  have hfac' : ((-3*u-1/v^2) - 2*γ.re)*((-3*u-1/v^2) - Z1)*((-3*u-1/v^2) - Z2) = 0 := by
    have e1 : (-3*u-1/v^2) + γ.re + Real.sqrt 3*B = (-3*u-1/v^2) - Z1 := by
      rw [hZ1def]; ring
    have e2 : (-3*u-1/v^2) + γ.re - Real.sqrt 3*B = (-3*u-1/v^2) - Z2 := by
      rw [hZ2def]; ring
    rw [e1, e2] at hfac
    rw [hfac]; exact hZu
  have hZu_ne_Z0 : (-3*u-1/v^2) ≠ 2*γ.re := by
    have hZu_neg : -3*u-1/v^2 < 0 := by
      have hv2 : 0 < 1/v^2 := by positivity
      linarith
    have hZ0 : 0 < 2*γ.re := by linarith [hA]
    linarith
  have hZu_ne_Z2 : (-3*u-1/v^2) ≠ Z2 := by
    intro hZuZ2
    set c1 : ℝ := -(1/v^2 + Z1)/3 with hc1def
    have hZ1root : -3*c1 - 1/v^2 = Z1 := by rw [hc1def]; ring
    have hfac1 := cubic_roots γ.re B m P Z1 hmod hA3B
    have e1 : Z1 + γ.re + Real.sqrt 3*B = Z1 - Z1 := by rw [hZ1def]; ring
    have e2 : Z1 + γ.re - Real.sqrt 3*B = Z1 - Z2 := by rw [hZ2def]; ring
    rw [e1, e2] at hfac1
    have hg2Z1 : Z1^3 - 3*m*Z1 - 2*P = 0 := by
      rw [← hfac1]; ring
    have hrel : v^6*((-3*c1-1/v^2)^3 - 3*m*(-3*c1-1/v^2) - 2*P) =
        -27*v^4*(v^2*c1^3+c1^2+v^3*c1-v) := by
      rw [hmdef, hPdef]; field_simp [hv.ne']; ring
    have hhc1 : v^2*c1^3+c1^2+v^3*c1-v = 0 := by
      have hz : v^6*((-3*c1-1/v^2)^3 - 3*m*(-3*c1-1/v^2) - 2*P) = 0 := by
        rw [hZ1root, hg2Z1]; ring
      rw [hrel] at hz
      have hcoef : -27*v^4 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hz).resolve_left hcoef
    have hc1gt : u < c1 := by
      have hZu_gt_Z1 : Z1 < -3*u - 1/v^2 := by
        rw [hZuZ2]; exact hZ2gtZ1
      rw [hc1def]; linarith
    have hdiff : (v^2*c1^3+c1^2+v^3*c1-v) - (v^2*u^3+u^2+v^3*u-v) =
        (c1-u)*(v^3 + v^2*(c1^2+c1*u+u^2) + c1+u) := by ring
    have hc1pos : 0 < c1 := by linarith
    have hposfac : 0 < v^3 + v^2*(c1^2+c1*u+u^2) + c1+u := by positivity
    have hdiffpos : 0 < (v^2*c1^3+c1^2+v^3*c1-v) - (v^2*u^3+u^2+v^3*u-v) := by
      rw [hdiff]
      exact mul_pos (by linarith) hposfac
    linarith [hhc1, hh, hdiffpos]
  have hZu_eq_Z1 : -3*u - 1/v^2 = Z1 := by
    rcases mul_eq_zero.mp hfac' with h0 | h2
    · rcases mul_eq_zero.mp h0 with h0 | h1
      · exact False.elim (hZu_ne_Z0 (sub_eq_zero.mp h0))
      · exact sub_eq_zero.mp h1
    · exact False.elim (hZu_ne_Z2 (sub_eq_zero.mp h2))
  have hfirst : ch1CubeRoot ((P:ℂ) - ((-S:ℝ):ℂ)*Complex.I) =
      (γ.re:ℂ) + (B:ℂ)*Complex.I := by
    rw [hconj]; push_cast; ring
  have hsecond : γ = (γ.re:ℂ) - (B:ℂ)*Complex.I := by
    apply Complex.ext
    · simp
    · simp
      rw [hBdef]
      ring
  have hω := omega_conj_sum γ.re B
  have key2 : Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2 *
        ch1CubeRoot ((P:ℂ) + ((-S:ℝ):ℂ)*Complex.I) =
      Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2 *
        ((γ.re:ℂ) - (B:ℂ)*Complex.I) := by
    rw [← hγdef]
    exact congrArg (fun z => Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)^2 * z) hsecond
  rw [hfirst, key2]
  calc ((-3*u:ℝ):ℂ)
      = 1/(v:ℂ)^2 + ((-γ.re - Real.sqrt 3*B:ℝ):ℂ) := by
        have hkey : (-3*u:ℝ) = 1/v^2 + (-γ.re - Real.sqrt 3*B) := by
          rw [hZ1def] at hZu_eq_Z1
          linarith
        have hcast : ((1:ℂ)/(v:ℂ)^2) = ((1/v^2:ℝ):ℂ) := by push_cast; ring
        rw [hcast]
        exact_mod_cast hkey
    _ = _ := by linear_combination -hω

end

end Entry1101Aux

end RamanujanLostNotebook.PartI


