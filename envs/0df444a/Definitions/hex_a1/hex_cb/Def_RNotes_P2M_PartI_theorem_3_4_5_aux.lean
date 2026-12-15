-- Prove2me | Definitions.hex_a1.hex_cb.Def_RNotes_P2M_PartI_theorem_3_4_5_aux
-- name    : RNotes_P2M_PartI_theorem_3_4_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:01:41.611627+00:00
-- url     : https://prove2.me/theorems/a1cbd8f2-961e-5cd9-a320-18f5436d5b86
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_3_4_5_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_3_4_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_3_4_5_aux of the rnote repository at 4d5ddaa8.

import Definitions.hex_05.hex_0c.Def_RamanujanLostNotebook_PartI_ch03_ch03ClassG
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
import Definitions.hex_0e.hex_2f.Def_RNotes_P2M_PartI_entry_3_4_1_aux
import Definitions.hex_9d.hex_97.Def_RNotes_P2M_PartI_theorem_2_3_2_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for Theorem 3.4.5 (negative cubic value from G class invariants)
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02

noncomputable section

/-- The class invariant `ch03ClassG n` is positive for `n > 0`. -/
lemma classG_pos (n : ℚ) (hn : 0 < n) : 0 < ch03ClassG n := by
  have hq0 : 0 < Real.exp (-Real.pi * Real.sqrt (n : ℝ)) := Real.exp_pos _
  have hq1 : Real.exp (-Real.pi * Real.sqrt (n : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < Real.pi * Real.sqrt (n : ℝ) := by positivity
    linarith
  have hq : |Real.exp (-Real.pi * Real.sqrt (n : ℝ))| < 1 := by
    rwa [abs_of_pos hq0]
  have hchi : 0 < RNotes.PartI.Chapter02.chi (Real.exp (-Real.pi * Real.sqrt (n : ℝ))) :=
    classInv_chi_pos _ hq
  have htheta : 0 < (thetaChi ((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)).re := by
    rw [classInv_chi _ hq]
    exact hchi
  unfold ch03ClassG
  have h2 : 0 < Real.rpow 2 (-1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have he : 0 < Real.exp (Real.pi * Real.sqrt (n : ℝ) / 24) := Real.exp_pos _
  positivity

/-- The `K` relation at real `s`: `s(1 - 8 G(s)^3) = G(s)(1+G(s)^3) a^8`, where
`a = (s^3; s^6)_∞` and `G(s)` is real for real `s`. -/
lemma t345_K (s : ℝ) (hs0 : s ≠ 0) (hs : |s| < 1) :
    s*(1-8*(ch03Cubic (s:ℂ)).re^3) =
      (ch03Cubic (s:ℂ)).re*(1+(ch03Cubic (s:ℂ)).re^3)*qPochR (s^3) (s^6)^8 := by
  have hn : ‖(s:ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hp (k : ℕ) (hk : k ≠ 0) : |s^k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg s) hs hk
  have e1 := classInv_qPochInf_ofReal (s^3) (s^6) (hp 6 (by norm_num))
  have e2 := classInv_qPochInf_ofReal (s^9) (s^18) (hp 18 (by norm_num))
  rw [Complex.ofReal_pow, Complex.ofReal_pow] at e1 e2
  obtain ⟨g, hg⟩ : ∃ g : ℝ, ch03Cubic (s:ℂ) = (g:ℂ) :=
    ⟨s*qPochR (s^3) (s^6)/qPochR (s^9) (s^18)^3, by
      rw [(entry_3_3_1_a (s:ℂ) hn).2.2.2.2, e1, e2, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_pow]⟩
  have hK := e341_K (s:ℂ) hn (by exact_mod_cast hs0)
  rw [hg, e1] at hK
  rw [hg, Complex.ofReal_re]
  exact_mod_cast hK

/-- The real data for the cubic continued fraction at `±q`, `0 < q < 1`:
`R = q^(1/3)`, `u = -G(-q)`, `v = G(q)`, all positive, with the three relations
`2u²v² + v - u = 0`, `R(1+8u³) = u(1-u³)χ(q)^8`,
`R(1-8v³) = v(1+v³)χ(-q)^8`. -/
lemma t345_data (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ R u v : ℝ, R = Real.rpow q (1/3) ∧ u = -ch03CubicReal (-q) ∧ 0 < R ∧ 0 < u ∧ 0 < v ∧
      2*u^2*v^2+v-u = 0 ∧ R*(1+8*u^3) = u*(1-u^3)*chi q^8 ∧
      R*(1-8*v^3) = v*(1+v^3)*chi (-q)^8 := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.rpow q (1/3) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hq0 _
  have hR1 : R < 1 := by rw [hR]; exact Real.rpow_lt_one hq0.le hq1 (by norm_num)
  have hR3 : R^3 = q := by
    rw [hR]
    have h := Real.rpow_inv_natCast_pow (x := q) (n := 3) hq0.le (by norm_num)
    simpa [one_div] using h
  have hRa : |R| < 1 := by rwa [abs_of_pos hR0]
  have k1 := t345_K R hR0.ne' hRa
  have k2 := t345_K (-R) (neg_ne_zero.mpr hR0.ne') (by rwa [abs_neg])
  have g1 : ch03CubicReal q = (ch03Cubic (R:ℂ)).re := by
    unfold ch03CubicReal; rw [signed_root_pos hq0, ← hR]
  have g2 : ch03CubicReal (-q) = (ch03Cubic ((-R:ℝ):ℂ)).re := by
    unfold ch03CubicReal; rw [signed_root_neg hq0, ← hR]
  have c1 : qPochR (R^3) (R^6) = chi (-q) := by
    unfold chi
    rw [neg_neg, neg_sq, ← hR3, show (R^3)^2 = R^6 by ring]
  have c2 : qPochR ((-R)^3) ((-R)^6) = chi q := by
    unfold chi
    rw [← hR3, show (-R)^3 = -R^3 by ring, show (-R)^6 = (R^3)^2 by ring]
  rw [← g1, c1] at k1
  rw [← g2, c2] at k2
  obtain ⟨hv, hu⟩ := cubic_product_real_signs hq0 hq1
  refine ⟨R, -ch03CubicReal (-q), ch03CubicReal q, hR, rfl, hR0, by linarith, hv, ?_, ?_, k1⟩
  · linear_combination cubic_sign_relation_real hq0 hq1
  · linear_combination -k2

/-- The `w`-relation: for the data of `t345_data`, `u < 1` and there is
`w = 1 + 4u²v` with `1 < w < 3`, `w² = 1 + 8u³`, and
`(3-w)³(w+1)χ(q)^8 = 16w³χ(-q)^8`. -/
lemma t345_w {R u v C c : ℝ} (hR : 0 < R) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (h1 : 2*u^2*v^2+v-u = 0) (h2 : R*(1+8*u^3) = u*(1-u^3)*C)
    (h3 : R*(1-8*v^3) = v*(1+v^3)*c) :
    u < 1 ∧ ∃ w, 1 < w ∧ w < 3 ∧ w^2 = 1+8*u^3 ∧ (3-w)^3*(w+1)*C = 16*w^3*c := by
  have hu3 : u^3 < 1 := by
    by_contra h
    have a1 := mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr (not_lt.mp h))) hC.le
    have a2 : 0 < R*(1+8*u^3) := by positivity
    nlinarith
  have hu1 : u < 1 := by
    by_contra h
    have := pow_le_pow_left₀ (zero_le_one' ℝ) (not_lt.mp h) 3
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = 1+4*u^2*v := ⟨_, rfl⟩
  have hpos : 0 < 4*u^2*v := by positivity
  have w1 : 1 < w := by linarith
  have w2 : w^2 = 1+8*u^3 := by rw [hw]; linear_combination 8*u^2*h1
  have w3 : w < 3 := by nlinarith
  have hvw : v*(w+1) = 2*u := by rw [hw]; linear_combination 2*h1
  have w0 : 0 < w+1 := by linarith
  have hv3 : v^3*(w+1)^2 = w-1 := by
    apply mul_right_cancel₀ w0.ne'
    linear_combination ((v*(w+1))^2+v*(w+1)*2*u+4*u^2)*hvw - w2
  have E2 : 16*R*w^2 = v*(w+1)*(9-w^2)*C := by
    linear_combination 16*h2 + 16*R*w2 - (9-w^2)*C*hvw + 2*u*C*w2
  have E3 : R*(3-w)^2 = v*w*(w+3)*c := by
    linear_combination (w+1)^2*h3 + 8*R*hv3 + v*c*hv3
  refine ⟨hu1, w, w1, w3, w2, ?_⟩
  have hm : 0 < v*(w+3)*R := mul_pos (mul_pos hv (by linarith)) hR
  apply mul_right_cancel₀ hm.ne'
  linear_combination -(3-w)^2*R*E2 + 16*w^2*R*E3

/-- Monotonicity of the class-invariant products: for `0 < q ≤ r < 1`,
`χ(q) ≤ χ(r)` and `χ(-r) ≤ χ(-q)`. -/
lemma t345_mono {q r : ℝ} (h0 : 0 < q) (hle : q ≤ r) (h1 : r < 1) :
    chi q ≤ chi r ∧ chi (-r) ≤ chi (-q) := by
  have hr := h0.trans_le hle
  have b (k : ℕ) : 0 ≤ q*(q^2)^k ∧ q*(q^2)^k ≤ r*(r^2)^k ∧ r*(r^2)^k ≤ 1 :=
    ⟨by positivity, by gcongr, mul_le_one₀ h1.le (by positivity)
      (pow_le_one₀ (by positivity) (pow_le_one₀ hr.le h1.le))⟩
  have t (c x : ℝ) (hx0 : 0 < x) (hx : x < 1) :
      Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1-c*(x^2)^k))
        Filter.atTop (nhds (qPochR c (x^2))) :=
    (qPochR_multipliable c (x^2)
      (classInv_abs_sq_lt x (by rwa [abs_of_pos hx0]))).hasProd.tendsto_prod_nat
  have hq1 := hle.trans_lt h1
  constructor
  · unfold chi
    refine le_of_tendsto_of_tendsto' (t (-q) q h0 hq1) (t (-r) r hr h1) fun N => ?_
    apply Finset.prod_le_prod <;> intro k _ <;> obtain ⟨b1,b2,b3⟩ := b k <;> linarith
  · unfold chi
    rw [neg_neg, neg_neg, neg_sq, neg_sq]
    refine le_of_tendsto_of_tendsto' (t r r hr h1) (t q q h0 hq1) fun N => ?_
    apply Finset.prod_le_prod <;> intro k _ <;> obtain ⟨b1,b2,b3⟩ := b k <;> linarith

/-- The negative cubic value is monotone increasing in `q`: for `0 < q ≤ r < 1`,
`-G(-q) ≤ -G(-r)`. -/
lemma t345_u_le {q r : ℝ} (h0 : 0 < q) (hle : q ≤ r) (h1 : r < 1) :
    -ch03CubicReal (-q) ≤ -ch03CubicReal (-r) := by
  have hr := h0.trans_le hle
  have hq1 := hle.trans_lt h1
  obtain ⟨R,u,v,-,hu,R0,u0,v0,e1,e2,e3⟩ := t345_data q h0 hq1
  obtain ⟨S,x,y,-,hx,S0,x0,y0,f1,f2,f3⟩ := t345_data r hr h1
  obtain ⟨m1,m2⟩ := t345_mono h0 hle h1
  have c1 : 0 < chi q := classInv_chi_pos q (by rwa [abs_of_pos h0])
  have c2 : 0 < chi r := classInv_chi_pos r (by rwa [abs_of_pos hr])
  have c3 : 0 < chi (-r) := classInv_chi_pos _ (by rwa [abs_neg, abs_of_pos hr])
  have M1 := pow_le_pow_left₀ c1.le m1 8
  have M2 := pow_le_pow_left₀ c3.le m2 8
  obtain ⟨-,w,w1,w3,w2,W⟩ := t345_w R0 u0 v0 (pow_pos c1 8) e1 e2 e3
  obtain ⟨-,t,t1,t3,t2,T⟩ := t345_w S0 x0 y0 (pow_pos c2 8) f1 f2 f3
  rw [← hu, ← hx]
  by_contra hcon
  have hx3 : x^3 < u^3 := pow_lt_pow_left₀ (not_le.mp hcon) x0.le (by norm_num)
  have w0 : 0 < w := by linarith
  have t0 : 0 < t := by linarith
  have tw : t < w := by
    by_contra h'
    have := pow_le_pow_left₀ w0.le (not_lt.mp h') 2
    linarith
  have p1 : (3-w)*t < (3-t)*w := by linarith
  have p2 : (3-w)*(w+1)*t < (3-t)*(t+1)*w := by
    nlinarith [mul_pos (mul_pos w0 t0) (sub_pos.mpr tw)]
  have n1 : 0 ≤ (3-w)*t := mul_nonneg (by linarith) t0.le
  have n2 : 0 ≤ (3-w)*(w+1)*t :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) t0.le
  have p3 := mul_lt_mul'' (pow_lt_pow_left₀ p1 n1 two_ne_zero) p2 (sq_nonneg _) n2
  have s1 := mul_lt_mul_of_pos_right p3 (pow_pos c1 8)
  have s2 := mul_le_mul_of_nonneg_left M1 ((mul_nonneg (sq_nonneg _) n2).trans p3.le)
  have s3 := mul_le_mul_of_nonneg_left M2 (show 0 ≤ 16*t^3*w^3 by positivity)
  have i1 : ((3-w)*t)^2*((3-w)*(w+1)*t)*chi q^8 = 16*t^3*w^3*chi (-q)^8 := by
    linear_combination t^3*W
  have i2 : ((3-t)*w)^2*((3-t)*(t+1)*w)*chi r^8 = 16*t^3*w^3*chi (-r)^8 := by
    linear_combination w^3*T
  linarith

/-- The final algebra: the radicals in the statement of Theorem 3.4.5 evaluate to `u`. -/
lemma t345_alg {z u p : ℝ} (hz : 0 < z) (hu : 0 < u) (hu1 : u < 1)
    (hW : 0 ≤ 1-2*u-2*u^2) (hr : z^2*(4*u*(1-u^3)) = 1+8*u^3) (hp : p*z = z^2+1) :
    Real.sqrt ((p-Real.sqrt (p^2-1))/(p+Real.sqrt (p^2-4))) *
      (Real.sqrt ((p^2-2+Real.sqrt ((p^2-1)*(p^2-4)))/2) -
       Real.sqrt ((p^2-4+Real.sqrt ((p^2-1)*(p^2-4)))/2)) = u := by
  have hu3 : u^3 < 1 := pow_lt_one₀ hu.le hu1 (by norm_num)
  have hY : 0 < 4*u*(1-u^3)*z := mul_pos (mul_pos (by linarith) (by linarith)) hz
  have hY2 := (pow_pos hY 2).ne'
  have hT : 0 ≤ 4*u^4-4*u^3+6*u^2+2*u+1 := by nlinarith [sq_nonneg (2*u^2-u), sq_nonneg u]
  obtain ⟨h,h0,hh⟩ : ∃ h, 0 ≤ h ∧ h*(4*u*(1-u^3)*z) = 4*u^4-4*u^3+6*u^2+2*u+1 :=
    ⟨(4*u^4-4*u^3+6*u^2+2*u+1)/(4*u*(1-u^3)*z), div_nonneg hT hY.le, div_mul_cancel₀ _ hY.ne'⟩
  obtain ⟨d,d0,hd⟩ : ∃ d, 0 ≤ d ∧ d*(4*u*(1-u^3)*z) = (1-2*u-2*u^2)^2 :=
    ⟨(1-2*u-2*u^2)^2/(4*u*(1-u^3)*z), div_nonneg (sq_nonneg _) hY.le, div_mul_cancel₀ _ hY.ne'⟩
  have s1 : p^2-1 = h^2 := by
    apply mul_right_cancel₀ hY2
    linear_combination (4*u*(1-u^3))^2*(p*z+z^2+1)*hp +
      (z^2*(4*u*(1-u^3))+(1+8*u^3)+4*u*(1-u^3))*hr -
      (h*(4*u*(1-u^3)*z)+(4*u^4-4*u^3+6*u^2+2*u+1))*hh
  have s2 : p^2-4 = d^2 := by
    apply mul_right_cancel₀ hY2
    linear_combination (4*u*(1-u^3))^2*(p*z+z^2+1)*hp +
      (z^2*(4*u*(1-u^3))+(1+8*u^3)-2*(4*u*(1-u^3)))*hr -
      (d*(4*u*(1-u^3)*z)+(1-2*u-2*u^2)^2)*hd
  have r1 : Real.sqrt (p^2-1) = h := by rw [s1, Real.sqrt_sq h0]
  have r2 : Real.sqrt (p^2-4) = d := by rw [s2, Real.sqrt_sq d0]
  have r3 : Real.sqrt ((p^2-1)*(p^2-4)) = h*d := by
    rw [s1, s2, ← mul_pow, Real.sqrt_sq (mul_nonneg h0 d0)]
  have k1 : p+d = 2*z := by
    apply mul_right_cancel₀ hY.ne'
    linear_combination 4*u*(1-u^3)*hp + hd - hr
  have k2 : (p-h)*(1+2*u) = u*(1-u)*(2*z) := by
    apply mul_right_cancel₀ hY.ne'
    linear_combination (1+2*u)*(4*u*(1-u^3))*hp - (1+2*u)*hh + ((1+2*u)-2*u*(1-u))*hr
  have h12 : 0 < 1+2*u := by linarith
  have hD : 0 < u*(1-u)*(1+2*u) := mul_pos (mul_pos hu (by linarith)) h12
  have hD4 : 0 < (2:ℝ)^2*(u*(1-u)*(1+2*u)) := mul_pos (by norm_num) hD
  obtain ⟨Q,Q0,hQ⟩ : ∃ Q, 0 < Q ∧ Q^2 = u*(1-u)*(1+2*u) :=
    ⟨_, Real.sqrt_pos.mpr hD, Real.sq_sqrt hD.le⟩
  have Q2 : 0 < 2*Q := by linarith
  have E1 : (p-h)/(p+d) = (Q/(1+2*u))^2 := by
    rw [div_pow, hQ, k1, div_eq_div_iff (by linarith : 0 < 2*z).ne' (pow_pos h12 2).ne']
    linear_combination (1+2*u)*k2
  have E2 : (p^2-2+h*d)/2 = ((2*u^2+1)/(2*Q))^2 := by
    rw [div_pow, mul_pow, hQ, div_eq_div_iff two_ne_zero hD4.ne']
    apply mul_right_cancel₀ hY2
    linear_combination 4*(u*(1-u)*(1+2*u))*((4*u*(1-u^3))^2*(p*z+z^2+1)*hp +
      d*(4*u*(1-u^3)*z)*hh + (4*u^4-4*u^3+6*u^2+2*u+1)*hd) +
      (4*(u*(1-u)*(1+2*u))*(z^2*(4*u*(1-u^3))+(1+8*u^3)) -
        2*(2*u^2+1)^2*(4*u*(1-u^3)))*hr
  have E3 : (p^2-4+h*d)/2 = ((1-2*u-2*u^2)/(2*Q))^2 := by
    rw [div_pow, mul_pow, hQ, div_eq_div_iff two_ne_zero hD4.ne']
    apply mul_right_cancel₀ hY2
    linear_combination 4*(u*(1-u)*(1+2*u))*((4*u*(1-u^3))^2*(p*z+z^2+1)*hp +
      d*(4*u*(1-u^3)*z)*hh + (4*u^4-4*u^3+6*u^2+2*u+1)*hd) +
      (4*(u*(1-u)*(1+2*u))*(z^2*(4*u*(1-u^3))+(1+8*u^3)-2*(4*u*(1-u^3))) -
        2*(1-2*u-2*u^2)^2*(4*u*(1-u^3)))*hr
  rw [r3, r1, r2, E1, E2, E3, Real.sqrt_sq (div_nonneg Q0.le h12.le),
    Real.sqrt_sq (div_nonneg (by positivity) Q2.le), Real.sqrt_sq (div_nonneg hW Q2.le),
    div_sub_div_same, div_mul_div_comm, div_eq_iff (mul_pos h12 Q2).ne']
  ring

/-- Main equality of Theorem 3.4.5, in the form of the node's last conjunct. -/
lemma t345_main (n : ℚ) (hn1 : 1 ≤ n) {p : ℝ}
    (hp : p = ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4) :
    ch03CubicReal (-Real.exp (-Real.pi * Real.sqrt (n : ℝ))) =
      -Real.sqrt ((p-Real.sqrt (p^2-1))/(p+Real.sqrt (p^2-4))) *
      (Real.sqrt ((p^2-2+Real.sqrt ((p^2-1)*(p^2-4)))/2) -
       Real.sqrt ((p^2-4+Real.sqrt ((p^2-1)*(p^2-4)))/2)) := by
  have hG := classG_pos n (lt_of_lt_of_le one_pos hn1)
  have hs : 1 ≤ Real.sqrt (n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
  have hpi := Real.pi_pos
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-Real.pi * Real.sqrt (n:ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hle : q ≤ Real.exp (-Real.pi) := by
    rw [hq]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hs)])
  have h1 : Real.exp (-Real.pi) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hq1 := hle.trans_lt h1
  have hqa : |q| < 1 := by rwa [abs_of_pos hq0]
  obtain ⟨R,u,v,hR,hu,R0,u0,v0,e1,e2,e3⟩ := t345_data q hq0 hq1
  have hu1 := (t345_w R0 u0 v0 (pow_pos (classInv_chi_pos q hqa) 8) e1 e2 e3).1
  have hc := t345_u_le hq0 hle h1
  rw [cubic_negative_exp_pi, ← hu] at hc
  have hW : 0 ≤ 1-2*u-2*u^2 := by
    have a1 := pow_le_pow_left₀ (by linarith : 0 ≤ 2*u+1)
      (by linarith : 2*u+1 ≤ Real.sqrt 3) 2
    rw [Real.sq_sqrt (by norm_num)] at a1
    linarith
  obtain ⟨A,E,hGe,hA,hE⟩ : ∃ A E : ℝ, ch03ClassG n = A*E*chi q ∧ A^8 = 1/4 ∧ E^8*R = 1 := by
    refine ⟨Real.rpow 2 (-1/4:ℝ), Real.exp (Real.pi * Real.sqrt (n:ℝ)/24), ?_, ?_, ?_⟩
    · unfold ch03ClassG
      rw [← hq, classInv_chi q hqa]
    · change ((2:ℝ)^(-1/4:ℝ))^8 = 1/4
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (-1/4:ℝ)*((8:ℕ):ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    · rw [hR]
      change _ * q^(1/3:ℝ) = 1
      rw [Real.rpow_def_of_pos hq0, hq, Real.log_exp, ← Real.exp_nat_mul,
        ← Real.exp_add, Real.exp_eq_one_iff]
      push_cast
      ring
  have hr : (ch03ClassG n^4)^2*(4*u*(1-u^3)) = 1+8*u^3 := by
    rw [hGe]
    linear_combination 4*u*(1-u^3)*E^8*chi q^8*hA - E^8*e2 + (1+8*u^3)*hE
  have h := t345_alg (p := p) (pow_pos hG 4) u0 hu1 hW hr (by
    rw [hp, add_mul, one_div_mul_cancel (pow_pos hG 4).ne']; ring)
  rw [← hq]
  linear_combination h + hu

end

end RamanujanLostNotebook.PartI


