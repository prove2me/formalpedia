-- Prove2me | Definitions.hex_87.hex_b4.Def_RNotes_PartI_Chapter15_Entry_15_9_1_Real
-- name    : RNotes_PartI_Chapter15_Entry_15_9_1_Real
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:09:18.100054+00:00
-- url     : https://prove2.me/theorems/87b48f5c-5203-5811-8c10-dfab7f3134ab
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_9_1_Real
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_9_1_Real` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_9_1_Real of the rnote repository at 968ff9e5.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Real branch and endpoint reduction for Entry 15.9.1.

The intended final remaining input is the squared differential identity
on the open branch. The turning point is handled by monotone
change of variables, not by division by the radical at the endpoint.
-/

namespace RNotes.PartI.Chapter15.Entry1591Real

open RNotes RNotes.PartI.Chapter15 Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

noncomputable section

def qStar : ℝ := Real.exp (-2*Real.pi / Real.sqrt 35)

def P (t : ℝ) : ℝ :=
  (1+t-t^2)*(1-5*t-9*t^3-5*t^5-t^6)

def J (t : ℝ) : ℝ :=
  t*f t*f (t^5)*f (t^7)*f (t^35)

theorem P_expand (t : ℝ) :
    P t = 1-4*t-6*t^2-4*t^3-9*t^4+4*t^5-6*t^6+4*t^7+t^8 := by
  unfold P
  ring

theorem qStar_pos : 0 < qStar := Real.exp_pos _

theorem qStar_lt_one : qStar < 1 := by
  unfold qStar
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr
    (div_neg_of_neg_of_pos (by linarith [Real.pi_pos])
      (Real.sqrt_pos.2 (by norm_num)))

private theorem abs_pow_lt {x : ℝ} (hx : |x| < 1)
    {d : ℕ} (hd : 0 < d) : |x^d| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hx (by omega)

private theorem complexEuler {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  have hm := (RNotes.PartI.Chapter02.qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    _ = ∏' n : ℕ, Complex.ofRealHom (1 - x*x^n) := by
      unfold qPochhammerInfinity
      apply tprod_congr
      intro n
      simp only [qPochhammerFactor, Complex.ofRealHom_eq_coe,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow]
    _ = _ := hm.symm

private theorem f_eq_real {x : ℝ} (hx : |x| < 1) :
    f x = RNotes.PartI.Chapter02.qPochR x x := by
  unfold f
  rw [complexEuler hx, Complex.ofReal_re]

private theorem complex_f_eq {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (f x : ℂ) := by
  rw [complexEuler hx, f_eq_real hx]

theorem f_pos {x : ℝ} (hx : |x| < 1) : 0 < f x := by
  rw [f_eq_real hx]
  exact RNotes.PartI.Chapter02.qPochR_pos x x hx hx

private theorem f_pow_pos {x : ℝ} (hx : |x| < 1)
    {d : ℕ} (hd : 0 < d) : 0 < f (x^d) :=
  f_pos (abs_pow_lt hx hd)

def M (d : ℕ) (x : ℝ) : ℝ :=
  (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x : ℂ)).re

def D (x : ℝ) : ℝ :=
  1 - x*M 1 x - x*M 35 x + x*M 5 x + x*M 7 x

private theorem moving_real_deriv (d : ℕ) (hd : 0 < d)
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ => f (y^d))
      (-f (x^d)*M d x) x := by
  have hc : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hh := (RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_movingProduct d d hd hd hc).real_of_complex
  have hf : (fun y : ℝ => (RNotes.PartI.Chapter02.ProductDerivative.movingProduct d d (y : ℂ)).re) =
      (fun y : ℝ => f (y^d)) := by
    funext y
    simp [RNotes.PartI.Chapter02.ProductDerivative.movingProduct, f, Complex.ofReal_pow]
  have hv : RNotes.PartI.Chapter02.ProductDerivative.movingProduct d d (x : ℂ) = (f (x^d) : ℂ) := by
    unfold RNotes.PartI.Chapter02.ProductDerivative.movingProduct
    rw [← Complex.ofReal_pow]
    exact complex_f_eq (abs_pow_lt hx hd)
  rw [hf, hv] at hh
  simpa [M, Complex.mul_re] using hh

theorem v_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < v35 x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  unfold v35
  exact div_pos
    (mul_pos (mul_pos hx (f_pos ha)) (f_pow_pos ha (by decide)))
    (mul_pos (f_pow_pos ha (by decide)) (f_pow_pos ha (by decide)))

theorem v_zero : v35 0 = 0 := by simp [v35]

theorem J_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < J x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  unfold J
  exact mul_pos
    (mul_pos
      (mul_pos
        (mul_pos hx (f_pos ha))
        (f_pow_pos ha (by decide)))
      (f_pow_pos ha (by decide)))
    (f_pow_pos ha (by decide))

theorem v_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt v35 x := by
  have h1 : ContinuousAt f x := by
    simpa only [pow_one] using (moving_real_deriv 1 (by decide) hx).continuousAt
  have h5 := (moving_real_deriv 5 (by decide) hx).continuousAt
  have h7 := (moving_real_deriv 7 (by decide) hx).continuousAt
  have h35 := (moving_real_deriv 35 (by decide) hx).continuousAt
  have h5n := (f_pow_pos hx (d := 5) (by decide)).ne'
  have h7n := (f_pow_pos hx (d := 7) (by decide)).ne'
  unfold v35
  exact ((continuousAt_id.mul h1).mul h35).div (h5.mul h7)
    (mul_ne_zero h5n h7n)

theorem v_hasDerivAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt v35 (v35 x*D x/x) x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h1 : HasDerivAt f (-f x*M 1 x) x := by
    simpa only [pow_one] using moving_real_deriv 1 (by decide) ha
  have h5 := moving_real_deriv 5 (by decide) ha
  have h7 := moving_real_deriv 7 (by decide) ha
  have h35 := moving_real_deriv 35 (by decide) ha
  have h5n := (f_pow_pos ha (d := 5) (by decide)).ne'
  have h7n := (f_pow_pos ha (d := 7) (by decide)).ne'
  have hh := (((hasDerivAt_id x).mul h1).mul h35).div (h5.mul h7)
    (mul_ne_zero h5n h7n)
  convert hh using 1 <;> try rfl
  unfold v35 D
  simp only [Pi.mul_apply, id_eq]
  field_simp [hx.ne', h5n, h7n] <;> ring

/-! Cancellation of the Lambert terms at multiples of 5 or 7. -/

def term (x : ℝ) (n : ℕ) : ℝ := (n : ℝ)*x^n/(1-x^n)

def multipleTerm (d : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if d ∣ n then term x n else 0

def restrictedTerm (x : ℝ) (n : ℕ) : ℝ :=
  if 5 ∣ n ∨ 7 ∣ n then 0 else term x n

private theorem term_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) : 0 ≤ term x n := by
  unfold term
  exact div_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ hx hx1.le))

private theorem weighted_hasSum (d : ℕ) (hd : 0 < d)
    {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => term x (d*(n+1))) (x*M d x) := by
  have hc : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hs := RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm_summable d d hd hd hc
  have hsum : HasSum (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm d d (x : ℂ))
      ((x : ℂ) * RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x : ℂ)) := by
    rw [RNotes.PartI.Chapter02.ProductDerivative.mul_movingLambertSum d d hd]
    exact hs.hasSum
  have hh := Complex.hasSum_re hsum
  have hm : ((x : ℂ)*RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x : ℂ)).re = x*M d x := by
    simp [M, Complex.mul_re]
  rw [hm] at hh
  refine hh.congr_fun ?_
  intro n
  have ht : RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm d d (x : ℂ) n =
      (term x (d*(n+1)) : ℂ) := by
    unfold RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm term
    rw [show d+d*n = d*(n+1) by ring]
    push_cast <;> rfl
  simp [ht]

private theorem term_summable {x : ℝ} (hx : |x| < 1) :
    Summable (term x) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.one_mul] using (weighted_hasSum 1 (by decide) hx).summable

private theorem multiple_summable (d : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : Summable (multipleTerm d x) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  refine (term_summable ha).of_norm_bounded fun n => ?_
  unfold multipleTerm
  by_cases hd : d ∣ n
  · simp [hd, Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.le hx1 n)]
  · simpa [hd] using term_nonneg hx.le hx1 n

private theorem restricted_summable {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : Summable (restrictedTerm x) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  refine (term_summable ha).of_norm_bounded fun n => ?_
  unfold restrictedTerm
  by_cases hd : 5 ∣ n ∨ 7 ∣ n
  · simpa [hd] using term_nonneg hx.le hx1 n
  · simp [hd, Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.le hx1 n)]

private theorem multiple_eq (d : ℕ) (hd : 0 < d)
    {x : ℝ} (hx : |x| < 1) :
    x*M d x = ∑' n : ℕ, multipleTerm d x n := by
  have hi : Function.Injective (fun n : ℕ => d*n) := by
    intro a b hab
    exact mul_left_cancel₀ hd.ne' hab
  have hs : Summable (fun n : ℕ => term x (d*n)) :=
    (term_summable hx).comp_injective hi
  have hsupport : Function.support (multipleTerm d x) ⊆
      Set.range (fun n : ℕ => d*n) := by
    intro n hn
    by_cases h : d ∣ n
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,hk.symm⟩
    · exfalso
      exact hn (by simp [multipleTerm,h])
  calc
    _ = ∑' n : ℕ, term x (d*(n+1)) :=
      (weighted_hasSum d hd hx).tsum_eq.symm
    _ = ∑' n : ℕ, term x (d*n) := by
      rw [hs.tsum_eq_zero_add]
      simp [term]
    _ = ∑' n : ℕ, multipleTerm d x (d*n) := by
      apply tsum_congr
      intro n
      simp [multipleTerm]
    _ = _ := hi.tsum_eq hsupport

private theorem inclusion_exclusion (x : ℝ) (n : ℕ) :
    term x n + multipleTerm 35 x n - multipleTerm 5 x n -
      multipleTerm 7 x n = restrictedTerm x n := by
  by_cases h5 : 5 ∣ n <;> by_cases h7 : 7 ∣ n
  · have h35 : 35 ∣ n :=
      (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h7
    simp [multipleTerm, restrictedTerm, h5, h7, h35]
  · have h35 : ¬35 ∣ n :=
      fun h => h7 (dvd_trans (by decide : 7 ∣ 35) h)
    simp [multipleTerm, restrictedTerm, h5, h7, h35]
  · have h35 : ¬35 ∣ n :=
      fun h => h5 (dvd_trans (by decide : 5 ∣ 35) h)
    simp [multipleTerm, restrictedTerm, h5, h7, h35]
  · have h35 : ¬35 ∣ n :=
      fun h => h5 (dvd_trans (by decide : 5 ∣ 35) h)
    simp [multipleTerm, restrictedTerm, h5, h7, h35]

theorem D_eq_restricted {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    D x = 1 - (∑' n : ℕ, restrictedTerm x n) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h :
      (∑' n : ℕ, (term x n + multipleTerm 35 x n -
        multipleTerm 5 x n - multipleTerm 7 x n)) =
      (∑' n : ℕ, restrictedTerm x n) :=
    tsum_congr (inclusion_exclusion x)
  have hs := term_summable ha
  have h35 := multiple_summable 35 hx hx1
  have h5 := multiple_summable 5 hx hx1
  have h7 := multiple_summable 7 hx hx1
  rw [((hs.add h35).sub h5).tsum_sub h7,
    (hs.add h35).tsum_sub h5, hs.tsum_add h35] at h
  have h1 : x*M 1 x = ∑' n : ℕ, term x n := by
    simpa [multipleTerm] using multiple_eq 1 (by decide) ha
  unfold D
  rw [h1, multiple_eq 35 (by decide) ha, multiple_eq 5 (by decide) ha,
    multiple_eq 7 (by decide) ha]
  linarith only [h]

private theorem term_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy1 : y < 1) (n : ℕ) : term x n ≤ term y n := by
  by_cases hn : n = 0
  · simp [hn,term]
  have hy : 0 < y := hx.trans_le hxy
  have hx1 : x < 1 := hxy.trans_lt hy1
  have hxden : 0 < 1-x^n := sub_pos.mpr (pow_lt_one₀ hx.le hx1 hn)
  have hyden : 0 < 1-y^n := sub_pos.mpr (pow_lt_one₀ hy.le hy1 hn)
  have hp : x^n ≤ y^n := pow_le_pow_left₀ hx.le hxy n
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ (n : ℝ) by positivity)
  unfold term
  apply (div_le_div_iff₀ hxden hyden).2
  nlinarith only [hh]

theorem D_strictAnti : StrictAntiOn D (Ioo 0 1) := by
  intro x hx y hy hxy
  have hle : restrictedTerm x ≤ restrictedTerm y := by
    intro n
    unfold restrictedTerm
    by_cases h : 5 ∣ n ∨ 7 ∣ n
    · simp [h]
    · simpa [h] using term_mono hx.1 hxy.le hy.2 n
  have hlt1 : restrictedTerm x 1 < restrictedTerm y 1 := by
    have hh : x/(1-x) < y/(1-y) := by
      apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2
      nlinarith only [hxy]
    simpa [restrictedTerm, term, show ¬5 ∣ (1 : ℕ) by decide,
      show ¬7 ∣ (1 : ℕ) by decide] using hh
  have hlt := Summable.tsum_lt_tsum hle hlt1
    (restricted_summable hx.1 hx.2) (restricted_summable hy.1 hy.2)
  rw [D_eq_restricted hx.1 hx.2, D_eq_restricted hy.1 hy.2]
  exact sub_lt_sub_left hlt 1

/-! Positive imaginary-axis eta inversion, not the negative-nome formula. -/

def nome (y : ℝ) : ℝ := Real.exp (-2*Real.pi*y)

private theorem nome_pos (y : ℝ) : 0 < nome y := Real.exp_pos _

private theorem nome_lt_one {y : ℝ} (hy : 0 < y) : nome y < 1 := by
  unfold nome
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos Real.pi_pos hy])

private theorem nome_mul (d : ℕ) (y : ℝ) :
    nome ((d : ℝ)*y) = nome y ^ d := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast <;> ring

def etaNorm (y : ℝ) : ℝ := ‖ModularForm.eta ((y : ℂ)*Complex.I)‖

private theorem etaNorm_formula {y : ℝ} (hy : 0 < y) :
    etaNorm y = Real.exp (-Real.pi*y/12)*f (nome y) := by
  have ha : |nome y| < 1 := by
    rw [abs_of_pos (nome_pos y)]
    exact nome_lt_one hy
  have he : (Real.pi : ℂ)*Complex.I*((y : ℂ)*Complex.I)/12 =
      ((-Real.pi*y/12 : ℝ) : ℂ) := by
    calc
      _ = (Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq : RNotes.PartIII.Chapter06.EtaProductPhase.q ((y : ℂ)*Complex.I) = (nome y : ℂ) := by
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.q nome
    have harg : 2*(Real.pi : ℂ)*Complex.I*((y : ℂ)*Complex.I) =
        ((-2*Real.pi*y : ℝ) : ℂ) := by
      calc
        _ = 2*(Real.pi : ℂ)*(y : ℂ)*(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
    rw [harg, ← Complex.ofReal_exp]
  have hprod : RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct (nome y : ℂ) = (f (nome y) : ℂ) := by
    rw [← complex_f_eq ha]
    unfold RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct qPochhammerInfinity
    apply tprod_congr
    intro n
    simp [qPochhammerFactor, pow_succ, mul_comm]
  unfold etaNorm
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct, RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct, he, hq, hprod,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (f_pos ha))]

private theorem etaNorm_pos {y : ℝ} (hy : 0 < y) : 0 < etaNorm y := by
  rw [etaNorm_formula hy]
  exact mul_pos (Real.exp_pos _)
    (f_pos (by rw [abs_of_pos (nome_pos y)]; exact nome_lt_one hy))

private theorem etaNorm_inverse_sq {y : ℝ} (hy : 0 < y) :
    etaNorm (1/y)^2 = y*etaNorm y^2 := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz : (y : ℂ)*Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((y : ℂ)*Complex.I).im
    simpa [Complex.mul_im] using hy
  have hm : -1/((y : ℂ)*Complex.I) = ((1/y : ℝ) : ℂ)*Complex.I := by
    apply (div_eq_iff (mul_ne_zero hyc Complex.I_ne_zero)).2
    push_cast
    calc
      (-1 : ℂ) = (1/(y : ℂ))*(y : ℂ)*(Complex.I*Complex.I) := by
        rw [Complex.I_mul_I]
        field_simp [hyc]
      _ = _ := by ring
  have h := RNotes.PartIII.Chapter06.EtaSTTransform.eta_S hz
  change ModularForm.eta (-1/((y : ℂ)*Complex.I)) =
    RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)*ModularForm.eta ((y : ℂ)*Complex.I) at h
  rw [hm] at h
  have hs : ‖RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)‖^2 = y := by
    rw [← norm_pow, RNotes.PartIII.Chapter06.EtaSPhase.sFactor_sq]
    have he : -Complex.I*((y : ℂ)*Complex.I) = (y : ℂ) := by
      calc
        _ = -(y : ℂ)*(Complex.I*Complex.I) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hh := congrArg (fun z : ℂ => ‖z‖^2) h
  change etaNorm (1/y)^2 =
    ‖RNotes.PartIII.Chapter06.EtaSPhase.sFactor ((y : ℂ)*Complex.I)*ModularForm.eta ((y : ℂ)*Complex.I)‖^2 at hh
  rw [norm_mul, mul_pow, hs] at hh
  exact hh

private theorem etaRatio {y : ℝ} (hy : 0 < y) :
    etaNorm y*etaNorm (35*y)/(etaNorm (5*y)*etaNorm (7*y)) =
      v35 (nome y) := by
  have ha : |nome y| < 1 := by
    rw [abs_of_pos (nome_pos y)]
    exact nome_lt_one hy
  have h5 := (f_pow_pos ha (d := 5) (by decide)).ne'
  have h7 := (f_pow_pos ha (d := 7) (by decide)).ne'
  rw [etaNorm_formula hy, etaNorm_formula (y := 35*y) (by positivity),
    etaNorm_formula (y := 5*y) (by positivity),
    etaNorm_formula (y := 7*y) (by positivity)]
  rw [show nome (35*y) = nome y^35 by exact nome_mul 35 y,
    show nome (5*y) = nome y^5 by exact nome_mul 5 y,
    show nome (7*y) = nome y^7 by exact nome_mul 7 y]
  have he : Real.exp (-Real.pi*y/12)*Real.exp (-Real.pi*(35*y)/12) =
      nome y*(Real.exp (-Real.pi*(5*y)/12)*Real.exp (-Real.pi*(7*y)/12)) := by
    unfold nome
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (-Real.pi*y/12)*Real.exp (-Real.pi*(35*y)/12)) *
        (f (nome y)*f (nome y^35)) /
        ((Real.exp (-Real.pi*(5*y)/12)*Real.exp (-Real.pi*(7*y)/12)) *
          (f (nome y^5)*f (nome y^7))) := by ring
    _ = _ := by
      rw [he]
      unfold v35
      field_simp [Real.exp_ne_zero, h5, h7] <;> ring

theorem fricke_symmetry {y : ℝ} (hy : 0 < y) :
    v35 (nome (1/(35*y))) = v35 (nome y) := by
  let z : ℝ := 1/(35*y)
  have hz : 0 < z := by dsimp [z]; positivity
  have h35 : 35*z = 1/y := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h5 : 5*z = 1/(7*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h7 : 7*z = 1/(5*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have hs :
      (etaNorm z*etaNorm (35*z)/(etaNorm (5*z)*etaNorm (7*z)))^2 =
      (etaNorm y*etaNorm (35*y)/(etaNorm (5*y)*etaNorm (7*y)))^2 := by
    simp only [div_pow, mul_pow]
    rw [h35, h5, h7, show z = 1/(35*y) by rfl,
      etaNorm_inverse_sq (y := 35*y) (by positivity),
      etaNorm_inverse_sq hy,
      etaNorm_inverse_sq (y := 7*y) (by positivity),
      etaNorm_inverse_sq (y := 5*y) (by positivity)]
    have hn5 := (etaNorm_pos (y := 5*y) (by positivity)).ne'
    have hn7 := (etaNorm_pos (y := 7*y) (by positivity)).ne'
    field_simp [hy.ne', hn5, hn7] <;> ring
  rw [etaRatio hz, etaRatio hy] at hs
  have hpz := v_pos (nome_pos z) (nome_lt_one hz)
  have hpy := v_pos (nome_pos y) (nome_lt_one hy)
  have hh : (v35 (nome z)-v35 (nome y))*(v35 (nome z)+v35 (nome y)) = 0 := by
    nlinarith only [hs]
  rcases mul_eq_zero.mp hh with h | h
  · exact sub_eq_zero.mp h
  · linarith

theorem D_turning : D qStar = 0 := by
  let y₀ : ℝ := 1/Real.sqrt 35
  have hs : 0 < Real.sqrt (35 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (35 : ℝ))^2 = 35 := Real.sq_sqrt (by norm_num)
  have hy₀ : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₂ : 35*y₀^2 = 1 := by
    dsimp [y₀]
    field_simp [hs.ne'] <;> nlinarith only [hs2]
  have hfixed : 1/(35*y₀) = y₀ := by
    apply (div_eq_iff (by positivity : (35*y₀ : ℝ) ≠ 0)).2
    nlinarith only [hy₂]
  have hnome : nome y₀ = qStar := by
    unfold nome qStar
    dsimp [y₀]
    congr 1
    ring
  let W : ℝ → ℝ := fun y => v35 (nome y)
  have hn : HasDerivAt nome ((-2*Real.pi)*nome y₀) y₀ := by
    have hlin : HasDerivAt (fun y : ℝ => -2*Real.pi*y) (-2*Real.pi) y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (-2*Real.pi)
    have hExp : HasDerivAt nome (nome y₀ * (-2*Real.pi)) y₀ :=
      hlin.exp
    simpa only [mul_comm] using hExp
  have hw : HasDerivAt W (-2*Real.pi*v35 qStar*D qStar) y₀ := by
    have hv := v_hasDerivAt qStar_pos qStar_lt_one
    rw [← hnome] at hv
    have hh := hv.comp y₀ hn
    convert hh using 1 <;> try rfl
    rw [hnome]
    field_simp [qStar_pos.ne'] <;> ring
  have hmap : HasDerivAt (fun y : ℝ => 1/(35*y)) (-1) y₀ := by
    have hlin : HasDerivAt (fun y : ℝ => 35*y) 35 y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (35 : ℝ)
    have hh := (hasDerivAt_const y₀ (1 : ℝ)).div hlin
      (by positivity : (35*y₀ : ℝ) ≠ 0)
    convert hh using 1 <;> try rfl
    field_simp [hy₀.ne'] <;> nlinarith only [hy₂]
  have hw' : HasDerivAt W (-2*Real.pi*v35 qStar*D qStar) (1/(35*y₀)) := by
    rw [hfixed]
    exact hw
  have hw2 : HasDerivAt W ((-2*Real.pi*v35 qStar*D qStar)*(-1)) y₀ := by
    apply (hw'.comp y₀ hmap).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy₀] with y hy
    exact (fricke_symmetry hy).symm
  have he := hw.deriv.symm.trans hw2.deriv
  have hzero : (-2*Real.pi*v35 qStar)*D qStar = 0 := by linarith only [he]
  exact (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (by linarith [Real.pi_pos]) (v_pos qStar_pos qStar_lt_one).ne')

theorem deriv_pos_on_branch {x : ℝ} (hx : 0 < x) (hxq : x < qStar) :
    0 < deriv v35 x := by
  have hx1 := hxq.trans qStar_lt_one
  have hd : D qStar < D x :=
    D_strictAnti ⟨hx,hx1⟩ ⟨qStar_pos,qStar_lt_one⟩ hxq
  rw [D_turning] at hd
  rw [(v_hasDerivAt hx hx1).deriv]
  exact div_pos (mul_pos (v_pos hx hx1) hd) hx

/-- The single intended analytic input.  A squared equation suffices
because the derivative, Euler products and radical have the correct
strict signs at every interior point of the increasing branch. -/
theorem entry_of_squared_derivative
    (hsq : ∀ x ∈ Ioo 0 qStar,
      (v35 x * deriv v35 x)^2 = J x^2 * P (v35 x))
    (q : ℝ) : RNotes.PartI.Chapter15.entry_15_9_1 q := by
  intro hq
  rcases hq with ⟨⟨hq0,hq1⟩,hqb⟩
  have hb : q ≤ qStar := hqb
  have hcont : ContinuousOn v35 (uIcc 0 q) := by
    rw [uIcc_of_le hq0.le]
    intro t ht
    have ha : |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt hq1
    exact (v_continuousAt ha).continuousWithinAt
  have hder : ∀ t ∈ Ioo (min 0 q) (max 0 q),
      HasDerivAt v35 (deriv v35 t) t := by
    rw [min_eq_left hq0.le, max_eq_right hq0.le]
    intro t ht
    exact (v_hasDerivAt ht.1 (ht.2.trans hq1)).differentiableAt.hasDerivAt
  have hnonneg : ∀ t ∈ Ioo (min 0 q) (max 0 q), 0 ≤ deriv v35 t := by
    rw [min_eq_left hq0.le, max_eq_right hq0.le]
    intro t ht
    exact (deriv_pos_on_branch ht.1 (ht.2.trans_le hb)).le
  let g : ℝ → ℝ := fun t => t / Real.sqrt (P t)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := v35) (f' := deriv v35) (g := g) hcont hder hnonneg
  have heq : (∫ t in 0..q, J t) =
      ∫ t in 0..q, (g ∘ v35) t * deriv v35 t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hq0.le
    intro t ht
    have htq : t < qStar := ht.2.trans_le hb
    have ht1 : t < 1 := ht.2.trans hq1
    have hv := v_pos ht.1 ht1
    have hd := deriv_pos_on_branch ht.1 htq
    have hj := J_pos ht.1 ht1
    have hsq' := hsq t ⟨ht.1,htq⟩
    have hP : 0 < P (v35 t) := by
      by_contra! hP
      have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J t)) hP
      have hp := pow_pos (mul_pos hv hd) 2
      linarith only [hn,hp,hsq']
    have hr := Real.sqrt_pos.2 hP
    have hsq'' : (v35 t*deriv v35 t)^2 =
        (J t*Real.sqrt (P (v35 t)))^2 := by
      calc
        _ = J t^2 * P (v35 t) := hsq'
        _ = _ := by rw [mul_pow, Real.sq_sqrt hP.le]
    have hf : (v35 t*deriv v35 t - J t*Real.sqrt (P (v35 t))) *
        (v35 t*deriv v35 t + J t*Real.sqrt (P (v35 t))) = 0 := by
      nlinarith only [hsq'']
    have hroot : v35 t*deriv v35 t = J t*Real.sqrt (P (v35 t)) := by
      rcases mul_eq_zero.mp hf with h | h
      · exact sub_eq_zero.mp h
      · linarith [mul_pos hv hd, mul_pos hj hr]
    change J t = v35 t / Real.sqrt (P (v35 t)) * deriv v35 t
    rw [div_mul_eq_mul_div]
    exact ((div_eq_iff hr.ne').2 hroot).symm
  have hfinal := heq.trans hsub
  rw [v_zero] at hfinal
  exact hfinal

end
end RNotes.PartI.Chapter15.Entry1591Real


