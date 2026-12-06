-- Prove2me | Definitions.hex_0d.hex_6f.Def_RNotes_PartI_Chapter15_Entry_15_7_1_Real
-- name    : RNotes_PartI_Chapter15_Entry_15_7_1_Real
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:36:51.015341+00:00
-- url     : https://prove2.me/theorems/0d6fb73d-9430-5bd5-89c4-6ff17db5cd94
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_7_1_Real
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_7_1_Real` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 97 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_7_1_Real of the rnote repository at 10f18208.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_c5.hex_14.Def_RNotes_PartI_Chapter15_Entry_15_7_1_Modular
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit true
set_option relaxedAutoImplicit true










namespace RNotes.PartI.Chapter15.Entry1571Real

open RNotes RNotes.PartI.Chapter15 Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period (eulerDisk643)

noncomputable section

def qStar : ℝ := Real.exp (-2*Real.pi / Real.sqrt 15)

def P (t : ℝ) : ℝ := 1-10*t-13*t^2+10*t^3+t^4

def J (t : ℝ) : ℝ := f t*f (t^3)*f (t^5)*f (t^15)

def vNat (t : ℝ) : ℝ := t*(f t*f (t^15)/(f (t^3)*f (t^5)))^3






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
  1 - 3*(x*M 1 x+x*M 15 x-x*M 3 x-x*M 5 x)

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

theorem v_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < vNat x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  unfold vNat
  exact mul_pos hx (pow_pos (div_pos (mul_pos (f_pos ha) (f_pow_pos ha (by decide)))
    (mul_pos (f_pow_pos ha (by decide)) (f_pow_pos ha (by decide)))) 3)

theorem v_zero : vNat 0 = 0 := by simp [vNat]

theorem J_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < J x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  unfold J
  exact mul_pos (mul_pos (mul_pos (f_pos ha) (f_pow_pos ha (by decide)))
    (f_pow_pos ha (by decide))) (f_pow_pos ha (by decide))

theorem v_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt vNat x := by
  have h1 : ContinuousAt f x := by
    simpa only [pow_one] using (moving_real_deriv 1 (by decide) hx).continuousAt
  have h2 := (moving_real_deriv 3 (by decide) hx).continuousAt
  have h7 := (moving_real_deriv 5 (by decide) hx).continuousAt
  have h14 := (moving_real_deriv 15 (by decide) hx).continuousAt
  have h2n := (f_pow_pos hx (d := 3) (by decide)).ne'
  have h7n := (f_pow_pos hx (d := 5) (by decide)).ne'
  unfold vNat
  exact continuousAt_id.mul (((h1.mul h14).div (h2.mul h7)
    (mul_ne_zero h2n h7n)).pow 3)

theorem v_hasDerivAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt vNat (vNat x*D x/x) x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h1 : HasDerivAt f (-f x*M 1 x) x := by
    simpa only [pow_one] using moving_real_deriv 1 (by decide) ha
  have h2 := moving_real_deriv 3 (by decide) ha
  have h7 := moving_real_deriv 5 (by decide) ha
  have h14 := moving_real_deriv 15 (by decide) ha
  have h2n := (f_pow_pos ha (d := 3) (by decide)).ne'
  have h7n := (f_pow_pos ha (d := 5) (by decide)).ne'
  have hh := (hasDerivAt_id x).mul (((h1.mul h14).div (h2.mul h7)
    (mul_ne_zero h2n h7n)).pow 3)
  convert hh using 1 <;> try rfl
  unfold vNat D
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq]
  norm_num <;> field_simp [hx.ne',h2n,h7n] <;> ring

/-! Cancellation of the Lambert terms at multiples of 3 or 5. -/

def term (x : ℝ) (n : ℕ) : ℝ := (n : ℝ)*x^n/(1-x^n)

def multipleTerm (d : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if d ∣ n then term x n else 0

def restrictedTerm (x : ℝ) (n : ℕ) : ℝ :=
  if 3 ∣ n ∨ 5 ∣ n then 0 else term x n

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
  by_cases hd : 3 ∣ n ∨ 5 ∣ n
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
    term x n + multipleTerm 15 x n - multipleTerm 3 x n -
      multipleTerm 5 x n = restrictedTerm x n := by
  by_cases h2 : 3 ∣ n <;> by_cases h7 : 5 ∣ n
  · have h14 : 15 ∣ n :=
      (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h2 h7
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬15 ∣ n :=
      fun h => h7 (dvd_trans (by decide : 5 ∣ 15) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬15 ∣ n :=
      fun h => h2 (dvd_trans (by decide : 3 ∣ 15) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬15 ∣ n :=
      fun h => h2 (dvd_trans (by decide : 3 ∣ 15) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]

theorem D_eq_restricted {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    D x = 1 - 3*(∑' n : ℕ, restrictedTerm x n) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h :
      (∑' n : ℕ, (term x n + multipleTerm 15 x n -
        multipleTerm 3 x n - multipleTerm 5 x n)) =
      (∑' n : ℕ, restrictedTerm x n) :=
    tsum_congr (inclusion_exclusion x)
  have hs := term_summable ha
  have h14 := multiple_summable 15 hx hx1
  have h2 := multiple_summable 3 hx hx1
  have h7 := multiple_summable 5 hx hx1
  rw [((hs.add h14).sub h2).tsum_sub h7,
    (hs.add h14).tsum_sub h2, hs.tsum_add h14] at h
  have h1 : x*M 1 x = ∑' n : ℕ, term x n := by
    simpa [multipleTerm] using multiple_eq 1 (by decide) ha
  unfold D
  rw [h1, multiple_eq 15 (by decide) ha, multiple_eq 3 (by decide) ha,
    multiple_eq 5 (by decide) ha]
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
    by_cases h : 3 ∣ n ∨ 5 ∣ n
    · simp [h]
    · simpa [h] using term_mono hx.1 hxy.le hy.2 n
  have hlt1 : restrictedTerm x 1 < restrictedTerm y 1 := by
    have hh : x/(1-x) < y/(1-y) := by
      apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2
      nlinarith only [hxy]
    simpa [restrictedTerm, term, show ¬3 ∣ (1 : ℕ) by decide,
      show ¬5 ∣ (1 : ℕ) by decide] using hh
  have hlt := Summable.tsum_lt_tsum hle hlt1
    (restricted_summable hx.1 hx.2) (restricted_summable hy.1 hy.2)
  rw [D_eq_restricted hx.1 hx.2, D_eq_restricted hy.1 hy.2]
  linarith only [hlt]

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
    (etaNorm y*etaNorm (15*y)/(etaNorm (3*y)*etaNorm (5*y)))^3 =
      vNat (nome y) := by
  have ha : |nome y| < 1 := by
    rw [abs_of_pos (nome_pos y)]
    exact nome_lt_one hy
  have h2 := (f_pow_pos ha (d := 3) (by decide)).ne'
  have h7 := (f_pow_pos ha (d := 5) (by decide)).ne'
  rw [etaNorm_formula hy,etaNorm_formula (y := 15*y) (by positivity),
    etaNorm_formula (y := 3*y) (by positivity),etaNorm_formula (y := 5*y) (by positivity)]
  rw [show nome (15*y)=nome y^15 by exact nome_mul 15 y,
    show nome (3*y)=nome y^3 by exact nome_mul 3 y,
    show nome (5*y)=nome y^5 by exact nome_mul 5 y]
  let A := Real.exp (-Real.pi*y/12)*Real.exp (-Real.pi*(15*y)/12)
  let B := Real.exp (-Real.pi*(3*y)/12)*Real.exp (-Real.pi*(5*y)/12)
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have he : A^3=nome y*B^3 := by
    dsimp [A,B,nome]
    rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num <;> ring
  calc
    _ = (A*(f (nome y)*f (nome y^15))/(B*(f (nome y^3)*f (nome y^5))))^3 := by
      dsimp [A,B]
      field_simp [Real.exp_ne_zero, h2, h7] <;> ring
    _ = _ := by
      unfold vNat
      rw [div_pow,mul_pow A,mul_pow B,he]
      field_simp [hB,h2,h7] <;> ring

theorem fricke_symmetry {y : ℝ} (hy : 0 < y) :
    vNat (nome (1/(15*y))) = vNat (nome y) := by
  let z : ℝ := 1/(15*y)
  have hz : 0 < z := by dsimp [z]; positivity
  have h14 : 15*z = 1/y := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h2 : 3*z = 1/(5*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h7 : 5*z = 1/(3*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have hs :
      (etaNorm z*etaNorm (15*z)/(etaNorm (3*z)*etaNorm (5*z)))^2 =
      (etaNorm y*etaNorm (15*y)/(etaNorm (3*y)*etaNorm (5*y)))^2 := by
    simp only [div_pow, mul_pow]
    rw [h14, h2, h7, show z = 1/(15*y) by rfl,
      etaNorm_inverse_sq (y := 15*y) (by positivity),
      etaNorm_inverse_sq hy,
      etaNorm_inverse_sq (y := 5*y) (by positivity),
      etaNorm_inverse_sq (y := 3*y) (by positivity)]
    have hn2 := (etaNorm_pos (y := 3*y) (by positivity)).ne'
    have hn7 := (etaNorm_pos (y := 5*y) (by positivity)).ne'
    field_simp [hy.ne', hn2, hn7] <;> ring
  let a := etaNorm z*etaNorm (15*z)/(etaNorm (3*z)*etaNorm (5*z))
  let b := etaNorm y*etaNorm (15*y)/(etaNorm (3*y)*etaNorm (5*y))
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (mul_pos (etaNorm_pos hz) (etaNorm_pos (by positivity)))
      (mul_pos (etaNorm_pos (by positivity)) (etaNorm_pos (by positivity)))
  have hb : 0 < b := by
    dsimp [b]
    exact div_pos (mul_pos (etaNorm_pos hy) (etaNorm_pos (by positivity)))
      (mul_pos (etaNorm_pos (by positivity)) (etaNorm_pos (by positivity)))
  have he : a = b := by
    change a^2=b^2 at hs
    have hh : (a-b)*(a+b)=0 := by linear_combination hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (add_pos ha hb).ne')
  have hh : (etaNorm z*etaNorm (15*z)/(etaNorm (3*z)*etaNorm (5*z)))^3 =
      (etaNorm y*etaNorm (15*y)/(etaNorm (3*y)*etaNorm (5*y)))^3 :=
    congrArg (fun t : ℝ => t^3) he
  rw [etaRatio hz,etaRatio hy] at hh
  exact hh









theorem D_turning : D qStar = 0 := by
  let y₀ : ℝ := 1/Real.sqrt 15
  have hs : 0 < Real.sqrt (15 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (15 : ℝ))^2 = 15 := Real.sq_sqrt (by norm_num)
  have hy₀ : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₂ : 15*y₀^2 = 1 := by
    dsimp [y₀]
    field_simp [hs.ne'] <;> nlinarith only [hs2]
  have hfixed : 1/(15*y₀) = y₀ := by
    apply (div_eq_iff (by positivity : (15*y₀ : ℝ) ≠ 0)).2
    nlinarith only [hy₂]
  have hnome : nome y₀ = qStar := by
    unfold nome qStar
    dsimp [y₀]
    congr 1
    ring
  let W : ℝ → ℝ := fun y => vNat (nome y)
  have hn : HasDerivAt nome ((-2*Real.pi)*nome y₀) y₀ := by
    have hlin : HasDerivAt (fun y : ℝ => -2*Real.pi*y) (-2*Real.pi) y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (-2*Real.pi)
    have hExp : HasDerivAt nome (nome y₀ * (-2*Real.pi)) y₀ :=
      hlin.exp
    simpa only [mul_comm] using hExp
  have hw : HasDerivAt W (-2*Real.pi*vNat qStar*D qStar) y₀ := by
    have hv := v_hasDerivAt qStar_pos qStar_lt_one
    rw [← hnome] at hv
    have hh := hv.comp y₀ hn
    convert hh using 1 <;> try rfl
    rw [hnome]
    field_simp [qStar_pos.ne'] <;> ring
  have hmap : HasDerivAt (fun y : ℝ => 1/(15*y)) (-1) y₀ := by
    have hlin : HasDerivAt (fun y : ℝ => 15*y) 15 y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (15 : ℝ)
    have hh := (hasDerivAt_const y₀ (1 : ℝ)).div hlin
      (by positivity : (15*y₀ : ℝ) ≠ 0)
    convert hh using 1 <;> try rfl
    field_simp [hy₀.ne'] <;> nlinarith only [hy₂]
  have hw' : HasDerivAt W (-2*Real.pi*vNat qStar*D qStar) (1/(15*y₀)) := by
    rw [hfixed]
    exact hw
  have hw2 : HasDerivAt W ((-2*Real.pi*vNat qStar*D qStar)*(-1)) y₀ := by
    apply (hw'.comp y₀ hmap).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy₀] with y hy
    exact (fricke_symmetry hy).symm
  have he := hw.deriv.symm.trans hw2.deriv
  have hzero : (-2*Real.pi*vNat qStar)*D qStar = 0 := by linarith only [he]
  exact (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (by linarith [Real.pi_pos]) (v_pos qStar_pos qStar_lt_one).ne')

theorem deriv_pos_on_branch {x : ℝ} (hx : 0 < x) (hxq : x < qStar) :
    0 < deriv vNat x := by
  have hx1 := hxq.trans qStar_lt_one
  have hd : D qStar < D x :=
    D_strictAnti ⟨hx,hx1⟩ ⟨qStar_pos,qStar_lt_one⟩ hxq
  rw [D_turning] at hd
  rw [(v_hasDerivAt hx hx1).deriv]
  exact div_pos (mul_pos (v_pos hx hx1) hd) hx


private theorem disk_cast {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  rw [← complex_f_eq hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private theorem square_derivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (deriv vNat x)^2=J x^2*P (vNat x) := by
  have ha : |x|<1 := by simpa [abs_of_pos hx] using hx1
  have hc : ‖(x:ℂ)‖<1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hc0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := Entry1571Modular.squared_nome (x:ℂ) hc hc0
  try dsimp only at h
  simp only [← Complex.ofReal_pow] at h
  rw [disk_cast ha,disk_cast (abs_pow_lt ha (by decide : 0<3)),
    disk_cast (abs_pow_lt ha (by decide : 0<5)),
    disk_cast (abs_pow_lt ha (by decide : 0<15))] at h
  have hreal (d : ℕ) (hd : 0<d) :
      RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x:ℂ)=(M d x:ℂ) := by
    unfold M
    apply Complex.ext
    · simp
    · have hsum := RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm_summable
        d d hd hd hc
      have hweighted : ((x:ℂ)*RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x:ℂ)).im=0 := by
        rw [RNotes.PartI.Chapter02.ProductDerivative.mul_movingLambertSum d d hd]
        have h' := Complex.hasSum_im hsum.hasSum
        have hterm (n : ℕ) :
            (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm d d (x:ℂ) n).im=0 := by
          have ht : RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
              d d (x:ℂ) n = (term x (d*(n+1)):ℂ) := by
            unfold RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm term
            rw [show d+d*n=d*(n+1) by ring]
            push_cast <;> rfl
          rw [ht,Complex.ofReal_im]
        have ht : (fun n => (RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
            d d (x:ℂ) n).im)=fun _ : ℕ => (0:ℝ) := funext hterm
        rw [ht] at h'
        exact h'.unique hasSum_zero
      have hmul : x*(RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum
          d d (x:ℂ)).im=0 := by
        simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,add_zero] using hweighted
      simpa only [Complex.ofReal_im] using
        (mul_eq_zero.mp hmul).resolve_left hx.ne'
  rw [hreal 1 (by decide),hreal 15 (by decide),hreal 3 (by decide),hreal 5 (by decide)] at h
  have hr : (vNat x*D x)^2=(x*J x)^2*P (vNat x) := by
    unfold vNat D J P
    exact_mod_cast h
  rw [(v_hasDerivAt hx hx1).deriv]
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
  calc
    x^2*(vNat x*D x/x)^2 = (vNat x*D x)^2 := by
      field_simp [hx.ne'] <;> ring
    _ = (x*J x)^2*P (vNat x) := hr
    _ = x^2*(J x^2*P (vNat x)) := by ring

private theorem P_pos {x : ℝ} (hx : 0<x) (hxq : x<qStar) : 0<P (vNat x) := by
  have hx1 := hxq.trans qStar_lt_one
  have h := square_derivative hx hx1
  have hd := deriv_pos_on_branch hx hxq
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J x)) hn
  linarith only [h,hm,pow_pos hd 2]

/-! The positive golden-ratio algebra for the second elliptic substitution.
All polynomial identities use certificates modulo e²-e-1. -/

private lemma eps_pos : 0 < eps := by
  unfold eps
  positivity

private lemma eps_sq : eps^2 = eps+1 := by
  unfold eps
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private lemma eps_gt_one : 1 < eps := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) < 5)
  rw [Real.sqrt_one] at h
  unfold eps
  linarith

private lemma eps_lt_two : eps < 2 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num : (5:ℝ) < 9)
  have h9 : Real.sqrt (9:ℝ) = 3 := by norm_num
  rw [h9] at h
  unfold eps
  linarith

private lemma eps_cube : eps^3 = 2*eps+1 := by
  linear_combination (eps+1)*eps_sq

private lemma eps_fifth : eps^5 = 5*eps+3 := by
  linear_combination (eps^3+eps^2+2*eps+3)*eps_sq

private lemma eps_inv : eps⁻¹ = eps-1 := by
  apply mul_left_cancel₀ eps_pos.ne'
  rw [mul_inv_cancel₀ eps_pos.ne']
  nlinarith only [eps_sq]

private lemma eps_inv_cube : (eps^3)⁻¹ = 2*eps-3 := by
  rw [← inv_pow,eps_inv]
  linear_combination (eps-2)*eps_sq

private lemma eps_inv_fifth : (eps^5)⁻¹ = 5*eps-8 := by
  rw [← inv_pow,eps_inv]
  linear_combination (eps^3-4*eps^2+7*eps-7)*eps_sq

private def root : ℝ := (eps^5)⁻¹

private lemma root_pos : 0 < root := inv_pos.mpr (pow_pos eps_pos 5)

private lemma root_lt : root < 1 := by
  unfold root
  rw [← one_div]
  apply (div_lt_iff₀ (pow_pos eps_pos 5)).2
  rw [eps_fifth]
  linarith [eps_gt_one]

private def ellN (e v : ℝ) : ℝ := 1-v*(2*e-3)
private def ellD (e v : ℝ) : ℝ := 1+v*(2*e+1)
private def ellA (e v : ℝ) : ℝ := (1+v*e)*(1-v*(5*e+3))
private def ellB (e v : ℝ) : ℝ := (1-v*(e-1))*(1+v*(5*e-8))
private def ellA1 (e v : ℝ) : ℝ :=
  e*(1-v*(5*e+3))-(1+v*e)*(5*e+3)
private def ellB1 (e v : ℝ) : ℝ :=
  -(e-1)*(1+v*(5*e-8))+(1-v*(e-1))*(5*e-8)
private def ellM (e v : ℝ) : ℝ :=
  (ellD e v)^2*ellB e v+(ellN e v)^2*ellA e v
private def ellC (e v : ℝ) : ℝ :=
  2*(-(2*e-3)*ellD e v-ellN e v*(2*e+1))*ellA e v*ellB e v+
    ellN e v*ellD e v*(ellA1 e v*ellB e v-ellA e v*ellB1 e v)

private lemma AB_eq (e v : ℝ) (he : e^2=e+1) :
    ellA e v*ellB e v=P v := by
  unfold ellA ellB P
  linear_combination (-26*v^2-14*v^3+v^4-25*v^4*e+25*v^4*e^2)*he

private lemma M_eq (e v : ℝ) (he : e^2=e+1) :
    ellM e v=2*(1-v-v^3-v^4) := by
  unfold ellM ellN ellD ellA ellB
  linear_combination (30*v^2+48*v^3+6*v^4+40*v^4*e-40*v^4*e^2)*he

private lemma C_eq (e v : ℝ) (he : e^2=e+1) :
    ellC e v= -4*(2*e-1)*(2*v^4+2*v^3+v^2-2*v+2) := by
  unfold ellC ellN ellD ellA ellB ellA1 ellB1
  linear_combination
    (-100*v^2+200*v^2*e-40*v^3+80*v^3*e+
      80*v^4-180*v^4*e+60*v^4*e^2-40*v^4*e^3)*he

private lemma C_sq (e v : ℝ) (he : e^2=e+1) :
    (ellC e v)^2=81*(ellM e v)^2-
      4*(ellN e v)^2*(ellD e v)^2*(ellA e v*ellB e v) := by
  rw [C_eq e v he,M_eq e v he,AB_eq e v he]
  unfold ellN ellD P
  linear_combination
    (256-512*v+480*v^2+448*v^3+1728*v^4-64*v^4*e+64*v^4*e^2+
      1408*v^5+640*v^5*e-640*v^5*e^2-384*v^6+832*v^6*e-
      832*v^6*e^2+64*v^7-640*v^7*e+640*v^7*e^2+
      224*v^8-64*v^8*e+64*v^8*e^2)*he

private lemma P_root : P root=0 := by
  have ha : ellA eps root=0 := by
    unfold ellA root
    rw [← eps_fifth,inv_mul_cancel₀ (pow_ne_zero 5 eps_pos.ne'),sub_self,mul_zero]
  rw [← AB_eq eps root eps_sq,ha,zero_mul]

private lemma v_cont_Icc {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    ContinuousOn vNat (Icc 0 x) := by
  intro t ht
  apply (v_continuousAt ?_).continuousWithinAt
  rw [abs_of_nonneg ht.1]
  exact ht.2.trans_lt hx1

private lemma v_strict_bound {x : ℝ} (hx : 0<x) (hxq : x<qStar) :
    vNat x<root := by
  by_contra! hh
  have hmem : root ∈ Icc (vNat 0) (vNat x) := by
    rw [v_zero]
    exact ⟨root_pos.le,hh⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.le
    (v_cont_Icc hx.le (hxq.trans qStar_lt_one)) hmem
  have ht0 : 0<t := by
    by_contra! h
    have hz : t=0 := le_antisymm h ht.1
    rw [hz,v_zero] at he
    linarith only [he,root_pos]
  have hp := P_pos ht0 (ht.2.trans_lt hxq)
  rw [he,P_root] at hp
  exact (lt_irrefl _ hp)


private lemma A_pos {v : ℝ} (hv : 0 ≤ v) (hr : v < root) : 0 < ellA eps v := by
  have h5 : 0 < eps^5 := pow_pos eps_pos 5
  have h : v*eps^5<1 := (lt_div_iff₀ h5).1 (by simpa only [root,one_div] using hr)
  unfold ellA
  rw [← eps_fifth]
  exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv eps_pos.le))
    (sub_pos.mpr h)

private lemma B_pos {v : ℝ} (hv : 0 ≤ v) (hr : v < root) : 0 < ellB eps v := by
  have he0 : 0 ≤ eps-1 := by linarith [eps_gt_one]
  have he1 : eps-1 ≤ 1 := by linarith [eps_lt_two]
  have hv1 : v < 1 := hr.trans root_lt
  have h : v*(eps-1)<1 := by
    calc
      _ ≤ v*1 := mul_le_mul_of_nonneg_left he1 hv
      _ < 1 := by simpa using hv1
  have he5 : 0 ≤ 5*eps-8 := by
    rw [← eps_inv_fifth]
    exact (inv_pos.mpr (pow_pos eps_pos 5)).le
  unfold ellB
  exact mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv he5))

private lemma D_pos {v : ℝ} (hv : 0 ≤ v) : 0 < ellD eps v := by
  unfold ellD
  have he := eps_pos
  positivity

private lemma C_neg {v : ℝ} (hv : 0 ≤ v) : ellC eps v < 0 := by
  have he : 0 < 2*eps-1 := by linarith [eps_gt_one]
  have hp : 0 < 2*v^4+2*v^3+v^2-2*v+2 := by
    nlinarith only [pow_nonneg hv 4,pow_nonneg hv 3,sq_nonneg (v-1)]
  rw [C_eq eps v eps_sq]
  nlinarith only [mul_pos he hp]

private lemma positive_square_eq {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a^2=b^2) :
    a=b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private def argV (v : ℝ) : ℝ :=
  ellN eps v/ellD eps v*Real.sqrt (ellA eps v/ellB eps v)
private def angleV (v : ℝ) : ℝ := 2*Real.arctan (argV v)
private def angle (q : ℝ) : ℝ := angleV (vNat q)
private def ell (x : ℝ) : ℝ := 1/Real.sqrt (1-(1/81:ℝ)*Real.sin x^2)

private lemma angleV_eq (v : ℝ) :
    angleV v=2*Real.arctan ((1-v/eps^3)/(1+v*eps^3)*
      Real.sqrt ((1+v*eps)*(1-v*eps^5)/((1-v/eps)*(1+v/eps^5)))) := by
  unfold angleV argV ellN ellD ellA ellB
  rw [div_eq_mul_inv v (eps^3),div_eq_mul_inv v eps,div_eq_mul_inv v (eps^5),
    eps_inv_cube,eps_inv,eps_inv_fifth,eps_cube,eps_fifth]

private lemma angle_zero : angle 0=Real.pi/2 := by
  simp [angle,angleV,argV,ellN,ellD,ellA,ellB,v_zero,Real.arctan_one] <;> ring

private lemma ell_rad_pos (x : ℝ) : 0 < 1-(1/81:ℝ)*Real.sin x^2 := by
  nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]

private lemma A_deriv (e v : ℝ) : HasDerivAt (ellA e) (ellA1 e v) v := by
  have hi := hasDerivAt_id v
  have h := ((hasDerivAt_const v (1:ℝ)).add (hi.mul_const e)).mul
    ((hasDerivAt_const v (1:ℝ)).sub (hi.mul_const (5*e+3)))
  change HasDerivAt (ellA e) _ v at h
  refine h.congr_deriv ?_
  simp [ellA1] <;> ring

private lemma B_deriv (e v : ℝ) : HasDerivAt (ellB e) (ellB1 e v) v := by
  have hi := hasDerivAt_id v
  have h := ((hasDerivAt_const v (1:ℝ)).sub (hi.mul_const (e-1))).mul
    ((hasDerivAt_const v (1:ℝ)).add (hi.mul_const (5*e-8)))
  change HasDerivAt (ellB e) _ v at h
  refine h.congr_deriv ?_
  simp [ellB1] <;> ring

private lemma N_deriv (e v : ℝ) : HasDerivAt (ellN e) (-(2*e-3)) v := by
  have h := (hasDerivAt_const v (1:ℝ)).sub ((hasDerivAt_id v).mul_const (2*e-3))
  change HasDerivAt (ellN e) _ v at h
  refine h.congr_deriv ?_
  simp <;> ring

private lemma D_deriv (e v : ℝ) : HasDerivAt (ellD e) (2*e+1) v := by
  have h := (hasDerivAt_const v (1:ℝ)).add ((hasDerivAt_id v).mul_const (2*e+1))
  change HasDerivAt (ellD e) _ v at h
  refine h.congr_deriv ?_
  ring

private lemma angleV_deriv {v : ℝ} (hv : 0 ≤ v) (hr : v < root) :
    HasDerivAt angleV
      (-9*Real.sqrt (1-(1/81:ℝ)*Real.sin (angleV v)^2)/Real.sqrt (P v)) v := by
  let a := ellA eps v
  let b := ellB eps v
  let n := ellN eps v
  let d := ellD eps v
  let a1 := ellA1 eps v
  let b1 := ellB1 eps v
  let n1 := -(2*eps-3)
  let d1 := 2*eps+1
  let s := Real.sqrt (a/b)
  let m := ellM eps v
  let c := ellC eps v
  have ha : 0 < a := A_pos hv hr
  have hb : 0 < b := B_pos hv hr
  have hd : 0 < d := D_pos hv
  have hs : 0 < s := Real.sqrt_pos.2 (div_pos ha hb)
  have hs2 : s^2=a/b := Real.sq_sqrt (div_pos ha hb).le
  have hba : b*s^2=a := by rw [hs2]; field_simp [hb.ne'] <;> ring
  have hm : 0 < m := by
    change 0 < d^2*b+n^2*a
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hd _) hb)
      (mul_nonneg (sq_nonneg n) ha.le)
  have hc : c < 0 := C_neg hv
  have hab : a*b=P v := AB_eq eps v eps_sq
  have hp : 0 < P v := by rw [← hab]; exact mul_pos ha hb
  have hbs : b*s=Real.sqrt (P v) := by
    apply positive_square_eq (mul_pos hb hs) (Real.sqrt_pos.2 hp)
    rw [mul_pow,hs2,Real.sq_sqrt hp.le,← hab]
    field_simp [hb.ne'] <;> ring
  have he : argV v=n/d*s := rfl
  have hdA : HasDerivAt (ellA eps) a1 v := A_deriv eps v
  have hdB : HasDerivAt (ellB eps) b1 v := B_deriv eps v
  have hdN : HasDerivAt (ellN eps) n1 v := N_deriv eps v
  have hdD : HasDerivAt (ellD eps) d1 v := D_deriv eps v
  have hdS : HasDerivAt (fun x => Real.sqrt (ellA eps x/ellB eps x))
      (1/(2*s)*((a1*b-a*b1)/b^2)) v := by
    exact (Real.hasDerivAt_sqrt (div_pos ha hb).ne').comp v (hdA.div hdB hb.ne')
  have hdarg : HasDerivAt argV
      (((n1*d-n*d1)/d^2)*s+(n/d)*(1/(2*s)*((a1*b-a*b1)/b^2))) v := by
    exact (hdN.div hdD hd.ne').mul hdS
  have hsum : 1+(argV v)^2=m/(d^2*b) := by
    rw [he,mul_pow,div_pow,hs2]
    change 1+n^2/d^2*(a/b)=(d^2*b+n^2*a)/(d^2*b)
    field_simp [hd.ne',hb.ne'] <;> ring
  have hder := ((Real.hasDerivAt_arctan (argV v)).comp v hdarg).const_mul 2
  change HasDerivAt angleV
    (2*(1/(1+(argV v)^2)*(((n1*d-n*d1)/d^2)*s+
      (n/d)*(1/(2*s)*((a1*b-a*b1)/b^2))))) v at hder
  have hcoef : 2*(1/(1+(argV v)^2)*(((n1*d-n*d1)/d^2)*s+
      (n/d)*(1/(2*s)*((a1*b-a*b1)/b^2))))=c/(b*s*m) := by
    rw [hsum]
    change 2*(1/(m/(d^2*b))*(((n1*d-n*d1)/d^2)*s+
      (n/d)*(1/(2*s)*((a1*b-a*b1)/b^2))))=
      (2*(n1*d-n*d1)*a*b+n*d*(a1*b-a*b1))/(b*s*m)
    rw [← hba]
    field_simp [hd.ne',hb.ne',hs.ne',hm.ne'] <;> ring
  rw [hcoef] at hder
  have hsin : Real.sin (angleV v)^2=4*(argV v)^2/(1+(argV v)^2)^2 := by
    unfold angleV
    rw [Real.sin_two_mul,mul_pow,mul_pow,Real.sin_sq_arctan,Real.cos_sq_arctan]
    have h0 : 0 < 1+(argV v)^2 := by positivity
    field_simp [h0.ne'] <;> ring
  have hsin' : Real.sin (angleV v)^2=4*n^2*d^2*a*b/m^2 := by
    rw [hsin,hsum,he]
    simp only [mul_pow,div_pow,hs2]
    field_simp [hd.ne',hb.ne',hm.ne'] <;> ring
  have hc2 : c^2=81*m^2-4*n^2*d^2*a*b := by
    simpa only [mul_assoc] using C_sq eps v eps_sq
  have hrad : 1-(1/81:ℝ)*Real.sin (angleV v)^2=(-c/(9*m))^2 := by
    rw [hsin']
    calc
      _ = (81*m^2-4*n^2*d^2*a*b)/(81*m^2) := by
        field_simp [hm.ne'] <;> ring
      _ = c^2/(81*m^2) := by rw [← hc2]
      _ = _ := by field_simp [hm.ne'] <;> ring
  have hroot : Real.sqrt (1-(1/81:ℝ)*Real.sin (angleV v)^2)= -c/(9*m) := by
    rw [hrad,Real.sqrt_sq (div_nonneg (neg_nonneg.mpr hc.le) (by positivity))]
  have hfinal : c/(b*s*m)=
      -9*Real.sqrt (1-(1/81:ℝ)*Real.sin (angleV v)^2)/Real.sqrt (P v) := by
    rw [hroot,← hbs]
    field_simp [hb.ne',hs.ne',hm.ne'] <;> ring
  rw [hfinal] at hder
  exact hder

private theorem branch_deriv {t : ℝ} (ht : 0<t) (htq : t<qStar) :
    HasDerivAt vNat (J t*Real.sqrt (P (vNat t))) t := by
  have ht1 := htq.trans qStar_lt_one
  have hp := P_pos ht htq
  have hsq : (deriv vNat t)^2=(J t*Real.sqrt (P (vNat t)))^2 := by
    rw [mul_pow,Real.sq_sqrt hp.le,square_derivative ht ht1]
  have he := positive_square_eq (deriv_pos_on_branch ht htq)
    (mul_pos (J_pos ht ht1) (Real.sqrt_pos.2 hp)) hsq
  rw [← he]
  exact (v_hasDerivAt ht ht1).differentiableAt.hasDerivAt

private lemma angle_deriv {t : ℝ} (ht : 0<t) (htq : t<qStar) :
    HasDerivAt angle (-9*J t*Real.sqrt (1-(1/81:ℝ)*Real.sin (angle t)^2)) t := by
  have hv := v_pos ht (htq.trans qStar_lt_one)
  have hd := (angleV_deriv hv.le (v_strict_bound ht htq)).comp t (branch_deriv ht htq)
  change HasDerivAt angle _ t at hd
  refine hd.congr_deriv ?_
  change (-9*Real.sqrt (1-(1/81:ℝ)*Real.sin (angle t)^2)/Real.sqrt (P (vNat t)))*
      (J t*Real.sqrt (P (vNat t)))=_
  field_simp [(Real.sqrt_pos.2 (P_pos ht htq)).ne'] <;> ring

private lemma angle_cont {q : ℝ} (hq0 : 0<q) (hq1 : q<qStar) :
    ContinuousOn angle (uIcc 0 q) := by
  rw [uIcc_of_le hq0.le]
  intro t ht
  have htq := ht.2.trans_lt hq1
  have ht1 := htq.trans qStar_lt_one
  have hv : 0 ≤ vNat t ∧ vNat t < root := by
    rcases eq_or_lt_of_le ht.1 with h|h
    · rw [← h,v_zero]
      exact ⟨le_rfl,root_pos⟩
    · exact ⟨(v_pos h ht1).le,v_strict_bound h htq⟩
  have ha : |t|<1 := by simpa [abs_of_nonneg ht.1] using ht1
  exact ((angleV_deriv hv.1 hv.2).continuousAt.comp (v_continuousAt ha)).continuousWithinAt

private lemma J_cont {t : ℝ} (ht : |t|<1) : ContinuousAt J t := by
  have h1 : ContinuousAt f t := by
    simpa only [pow_one] using (moving_real_deriv 1 (by decide) ht).continuousAt
  have h3 := (moving_real_deriv 3 (by decide) ht).continuousAt
  have h5 := (moving_real_deriv 5 (by decide) ht).continuousAt
  have h15 := (moving_real_deriv 15 (by decide) ht).continuousAt
  exact ((h1.mul h3).mul h5).mul h15

/-- Both the integrability assertion and the second incomplete elliptic integral.
The nome is strictly below the Fricke fixed point, so all square roots used
in the change of variable are on the positive branch. -/
theorem entry_integral (q : ℝ) (hq0 : 0<q) (hq1 : q<qStar) :
    IntervalIntegrable J volume 0 q ∧
    (∫ t in 0..q, J t)=(1/9:ℝ)*E (1/81:ℝ)
      (2*Real.arctan ((1-vNat q/eps^3)/(1+vNat q*eps^3)*
        Real.sqrt ((1+vNat q*eps)*(1-vNat q*eps^5)/
          ((1-vNat q/eps)*(1+vNat q/eps^5))))) (Real.pi/2) := by
  have hq1' := hq1.trans qStar_lt_one
  have hJ : ContinuousOn J (Icc 0 q) := by
    intro t ht
    have ha : |t|<1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt hq1'
    exact (J_cont ha).continuousWithinAt
  refine ⟨hJ.intervalIntegrable_of_Icc hq0.le,?_⟩
  let dθ := fun t => -9*J t*Real.sqrt (1-(1/81:ℝ)*Real.sin (angle t)^2)
  have hder : ∀ t ∈ Ioo (min 0 q) (max 0 q), HasDerivAt angle (dθ t) t := by
    rw [min_eq_left hq0.le,max_eq_right hq0.le]
    intro t ht
    exact angle_deriv ht.1 (ht.2.trans hq1)
  have hnonpos : ∀ t ∈ Ioo (min 0 q) (max 0 q), dθ t≤0 := by
    rw [min_eq_left hq0.le,max_eq_right hq0.le]
    intro t ht
    dsimp [dθ]
    have hj := J_pos ht.1 (ht.2.trans hq1')
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hj.le) (Real.sqrt_nonneg _)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := angle) (f' := dθ) (g := ell) (angle_cont hq0 hq1) hder hnonpos
  have hpoint : (∫ t in 0..q, (ell ∘ angle) t*dθ t)=
      ∫ t in 0..q, -9*J t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hq0.le
    intro t ht
    let r : ℝ := Real.sqrt (1-(1/81:ℝ)*Real.sin (angle t)^2)
    have hr : r ≠ 0 := (Real.sqrt_pos.2 (ell_rad_pos (angle t))).ne'
    change (1/r)*(-9*J t*r) = -9*J t
    calc
      _ = (-9*J t)*(r*(1/r)) := by ac_rfl
      _ = _ := by rw [div_eq_mul_inv, one_mul, mul_inv_cancel₀ hr, mul_one]
  rw [hpoint,intervalIntegral.integral_const_mul,angle_zero] at hsub
  have hrev : (∫ x in Real.pi/2..angle q, ell x)=
      -(∫ x in angle q..Real.pi/2, ell x) := by
    rw [intervalIntegral.integral_symm]
  rw [hrev] at hsub
  have hfinal : (∫ t in 0..q, J t)=
      (1/9:ℝ)*∫ x in angle q..Real.pi/2, ell x := by
    linarith only [hsub]
  change (∫ t in 0..q, J t)=(1/9:ℝ)*E (1/81:ℝ)
    (angleV (vNat q)) (Real.pi/2) at hfinal
  rw [angleV_eq] at hfinal
  exact hfinal

end
end RNotes.PartI.Chapter15.Entry1571Real


