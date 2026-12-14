-- Prove2me | Definitions.hex_64.hex_7d.Def_RNotes_PartI_Chapter15_Entry_15_8_1_r3
-- name    : RNotes_PartI_Chapter15_Entry_15_8_1_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T09:12:26.156924+00:00
-- url     : https://prove2.me/theorems/647d2a58-27c7-517c-b4ca-76e1169ff7aa
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_8_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_8_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 82 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_8_1 of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_d7.hex_68.Def_RNotes_PartI_Chapter15_Entry_15_8_1_Modular_r3
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 15.8.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.8.1.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_8_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_8_1

open RNotes RNotes.PartI.Chapter15 Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period (eulerDisk643)

noncomputable section

def qStar : ℝ := Real.exp (-2*Real.pi / Real.sqrt 14)

def P (t : ℝ) : ℝ := 1-14*t+19*t^2-14*t^3+t^4

def J (t : ℝ) : ℝ := f t*f (t^2)*f (t^7)*f (t^14)

def vNat (t : ℝ) : ℝ := t*(f t*f (t^14)/(f (t^2)*f (t^7)))^4

theorem vNat_eq (t : ℝ) : vNat t=v14 t := by
  unfold vNat v14
  have h := Real.rpow_natCast (f t*f (t^14)/(f (t^2)*f (t^7))) 4
  simpa using congrArg (fun a : ℝ => t*a) h.symm

theorem qStar_pos : 0 < qStar := Real.exp_pos _

theorem qStar_lt_one : qStar < 1 := by
  unfold qStar
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr
    (div_neg_of_neg_of_pos (by linarith [Real.pi_pos])
      (Real.sqrt_pos.2 (by norm_num)))

theorem abs_pow_lt {x : ℝ} (hx : |x| < 1)
    {d : ℕ} (hd : 0 < d) : |x^d| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) hx (by omega)

theorem complexEuler {x : ℝ} (hx : |x| < 1) :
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

theorem f_eq_real {x : ℝ} (hx : |x| < 1) :
    f x = RNotes.PartI.Chapter02.qPochR x x := by
  unfold f
  rw [complexEuler hx, Complex.ofReal_re]

theorem complex_f_eq {x : ℝ} (hx : |x| < 1) :
    qPochhammerInfinity (x : ℂ) (x : ℂ) = (f x : ℂ) := by
  rw [complexEuler hx, f_eq_real hx]

theorem f_pos {x : ℝ} (hx : |x| < 1) : 0 < f x := by
  rw [f_eq_real hx]
  exact RNotes.PartI.Chapter02.qPochR_pos x x hx hx

theorem f_pow_pos {x : ℝ} (hx : |x| < 1)
    {d : ℕ} (hd : 0 < d) : 0 < f (x^d) :=
  f_pos (abs_pow_lt hx hd)

def M (d : ℕ) (x : ℝ) : ℝ :=
  (RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum d d (x : ℂ)).re

def D (x : ℝ) : ℝ :=
  1 - 4*(x*M 1 x+x*M 14 x-x*M 2 x-x*M 7 x)

theorem moving_real_deriv (d : ℕ) (hd : 0 < d)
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
    (mul_pos (f_pow_pos ha (by decide)) (f_pow_pos ha (by decide)))) 4)

theorem v_zero : vNat 0 = 0 := by simp [vNat]

theorem J_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < J x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  unfold J
  exact mul_pos (mul_pos (mul_pos (f_pos ha) (f_pow_pos ha (by decide)))
    (f_pow_pos ha (by decide))) (f_pow_pos ha (by decide))

theorem v_continuousAt {x : ℝ} (hx : |x| < 1) : ContinuousAt vNat x := by
  have h1 : ContinuousAt f x := by
    simpa only [pow_one] using (moving_real_deriv 1 (by decide) hx).continuousAt
  have h2 := (moving_real_deriv 2 (by decide) hx).continuousAt
  have h7 := (moving_real_deriv 7 (by decide) hx).continuousAt
  have h14 := (moving_real_deriv 14 (by decide) hx).continuousAt
  have h2n := (f_pow_pos hx (d := 2) (by decide)).ne'
  have h7n := (f_pow_pos hx (d := 7) (by decide)).ne'
  unfold vNat
  exact continuousAt_id.mul (((h1.mul h14).div (h2.mul h7)
    (mul_ne_zero h2n h7n)).pow 4)

theorem v_hasDerivAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt vNat (vNat x*D x/x) x := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h1 : HasDerivAt f (-f x*M 1 x) x := by
    simpa only [pow_one] using moving_real_deriv 1 (by decide) ha
  have h2 := moving_real_deriv 2 (by decide) ha
  have h7 := moving_real_deriv 7 (by decide) ha
  have h14 := moving_real_deriv 14 (by decide) ha
  have h2n := (f_pow_pos ha (d := 2) (by decide)).ne'
  have h7n := (f_pow_pos ha (d := 7) (by decide)).ne'
  have hh := (hasDerivAt_id x).mul (((h1.mul h14).div (h2.mul h7)
    (mul_ne_zero h2n h7n)).pow 4)
  convert hh using 1 <;> try rfl
  unfold vNat D
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq]
  norm_num <;> field_simp [hx.ne',h2n,h7n] <;> ring

/-! Cancellation of the Lambert terms at multiples of 2 or 7. -/

def term (x : ℝ) (n : ℕ) : ℝ := (n : ℝ)*x^n/(1-x^n)

def multipleTerm (d : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if d ∣ n then term x n else 0

def restrictedTerm (x : ℝ) (n : ℕ) : ℝ :=
  if 2 ∣ n ∨ 7 ∣ n then 0 else term x n

theorem term_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) : 0 ≤ term x n := by
  unfold term
  exact div_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ hx hx1.le))

theorem weighted_hasSum (d : ℕ) (hd : 0 < d)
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

theorem term_summable {x : ℝ} (hx : |x| < 1) :
    Summable (term x) := by
  apply (summable_nat_add_iff 1).mp
  simpa only [Nat.one_mul] using (weighted_hasSum 1 (by decide) hx).summable

theorem multiple_summable (d : ℕ) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : Summable (multipleTerm d x) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  refine (term_summable ha).of_norm_bounded fun n => ?_
  unfold multipleTerm
  by_cases hd : d ∣ n
  · simp [hd, Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.le hx1 n)]
  · simpa [hd] using term_nonneg hx.le hx1 n

theorem restricted_summable {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) : Summable (restrictedTerm x) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  refine (term_summable ha).of_norm_bounded fun n => ?_
  unfold restrictedTerm
  by_cases hd : 2 ∣ n ∨ 7 ∣ n
  · simpa [hd] using term_nonneg hx.le hx1 n
  · simp [hd, Real.norm_eq_abs, abs_of_nonneg (term_nonneg hx.le hx1 n)]

theorem multiple_eq (d : ℕ) (hd : 0 < d)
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

theorem inclusion_exclusion (x : ℝ) (n : ℕ) :
    term x n + multipleTerm 14 x n - multipleTerm 2 x n -
      multipleTerm 7 x n = restrictedTerm x n := by
  by_cases h2 : 2 ∣ n <;> by_cases h7 : 7 ∣ n
  · have h14 : 14 ∣ n :=
      (show Nat.Coprime 2 7 by decide).mul_dvd_of_dvd_of_dvd h2 h7
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬14 ∣ n :=
      fun h => h7 (dvd_trans (by decide : 7 ∣ 14) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬14 ∣ n :=
      fun h => h2 (dvd_trans (by decide : 2 ∣ 14) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]
  · have h14 : ¬14 ∣ n :=
      fun h => h2 (dvd_trans (by decide : 2 ∣ 14) h)
    simp [multipleTerm, restrictedTerm, h2, h7, h14]

theorem D_eq_restricted {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    D x = 1 - 4*(∑' n : ℕ, restrictedTerm x n) := by
  have ha : |x| < 1 := by simpa [abs_of_pos hx] using hx1
  have h :
      (∑' n : ℕ, (term x n + multipleTerm 14 x n -
        multipleTerm 2 x n - multipleTerm 7 x n)) =
      (∑' n : ℕ, restrictedTerm x n) :=
    tsum_congr (inclusion_exclusion x)
  have hs := term_summable ha
  have h14 := multiple_summable 14 hx hx1
  have h2 := multiple_summable 2 hx hx1
  have h7 := multiple_summable 7 hx hx1
  rw [((hs.add h14).sub h2).tsum_sub h7,
    (hs.add h14).tsum_sub h2, hs.tsum_add h14] at h
  have h1 : x*M 1 x = ∑' n : ℕ, term x n := by
    simpa [multipleTerm] using multiple_eq 1 (by decide) ha
  unfold D
  rw [h1, multiple_eq 14 (by decide) ha, multiple_eq 2 (by decide) ha,
    multiple_eq 7 (by decide) ha]
  linarith only [h]

theorem term_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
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
    by_cases h : 2 ∣ n ∨ 7 ∣ n
    · simp [h]
    · simpa [h] using term_mono hx.1 hxy.le hy.2 n
  have hlt1 : restrictedTerm x 1 < restrictedTerm y 1 := by
    have hh : x/(1-x) < y/(1-y) := by
      apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).2
      nlinarith only [hxy]
    simpa [restrictedTerm, term, show ¬2 ∣ (1 : ℕ) by decide,
      show ¬7 ∣ (1 : ℕ) by decide] using hh
  have hlt := Summable.tsum_lt_tsum hle hlt1
    (restricted_summable hx.1 hx.2) (restricted_summable hy.1 hy.2)
  rw [D_eq_restricted hx.1 hx.2, D_eq_restricted hy.1 hy.2]
  linarith only [hlt]

/-! Positive imaginary-axis eta inversion, not the negative-nome formula. -/

def nome (y : ℝ) : ℝ := Real.exp (-2*Real.pi*y)

theorem nome_pos (y : ℝ) : 0 < nome y := Real.exp_pos _

theorem nome_lt_one {y : ℝ} (hy : 0 < y) : nome y < 1 := by
  unfold nome
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos Real.pi_pos hy])

theorem nome_mul (d : ℕ) (y : ℝ) :
    nome ((d : ℝ)*y) = nome y ^ d := by
  unfold nome
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast <;> ring

def etaNorm (y : ℝ) : ℝ := ‖ModularForm.eta ((y : ℂ)*Complex.I)‖

theorem etaNorm_formula {y : ℝ} (hy : 0 < y) :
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

theorem etaNorm_pos {y : ℝ} (hy : 0 < y) : 0 < etaNorm y := by
  rw [etaNorm_formula hy]
  exact mul_pos (Real.exp_pos _)
    (f_pos (by rw [abs_of_pos (nome_pos y)]; exact nome_lt_one hy))

theorem etaNorm_inverse_sq {y : ℝ} (hy : 0 < y) :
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

theorem etaRatio {y : ℝ} (hy : 0 < y) :
    (etaNorm y*etaNorm (14*y)/(etaNorm (2*y)*etaNorm (7*y)))^4 =
      vNat (nome y) := by
  have ha : |nome y| < 1 := by
    rw [abs_of_pos (nome_pos y)]
    exact nome_lt_one hy
  have h2 := (f_pow_pos ha (d := 2) (by decide)).ne'
  have h7 := (f_pow_pos ha (d := 7) (by decide)).ne'
  rw [etaNorm_formula hy,etaNorm_formula (y := 14*y) (by positivity),
    etaNorm_formula (y := 2*y) (by positivity),etaNorm_formula (y := 7*y) (by positivity)]
  rw [show nome (14*y)=nome y^14 by exact nome_mul 14 y,
    show nome (2*y)=nome y^2 by exact nome_mul 2 y,
    show nome (7*y)=nome y^7 by exact nome_mul 7 y]
  let A := Real.exp (-Real.pi*y/12)*Real.exp (-Real.pi*(14*y)/12)
  let B := Real.exp (-Real.pi*(2*y)/12)*Real.exp (-Real.pi*(7*y)/12)
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have he : A^4=nome y*B^4 := by
    dsimp [A,B,nome]
    rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    norm_num <;> ring
  calc
    _ = (A*(f (nome y)*f (nome y^14))/(B*(f (nome y^2)*f (nome y^7))))^4 := by
      dsimp [A,B]
      field_simp [Real.exp_ne_zero, h2, h7] <;> ring
    _ = _ := by
      unfold vNat
      rw [div_pow,mul_pow A,mul_pow B,he]
      field_simp [hB,h2,h7] <;> ring

theorem fricke_symmetry {y : ℝ} (hy : 0 < y) :
    vNat (nome (1/(14*y))) = vNat (nome y) := by
  let z : ℝ := 1/(14*y)
  have hz : 0 < z := by dsimp [z]; positivity
  have h14 : 14*z = 1/y := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h2 : 2*z = 1/(7*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have h7 : 7*z = 1/(2*y) := by dsimp [z]; field_simp [hy.ne'] <;> ring
  have hs :
      (etaNorm z*etaNorm (14*z)/(etaNorm (2*z)*etaNorm (7*z)))^2 =
      (etaNorm y*etaNorm (14*y)/(etaNorm (2*y)*etaNorm (7*y)))^2 := by
    simp only [div_pow, mul_pow]
    rw [h14, h2, h7, show z = 1/(14*y) by rfl,
      etaNorm_inverse_sq (y := 14*y) (by positivity),
      etaNorm_inverse_sq hy,
      etaNorm_inverse_sq (y := 7*y) (by positivity),
      etaNorm_inverse_sq (y := 2*y) (by positivity)]
    have hn2 := (etaNorm_pos (y := 2*y) (by positivity)).ne'
    have hn7 := (etaNorm_pos (y := 7*y) (by positivity)).ne'
    field_simp [hy.ne', hn2, hn7] <;> ring
  have hh : (etaNorm z*etaNorm (14*z)/(etaNorm (2*z)*etaNorm (7*z)))^4 =
      (etaNorm y*etaNorm (14*y)/(etaNorm (2*y)*etaNorm (7*y)))^4 := by
    calc
      _ = ((etaNorm z*etaNorm (14*z)/(etaNorm (2*z)*etaNorm (7*z)))^2)^2 := by ring
      _ = ((etaNorm y*etaNorm (14*y)/(etaNorm (2*y)*etaNorm (7*y)))^2)^2 :=
        congrArg (fun t : ℝ => t^2) hs
      _ = _ := by ring
  rw [etaRatio hz,etaRatio hy] at hh
  exact hh

theorem D_turning : D qStar = 0 := by
  let y₀ : ℝ := 1/Real.sqrt 14
  have hs : 0 < Real.sqrt (14 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (14 : ℝ))^2 = 14 := Real.sq_sqrt (by norm_num)
  have hy₀ : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₂ : 14*y₀^2 = 1 := by
    dsimp [y₀]
    field_simp [hs.ne'] <;> nlinarith only [hs2]
  have hfixed : 1/(14*y₀) = y₀ := by
    apply (div_eq_iff (by positivity : (14*y₀ : ℝ) ≠ 0)).2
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
  have hmap : HasDerivAt (fun y : ℝ => 1/(14*y)) (-1) y₀ := by
    have hlin : HasDerivAt (fun y : ℝ => 14*y) 14 y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul (14 : ℝ)
    have hh := (hasDerivAt_const y₀ (1 : ℝ)).div hlin
      (by positivity : (14*y₀ : ℝ) ≠ 0)
    convert hh using 1 <;> try rfl
    field_simp [hy₀.ne'] <;> nlinarith only [hy₂]
  have hw' : HasDerivAt W (-2*Real.pi*vNat qStar*D qStar) (1/(14*y₀)) := by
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


theorem disk_cast {x : ℝ} (hx : |x| < 1) :
    eulerDisk643 (x:ℂ)=(f x:ℂ) := by
  rw [← complex_f_eq hx]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

theorem square_derivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (deriv vNat x)^2=J x^2*P (vNat x) := by
  have ha : |x|<1 := by simpa [abs_of_pos hx] using hx1
  have hc : ‖(x:ℂ)‖<1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using ha
  have hc0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := Entry1581Modular.squared_nome (x:ℂ) hc hc0
  try dsimp only at h
  simp only [← Complex.ofReal_pow] at h
  rw [disk_cast ha,disk_cast (abs_pow_lt ha (by decide : 0<2)),
    disk_cast (abs_pow_lt ha (by decide : 0<7)),
    disk_cast (abs_pow_lt ha (by decide : 0<14))] at h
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
  rw [hreal 1 (by decide),hreal 14 (by decide),hreal 2 (by decide),hreal 7 (by decide)] at h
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

theorem P_pos {x : ℝ} (hx : 0<x) (hxq : x<qStar) : 0<P (vNat x) := by
  have hx1 := hxq.trans qStar_lt_one
  have h := square_derivative hx hx1
  have hd := deriv_pos_on_branch hx hxq
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J x)) hn
  linarith only [h,hm,pow_pos hd 2]

def c : ℝ := Real.sqrt (13+16*Real.sqrt 2)/7
def k : ℝ := (16*Real.sqrt 2-13)/(32*Real.sqrt 2)
def root : ℝ := (1-c)/(1+c)

lemma s2 : (Real.sqrt (2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
lemma s_pos : 0<Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
lemma s_lo : 1<Real.sqrt (2:ℝ) := by
  by_contra! h
  nlinarith only [s2,s_pos,h,mul_nonneg (sub_nonneg.mpr h) (show 0≤1+Real.sqrt 2 by positivity)]
lemma s_hi : Real.sqrt (2:ℝ)<2 := by
  by_contra! h
  nlinarith only [s2,h,mul_nonneg (sub_nonneg.mpr h) (show 0≤2+Real.sqrt 2 by positivity)]

lemma c_pos : 0<c := by unfold c; positivity
lemma c_sq : c^2=(13+16*Real.sqrt 2)/49 := by
  unfold c
  rw [div_pow,Real.sq_sqrt (by positivity)]
  norm_num
lemma c_lt : c<1 := by
  have h : c^2<1 := by rw [c_sq]; linarith only [s_hi]
  by_contra! hn
  nlinarith only [h,hn,mul_nonneg (sub_nonneg.mpr hn) (show 0≤c+1 by positivity)]
lemma k_pos : 0<k := by
  unfold k
  exact div_pos (by linarith only [s_lo]) (by positivity)
lemma k_lt : k<1 := by
  unfold k
  apply (div_lt_iff₀ (by positivity : 0<32*Real.sqrt (2:ℝ))).2
  linarith only [s_pos]
lemma root_pos : 0<root := div_pos (sub_pos.mpr c_lt) (add_pos zero_lt_one c_pos)
lemma root_lt : root<1 := by
  unfold root
  apply (div_lt_iff₀ (add_pos zero_lt_one c_pos)).2
  linarith only [c_pos]

lemma P_factor (v : ℝ) :
    4*c^2*P v=8*Real.sqrt 2*
      ((1-v)^2-c^2*(1+v)^2)*
      ((1-k)*(1-v)^2+k*c^2*(1+v)^2) := by
  let s := Real.sqrt (2:ℝ)
  have hs : s^2=2 := s2
  have hs0 : s ≠ 0 := s_pos.ne'
  have hc : c^2=(13+16*s)/49 := c_sq
  have hk : k=(16*s-13)/(32*s) := rfl
  have hku : k*c^2=7/(32*s) := by
    rw [hk,hc]
    field_simp [hs0]
    nlinarith only [hs]
  have hM : 1-k+k*c^2=(20+16*s)/(32*s) := by
    rw [hku,hk]
    field_simp [hs0] <;> ring
  have hL : (1-c^2)*(7+4*s)=2*(1+c^2) := by
    rw [hc]
    nlinarith only [hs]
  have hB : (1-k+k*c^2)*(7-4*s)=2*(1-k-k*c^2) := by
    rw [hM,hku,hk]
    field_simp [hs0]
    nlinarith only [hs]
  have hC : 8*s*(1-c^2)*(1-k+k*c^2)=4*c^2 := by
    calc
      _ = (1-c^2)*(5+4*s) := by
        rw [hM]
        field_simp [hs0] <;> ring
      _ = _ := by rw [hc]; nlinarith only [hs]
  have hL' : (1-v)^2-c^2*(1+v)^2=(1-c^2)*(1-(7+4*s)*v+v^2) := by
    linear_combination v*hL
  have hM' : (1-k)*(1-v)^2+k*c^2*(1+v)^2=
      (1-k+k*c^2)*(1-(7-4*s)*v+v^2) := by
    linear_combination v*hB
  have hP : P v=(1-(7+4*s)*v+v^2)*(1-(7-4*s)*v+v^2) := by
    unfold P
    linear_combination (16*v^2)*hs
  rw [hL',hM',hP]
  change 4*c^2*((1-(7+4*s)*v+v^2)*(1-(7-4*s)*v+v^2))=_
  linear_combination -((1-(7+4*s)*v+v^2)*(1-(7-4*s)*v+v^2))*hC

lemma P_root : P root=0 := by
  have hl : (1-root)^2-c^2*(1+root)^2=0 := by
    unfold root
    field_simp [(add_pos zero_lt_one c_pos).ne'] <;> ring
  have h := P_factor root
  rw [hl,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 c_pos.ne'))

lemma v_cont_Icc {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    ContinuousOn vNat (Icc 0 x) := by
  intro t ht
  apply (v_continuousAt ?_).continuousWithinAt
  rw [abs_of_nonneg ht.1]
  exact ht.2.trans_lt hx1

lemma v_strict_bound {x : ℝ} (hx : 0<x) (hxq : x<qStar) :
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

lemma v_bound {x : ℝ} (hx : 0≤x) (hxq : x≤qStar) :
    vNat x≤root := by
  by_contra! hh
  have hmem : root ∈ Icc (vNat 0) (vNat x) := by
    rw [v_zero]
    exact ⟨root_pos.le,hh.le⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx
    (v_cont_Icc hx (hxq.trans_lt qStar_lt_one)) hmem
  have ht0 : 0<t := by
    by_contra! h
    rw [le_antisymm h ht.1,v_zero] at he
    linarith only [he,root_pos]
  have htx : t<x := by
    by_contra! h
    have ht' := le_antisymm ht.2 h
    rw [ht'] at he
    linarith only [he,hh]
  have hlt := v_strict_bound ht0 (htx.trans_le hxq)
  linarith only [hlt,he]

def arg (x : ℝ) : ℝ := c*(1+vNat x)/(1-vNat x)
def angle (x : ℝ) : ℝ := Real.arccos (arg x)
def ell (x : ℝ) : ℝ := 1/Real.sqrt (1-k*Real.sin x^2)
def scale : ℝ := Real.sqrt (8*Real.sqrt 2)

lemma scale_pos : 0<scale := by unfold scale; positivity
lemma scale_sq : scale^2=8*Real.sqrt 2 := by
  unfold scale
  exact Real.sq_sqrt (by positivity)

lemma ell_rad_pos (x : ℝ) : 0<1-k*Real.sin x^2 := by
  have hs : Real.sin x^2≤1 := by nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
  have hm := mul_le_mul_of_nonneg_left hs k_pos.le
  linarith only [hm,k_lt]

lemma angle_zero : angle 0=Real.arccos c := by simp [angle,arg,v_zero]

lemma angle_cont {q : ℝ} (hq : 0<q) (hq1 : q<1) (hb : q≤qStar) :
    ContinuousOn angle (uIcc 0 q) := by
  rw [uIcc_of_le hq.le]
  have hv := v_cont_Icc hq.le hq1
  unfold angle arg
  apply ContinuousOn.arccos
  refine (continuousOn_const.mul (continuousOn_const.add hv)).div
    (continuousOn_const.sub hv) ?_
  intro t ht
  exact sub_ne_zero.mpr (ne_of_gt ((v_bound ht.1 (ht.2.trans hb)).trans_lt root_lt))

lemma arg_range {t : ℝ} (ht : 0<t) (htq : t<qStar) :
    0<arg t ∧ arg t<1 := by
  have hv := v_pos ht (htq.trans qStar_lt_one)
  have hvr := v_strict_bound ht htq
  have hd : 0<1-vNat t := sub_pos.mpr (hvr.trans root_lt)
  have h := (lt_div_iff₀ (add_pos zero_lt_one c_pos)).1 hvr
  unfold arg
  refine ⟨div_pos (mul_pos c_pos (add_pos zero_lt_one hv)) hd,?_⟩
  apply (div_lt_iff₀ hd).2
  nlinarith only [h]

lemma positive_square_eq {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a^2=b^2) :
    a=b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

lemma angle_deriv {t : ℝ} (ht : 0<t) (htq : t<qStar) :
    HasDerivAt angle (-scale*J t*Real.sqrt (1-k*Real.sin (angle t)^2)) t := by
  have ht1 := htq.trans qStar_lt_one
  have hv := (v_hasDerivAt ht ht1).differentiableAt.hasDerivAt
  have hden : 0<1-vNat t := sub_pos.mpr ((v_strict_bound ht htq).trans root_lt)
  obtain ⟨hw0,hw1⟩ := arg_range ht htq
  have hrad : 0<1-arg t^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hw1) (show 0<1+arg t by linarith)]
  have harg : HasDerivAt arg (2*c*deriv vNat t/(1-vNat t)^2) t := by
    have hh := ((hv.const_add 1).const_mul c).div ((hasDerivAt_const t (1:ℝ)).sub hv) hden.ne'
    convert hh using 1 <;> try rfl
    try simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    field_simp [hden.ne'] <;> ring
  have hsin : Real.sin (angle t)^2=1-arg t^2 := by
    unfold angle
    rw [Real.sin_arccos,Real.sq_sqrt hrad.le]
  have hpoly := P_factor (vNat t)
  have hpoly' : 4*c^2*P (vNat t)=8*Real.sqrt 2*(1-vNat t)^4*
      (1-arg t^2)*(1-k*Real.sin (angle t)^2) := by
    rw [hsin]
    calc
      _ = 8*Real.sqrt 2*((1-vNat t)^2-c^2*(1+vNat t)^2)*
          ((1-k)*(1-vNat t)^2+k*c^2*(1+vNat t)^2) := hpoly
      _ = _ := by unfold arg; field_simp [hden.ne'] <;> ring
  have hsq : (2*c*deriv vNat t)^2=
      (scale*J t*(1-vNat t)^2*Real.sqrt (1-arg t^2)*
        Real.sqrt (1-k*Real.sin (angle t)^2))^2 := by
    calc
      _ = J t^2*(4*c^2*P (vNat t)) := by rw [mul_pow,mul_pow,square_derivative ht ht1]; ring
      _ = _ := by rw [hpoly']; simp only [mul_pow,scale_sq,Real.sq_sqrt hrad.le,
        Real.sq_sqrt (ell_rad_pos _).le]; ring
  have hroot := positive_square_eq
    (mul_pos (mul_pos (by norm_num) c_pos) (deriv_pos_on_branch ht htq))
    (mul_pos (mul_pos (mul_pos (mul_pos scale_pos (J_pos ht ht1)) (pow_pos hden 2))
      (Real.sqrt_pos.2 hrad)) (Real.sqrt_pos.2 (ell_rad_pos _))) hsq
  have hh := (Real.hasDerivAt_arccos (by linarith : arg t ≠ -1) hw1.ne).comp t harg
  convert hh using 1 <;> try rfl
  rw [hroot]
  field_simp [hden.ne',(Real.sqrt_pos.2 hrad).ne'] <;> ring

theorem entry_proof (q : ℝ) : RNotes.PartI.Chapter15.entry_15_8_1 q := by
  intro hq
  rcases hq with ⟨⟨hq0,hq1⟩,hb⟩
  change q≤qStar at hb
  have hcont := angle_cont hq0 hq1 hb
  let dθ := fun t => -scale*J t*Real.sqrt (1-k*Real.sin (angle t)^2)
  have hder : ∀ t ∈ Ioo (min 0 q) (max 0 q), HasDerivAt angle (dθ t) t := by
    rw [min_eq_left hq0.le,max_eq_right hq0.le]
    intro t ht
    exact angle_deriv ht.1 (ht.2.trans_le hb)
  have hnonpos : ∀ t ∈ Ioo (min 0 q) (max 0 q), dθ t≤0 := by
    rw [min_eq_left hq0.le,max_eq_right hq0.le]
    intro t ht
    dsimp [dθ]
    have hj := J_pos ht.1 (ht.2.trans hq1)
    have hs := Real.sqrt_nonneg (1-k*Real.sin (angle t)^2)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr scale_pos.le) hj.le) hs
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (f := angle) (f' := dθ) (g := ell) hcont hder hnonpos
  have hpoint : (∫ t in 0..q, (ell ∘ angle) t*dθ t)=
      ∫ t in 0..q, -scale*J t := by
    apply intervalIntegral.integral_congr_Ioo_of_le hq0.le
    intro t ht
    dsimp [ell,dθ,Function.comp_def]
    field_simp [(Real.sqrt_pos.2 (ell_rad_pos (angle t))).ne'] <;> ring
  rw [hpoint,intervalIntegral.integral_const_mul,angle_zero] at hsub
  have hrev : (∫ x in Real.arccos c..angle q, ell x)=
      -(∫ x in angle q..Real.arccos c, ell x) := by
    rw [intervalIntegral.integral_symm]
  rw [hrev] at hsub
  have hfinal : (∫ t in 0..q, J t)=
      (1/scale)*∫ x in angle q..Real.arccos c, ell x := by
    apply mul_left_cancel₀ scale_pos.ne'
    field_simp [scale_pos.ne'] <;> linarith only [hsub]
  change (∫ t in 0..q, J t)=(1/scale)*
    RNotes.PartI.Chapter15.E k (Real.arccos (c*(1+v14 q)/(1-v14 q))) (Real.arccos c)
  rw [← vNat_eq q]
  exact hfinal


/-- Entry 15.8.1: `entry_15_8_1` holds for all parameters. -/
theorem entry_15_8_1 (q : ℝ) : RNotes.PartI.Chapter15.entry_15_8_1 q := by
  exact entry_proof q

/-- Positive radical form of the derivative on the increasing branch. -/
theorem v_hasDerivAt_radical {x : ℝ} (hx : 0 < x) (hxq : x < qStar) :
    HasDerivAt vNat (J x * Real.sqrt (P (vNat x))) x := by
  have hx1 := hxq.trans qStar_lt_one
  have hs : (deriv vNat x)^2 =
      (J x * Real.sqrt (P (vNat x)))^2 := by
    rw [square_derivative hx hx1, mul_pow, Real.sq_sqrt (P_pos hx hxq).le]
  have he := positive_square_eq (deriv_pos_on_branch hx hxq)
    (mul_pos (J_pos hx hx1) (Real.sqrt_pos.2 (P_pos hx hxq))) hs
  rw [← he]
  exact (v_hasDerivAt hx hx1).differentiableAt.hasDerivAt

end
end RNotes.PartI.Chapter15.Entry_15_8_1


