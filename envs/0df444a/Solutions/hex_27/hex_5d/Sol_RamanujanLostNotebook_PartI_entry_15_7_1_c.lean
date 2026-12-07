-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_7_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:09:44.741619+00:00
-- url     : https://prove2.me/submissions/cb242f3e-f869-48b0-ad3c-32dfe77f7c4b

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_87.hex_ef.Def_RamanujanLostNotebook_PartI_ch15_ch15V15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_7_1_c`

Title: Order-fifteen incomplete elliptic integral c.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.7.1, p. 352, eq. (15.7.13).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

namespace E1571c
open RNotes RNotes.PartI.Chapter15
open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

-- The auxiliary parameter rrV and its positive derivative are reproduced
-- from the pinned Chapter15/Entry_15_7_2.lean (its helpers are private).
private theorem disk {q : ℝ} (hq : domain q) : ‖(q : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1] using hq.2

private theorem domPow {q : ℝ} (hq : domain q) : domain (q^5) :=
  ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

private theorem f_cast {q : ℝ} (hq : domain q) :
    (f q : ℂ) = qPochhammerInfinity (q:ℂ) (q:ℂ) := by
  have he := qPochR_cast q q (by simpa [abs_of_pos hq.1] using hq.2)
  change (RNotes.PartI.Chapter02.qPochR q q : ℂ) =
    qPochhammerInfinity (q:ℂ) (q:ℂ) at he
  unfold f
  rw [← he]
  simp

private theorem f_pos {q : ℝ} (hq : domain q) : 0 < f q := by
  have ha : |q| < 1 := by simpa [abs_of_pos hq.1] using hq.2
  have he := congrArg Complex.re (qPochR_cast q q ha)
  have he' : RNotes.PartI.Chapter02.qPochR q q = f q := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos q q ha ha

private theorem U_eq (z : ℂ) : U z = rrUnitC z := by
  simp [U, residueProduct, rrUnitC]

private theorem U_cast {q : ℝ} (hq : domain q) :
    (rrUnitR q : ℂ) = U (q:ℂ) := by
  rw [U_eq]
  exact rrUnitR_cast q (by simpa [abs_of_pos hq.1] using hq.2)

private theorem u_as (q : ℝ) : u q = q^((1:ℝ)/5) * (U (q:ℂ)).re := by
  simp only [u, U, residueProduct, pow_one] <;> rfl

private theorem u_pos {q : ℝ} (hq : domain q) : 0 < u q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hq.1 _)
    (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2))

private theorem root_dom {q : ℝ} (hq : domain q) : domain (q^((1:ℝ)/5)) :=
  ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 (by norm_num)⟩

private theorem root_pow {q : ℝ} (hq : domain q) :
    (q^((1:ℝ)/5))^5 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.1.le]
  norm_num

private theorem mu_pos {q : ℝ} (hq : domain q) : 0 < mu q := by
  unfold mu
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hq.1 _) (f_pos (domPow hq)))
    (f_pos (root_dom hq))

-- The first-power reciprocal relation, not the fifth-power relation.
private theorem mu_eq {q : ℝ} (hq : domain q) :
    (mu q)⁻¹ = (u q)⁻¹ - 1 - u q := by
  let r : ℝ := q^((1:ℝ)/5)
  have hr : domain r := root_dom hq
  have hr5 : r^5 = q := root_pow hq
  have hr25 : r^25 = q^5 := by
    rw [show (25:ℕ) = 5*5 by decide, pow_mul, hr5]
  have hc := reciprocal_identity (r:ℂ) (disk hr)
  change qPochhammerInfinity (r:ℂ) (r:ℂ) =
    qPochhammerInfinity ((r:ℂ)^25) ((r:ℂ)^25) *
      (1/U ((r:ℂ)^5) - (r:ℂ) - (r:ℂ)^2*U ((r:ℂ)^5)) at hc
  rw [← Complex.ofReal_pow, hr25, ← Complex.ofReal_pow, hr5,
    ← f_cast hr, ← f_cast (domPow hq), ← U_cast hq] at hc
  have he : f r = f (q^5) * (1/rrUnitR q-r-r^2*rrUnitR q) := by
    exact_mod_cast hc
  have hu : u q = r*rrUnitR q := by
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
  have hr0 := hr.1.ne'
  have hf0 := (f_pos hr).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hU0 := (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2)).ne'
  calc
    (mu q)⁻¹ = f r/(r*f (q^5)) := by
      change (r*f (q^5)/f r)⁻¹ = _
      field_simp [hr0,hf0,hf5] <;> ring
    _ = (u q)⁻¹-1-u q := by
      rw [he, hu]
      field_simp [hr0,hf5,hU0] <;> ring

private theorem gap_eq {q : ℝ} (hq : domain q) :
    1-u q-(u q)^2 = u q/mu q := by
  have h := mu_eq hq
  have h' : u q * ((u q)⁻¹ - 1 - u q) = 1-u q-(u q)^2 := by
    field_simp [(u_pos hq).ne'] <;> ring
  rw [← h, ← div_eq_mul_inv] at h'
  exact h'.symm

private theorem gap_pos {q : ℝ} (hq : domain q) :
    0 < 1-u q-(u q)^2 := by
  rw [gap_eq hq]
  exact div_pos (u_pos hq) (mu_pos hq)

private def K (q : ℝ) : ℝ := f q^5/(q*f (q^5))
private def dU (q : ℝ) : ℝ := u q*K q/5
private theorem U_real_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun t : ℝ => (U (t:ℂ)).re)
      ((rrUnitR q)*(f q^5/f (q^5)-1)/(5*q)) q := by
  let C := RNotes.PartI.Chapter03.C
  have hC (z : ℂ) (hz : ‖z‖ < 1) : C z = 1/U z := by
    change 1/RNotes.PartI.Chapter03.F z = _
    rw [F_eq_rrUnitC z hz, ← U_eq z]
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have hU := U_ne_zero (q:ℂ) (disk hq)
  obtain ⟨c,hd,he⟩ := RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (q:ℂ) (disk hq)
  change HasDerivAt C c (q:ℂ) at hd
  change 5*(q:ℂ)*c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
    qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ) at he
  have hc0 : C (q:ℂ) ≠ 0 := by rw [hC _ (disk hq)]; exact div_ne_zero one_ne_zero hU
  have hnear : ∀ᶠ z : ℂ in 𝓝 (q:ℂ), ‖z‖ < 1 :=
    (continuousAt_id.norm.tendsto.eventually (isOpen_Iio.mem_nhds (disk hq)))
  have heq : U =ᶠ[𝓝 (q:ℂ)] (fun z => (C z)⁻¹) := by
    filter_upwards [hnear] with z hz
    rw [hC z hz]
    simp
  have hder : HasDerivAt U (-c/(C (q:ℂ))^2) (q:ℂ) := by
    exact (hd.inv hc0).congr_of_eventuallyEq heq
  have hc : c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
        qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ)/(5*(q:ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hqC)).2
    linear_combination he
  have hval : -c/(C (q:ℂ))^2 =
      ((rrUnitR q*(f q^5/f (q^5)-1)/(5*q) : ℝ):ℂ) := by
    rw [hc, hC _ (disk hq), ← Complex.ofReal_pow, ← f_cast hq,
      ← f_cast (domPow hq), ← U_cast hq]
    push_cast
    have hU' : (rrUnitR q:ℂ) ≠ 0 := by rwa [U_cast hq]
    field_simp [hqC, hU', show (f (q^5):ℂ) ≠ 0 by exact_mod_cast (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hder
  simpa only [Complex.ofReal_re] using hder.real_of_complex

private theorem u_deriv {q : ℝ} (hq : domain q) : HasDerivAt u (dU q) q := by
  have hr : HasDerivAt (fun t : ℝ => t^((1:ℝ)/5))
      ((1/5)*q^((1:ℝ)/5-1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.1.ne')
  have hd := hr.mul (U_real_deriv hq)
  have hf : u = ((fun t : ℝ => t^((1:ℝ)/5)) *
      (fun t : ℝ => (U (t:ℂ)).re)) := by
    funext t
    exact u_as t
  rw [← hf] at hd
  have hval : (1/5)*q^((1:ℝ)/5-1)*(U (q:ℂ)).re +
      q^((1:ℝ)/5)*(rrUnitR q*(f q^5/f (q^5)-1)/(5*q)) = dU q := by
    rw [Real.rpow_sub hq.1, Real.rpow_one, ← U_cast hq, Complex.ofReal_re]
    unfold dU K
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
    field_simp [hq.1.ne', (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hd
  exact hd


-- All the polynomial identities below have exact ring certificates.
private def pH (t : ℝ) : ℝ := 1+t^2
private def pG (t : ℝ) : ℝ := 1-4*t-t^2
private def pJ (t : ℝ) : ℝ := 1+t-t^2
private def pN (t : ℝ) : ℝ := 1-3*t-16*t^2+3*t^3+t^4
private def pD (t : ℝ) : ℝ := t^2+3*t-1
private def pA (t s : ℝ) : ℝ :=
  (s+pD t)-t^4*(s-pD t)-22*t^3
private def pB (t s : ℝ) : ℝ :=
  (s-pD t)^2-t^2*(s+pD t)^2-44*t^3
private def pL (t s : ℝ) : ℝ := 2*s-pH t
private def pR (t s : ℝ) : ℝ := s+2*pH t
private def pF (t v : ℝ) : ℝ := 9*t*pG t*v^2+pN t*v-t*pJ t
private def pFt (t v : ℝ) : ℝ :=
  9*(1-8*t-3*t^2)*v^2+(-3-32*t+9*t^2+4*t^3)*v-(1+2*t-3*t^2)
private def pQ (v : ℝ) : ℝ := 1+10*v+47*v^2+90*v^3+81*v^4

private theorem sq_unique_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by
  have hh : (a-b)*(a+b)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (add_pos ha hb).ne')

private theorem core_algebra (t s v p r : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hv : 0 < v)
    (hp : 0 < p) (hr : 0 < r) (hg : 0 < pG t)
    (hc : s^2=(pD t)^2+4*t^2)
    (hpr : p*pR t s=r*pL t s)
    (hpA : 2*t*p^2*v=pA t s)
    (hrB : 4*t*r^2=9*v*pB t s) :
    p=pL t s ∧ r=pR t s ∧ pF t v=0 ∧
      18*t*pG t*v+pN t=pH t*s := by
  have hb : 0 < pR t s := by
    unfold pR pH
    positivity
  have ha : 0 < pL t s := by
    by_contra! hn
    have h1 := mul_pos hp hb
    have h2 := mul_nonpos_of_nonneg_of_nonpos hr.le hn
    linarith only [h1,h2,hpr]
  have hprod : 9*pA t s*pB t s =
      8*t^2*(pL t s)^2*(pR t s)^2 := by
    simp only [pA,pB,pL,pR,pH,pD] at hc ⊢
    linear_combination
      (-32*t^2*s^2+(9*t^6-105*t^4-105*t^2+9)*s+
        9*t^8+27*t^7-22*t^6+87*t^5-422*t^4-87*t^3-22*t^2-27*t+9)*hc
  have hrB' : 4*t*r^2/v=9*pB t s := by
    apply (div_eq_iff hv.ne').2
    linear_combination hrB
  have hsq : (p*r)^2=(pL t s*pR t s)^2 := by
    apply mul_left_cancel₀ (show (8*t^2 : ℝ) ≠ 0 by positivity)
    calc
      _ = (2*t*p^2*v)*(4*t*r^2/v) := by field_simp [hv.ne'] <;> ring
      _ = pA t s*(9*pB t s) := by rw [hpA,hrB']
      _ = _ := by linear_combination hprod
  have hmul := sq_unique_pos (mul_pos hp hr) (mul_pos ha hb) hsq
  have hp2 : p^2=(pL t s)^2 := by
    apply mul_right_cancel₀ hb.ne'
    calc
      _ = p*(r*pL t s) := by linear_combination p*hpr
      _ = _ := by linear_combination (pL t s)*hmul
  have hpa := sq_unique_pos hp ha hp2
  have hrb : r=pR t s := by
    apply mul_right_cancel₀ ha.ne'
    rw [hpa] at hpr
    linear_combination -hpr
  have hlin0 : 9*pG t*pA t s =
      (pH t*s-pN t)*(pL t s)^2 := by
    simp only [pG,pA,pH,pN,pL,pD] at hc ⊢
    linear_combination
      (-4*t^2*s-4*s+8*t^4+12*t^3-56*t^2-12*t+8)*hc
  have hpA' : 2*t*(pL t s)^2*v=pA t s := by rwa [hpa] at hpA
  have hlin : 18*t*pG t*v=pH t*s-pN t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
    linear_combination hlin0+9*pG t*hpA'
  have hnorm : (pH t*s)^2-(pN t)^2=36*t^2*pG t*pJ t := by
    simp only [pH,pN,pG,pJ,pD] at hc ⊢
    linear_combination (t^4+2*t^2+1)*hc
  have hsq' : (18*t*pG t*v+pN t)^2=(pH t*s)^2 := by
    rw [hlin]
    ring
  have hf : pF t v=0 := by
    apply mul_left_cancel₀ (show (36*t*pG t : ℝ) ≠ 0 by positivity)
    unfold pF
    linear_combination hsq'+hnorm
  exact ⟨hpa,hrb,hf,by linarith only [hlin]⟩

private theorem pQ_pos {v : ℝ} (hv : 0 ≤ v) : 0 < pQ v := by
  unfold pQ
  positivity

private theorem pFt_sq (t v : ℝ) (hf : pF t v=0) :
    (pFt t v)^2=(pH t)^2*pQ v := by
  simp only [pF,pFt,pG,pN,pJ,pH,pQ] at hf ⊢
  linear_combination
    (-72*(t+2)*v^2+(16*t^2+24*t-56)*v+8*t-4)*hf

private theorem pFt_neg {t v : ℝ} (ht : 0 < t) (ht1 : t < 1/4)
    (hv : 0 < v) (hf : pF t v=0) : pFt t v < 0 := by
  have ht2 : t^2 < 1 := by
    nlinarith only [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+t by linarith)]
  have hm : 0 < 16-6*t-3*t^2 := by linarith only [ht1,ht2]
  have h1 : 0 < 9*t^2*(4+2*t)*v^2 := by positivity
  have h2 : 0 < (1+t^2*(16-6*t-3*t^2))*v := by positivity
  have h3 : 0 < t^2*(1-2*t) := mul_pos (pow_pos ht _) (by linarith)
  have he : t*pFt t v =
      -(9*t^2*(4+2*t)*v^2)-(1+t^2*(16-6*t-3*t^2))*v-t^2*(1-2*t) := by
    simp only [pF,pFt,pG,pN,pJ] at hf ⊢
    linear_combination hf
  have hh : t*pFt t v < 0 := by linarith only [he,h1,h2,h3]
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg ht.le hn)) hh

private theorem rootFt {t v : ℝ} (ht : 0 < t) (ht1 : t < 1/4)
    (hv : 0 < v) (hf : pF t v=0) :
    -pFt t v/pH t=Real.sqrt (pQ v) := by
  have hh : 0 < pH t := by unfold pH; positivity
  apply sq_unique_pos (div_pos (neg_pos.mpr (pFt_neg ht ht1 hv hf)) hh)
    (Real.sqrt_pos.2 (pQ_pos hv.le))
  rw [div_pow,Real.sq_sqrt (pQ_pos hv.le).le]
  apply (div_eq_iff (pow_ne_zero 2 hh.ne')).2
  linear_combination pFt_sq t v hf

-- RR variables and the actual Euler products in the chapter statement.
private theorem dom_pow {q : ℝ} (hq : domain q) (n : ℕ) (hn : n ≠ 0) :
    domain (q^n) := ⟨pow_pos hq.1 _,pow_lt_one₀ hq.1.le hq.2 hn⟩

private theorem u_eq_R {q : ℝ} (hq : domain q) :
    u q=RNotes.PartI.Chapter02.R q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re,
    RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit q hq.1 hq.2]

private theorem quintic {q : ℝ} (hq : domain q) :
    1/(u q)^5-(u q)^5-11=f q^6/(q*f (q^5)^6) := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q hq.1 hq.2
  have he (x : ℝ) (hx : domain x) :=
    congrArg Complex.re
      (RNotes.PartI.Chapter02.T1RRAnalytic.E_cast x hx.1 hx.2)
  have h1 := he q hq
  have h5 := he (q^5) (domPow hq)
  simp only [Complex.ofReal_re] at h1 h5
  change _ = f q at h1
  change _ = f (q^5) at h5
  rw [h1,h5, ← u_eq_R hq] at h
  exact h

private def rrT (q : ℝ) : ℝ := u q^2*u (q^3)
private def rrX (q : ℝ) : ℝ := u q^3/u (q^3)
private def rrY (q : ℝ) : ℝ := u q*u (q^3)^3
private def rrS (q : ℝ) : ℝ := rrX q+rrY q
private def rrW (q : ℝ) : ℝ := f q*f (q^3)*f (q^5)*f (q^15)
private def rrV (q : ℝ) : ℝ := q*(f (q^3)*f (q^15)/(f q*f (q^5)))^2
private def rrM (q : ℝ) : ℝ := f (q^3)^5/(q*f (q^15))

private theorem rrT_pos {q : ℝ} (hq : domain q) : 0 < rrT q := by
  unfold rrT
  have := u_pos hq
  have := u_pos (dom_pow hq 3 (by decide))
  positivity

private theorem rrS_pos {q : ℝ} (hq : domain q) : 0 < rrS q := by
  unfold rrS rrX rrY
  have := u_pos hq
  have := u_pos (dom_pow hq 3 (by decide))
  positivity

private theorem rrW_pos {q : ℝ} (hq : domain q) : 0 < rrW q := by
  unfold rrW
  have := f_pos hq
  have := f_pos (dom_pow hq 3 (by decide))
  have := f_pos (domPow hq)
  have := f_pos (dom_pow hq 15 (by decide))
  positivity

private theorem rrV_pos {q : ℝ} (hq : domain q) : 0 < rrV q := by
  unfold rrV
  have := hq.1
  have := f_pos hq
  have := f_pos (dom_pow hq 3 (by decide))
  have := f_pos (domPow hq)
  have := f_pos (dom_pow hq 15 (by decide))
  positivity

private theorem K_pos' {q : ℝ} (hq : domain q) : 0 < K q := by
  unfold K
  exact div_pos (pow_pos (f_pos hq) _) (mul_pos hq.1 (f_pos (domPow hq)))

private theorem M_pos' {q : ℝ} (hq : domain q) : 0 < rrM q := by
  unfold rrM
  exact div_pos (pow_pos (f_pos (dom_pow hq 3 (by decide))) _)
    (mul_pos hq.1 (f_pos (dom_pow hq 15 (by decide))))

private theorem rrT_bound {q : ℝ} (hq : domain q) :
    rrT q < 1/4 ∧ 0 < pG (rrT q) := by
  let g : ℝ := (Real.sqrt 5-1)/2
  have hg0 : 0 < g := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 5)
    rw [Real.sqrt_one] at h
    dsimp [g]
    linarith
  have hge : g^2+g=1 := by
    dsimp [g]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hlt (x : ℝ) (hx : domain x) : u x < g := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hg0.le hn 2
    linarith only [gap_pos hx,hge,hn,hp]
  have hq3 := dom_pow hq 3 (by decide)
  have h1 : (u q)^2 < g^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (hlt q hq))
      (add_pos hg0 (u_pos hq))]
  have ht : rrT q < g^3 := by
    unfold rrT
    calc
      _ < g^2*u (q^3) := mul_lt_mul_of_pos_right h1 (u_pos hq3)
      _ < g^2*g := mul_lt_mul_of_pos_left (hlt _ hq3) (pow_pos hg0 _)
      _ = _ := by ring
  have hg3 : g^3=2*g-1 := by linear_combination (g-1)*hge
  have hG : 1-4*g^3-(g^3)^2=0 := by
    rw [hg3]
    linear_combination -4*hge
  have hg4 : g^3 ≤ 1/4 := by nlinarith only [hG,sq_nonneg (g^3)]
  have hdiff := mul_pos (sub_pos.mpr ht) (add_pos (pow_pos hg0 3) (rrT_pos hq))
  constructor
  · exact ht.trans_le hg4
  · unfold pG
    nlinarith only [hG,hdiff,ht]

private theorem cubic_curve {q : ℝ} (hq : domain q) :
    rrY q-rrX q=pD (rrT q) := by
  have hq3 := dom_pow hq 3 (by decide)
  have h := RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q hq.1 hq.2
  rw [← u_eq_R hq,← u_eq_R hq3] at h
  unfold rrY rrX pD rrT
  field_simp [(u_pos hq3).ne'] <;> linear_combination h

private theorem cubic_square {q : ℝ} (hq : domain q) :
    (rrS q)^2=(pD (rrT q))^2+4*(rrT q)^2 := by
  have hm : rrX q*rrY q=(rrT q)^2 := by
    unfold rrX rrY rrT
    field_simp [(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring
  unfold rrS
  calc
    _ = (rrY q-rrX q)^2+4*(rrX q*rrY q) := by ring
    _ = _ := by rw [cubic_curve hq,hm]

private theorem u3_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun x : ℝ => u (x^3)) (3*u (q^3)*rrM q/5) q := by
  have hp : HasDerivAt (fun x : ℝ => x^3) (3*q^2) q := by
    simpa using! (hasDerivAt_id q).pow 3
  have hu : HasDerivAt u (dU (q^3)) (q^3) :=
    u_deriv (dom_pow hq 3 (by decide))
  have hd := hu.comp_of_eq q hp rfl
  change HasDerivAt (fun x : ℝ => u (x^3)) _ q at hd
  refine hd.congr_deriv ?_
  unfold dU K rrM
  rw [show (q^3)^5=q^15 by ring]
  field_simp [hq.1.ne',(f_pos (dom_pow hq 15 (by decide))).ne'] <;> ring

private theorem T_deriv0 {q : ℝ} (hq : domain q) :
    HasDerivAt rrT (rrT q*(2*K q+3*rrM q)/5) q := by
  have hd := ((u_deriv hq).pow 2).mul (u3_deriv hq)
  change HasDerivAt rrT _ q at hd
  refine hd.congr_deriv ?_
  simp [rrT,dU] <;> ring

private theorem X_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrX (rrX q*(3*K q-3*rrM q)/5) q := by
  have hn := (u_pos (dom_pow hq 3 (by decide))).ne'
  have hd := ((u_deriv hq).pow 3).div (u3_deriv hq) hn
  change HasDerivAt rrX _ q at hd
  refine hd.congr_deriv ?_
  simp [rrX,dU] <;> field_simp [hn] <;> ring

private theorem Y_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrY (rrY q*(K q+9*rrM q)/5) q := by
  have hd := (u_deriv hq).mul ((u3_deriv hq).pow 3)
  change HasDerivAt rrY _ q at hd
  refine hd.congr_deriv ?_
  simp [rrY,dU] <;> ring

private theorem diff_curve {q : ℝ} (hq : domain q) :
    K q*pR (rrT q) (rrS q)=3*rrM q*pL (rrT q) (rrS q) := by
  have hT := T_deriv0 hq
  have hd := (Y_deriv hq).sub (X_deriv hq)
  have hg : HasDerivAt (fun x => pD (rrT x))
      ((2*rrT q+3)*(rrT q*(2*K q+3*rrM q)/5)) q := by
    have hd' := (((hT.pow 2).add (hT.const_mul 3)).sub_const 1)
    change HasDerivAt (fun x => pD (rrT x)) _ q at hd'
    refine hd'.congr_deriv ?_
    norm_num <;> ring
  have he : (fun x => pD (rrT x)) =ᶠ[𝓝 q] (fun x => rrY x-rrX x) := by
    filter_upwards [show ∀ᶠ x in 𝓝 q, domain x from isOpen_Ioo.mem_nhds hq] with x hx
    exact (cubic_curve hx).symm
  have h := (hd.congr_of_eventuallyEq he).unique hg
  have hc := cubic_curve hq
  simp only [pR,pL,pH,rrS,pD] at hc ⊢
  linear_combination -5*h+(2*K q+3*rrM q)*hc

private theorem A_eval {q : ℝ} (hq : domain q) :
    pA (rrT q) (rrS q)=2*(rrT q)^3*(f q^6/(q*f (q^5)^6)) := by
  have hc := cubic_curve hq
  have hx : rrS q-pD (rrT q)=2*rrX q := by unfold rrS; linarith only [hc]
  have hy : rrS q+pD (rrT q)=2*rrY q := by unfold rrS; linarith only [hc]
  rw [← quintic hq]
  unfold pA
  rw [hx,hy]
  unfold rrT rrX rrY
  field_simp [(u_pos hq).ne',(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring

private theorem B_eval {q : ℝ} (hq : domain q) :
    pB (rrT q) (rrS q)=4*(rrT q)^3*(f (q^3)^6/(q^3*f (q^15)^6)) := by
  have hc := cubic_curve hq
  have hx : rrS q-pD (rrT q)=2*rrX q := by unfold rrS; linarith only [hc]
  have hy : rrS q+pD (rrT q)=2*rrY q := by unfold rrS; linarith only [hc]
  have h := quintic (dom_pow hq 3 (by decide))
  rw [show (q^3)^5=q^15 by ring] at h
  rw [← h]
  unfold pB
  rw [hx,hy]
  unfold rrT rrX rrY
  field_simp [(u_pos hq).ne',(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring

private theorem rr_data {q : ℝ} (hq : domain q) :
    HasDerivAt rrT (rrW q*rrS q) q ∧ pF (rrT q) (rrV q)=0 ∧
    18*rrT q*pG (rrT q)*rrV q+pN (rrT q)=pH (rrT q)*rrS q := by
  let t := rrT q
  let s := rrS q
  let v := rrV q
  let p := t*K q/rrW q
  let r := 3*t*rrM q/rrW q
  have ht : 0 < t := rrT_pos hq
  have hs : 0 < s := rrS_pos hq
  have hv : 0 < v := rrV_pos hq
  have hw := rrW_pos hq
  have hp : 0 < p := div_pos (mul_pos ht (K_pos' hq)) hw
  have hr : 0 < r := div_pos (mul_pos (mul_pos (by norm_num) ht) (M_pos' hq)) hw
  have h1 : p*pR t s=r*pL t s := by
    have he := diff_curve hq
    change K q*pR t s=3*rrM q*pL t s at he
    dsimp only [p,r]
    calc
      _ = (t/rrW q)*(K q*pR t s) := by ring
      _ = (t/rrW q)*(3*rrM q*pL t s) := by rw [he]
      _ = _ := by ring
  have hf0 := (f_pos hq).ne'
  have hf3 := (f_pos (dom_pow hq 3 (by decide))).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hf15 := (f_pos (dom_pow hq 15 (by decide))).ne'
  have hpA : 2*t*p^2*v=pA t s := by
    have he := A_eval hq
    change pA t s=2*t^3*(f q^6/(q*f (q^5)^6)) at he
    rw [he]
    dsimp only [p,v,rrV,K,rrW]
    field_simp [hq.1.ne',hf0,hf3,hf5,hf15] <;> ring
  have hrB : 4*t*r^2=9*v*pB t s := by
    have he := B_eval hq
    change pB t s=4*t^3*(f (q^3)^6/(q^3*f (q^15)^6)) at he
    rw [he]
    dsimp only [r,v,rrV,rrM,rrW]
    field_simp [hq.1.ne',hf0,hf3,hf5,hf15] <;> ring
  obtain ⟨hpa,hrb,hf,hl⟩ := core_algebra t s v p r ht hs hv hp hr
    (rrT_bound hq).2 (cubic_square hq) h1 hpA hrB
  have hpk : t*K q=pL t s*rrW q := (div_eq_iff hw.ne').mp hpa
  have hrm : 3*t*rrM q=pR t s*rrW q := (div_eq_iff hw.ne').mp hrb
  have hval : t*(2*K q+3*rrM q)/5=rrW q*s := by
    simp only [pL,pR] at hpk hrm
    linear_combination (2/5:ℝ)*hpk+(1/5:ℝ)*hrm
  have hd := T_deriv0 hq
  change HasDerivAt rrT (t*(2*K q+3*rrM q)/5) q at hd
  rw [hval] at hd
  exact ⟨hd,hf,hl⟩

-- Euler differentiability on the closed left endpoint as well.
private theorem f_diff {q : ℝ} (hq : |q| < 1) : DifferentiableAt ℝ f q := by
  have hd := hasDerivAt_movingProduct 1 1 (by decide) (by decide)
    (q := (q:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs] using hq)
  have hh : HasDerivAt f
      (-movingProduct 1 1 (q:ℂ)*movingLambertSum 1 1 (q:ℂ)).re q := by
    simpa only [movingProduct,pow_one,f] using! hd.real_of_complex
  exact hh.differentiableAt

private theorem f_zero : f 0=1 := by
  have h := congrArg Complex.re (movingProduct_zero 1 1 (by decide))
  simpa only [movingProduct,pow_one,Complex.ofReal_zero,Complex.one_re,f] using h

private theorem f_nonnegDomain_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < f q := by
  rcases eq_or_lt_of_le h0 with h|h
  · rw [← h,f_zero]; norm_num
  · exact f_pos ⟨h,h1⟩

private theorem f_pow_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : DifferentiableAt ℝ (fun x : ℝ => f (x^n)) q := by
  have hd : |q^n| < 1 := by rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_lt_one₀ h0 h1 hn
  exact (f_diff hd).comp q (differentiableAt_id.pow n)

private theorem V_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : DifferentiableAt ℝ rrV q := by
  have h1' := f_diff (q := q) (by simpa [abs_of_nonneg h0] using h1)
  have h3 := f_pow_diff h0 h1 3 (by decide)
  have h5 := f_pow_diff h0 h1 5 (by decide)
  have h15 := f_pow_diff h0 h1 15 (by decide)
  have hn := mul_ne_zero (f_nonnegDomain_pos h0 h1).ne'
    (f_nonnegDomain_pos (pow_nonneg h0 5) (pow_lt_one₀ h0 h1 (by decide))).ne'
  exact differentiableAt_id.mul (((h3.mul h15).div (h1'.mul h5) hn).pow 2)

private theorem W_cont {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : ContinuousAt rrW q := by
  have h1' := (f_diff (q := q) (by simpa [abs_of_nonneg h0] using h1)).continuousAt
  have h3 := (f_pow_diff h0 h1 3 (by decide)).continuousAt
  have h5 := (f_pow_diff h0 h1 5 (by decide)).continuousAt
  have h15 := (f_pow_diff h0 h1 15 (by decide)).continuousAt
  exact ((h1'.mul h3).mul h5).mul h15

private theorem G_deriv (t : ℝ) : HasDerivAt pG (-4-2*t) t := by
  have hi := hasDerivAt_id t
  have hd := (((hasDerivAt_const t (1:ℝ)).sub (hi.const_mul 4)).sub (hi.pow 2))
  change HasDerivAt pG _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem J_deriv (t : ℝ) : HasDerivAt pJ (1-2*t) t := by
  have hi := hasDerivAt_id t
  have hd := (((hasDerivAt_const t (1:ℝ)).add hi).sub (hi.pow 2))
  change HasDerivAt pJ _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem N_deriv (t : ℝ) :
    HasDerivAt pN (-3-32*t+9*t^2+4*t^3) t := by
  have hi := hasDerivAt_id t
  have hd := (((((hasDerivAt_const t (1:ℝ)).sub (hi.const_mul 3)).sub
      ((hi.pow 2).const_mul 16)).add ((hi.pow 3).const_mul 3)).add (hi.pow 4))
  change HasDerivAt pN _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem F_deriv {q : ℝ} {T V : ℝ → ℝ} {a b : ℝ}
    (ht : HasDerivAt T a q) (hv : HasDerivAt V b q) :
    HasDerivAt (fun x => pF (T x) (V x))
      (pFt (T q) (V q)*a+(18*T q*pG (T q)*V q+pN (T q))*b) q := by
  have hg := (G_deriv (T q)).comp q ht
  have hn := (N_deriv (T q)).comp q ht
  have hj := (J_deriv (T q)).comp q ht
  have hd := ((((ht.mul hg).mul (hv.pow 2)).const_mul 9).add (hn.mul hv)).sub (ht.mul hj)
  have hfun :
      ((fun y : ℝ => 9 * (T * (pG ∘ T) * V ^ 2) y) +
        (pN ∘ T) * V - T * (pJ ∘ T)) =
        (fun x => pF (T x) (V x)) := by
    funext x
    change 9 * (T x * pG (T x) * V x ^ 2) +
      pN (T x) * V x - T x * pJ (T x) = pF (T x) (V x)
    unfold pF
    ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  simp [pF,pFt,pG,pJ,Function.comp_def] <;> ring

private theorem V_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrV (rrW q*Real.sqrt (pQ (rrV q))) q := by
  obtain ⟨ht,hf,hl⟩ := rr_data hq
  have hv := (V_diff hq.1.le hq.2).hasDerivAt
  have hd := F_deriv ht hv
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 q] (fun x => pF (rrT x) (rrV x)) := by
    filter_upwards [show ∀ᶠ x in 𝓝 q, domain x from isOpen_Ioo.mem_nhds hq] with x hx
    exact (rr_data hx).2.1.symm
  have hz := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const q (0:ℝ))
  rw [hl] at hz
  have hs := rrS_pos hq
  have hh : 0 < pH (rrT q) := by unfold pH; positivity
  have hfac : rrS q*(pH (rrT q)*deriv rrV q+rrW q*pFt (rrT q) (rrV q))=0 := by
    linear_combination hz
  have hzero := (mul_eq_zero.mp hfac).resolve_left hs.ne'
  have hval : deriv rrV q=rrW q*(-pFt (rrT q) (rrV q)/pH (rrT q)) := by
    field_simp [hh.ne'] <;> linear_combination hzero
  rw [rootFt (rrT_pos hq) (rrT_bound hq).1 (rrV_pos hq) hf] at hval
  rw [hval] at hv
  exact hv


private def vv (q : ℝ) : ℝ := q*(f q*f (q^15)/(f (q^3)*f (q^5)))^3

private theorem vv_pos {q : ℝ} (hq : domain q) : 0 < vv q := by
  unfold vv
  exact mul_pos hq.1 (pow_pos (div_pos
    (mul_pos (f_pos hq) (f_pos (dom_pow hq 15 (by decide))))
    (mul_pos (f_pos (dom_pow hq 3 (by decide))) (f_pos (domPow hq)))) 3)

private theorem vv_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    DifferentiableAt ℝ vv q := by
  have h1' := f_diff (q := q) (by simpa [abs_of_nonneg h0] using h1)
  have h3 := f_pow_diff h0 h1 3 (by decide)
  have h5 := f_pow_diff h0 h1 5 (by decide)
  have h15 := f_pow_diff h0 h1 15 (by decide)
  have hn := mul_ne_zero
    (f_nonnegDomain_pos (pow_nonneg h0 3) (pow_lt_one₀ h0 h1 (by decide))).ne'
    (f_nonnegDomain_pos (pow_nonneg h0 5) (pow_lt_one₀ h0 h1 (by decide))).ne'
  exact differentiableAt_id.mul (((h1'.mul h15).div (h3.mul h5) hn).pow 3)

namespace EtaRelation
open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

private lemma divisors15 : (15:ℕ).divisors={1,3,5,15} := by decide

private noncomputable def nomeC (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

private noncomputable def phaseC (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * z / 12)

private lemma nome_disk (τ : ℍ) : ‖nomeC (τ : ℂ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma nome_scale (d : ℕ) (z : ℂ) :
    nomeC ((d : ℂ) * z) = nomeC z ^ d := by
  unfold nomeC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_scale (d : ℕ) (z : ℂ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ) * z) / 12) =
      phaseC z ^ d := by
  unfold phaseC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_power (s : ℕ) (z : ℂ) :
    phaseC z ^ (24*s) = nomeC z ^ s := by
  unfold phaseC nomeC
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d : ℂ) * z) = phaseC z ^ d * eulerDisk643 (nomeC z ^ d) := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
  change Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ)*z) / 12) *
    eulerDisk643 (nomeC ((d : ℂ)*z)) = _
  rw [phase_scale, nome_scale]

private noncomputable def basePS : PowerSeries ℂ :=
  RNotesQseries.PartIV.Ch19.qPochInfPS ℂ

private noncomputable def lanePS (d : ℕ) (hd : d ≠ 0) (e : ℕ) : PowerSeries ℂ :=
  PowerSeries.expand d hd (basePS ^ e)

private lemma monomialHasSum (q : ℂ) (s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℂ)^s) * q^n)
      (q^s) := by
  refine (hasSum_ite_eq s (q^s)).congr_fun ?_
  intro n
  by_cases hn : n=s <;> simp [PowerSeries.coeff_X_pow, hn]

private lemma mulHasSum {p r : PowerSeries ℂ} {q A B : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A)
    (hr : HasSum (fun n : ℕ => PowerSeries.coeff n r * q^n) B) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p*r) * q^n) (A*B) :=
  hasSum_coeff_mul643 p r q A B hp hr

private lemma powHasSum {p : PowerSeries ℂ} {q A : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p^e) * q^n) (A^e) := by
  induction e with
  | zero => simpa only [pow_zero] using monomialHasSum q 0
  | succ e ih =>
    simp only [pow_succ]
    exact mulHasSum ih hp

private lemma baseHasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => PowerSeries.coeff n basePS * q^n) (eulerDisk643 q) :=
  hasSum_qPochInfPS_complex643 q hq

private lemma laneHasSum (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (lanePS d hd e) * q^n)
      (eulerDisk643 (q^d)^e) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  have h := powHasSum (baseHasSum (q^d) hqd) e
  let g : ℕ → ℂ := fun n => PowerSeries.coeff n (lanePS d hd e) * q^n
  have hinj : Function.Injective (fun n : ℕ => d*n) := by
    intro i j hij
    exact mul_left_cancel₀ hd hij
  have hz : ∀ n, n ∉ Set.range (fun m : ℕ => d*m) → g n = 0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    change PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) * q^n = 0
    have hcoeff : PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd d hd (basePS ^ e) hnd
    simp only [hcoeff, zero_mul]
  have hc : HasSum (g ∘ fun m : ℕ => d*m) (eulerDisk643 (q^d)^e) := by
    refine h.congr_fun ?_
    intro n
    change PowerSeries.coeff (d*n) (lanePS d hd e) * q^(d*n) = _
    unfold lanePS
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  exact (hinj.hasSum_iff hz).mp hc

private lemma qParam_one (τ : ℍ) :
    Function.Periodic.qParam (1:ℝ) (τ:ℂ) = nomeC (τ:ℂ) := by
  simp [Function.Periodic.qParam, nomeC, mul_comm, mul_left_comm, mul_assoc]


-- Coefficient semantics specialized from Chapter17/Entry_17_2_12_Series.
def cutoff : ℕ := 12
def count (d : ℕ) : ℕ := cutoff/d+1

def ep (R : Type*) [CommRing R] : PowerSeries R :=
  RNotesQseries.PartIV.Ch19.qPochInfPS R

def epD (R : Type*) [CommRing R] (d : ℕ) (hd : d ≠ 0) :
    PowerSeries R := PowerSeries.expand d hd (ep R)

def epN (R : Type*) [CommRing R] (d N : ℕ) : PowerSeries R :=
  ∏ k ∈ Finset.range N, (1-PowerSeries.X^(d*(k+1)))

private def rowPS (R : Type*) [CommRing R] (a b c d s : ℕ) : PowerSeries R :=
  PowerSeries.X^s * (epD R 1 (by decide))^a * (epD R 3 (by decide))^b *
    (epD R 5 (by decide))^c * (epD R 15 (by decide))^d

private def rowFinitePS (a b c d s : ℕ) : PowerSeries ℤ :=
  PowerSeries.X^s * (epN ℤ 1 (count 1))^a * (epN ℤ 3 (count 3))^b *
    (epN ℤ 5 (count 5))^c * (epN ℤ 15 (count 15))^d

def Agrees {R : Type*} [CommRing R] (p q : PowerSeries R) : Prop :=
  ∀ n ≤ cutoff, p.coeff n = q.coeff n

theorem agrees_refl {R : Type*} [CommRing R] (p : PowerSeries R) : Agrees p p :=
  fun _ _ => rfl

theorem agrees_mul {R : Type*} [CommRing R] {p p' q q' : PowerSeries R}
    (hp : Agrees p p') (hq : Agrees q q') : Agrees (p*q) (p'*q') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1+t.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ht
  rw [hp _ (by omega),hq _ (by omega)]

theorem agrees_pow {R : Type*} [CommRing R] {p q : PowerSeries R}
    (hp : Agrees p q) (a : ℕ) : Agrees (p^a) (q^a) := by
  induction a with
  | zero => simpa only [pow_zero] using agrees_refl (1 : PowerSeries R)
  | succ a ih => simpa only [pow_succ] using agrees_mul ih hp

private theorem epN_eq_expand (R : Type*) [CommRing R] (d N : ℕ) (hd : d ≠ 0) :
    epN R d N = PowerSeries.expand d hd
      (∏ k ∈ Finset.range N, (1-PowerSeries.X^(k+1))) := by
  simp [epN,map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]

theorem epD_agrees (d : ℕ) (hd : d ≠ 0) :
    Agrees (epD ℤ d hd) (epN ℤ d (count d)) := by
  intro n hn
  rw [epN_eq_expand ℤ d (count d) hd,epD,
    PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs with h
  · unfold ep
    apply RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt
    unfold count
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn)
  · rfl

private theorem row_agrees (a b c d s : ℕ) :
    Agrees (rowPS ℤ a b c d s) (rowFinitePS a b c d s) := by
  unfold rowPS rowFinitePS
  exact agrees_mul
    (agrees_mul (agrees_mul (agrees_mul (agrees_refl _)
      (agrees_pow (epD_agrees 1 (by decide)) _))
      (agrees_pow (epD_agrees 3 (by decide)) _))
      (agrees_pow (epD_agrees 5 (by decide)) _))
      (agrees_pow (epD_agrees 15 (by decide)) _)

def seed48 (m : ℕ) : List ℤ :=
  (List.range (cutoff+1)).map fun n => if n=m then 1 else 0

def step48 (a : List ℤ) (d : ℕ) : List ℤ :=
  List.zipWith (fun x y : ℤ => x-y) a (List.replicate d 0 ++ a)

def Rep (a : List ℤ) (p : PowerSeries ℤ) : Prop :=
  ∀ n ≤ cutoff, a[n]? = some (p.coeff n)

theorem seed48_rep (m : ℕ) : Rep (seed48 m) (PowerSeries.X^m) := by
  intro n hn
  simp only [seed48,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hn),
    PowerSeries.coeff_X_pow,Option.map_some]

theorem step48_rep (a : List ℤ) (p : PowerSeries ℤ) (d : ℕ)
    (ha : Rep a p) : Rep (step48 a d) (p*(1-PowerSeries.X^d)) := by
  intro n hn
  rw [step48,List.getElem?_zipWith,ha n hn]
  by_cases hd : d ≤ n
  · have hs : (List.replicate d (0 : ℤ) ++ a)[n]? =
        some (p.coeff (n-d)) := by
      rw [List.getElem?_append_right (by
        simpa only [List.length_replicate] using hd),List.length_replicate]
      exact ha (n-d) ((Nat.sub_le n d).trans hn)
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_pos hd]
  · have hlt := Nat.lt_of_not_ge hd
    have hs : (List.replicate d (0 : ℤ) ++ a)[n]? = some 0 := by
      rw [List.getElem?_append_left (by
        simpa only [List.length_replicate] using hlt)]
      exact List.getElem?_replicate_of_lt hlt
    rw [hs]
    simp only [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow',if_neg hd]

def repeatStep (d : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | n+1,v => step48 (repeatStep d n v) d

theorem repeatStep_rep (d r : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (repeatStep d r v) (p*(1-PowerSeries.X^d)^r) := by
  induction r with
  | zero => simpa [repeatStep] using h
  | succ r ih =>
    simpa only [repeatStep,pow_succ,mul_assoc] using
      step48_rep _ _ d ih

def block48 (d r : ℕ) : ℕ → List ℤ → List ℤ
  | 0,v => v
  | N+1,v => repeatStep (d*(N+1)) r (block48 d r N v)

theorem block48_rep (d r N : ℕ) (v : List ℤ) (p : PowerSeries ℤ)
    (h : Rep v p) :
    Rep (block48 d r N v) (p*(epN ℤ d N)^r) := by
  induction N with
  | zero => simpa [block48,epN] using h
  | succ N ih =>
    simpa only [block48,epN,Finset.prod_range_succ,mul_pow,mul_assoc] using
      repeatStep_rep (d*(N+1)) r _ _ ih

private def rowVec (a b c d s : ℕ) : List ℤ :=
  block48 15 d (count 15) (block48 5 c (count 5)
    (block48 3 b (count 3) (block48 1 a (count 1) (seed48 s))))

private theorem rowVec_rep (a b c d s : ℕ) :
    Rep (rowVec a b c d s) (rowFinitePS a b c d s) := by
  unfold rowVec rowFinitePS
  exact block48_rep _ _ _ _ _
    (block48_rep _ _ _ _ _ (block48_rep _ _ _ _ _
      (block48_rep _ _ _ _ _ (seed48_rep _))))

private theorem rowPS_coeff_int (a b c d s n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℤ a b c d s).coeff n = ((rowVec a b c d s)[n]?).getD 0 := by
  have h := rowVec_rep a b c d s n hn
  rw [row_agrees a b c d s n hn]
  exact (congrArg (fun x : Option ℤ => x.getD 0) h).symm

private theorem rowPS_map (a b c d s : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (rowPS ℤ a b c d s) = rowPS ℂ a b c d s := by
  simp [rowPS,epD,ep,PowerSeries.map_expand,
    RNotesQseries.PartIV.Ch19.map_qPochInfPS]

private theorem rowPS_coeff_complex (a b c d s n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ a b c d s).coeff n = (((rowVec a b c d s)[n]?).getD 0 : ℂ) := by
  rw [← rowPS_map,PowerSeries.coeff_map,rowPS_coeff_int a b c d s n hn] <;> rfl

private def tab (l : List ℤ) (n : ℕ) : ℤ := (l[n]?).getD 0

private def table0 : List ℤ := [0,0,0,0,1,-6,9,10,-30,0,11,42,0]

private theorem vec0 : rowVec 6 0 0 6 4 = table0 := by decide +kernel

private theorem coeff0 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 6 0 0 6 4).coeff n = (tab table0 n : ℂ) := by
  rw [rowPS_coeff_complex 6 0 0 6 4 n hn,vec0]
  rfl

private def table1 : List ℤ := [0,0,1,-5,5,9,-10,-16,9,20,-29,25,59]

private theorem vec1 : rowVec 5 1 5 1 2 = table1 := by decide +kernel

private theorem coeff1 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 5 1 5 1 2).coeff n = (tab table1 n : ℂ) := by
  rw [rowPS_coeff_complex 5 1 5 1 2 n hn,vec1]
  rfl

private def table2 : List ℤ := [0,0,0,1,-3,0,2,9,-3,-13,0,-6,-1]

private theorem vec2 : rowVec 3 3 3 3 3 = table2 := by decide +kernel

private theorem coeff2 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 3 3 3 3 3).coeff n = (tab table2 n : ℂ) := by
  rw [rowPS_coeff_complex 3 3 3 3 3 n hn,vec2]
  rfl

private def table3 : List ℤ := [0,0,0,0,1,-1,-1,-5,5,5,6,-3,-5]

private theorem vec3 : rowVec 1 5 1 5 4 = table3 := by decide +kernel

private theorem coeff3 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 1 5 1 5 4).coeff n = (tab table3 n : ℂ) := by
  rw [rowPS_coeff_complex 1 5 1 5 4 n hn,vec3]
  rfl

private def table4 : List ℤ := [0,0,1,0,0,-6,0,-6,9,0,36,10,9]

private theorem vec4 : rowVec 0 6 6 0 2 = table4 := by decide +kernel

private theorem coeff4 (n : ℕ) (hn : n ≤ cutoff) :
    (rowPS ℂ 0 6 6 0 2).coeff n = (tab table4 n : ℂ) := by
  rw [rowPS_coeff_complex 0 6 6 0 2 n hn,vec4]
  rfl

private theorem finiteIdentity (n : ℕ) (hn : n ≤ cutoff) :
    tab table0 n+tab table1 n+5*tab table2 n+9*tab table3 n=tab table4 n := by
  unfold cutoff at hn
  interval_cases n <;> decide +kernel

private def rowValue (a b c d s : ℕ) (q : ℂ) : ℂ :=
  q^s * eulerDisk643 q^a * eulerDisk643 (q^3)^b *
    eulerDisk643 (q^5)^c * eulerDisk643 (q^15)^d

private lemma epHasSum (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (epD ℂ d hd)*q^n)
      (eulerDisk643 (q^d)) := by
  simpa only [epD,ep,lanePS,basePS,pow_one] using laneHasSum q hq d hd 1

private lemma rowHasSum (q : ℂ) (hq : ‖q‖ < 1) (a b c d s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (rowPS ℂ a b c d s)*q^n)
      (rowValue a b c d s q) := by
  have h1 : HasSum (fun n : ℕ => PowerSeries.coeff n (epD ℂ 1 (by decide))*q^n)
      (eulerDisk643 q) := by simpa only [pow_one] using epHasSum q hq 1 (by decide)
  unfold rowPS rowValue
  exact mulHasSum (mulHasSum (mulHasSum (mulHasSum (monomialHasSum q s)
    (powHasSum h1 a)) (powHasSum (epHasSum q hq 3 (by decide)) b))
    (powHasSum (epHasSum q hq 5 (by decide)) c))
    (powHasSum (epHasSum q hq 15 (by decide)) d)

private def etaRow (a b c d : ℕ) (j : ℕ) : ℤ :=
  if j=1 then (a:ℤ) else if j=3 then (b:ℤ) else if j=5 then (c:ℤ)
  else if j=15 then (d:ℤ) else 0

private theorem etaMon (a b c d : ℕ) (z : ℂ) :
    etaQuotient 15 (etaRow a b c d) z =
      ModularForm.eta z^a * ModularForm.eta (3*z)^b *
        ModularForm.eta (5*z)^c * ModularForm.eta (15*z)^d := by
  norm_num [etaQuotient,divisors15,etaRow,Finset.prod_insert,zpow_natCast] <;> ring

private theorem etaValue (a b c d s : ℕ) (h : a+3*b+5*c+15*d=24*s) (τ : ℍ) :
    etaQuotient 15 (etaRow a b c d) (τ:ℂ) = rowValue a b c d s (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa only [Nat.cast_one,one_mul,pow_one] using eta_scale 1 z
  have h3 : ModularForm.eta (3*z) = phaseC z^3*eulerDisk643 (nomeC z^3) := by
    simpa only [Nat.cast_ofNat] using eta_scale 3 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5*eulerDisk643 (nomeC z^5) := by
    simpa only [Nat.cast_ofNat] using eta_scale 5 z
  have h15 : ModularForm.eta (15*z) = phaseC z^15*eulerDisk643 (nomeC z^15) := by
    simpa only [Nat.cast_ofNat] using eta_scale 15 z
  change etaQuotient 15 (etaRow a b c d) z = rowValue a b c d s (nomeC z)
  rw [etaMon,h1,h3,h5,h15]
  unfold rowValue
  calc
    _ = phaseC z^(a+3*b+5*c+15*d) *
      (eulerDisk643 (nomeC z)^a * eulerDisk643 (nomeC z^3)^b *
        eulerDisk643 (nomeC z^5)^c * eulerDisk643 (nomeC z^15)^d) := by
      simp only [mul_pow,pow_add,← pow_mul] <;> ring
    _ = _ := by rw [h,phase_power]; ring

private theorem rowExpansion (a b c d s : ℕ) (F : ModularForm (Gamma0Real 15) 6)
    (hF : ∀ τ : ℍ, F τ = etaQuotient 15 (etaRow a b c d) (τ:ℂ))
    (h : a+3*b+5*c+15*d=24*s) : gamma0QExpansion F = rowPS ℂ a b c d s := by
  ext n
  symm
  unfold gamma0QExpansion
  refine ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun m : ℕ => PowerSeries.coeff m (rowPS ℂ a b c d s))
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 15) ?_ n
  intro τ
  rw [hF τ,etaValue a b c d s h τ]
  simpa only [qParam_one,smul_eq_mul] using rowHasSum (nomeC (τ:ℂ)) (nome_disk τ) a b c d s

private lemma criterion0 : EtaQuotientCriterion 15 (etaRow 6 0 0 6) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,by decide,by decide,
    ⟨3375,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,divisors15,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors15,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion1 : EtaQuotientCriterion 15 (etaRow 5 1 5 1) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,by decide,by decide,
    ⟨375,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,divisors15,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors15,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion2 : EtaQuotientCriterion 15 (etaRow 3 3 3 3) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,by decide,by decide,
    ⟨3375,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,divisors15,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors15,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion3 : EtaQuotientCriterion 15 (etaRow 1 5 1 5) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,by decide,by decide,
    ⟨30375,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,divisors15,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors15,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow
    split_ifs <;> norm_num

private lemma criterion4 : EtaQuotientCriterion 15 (etaRow 0 6 6 0) 6 := by
  refine ⟨by decide,by decide,?_,⟨3,by norm_num⟩,by decide,by decide,
    ⟨3375,?_⟩,?_⟩
  · norm_num [etaQuotientWeight,divisors15,etaRow,Finset.sum_insert]
  · norm_num [etaCharacterArgument,divisors15,etaRow,Finset.prod_insert,zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow
    split_ifs <;> norm_num

private lemma qexp_add (F G : ModularForm (Gamma0Real 15) 6) :
    gamma0QExpansion (F+G) = gamma0QExpansion F+gamma0QExpansion G := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_add] using ModularForm.qExpansion_add
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 15) F G

private lemma qexp_smul (c : ℂ) (F : ModularForm (Gamma0Real 15) 6) :
    gamma0QExpansion (c • F) = c • gamma0QExpansion F := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_smul] using ModularForm.qExpansion_smul
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 15) c F

private lemma bound15 : SturmBound 15 6 = cutoff := by
  simpa only [cutoff] using SturmBound_15_6

private theorem rowIdentity (τ : ℍ) :
    rowValue 6 0 0 6 4 (nomeC (τ:ℂ)) +
      rowValue 5 1 5 1 2 (nomeC (τ:ℂ)) +
      5*rowValue 3 3 3 3 3 (nomeC (τ:ℂ)) +
      9*rowValue 1 5 1 5 4 (nomeC (τ:ℂ)) =
      rowValue 0 6 6 0 2 (nomeC (τ:ℂ)) := by
  obtain ⟨F0,h0⟩ := etaQuotientModularCriterion 15 (etaRow 6 0 0 6) 6 criterion0
  have he0 := rowExpansion 6 0 0 6 4 F0 h0 (by decide)
  obtain ⟨F1,h1⟩ := etaQuotientModularCriterion 15 (etaRow 5 1 5 1) 6 criterion1
  have he1 := rowExpansion 5 1 5 1 2 F1 h1 (by decide)
  obtain ⟨F2,h2⟩ := etaQuotientModularCriterion 15 (etaRow 3 3 3 3) 6 criterion2
  have he2 := rowExpansion 3 3 3 3 3 F2 h2 (by decide)
  obtain ⟨F3,h3⟩ := etaQuotientModularCriterion 15 (etaRow 1 5 1 5) 6 criterion3
  have he3 := rowExpansion 1 5 1 5 4 F3 h3 (by decide)
  obtain ⟨F4,h4⟩ := etaQuotientModularCriterion 15 (etaRow 0 6 6 0) 6 criterion4
  have he4 := rowExpansion 0 6 6 0 2 F4 h4 (by decide)
  let L : ModularForm (Gamma0Real 15) 6 := F0+F1+(5:ℂ) • F2+(9:ℂ) • F3
  have he : L=F4 := by
    apply sturm_eq_of_coeff_eq 15 6 (by decide)
    intro n hn
    rw [bound15] at hn
    simp only [L,qexp_add,qexp_smul,he0,he1,he2,he3,he4,map_add,
      PowerSeries.coeff_smul,smul_eq_mul,coeff0 n hn,coeff1 n hn,
      coeff2 n hn,coeff3 n hn,coeff4 n hn]
    exact_mod_cast finiteIdentity n hn
  have hh := congrArg (fun F : ModularForm (Gamma0Real 15) 6 => F τ) he
  change F0 τ+F1 τ+5*F2 τ+9*F3 τ=F4 τ at hh
  rw [h0 τ,h1 τ,h2 τ,h3 τ,h4 τ] at hh
  rw [etaValue 6 0 0 6 4 (by decide) τ,
    etaValue 5 1 5 1 2 (by decide) τ,
    etaValue 3 3 3 3 3 (by decide) τ,
    etaValue 1 5 1 5 4 (by decide) τ,
    etaValue 0 6 6 0 2 (by decide) τ] at hh
  exact hh

private theorem euler_real {q : ℝ} (hq : domain q) :
    eulerDisk643 (q:ℂ) = (f q:ℂ) := by
  rw [f_cast hq]
  unfold eulerDisk643 qPochhammerInfinity
  apply tprod_congr
  intro n
  simp [qPochhammerFactor,pow_succ,mul_comm]

private theorem row_real (a b c d s : ℕ) (q : ℝ) (hq : domain q) :
    rowValue a b c d s (q:ℂ) =
      ((q^s*f q^a*f (q^3)^b*f (q^5)^c*f (q^15)^d:ℝ):ℂ) := by
  have h3 : eulerDisk643 ((q:ℂ)^3)=(f (q^3):ℂ) := by
    have h := euler_real (dom_pow hq 3 (by decide))
    rw [Complex.ofReal_pow q 3] at h
    exact h
  have h5 : eulerDisk643 ((q:ℂ)^5)=(f (q^5):ℂ) := by
    have h := euler_real (domPow hq)
    rw [Complex.ofReal_pow q 5] at h
    exact h
  have h15 : eulerDisk643 ((q:ℂ)^15)=(f (q^15):ℂ) := by
    have h := euler_real (dom_pow hq 15 (by decide))
    rw [Complex.ofReal_pow q 15] at h
    exact h
  unfold rowValue
  rw [euler_real hq,h3,h5,h15]
  push_cast <;> rfl

theorem relation {q : ℝ} (hq : domain q) :
    rrV q*(vv q)^2+(1+5*rrV q+9*(rrV q)^2)*vv q-rrV q=0 := by
  let τ : ℍ := ⟨Function.Periodic.invQParam (1:ℝ) (q:ℂ),
    Function.Periodic.im_invQParam_pos_of_norm_lt_one
      (by norm_num : (0:ℝ)<1) (disk hq) (by exact_mod_cast hq.1.ne')⟩
  have hnome : nomeC (τ:ℂ)=(q:ℂ) := by
    rw [← qParam_one τ]
    exact Function.Periodic.qParam_right_inv (by norm_num : (1:ℝ)≠0)
      (by exact_mod_cast hq.1.ne')
  have hc := rowIdentity τ
  rw [hnome,row_real _ _ _ _ _ q hq,row_real _ _ _ _ _ q hq,
    row_real _ _ _ _ _ q hq,row_real _ _ _ _ _ q hq,row_real _ _ _ _ _ q hq] at hc
  have hp : q^4*f q^6*f (q^15)^6+q^2*f q^5*f (q^3)*f (q^5)^5*f (q^15)+
      5*(q^3*f q^3*f (q^3)^3*f (q^5)^3*f (q^15)^3)+
      9*(q^4*f q*f (q^3)^5*f (q^5)*f (q^15)^5)=q^2*f (q^3)^6*f (q^5)^6 := by
    apply Complex.ofReal_injective
    push_cast at hc ⊢
    simpa only [pow_zero,pow_one,mul_one,one_mul] using hc
  let a := f q
  let b := f (q^3)
  let c := f (q^5)
  let d := f (q^15)
  have ha : a≠0 := (f_pos hq).ne'
  have hb : b≠0 := (f_pos (dom_pow hq 3 (by decide))).ne'
  have hc' : c≠0 := (f_pos (domPow hq)).ne'
  have hd : d≠0 := (f_pos (dom_pow hq 15 (by decide))).ne'
  have hw := (rrV_pos hq).ne'
  have he : (vv q)^2+vv q/rrV q+5*vv q+9*rrV q*vv q=1 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq.1.ne')
      (pow_ne_zero 6 hb)) (pow_ne_zero 6 hc'))
    change (q^2*b^6*c^6)*_=(q^2*b^6*c^6)*1
    calc
      _ = q^4*a^6*d^6+q^2*a^5*b*c^5*d+
        5*(q^3*a^3*b^3*c^3*d^3)+9*(q^4*a*b^5*c*d^5) := by
        change q^2*b^6*c^6*((q*(a*d/(b*c))^3)^2+
          (q*(a*d/(b*c))^3)/(q*(b*d/(a*c))^2)+5*(q*(a*d/(b*c))^3)+
          9*(q*(b*d/(a*c))^2)*(q*(a*d/(b*c))^3))=_
        field_simp [hq.1.ne',ha,hb,hc',hd] <;> ring
      _ = _ := by simpa only [mul_one] using hp
  have hmul : rrV q*(vv q/rrV q)=vv q := by field_simp [hw]
  linear_combination rrV q*he-hmul

end EtaRelation

open RNotes.PartI.Chapter02.Entry_2_5_1

-- The Fricke point gives rrV = 1/3; strict monotonicity comes from V_deriv.
private def yc : ℝ := 1/Real.sqrt 15
private def qc : ℝ := nome251 yc

private theorem yc_pos : 0<yc := one_div_pos.mpr (Real.sqrt_pos.2 (by norm_num))
private theorem yc_sq : yc^2=1/15 := by
  unfold yc
  rw [div_pow,one_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤15)]

private theorem qc_dom : domain qc := ⟨nome251_pos _,nome251_lt_one _ yc_pos⟩

private theorem qc_eq : qc=Real.exp (-2*Real.pi/Real.sqrt 15) := by
  unfold qc nome251 yc
  congr 1
  ring

private theorem eta_f (y : ℝ) (hy : 0<y) :
    etaR251 y=Real.exp (-Real.pi*y/12)*f (nome251 y) := by
  have hq : domain (nome251 y) := ⟨nome251_pos _,nome251_lt_one _ hy⟩
  have h := qPochR_cast (nome251 y) (nome251 y)
    (by simpa [abs_of_pos hq.1] using hq.2)
  have hr := congrArg Complex.re h
  have hf : E251 (nome251 y)=f (nome251 y) := by
    simpa [E251,f] using hr
  unfold etaR251
  rw [hf]

private theorem eta_at (y : ℝ) (hy : 0<y) (d : ℕ) (hd : d≠0) :
    etaR251 ((d:ℝ)*y)=Real.exp (-Real.pi*((d:ℝ)*y)/12)*f ((nome251 y)^d) := by
  have hp : 0<(d:ℝ)*y := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) hy
  rw [eta_f _ hp,nome251_mul_nat]

private theorem rrV_eta (y : ℝ) (hy : 0<y) :
    rrV (nome251 y)=(etaR251 (3*y)*etaR251 (15*y)/(etaR251 y*etaR251 (5*y)))^2 := by
  let q := nome251 y
  let p1 := Real.exp (-Real.pi*y/12)
  let p3 := Real.exp (-Real.pi*(3*y)/12)
  let p5 := Real.exp (-Real.pi*(5*y)/12)
  let p15 := Real.exp (-Real.pi*(15*y)/12)
  have hq : domain q := ⟨nome251_pos _,nome251_lt_one _ hy⟩
  have h1 : etaR251 y=p1*f q := eta_f y hy
  have h3 : etaR251 (3*y)=p3*f (q^3) := by
    simpa only [Nat.cast_ofNat] using eta_at y hy 3 (by decide)
  have h5 : etaR251 (5*y)=p5*f (q^5) := by
    simpa only [Nat.cast_ofNat] using eta_at y hy 5 (by decide)
  have h15 : etaR251 (15*y)=p15*f (q^15) := by
    simpa only [Nat.cast_ofNat] using eta_at y hy 15 (by decide)
  have hp1 : p1≠0 := Real.exp_ne_zero _
  have hp5 : p5≠0 := Real.exp_ne_zero _
  have hh : (p3*p15)^2=q*(p1*p5)^2 := by
    dsimp only [p1,p3,p5,p15,q,nome251]
    simp only [← Real.exp_add,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change rrV q=_
  rw [h1,h3,h5,h15]
  unfold rrV
  symm
  calc
    _ = ((p3*p15)/(p1*p5))^2*(f (q^3)*f (q^15)/(f q*f (q^5)))^2 := by
      field_simp [hp1,hp5,(f_pos hq).ne',(f_pos (domPow hq)).ne'] <;> ring
    _ = _ := by rw [div_pow,hh]; field_simp [hp1,hp5] <;> ring

private theorem rrV_qc : rrV qc=1/3 := by
  have hy := yc_pos
  have h15 : 1/yc=15*yc := by
    apply (div_eq_iff hy.ne').2
    nlinarith only [yc_sq]
  have h5 : 1/(3*yc)=5*yc := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (3:ℝ)≠0) hy.ne')).2
    nlinarith only [yc_sq]
  have hA := etaR251_inv yc hy
  have hB := etaR251_inv (3*yc) (by positivity)
  rw [h15] at hA
  rw [h5] at hB
  unfold qc
  rw [rrV_eta yc hy,hA,hB]
  have h1 := (etaR251_pos yc hy).ne'
  have h3 := (etaR251_pos (3*yc) (by positivity)).ne'
  have hs := (Real.sqrt_pos.2 (show 0<3*yc by positivity)).ne'
  calc
    _ = (Real.sqrt yc/Real.sqrt (3*yc))^2 := by
      field_simp [h1,h3,hs] <;> ring
    _ = _ := by
      rw [div_pow,Real.sq_sqrt hy.le,Real.sq_sqrt (by positivity : 0≤3*yc)]
      field_simp [hy.ne'] <;> ring

private theorem rrV_strict : StrictMonoOn rrV (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro t ht
    exact (V_diff ht.1.le ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
    have h : domain t := ht'
    rw [(V_deriv h).deriv]
    exact mul_pos (rrW_pos h) (Real.sqrt_pos.2 (pQ_pos (rrV_pos h).le))

private theorem rrV_small {q : ℝ} (h : domain q) (hq : q<qc) : rrV q<1/3 := by
  rw [← rrV_qc]
  exact rrV_strict h qc_dom hq

-- Implicit differentiation of the proved five-term eta relation.
private theorem vv_deriv {q : ℝ} (h : domain q) :
    HasDerivAt vv (rrW q*(vv q/rrV q)*(1-9*(rrV q)^2)) q := by
  let w := rrV q
  let v := vv q
  let W := rrW q
  let R := Real.sqrt (pQ w)
  have hw : 0<w := rrV_pos h
  have hv : 0<v := vv_pos h
  have hR : 0<R := Real.sqrt_pos.2 (pQ_pos hw.le)
  have rel : w*v^2+(1+5*w+9*w^2)*v-w=0 := EtaRelation.relation h
  have hco : 2*w*v+1+5*w+9*w^2=R := by
    apply sq_unique_pos (by positivity) hR
    change _=(Real.sqrt (pQ w))^2
    rw [Real.sq_sqrt (pQ_pos hw.le).le]
    unfold pQ
    linear_combination 4*w*rel
  have hcoeff : v^2+(5+18*w)*v-1=-(v/w*(1-9*w^2)) := by
    apply mul_left_cancel₀ hw.ne'
    field_simp [hw.ne'] <;> linear_combination rel
  have hdw : HasDerivAt rrV (W*R) q := V_deriv h
  have hdv := (vv_diff h.1.le h.2).hasDerivAt
  have hB := ((hasDerivAt_const q (1:ℝ)).add (hdw.const_mul 5)).add
    ((hdw.pow 2).const_mul 9)
  have hd := (((hdw.mul (hdv.pow 2)).add (hB.mul hdv)).sub hdw)
  change HasDerivAt (fun t : ℝ => rrV t*(vv t)^2+
    (1+5*rrV t+9*(rrV t)^2)*vv t-rrV t) _ q at hd
  have hdf : HasDerivAt (fun t : ℝ => rrV t*(vv t)^2+
      (1+5*rrV t+9*(rrV t)^2)*vv t-rrV t)
      ((2*w*v+1+5*w+9*w^2)*deriv vv q+
        (v^2+(5+18*w)*v-1)*(W*R)) q := by
    refine hd.congr_deriv ?_
    dsimp only [w,v,W,R]
    norm_num <;> ring
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 q]
      (fun t : ℝ => rrV t*(vv t)^2+(1+5*rrV t+9*(rrV t)^2)*vv t-rrV t) := by
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝 q, domain t from isOpen_Ioo.mem_nhds h] with t ht
    exact (EtaRelation.relation ht).symm
  have hz := (hdf.congr_of_eventuallyEq he).unique (hasDerivAt_const q (0:ℝ))
  rw [hco,hcoeff] at hz
  have hzero : R*(deriv vv q-W*(v/w)*(1-9*w^2))=0 := by linear_combination hz
  have hval := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hR.ne')
  change deriv vv q=rrW q*(vv q/rrV q)*(1-9*(rrV q)^2) at hval
  rw [hval] at hdv
  exact hdv

private theorem gaps {q : ℝ} (h : domain q) :
    1-11*vv q-(vv q)^2=vv q/rrV q*(1-3*rrV q)^2 ∧
    1+vv q-(vv q)^2=vv q/rrV q*(1+3*rrV q)^2 := by
  have hr := EtaRelation.relation h
  have hw := (rrV_pos h).ne'
  constructor <;> apply mul_left_cancel₀ hw <;> field_simp [hw] <;>
    linear_combination -hr

private theorem gap_small {q : ℝ} (h : domain q) (hq : q<qc) :
    0<1-11*vv q-(vv q)^2 := by
  rw [(gaps h).1]
  exact mul_pos (div_pos (vv_pos h) (rrV_pos h))
    (pow_pos (by linarith [rrV_small h hq] : 0<1-3*rrV q) _)

-- The real polynomials of the literal arctangent argument.
private def sC : ℝ := Real.sqrt 5
private def kC : ℝ := 3-sC
private def nC (z : ℝ) : ℝ := 1-(5+3*sC)*z+(7+3*sC)/2*z^2
private def dC (z : ℝ) : ℝ := 1+(-5+3*sC)*z+(7-3*sC)/2*z^2
private def dnC (z : ℝ) : ℝ := -(5+3*sC)+(7+3*sC)*z
private def ddC (z : ℝ) : ℝ := -5+3*sC+(7-3*sC)*z
private def crossC (z : ℝ) : ℝ := 6*sC*(1-z-z^2)

private theorem sC_sq : sC^2=5 := Real.sq_sqrt (by norm_num)
private theorem sC_pos : 0<sC := Real.sqrt_pos.2 (by norm_num)
private theorem kC_pos : 0<kC := by
  unfold kC
  have h : sC<3 := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hn 2
    rw [sC_sq] at hh
    norm_num at hh
  linarith

private theorem eps_pos : 0<ch15Epsilon := by unfold ch15Epsilon; positivity

private theorem eps_inv : 1/ch15Epsilon=(sC-1)/2 := by
  apply (div_eq_iff eps_pos.ne').2
  change 1=(sC-1)/2*((sC+1)/2)
  linear_combination -(1/4:ℝ)*sC_sq

private theorem eps5 : ch15Epsilon^5=(11+5*sC)/2 := by
  change ((sC+1)/2)^5=_
  linear_combination ((sC^3+5*sC^2+15*sC+35)/32)*sC_sq

private theorem eps5_inv : 1/ch15Epsilon^5=(5*sC-11)/2 := by
  apply (div_eq_iff (pow_ne_zero 5 eps_pos.ne')).2
  rw [eps5]
  linear_combination -(25/4:ℝ)*sC_sq

private theorem nC_factor (z : ℝ) :
    nC z=(1-z/ch15Epsilon)*(1-z*ch15Epsilon^5) := by
  rw [show z/ch15Epsilon=z*(1/ch15Epsilon) by ring,eps_inv,eps5]
  unfold nC
  linear_combination -(5/4:ℝ)*z^2*sC_sq

private theorem dC_factor (z : ℝ) :
    dC z=(1+z*ch15Epsilon)*(1+z/ch15Epsilon^5) := by
  rw [show z/ch15Epsilon^5=z*(1/ch15Epsilon^5) by ring,eps5_inv]
  change 1+(-5+3*sC)*z+(7-3*sC)/2*z^2=
    (1+z*((sC+1)/2))*(1+z*((5*sC-11)/2))
  linear_combination -(5/4:ℝ)*z^2*sC_sq

private theorem ndC (z : ℝ) :
    nC z*dC z=(1-11*z-z^2)*(1+z-z^2) := by
  unfold nC dC
  linear_combination ((-36*z^2+36*z^3-9*z^4)/4)*sC_sq

private theorem crossC_eq (z : ℝ) :
    ddC z*nC z-dnC z*dC z=crossC z := by
  unfold ddC nC dnC dC crossC
  ring

private theorem radpoly (z : ℝ) :
    (dC z+kC^2*nC z)*(dC z+kC^2*nC z/16)=(kC*crossC z/8)^2 := by
  unfold dC kC nC crossC
  linear_combination
    ((-200+2000*z-6400*z^2+7000*z^3-2450*z^4+
      sC*(168-1368*z+3660*z^2-4008*z^3+1512*z^4)+
      sC^2*(-32+320*z+92*z^2+4*z^3-113*z^4)+
      sC^3*(-24*z-300*z^2+288*z^3-66*z^4)+
      sC^4*(36*z^2-36*z^3+9*z^4))/64)*sC_sq

private theorem dC_pos (z : ℝ) (hz : 0≤z) : 0<dC z := by
  rw [dC_factor]
  exact mul_pos (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hz eps_pos.le))
    (add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg hz (pow_nonneg eps_pos.le _)))

private theorem nC_pos (z : ℝ) (hz : 0≤z) (hA : 0<1-11*z-z^2) : 0<nC z := by
  have hd := dC_pos z hz
  have hB : 0<1+z-z^2 := by linarith
  have hp : 0<nC z*dC z := by rw [ndC]; exact mul_pos hA hB
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hd.le)) hp

private theorem crossC_pos (z : ℝ) (hz : 0≤z) (hA : 0<1-11*z-z^2) :
    0<crossC z := by
  unfold crossC
  exact mul_pos (mul_pos (by norm_num) sC_pos) (by linarith)

private theorem nC_deriv (z : ℝ) : HasDerivAt nC (dnC z) z := by
  have hi := hasDerivAt_id z
  have hd := (((hasDerivAt_const z (1:ℝ)).sub (hi.const_mul (5+3*sC))).add
    ((hi.pow 2).const_mul ((7+3*sC)/2)))
  change HasDerivAt nC _ z at hd
  refine hd.congr_deriv ?_
  unfold dnC
  norm_num [id_eq] <;> ring

private theorem dC_deriv (z : ℝ) : HasDerivAt dC (ddC z) z := by
  have hi := hasDerivAt_id z
  have hd := (((hasDerivAt_const z (1:ℝ)).add (hi.const_mul (-5+3*sC))).add
    ((hi.pow 2).const_mul ((7-3*sC)/2)))
  change HasDerivAt dC _ z at hd
  refine hd.congr_deriv ?_
  unfold ddC
  norm_num [id_eq] <;> ring

private def angC (z : ℝ) : ℝ := Real.arctan (kC*Real.sqrt (nC z/dC z))
private def kerC (x : ℝ) : ℝ := 1/Real.sqrt (1-(15/16:ℝ)*Real.sin x^2)
private def primC (z : ℝ) : ℝ := (1/4:ℝ)*(∫ x in angC z..angC 0, kerC x)

private theorem radC_pos (x : ℝ) : 0<1-(15/16:ℝ)*Real.sin x^2 := by
  nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]

private theorem kerC_cont : Continuous kerC := by
  unfold kerC
  apply Continuous.div continuous_const
  · fun_prop
  · intro x
    exact (Real.sqrt_pos.2 (radC_pos x)).ne'

private theorem primC_deriv (z : ℝ) (hz : 0≤z) (hA : 0<1-11*z-z^2) :
    HasDerivAt primC (1/Real.sqrt (nC z*dC z)) z := by
  let N := nC z
  let D := dC z
  let r := Real.sqrt (N/D)
  let M := D+kC^2*N
  let L := D+kC^2*N/16
  let j := Real.sqrt (1-(15/16:ℝ)*Real.sin (angC z)^2)
  let C := crossC z
  have hN : 0<N := nC_pos z hz hA
  have hD : 0<D := dC_pos z hz
  have hC : 0<C := crossC_pos z hz hA
  have hk := kC_pos
  have hr : 0<r := Real.sqrt_pos.2 (div_pos hN hD)
  have hr2 : r^2=N/D := Real.sq_sqrt (div_nonneg hN.le hD.le)
  have hM : 0<M := by dsimp only [M]; positivity
  have hL : 0<L := by dsimp only [L]; positivity
  have hj : 0<j := Real.sqrt_pos.2 (radC_pos _)
  have harg : 1+(kC*r)^2=M/D := by
    rw [mul_pow,hr2]
    dsimp only [M]
    field_simp [hD.ne'] <;> ring
  have hsin : Real.sin (angC z)^2=(kC*r)^2/(1+(kC*r)^2) := by
    change Real.sin (Real.arctan (kC*r))^2=_
    rw [Real.sin_sq_arctan]
  have hj2 : j^2=L/M := by
    dsimp only [j]
    rw [Real.sq_sqrt (radC_pos _).le,hsin,harg,mul_pow,hr2]
    dsimp only [L,M]
    field_simp [hD.ne',hM.ne'] <;> ring
  have hprod : M*j=kC*C/8 := by
    apply sq_unique_pos (mul_pos hM hj)
      (div_pos (mul_pos hk hC) (by norm_num))
    rw [mul_pow,hj2]
    calc
      _ = M*L := by field_simp [hM.ne'] <;> ring
      _ = _ := radpoly z
  have hroot : r*D=Real.sqrt (N*D) := by
    apply sq_unique_pos (mul_pos hr hD) (Real.sqrt_pos.2 (mul_pos hN hD))
    rw [mul_pow,hr2,Real.sq_sqrt (mul_nonneg hN.le hD.le)]
    field_simp [hD.ne'] <;> ring
  have hrd : HasDerivAt (fun x : ℝ => Real.sqrt (nC x/dC x))
      ((dnC z*D-N*ddC z)/D^2/(2*r)) z :=
    ((nC_deriv z).div (dC_deriv z) hD.ne').sqrt (div_ne_zero hN.ne' hD.ne')
  have had : HasDerivAt angC
      (1/(1+(kC*r)^2)*(kC*((dnC z*D-N*ddC z)/D^2/(2*r)))) z :=
    (Real.hasDerivAt_arctan (kC*r)).comp z (hrd.const_mul kC)
  have hi := intervalIntegral.integral_hasDerivAt_left
    (kerC_cont.intervalIntegrable (angC z) (angC 0))
    kerC_cont.stronglyMeasurable.stronglyMeasurableAtFilter kerC_cont.continuousAt
  have hd := (hi.comp z had).const_mul (1/4:ℝ)
  change HasDerivAt primC ((1/4:ℝ)*(-(1/j)*
    (1/(1+(kC*r)^2)*(kC*((dnC z*D-N*ddC z)/D^2/(2*r)))))) z at hd
  refine hd.congr_deriv ?_
  have hnum : dnC z*D-N*ddC z = -C := by
    change dnC z*dC z-nC z*ddC z= -crossC z
    linear_combination -(crossC_eq z)
  rw [harg,hnum]
  change _ = 1/Real.sqrt (N*D)
  calc
    _ = (kC*C/8)/((r*D)*(M*j)) := by
      field_simp [hj.ne',hr.ne',hD.ne',hM.ne'] <;> ring
    _ = _ := by
      rw [hroot,hprod]
      field_simp [hk.ne',hC.ne',(Real.sqrt_pos.2 (mul_pos hN hD)).ne'] <;> ring

private theorem vv_root {q : ℝ} (h : domain q) (hq : q<qc) :
    Real.sqrt (nC (vv q)*dC (vv q))=vv q/rrV q*(1-9*(rrV q)^2) := by
  have hv := vv_pos h
  have hw := rrV_pos h
  have hs := rrV_small h hq
  have h1 : 0<1-3*rrV q := by linarith
  have h2 : 0<1+3*rrV q := by positivity
  have h3 : 0<1-9*(rrV q)^2 := by
    have hp := mul_pos h1 h2
    nlinarith only [hp]
  have hN := nC_pos (vv q) hv.le (gap_small h hq)
  have hD := dC_pos (vv q) hv.le
  apply sq_unique_pos (Real.sqrt_pos.2 (mul_pos hN hD))
    (mul_pos (div_pos hv hw) h3)
  rw [Real.sq_sqrt (mul_nonneg hN.le hD.le),ndC,(gaps h).1,(gaps h).2]
  ring

private theorem final_deriv {q : ℝ} (h : domain q) (hq : q<qc) :
    HasDerivAt (fun t : ℝ => primC (vv t)) (rrW q) q := by
  have hn := nC_pos (vv q) (vv_pos h).le (gap_small h hq)
  have hd := dC_pos (vv q) (vv_pos h).le
  have hh := (primC_deriv (vv q) (vv_pos h).le (gap_small h hq)).comp q (vv_deriv h)
  refine hh.congr_deriv ?_
  have hr := vv_root h hq
  change 1/Real.sqrt (nC (vv q)*dC (vv q)) *
    (rrW q*(vv q/rrV q)*(1-9*(rrV q)^2)) = rrW q
  have hp : Real.sqrt (nC (vv q)*dC (vv q))≠0 :=
    (Real.sqrt_pos.2 (mul_pos hn hd)).ne'
  rw [← mul_assoc]
  -- Keep the common nonzero radical grouped, then cancel it.
  calc
    _ = rrW q*(1/Real.sqrt (nC (vv q)*dC (vv q)) *
        (vv q/rrV q*(1-9*(rrV q)^2))) := by ring
    _ = _ := by rw [← hr]; field_simp [hp] <;> ring

private theorem final_integral {q : ℝ} (h : domain q) (hq : q<qc) :
    (∫ t in (0:ℝ)..q, rrW t)=primC (vv q) := by
  have hW : ContinuousOn rrW (Icc 0 q) := by
    intro t ht
    exact (W_cont ht.1 (ht.2.trans_lt h.2)).continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ => primC (vv t)) (Icc 0 q) := by
    intro t ht
    have ht1 : t<1 := ht.2.trans_lt h.2
    have htq : t<qc := ht.2.trans_lt hq
    have hvc := (vv_diff ht.1 ht1).continuousAt
    have hv : 0≤vv t := by
      rcases ht.1.eq_or_lt with h0|h0
      · rw [← h0]; simp [vv]
      · exact (vv_pos ⟨h0,ht1⟩).le
    have hA : 0<1-11*vv t-(vv t)^2 := by
      rcases ht.1.eq_or_lt with h0|h0
      · rw [← h0]; norm_num [vv]
      · exact gap_small ⟨h0,ht1⟩ htq
    exact ((primC_deriv (vv t) hv hA).continuousAt.comp hvc).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.1.le hcont
    (fun t ht => final_deriv ⟨ht.1,ht.2.trans h.2⟩ (ht.2.trans hq))
    (hW.intervalIntegrable_of_Icc h.1.le)
  have h0 : vv 0=0 := by simp [vv]
  have hp : primC 0=0 := by simp [primC]
  rw [h0,hp,sub_zero] at hi
  exact hi

private theorem f_bridge : ch15F=f := rfl

private theorem vv_bridge (q : ℝ) : ch15V15 q=vv q := by
  unfold ch15V15 vv
  rw [f_bridge]

private theorem angC_zero : angC 0=Real.arctan (3-Real.sqrt 5) := by
  simp [angC,nC,dC,kC,sC]

theorem finish (q : ℝ) (hq0 : 0<q)
    (hq1 : q<Real.exp (-2*Real.pi/Real.sqrt 15)) :
    IntervalIntegrable rrW volume 0 q ∧
    (∫ t in (0:ℝ)..q, rrW t)=(1/4:ℝ)*ch15Elliptic (15/16:ℝ)
      (Real.arctan ((3-Real.sqrt 5)*Real.sqrt ((1-ch15V15 q/ch15Epsilon)*
        (1-ch15V15 q*ch15Epsilon^5)/((1+ch15V15 q*ch15Epsilon)*
        (1+ch15V15 q/ch15Epsilon^5)))))
      (Real.arctan (3-Real.sqrt 5)) := by
  have hq : q<qc := by rwa [qc_eq]
  have h : domain q := ⟨hq0,hq.trans qc_dom.2⟩
  have hW : ContinuousOn rrW (Icc 0 q) := by
    intro t ht
    exact (W_cont ht.1 (ht.2.trans_lt h.2)).continuousWithinAt
  refine ⟨hW.intervalIntegrable_of_Icc hq0.le,?_⟩
  rw [final_integral h hq,vv_bridge]
  unfold primC ch15Elliptic
  rw [angC_zero]
  unfold angC
  rw [nC_factor,dC_factor]
  rfl

end
end E1571c

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 15)) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) = (1 / 4 : ℝ) * ch15Elliptic (15 / 16 : ℝ)
      (Real.arctan ((3 - Real.sqrt 5) * Real.sqrt ((1 - ch15V15 q / ch15Epsilon) *
        (1 - ch15V15 q * ch15Epsilon ^ 5) /
          ((1 + ch15V15 q * ch15Epsilon) * (1 + ch15V15 q / ch15Epsilon ^ 5)))))
      (Real.arctan (3 - Real.sqrt 5)) := by
  have h := E1571c.finish q hq0 hq1
  rw [one_mul]
  exact h