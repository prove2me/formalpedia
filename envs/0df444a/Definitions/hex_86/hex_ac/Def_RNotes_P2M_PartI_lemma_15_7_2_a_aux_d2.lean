-- Prove2me | Definitions.hex_86.hex_ac.Def_RNotes_P2M_PartI_lemma_15_7_2_a_aux_d2
-- name    : RNotes_P2M_PartI_lemma_15_7_2_a_aux_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:31:19.074893+00:00
-- url     : https://prove2.me/theorems/86ac673e-def6-5595-b5b0-9ea712c14508
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_15_7_2_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_15_7_2_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_15_7_2_a_aux of the rnote repository at latest.

import Definitions.hex_5f.hex_43.Def_RNotes_PartI_Chapter15_Entry_15_7_2
import Definitions.hex_a1.hex_0b.Def_RNotes_P2M_PartI_lemma_15_7_2_a_aux

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary product identity for Lemma 15.7.2(a)

The RR lemmas through `rr_algebra` are reproduced from
`RNotes/PartI/Chapter15/Entry_15_7_2.lean` at the pinned source commit.
They are private in that module.  The final two polynomial certificates are
specific to Lemma 15.7.2(a).
-/

namespace RNotes.P2M.PartI.Lemma1572AAux

open RNotes RNotes.PartI.Chapter15

open Filter Set MeasureTheory intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section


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
  have hc0 : C (q:ℂ) ≠ 0 := by
    rw [hC _ (disk hq)]
    exact div_ne_zero one_ne_zero hU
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
    field_simp [hqC, hU',
      show (f (q^5):ℂ) ≠ 0 by exact_mod_cast (f_pos (domPow hq)).ne'] <;> ring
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

private theorem rr_algebra {q : ℝ} (hq : domain q) :
    pF (rrT q) (rrV q)=0 ∧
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
  obtain ⟨_,_,hf,hl⟩ := core_algebra t s v p r ht hs hv hp hr
    (rrT_bound hq).2 (cubic_square hq) h1 hpA hrB
  exact ⟨hf,hl⟩

private def pMB (t v : ℝ) : ℝ :=
  (1 - 6*t + 22*t^3 - 6*t^5 - t^6) + 9*t*(1 - 7*t + 10*t^2 + 7*t^3 + t^4)*v

private def pCB (v : ℝ) : ℝ :=
  1 + 6*v + 15*v^2 - 4*v^3 + 9*v^4

private def pKB (t v : ℝ) : ℝ :=
  t^2*(t^2+2*t-1)*(t^2+5*t-1)
    - t*(t^6+5*t^5-8*t^4-38*t^3+8*t^2+5*t-1)*v
    + (t^8+9*t^7+25*t^6+24*t^5-6*t^4-24*t^3+25*t^2-9*t+1)*v^2
    - 9*t*(t^2+3*t-1)*(t^4+7*t^3+9*t^2-7*t+1)*v^3

private theorem pB_reduce_B (t s v : ℝ) :
    pB t s - 4*pMB t v =
      2*pD t*(18*t*pG t*v + pN t - pH t*s) +
        (1 - t^2)*(s^2 - (pD t)^2 - 4*t^2) := by
  simp only [pB,pD,pMB,pG,pN,pH]
  ring

private theorem elimination_factor_B (t v : ℝ) :
    v^3*(pMB t v)^2 - pCB v*t^3*pMB t v + 125*v^3*t^6 =
      pF t v * pKB t v := by
  simp only [pMB,pCB,pKB,pF,pG,pN,pJ]
  ring

private theorem quotient_polynomial_B (t s v Q : ℝ)
    (ht : 0 < t)
    (hf : pF t v=0)
    (hl : 18*t*pG t*v+pN t=pH t*s)
    (hcs : s^2=(pD t)^2+4*t^2)
    (hB : pB t s=4*t^3*Q) :
    v^3*Q^2-pCB v*Q+125*v^3=0 := by
  have hred : pB t s - 4*pMB t v = 0 := by
    calc
      pB t s - 4*pMB t v =
          2*pD t*(18*t*pG t*v+pN t-pH t*s) +
            (1-t^2)*(s^2-(pD t)^2-4*t^2) := pB_reduce_B t s v
      _ = 0 := by rw [hl,hcs]; ring
  have hBM : pB t s = 4*pMB t v := sub_eq_zero.mp hred
  have hQM : t^3*Q = pMB t v := by
    apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
    calc
      4*(t^3*Q) = 4*t^3*Q := by ring
      _ = pB t s := hB.symm
      _ = 4*pMB t v := hBM
      _ = 4*(pMB t v) := by ring
  have hfactor :
      v^3*(pMB t v)^2 - pCB v*t^3*pMB t v + 125*v^3*t^6 = 0 := by
    calc
      v^3*(pMB t v)^2 - pCB v*t^3*pMB t v + 125*v^3*t^6 =
          pF t v * pKB t v := elimination_factor_B t v
      _ = 0 := by rw [hf]; ring
  have hscaled :
      t^6*(v^3*Q^2-pCB v*Q+125*v^3) =
        v^3*(pMB t v)^2 - pCB v*t^3*pMB t v + 125*v^3*t^6 := by
    rw [show t^6*(v^3*Q^2-pCB v*Q+125*v^3) =
        v^3*(t^3*Q)^2 - pCB v*t^3*(t^3*Q) + 125*v^3*t^6 by ring]
    rw [hQM]
  have hzero : t^6*(v^3*Q^2-pCB v*Q+125*v^3)=0 := by
    rw [hscaled, hfactor]
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 6 ht.ne')

theorem product_identity_b (q : ℝ) (hq : domain q) :
    (f (q^3) / f (q^15)) ^ 6 / q^3 +
        125 / ((f (q^3) / f (q^15)) ^ 6 / q^3) =
      ((f q * f (q^5) / (f (q^3) * f (q^15))) ^ 2 / q)^3 +
        6 * ((f q * f (q^5) / (f (q^3) * f (q^15))) ^ 2 / q)^2 +
        15 * ((f q * f (q^5) / (f (q^3) * f (q^15))) ^ 2 / q) - 4 +
        9 / ((f q * f (q^5) / (f (q^3) * f (q^15))) ^ 2 / q) := by
  let Q : ℝ := (f (q^3) / f (q^15))^6/q^3
  let v : ℝ := rrV q
  let r : ℝ := (f q*f (q^5)/(f (q^3)*f (q^15)))^2/q
  change Q+125/Q=r^3+6*r^2+15*r-4+9/r
  have hf0 := f_pos hq
  have hf3 := f_pos (dom_pow hq 3 (by decide))
  have hf5 := f_pos (domPow hq)
  have hf15 := f_pos (dom_pow hq 15 (by decide))
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    exact div_pos (pow_pos (div_pos hf3 hf15) 6) (pow_pos hq.1 3)
  have hv_pos : 0 < v := by
    simpa only [v] using rrV_pos hq
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact div_pos
      (pow_pos (div_pos (mul_pos hf0 hf5) (mul_pos hf3 hf15)) 2) hq.1
  have hQ_formula : Q=f (q^3)^6/(q^3*f (q^15)^6) := by
    dsimp only [Q]
    rw [div_pow]
    field_simp [hq.1.ne',hf15.ne'] <;> ring
  have hB : pB (rrT q) (rrS q)=4*(rrT q)^3*Q := by
    rw [hQ_formula]
    exact B_eval hq
  obtain ⟨hf_raw,hl_raw⟩ := rr_algebra hq
  have hf : pF (rrT q) v=0 := by simpa only [v] using hf_raw
  have hl : 18*rrT q*pG (rrT q)*v+pN (rrT q)=pH (rrT q)*rrS q := by
    simpa only [v] using hl_raw
  have hcs : (rrS q)^2=(pD (rrT q))^2+4*(rrT q)^2 := cubic_square hq
  have hpoly : v^3*Q^2-pCB v*Q+125*v^3=0 :=
    quotient_polynomial_B (rrT q) (rrS q) v Q (rrT_pos hq) hf hl hcs hB
  have hmiddle : v^3*Q^2+125*v^3=pCB v*Q := by
    linear_combination hpoly
  have hrat : Q+125/Q=1/v^3+6/v^2+15/v-4+9*v := by
    have hmul :
        (Q+125/Q)*(Q*v^3)=(1/v^3+6/v^2+15/v-4+9*v)*(Q*v^3) := by
      calc
        (Q+125/Q)*(Q*v^3) = v^3*Q^2+125*v^3 := by
          field_simp [hQ_pos.ne'] <;> ring
        _ = pCB v*Q := hmiddle
        _ = (1/v^3+6/v^2+15/v-4+9*v)*(Q*v^3) := by
          unfold pCB
          field_simp [hv_pos.ne'] <;> ring
    exact mul_right_cancel₀ (mul_ne_zero hQ_pos.ne' (pow_ne_zero 3 hv_pos.ne')) hmul
  have hvr : v*r=1 := by
    dsimp only [v,r,rrV]
    field_simp [hq.1.ne',hf0.ne',hf3.ne',hf5.ne',hf15.ne'] <;> ring
  have hvR : v=1/r := by
    apply (eq_div_iff hr_pos.ne').2
    exact hvr
  have hRv : r=1/v := by
    apply (eq_div_iff hv_pos.ne').2
    simpa only [mul_comm] using hvr
  calc
    Q+125/Q = 1/v^3+6/v^2+15/v-4+9*v := hrat
    _ = r^3+6*r^2+15*r-4+9/r := by
      rw [hvR]
      field_simp [hr_pos.ne'] <;> ring

end



end RNotes.P2M.PartI.Lemma1572AAux


