-- Prove2me | Definitions.hex_1f.hex_19.Def_RNotes_PartI_Chapter15_Entry_15_6_3
-- name    : RNotes_PartI_Chapter15_Entry_15_6_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:56:51.252251+00:00
-- url     : https://prove2.me/theorems/1f19a2ba-cb1b-5724-b087-46cc63c1ebbd
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_6_3
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_6_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 43 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_6_3 of the rnote repository at 10f18208.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 15.6.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.6.3.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_6_3` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_6_3

open RNotes RNotes.PartI.Chapter15

open Filter Set MeasureTheory intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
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

private theorem u_lt_one {q : ℝ} (hq : domain q) : u q < 1 := by
  linarith [gap_pos hq, sq_nonneg (u q)]

private def K (q : ℝ) : ℝ := f q^5/(q*f (q^5))
private def dU (q : ℝ) : ℝ := u q*K q/5
private def A (q : ℝ) : ℝ := mu q*Real.sqrt (mu q)*K q
private def B (q : ℝ) : ℝ := K q/Real.sqrt (mu q)
private def H (q : ℝ) : ℝ := 10*(Real.sqrt (mu q)*(u q+(u q)⁻¹))

private theorem K_pos {q : ℝ} (hq : domain q) : 0 < K q := by
  unfold K
  exact div_pos (pow_pos (f_pos hq) _) (mul_pos hq.1 (f_pos (domPow hq)))

private theorem dU_pos {q : ℝ} (hq : domain q) : 0 < dU q := by
  unfold dU
  exact div_pos (mul_pos (u_pos hq) (K_pos hq)) (by norm_num)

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

private theorem dom_near {q : ℝ} (hq : domain q) :
    ∀ᶠ t : ℝ in 𝓝 q, domain t := isOpen_Ioo.mem_nhds hq

private theorem mu_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt mu ((mu q)^2*(u q+(u q)⁻¹)*K q/5) q := by
  let g : ℝ → ℝ := fun t => (u t)⁻¹-1-u t
  have hu := u_deriv hq
  have hg : HasDerivAt g (-dU q/(u q)^2-dU q) q :=
    (((hu.inv (u_pos hq).ne').sub_const 1).sub hu)
  have hgval : g q = (mu q)⁻¹ := (mu_eq hq).symm
  have hg0 : g q ≠ 0 := by rw [hgval]; exact inv_ne_zero (mu_pos hq).ne'
  have he : mu =ᶠ[𝓝 q] (fun t => (g t)⁻¹) := by
    filter_upwards [dom_near hq] with t ht
    change mu t = ((u t)⁻¹-1-u t)⁻¹
    rw [← mu_eq ht, inv_inv]
  have hd : HasDerivAt mu (-(-dU q/(u q)^2-dU q)/(g q)^2) q :=
    (hg.inv hg0).congr_of_eventuallyEq he
  have hval : -(-dU q/(u q)^2-dU q)/(g q)^2 =
      (mu q)^2*(u q+(u q)⁻¹)*K q/5 := by
    rw [hgval]
    unfold dU
    field_simp [(u_pos hq).ne', (mu_pos hq).ne'] <;> ring
  rwa [hval] at hd

private theorem H_deriv {q : ℝ} (hq : domain q) : HasDerivAt H (5*A q-B q) q := by
  let m := mu q
  let v := u q+(u q)⁻¹
  let w := u q-(u q)⁻¹
  let s := Real.sqrt m
  have hm : 0 < m := mu_pos hq
  have hs : 0 < s := Real.sqrt_pos.2 hm
  have hs2 : s^2=m := Real.sq_sqrt hm.le
  have hu0 := (u_pos hq).ne'
  have hw : w = -(1+1/m) := by
    dsimp [w,m]
    rw [one_div, mu_eq hq]
    ring
  have hv2 : v^2=w^2+4 := by
    dsimp [v,w]
    field_simp [hu0] <;> ring
  have hvd : HasDerivAt (fun t => u t+(u t)⁻¹) (w*K q/5) q := by
    have hd := (u_deriv hq).add ((u_deriv hq).inv hu0)
    have he : dU q+(-dU q/(u q)^2)=w*K q/5 := by
      dsimp [w,dU]
      field_simp [hu0] <;> ring
    rwa [he] at hd
  have hd : HasDerivAt H
      (10*((m^2*v*K q/5/(2*s))*v+s*(w*K q/5))) q :=
    (((mu_deriv hq).sqrt hm.ne').mul hvd).const_mul 10
  have he : 10*((m^2*v*K q/5/(2*s))*v+s*(w*K q/5)) = 5*A q-B q := by
    calc
      _ = K q/s*(m^2*v^2+2*s^2*w) := by field_simp [hs.ne'] <;> ring
      _ = K q/s*(5*m^2-1) := by
        rw [hs2, hv2, hw]
        field_simp [hm.ne'] <;> ring
      _ = 5*A q-B q := by
        change K q/s*(5*m^2-1) = 5*(m*s*K q)-K q/s
        field_simp [hs.ne'] <;> (linear_combination -5*m*K q*hs2)
  rwa [he] at hd

private theorem f_cont {q : ℝ} (hq : domain q) : ContinuousAt f q := by
  have hd := hasDerivAt_movingProduct 1 1 (by decide) (by decide) (disk hq)
  have hc := hd.real_of_complex.continuousAt
  first | (have hsimpa_aux := hc; simp only [movingProduct, pow_one, f, ContinuousAt] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hc; simp only [movingProduct, pow_one, f, ContinuousAt] at hsimpa_aux ⊢; exact hsimpa_aux)
        | exact hc
        | (delta movingProduct; simpa only [movingProduct, pow_one, f, ContinuousAt] using hc)
        | (delta pow_one; simpa only [movingProduct, pow_one, f, ContinuousAt] using hc)
        | (delta f; simpa only [movingProduct, pow_one, f, ContinuousAt] using hc)
        | (delta ContinuousAt; simpa only [movingProduct, pow_one, f, ContinuousAt] using hc)
        | simpa only [movingProduct, pow_one, f, ContinuousAt] using hc

private theorem K_cont {q : ℝ} (hq : domain q) : ContinuousAt K q := by
  have hc : ContinuousAt (fun t : ℝ => t^5) q := by fun_prop
  have hp : ContinuousAt (fun t : ℝ => f (t^5)) q :=
    ContinuousAt.comp' (f := fun t : ℝ => t^5) (x := q) (f_cont (domPow hq)) hc
  have hd : ContinuousAt (fun t : ℝ => t*f (t^5)) q :=
    continuousAt_id.mul hp
  exact ((f_cont hq).pow 5).div hd (mul_ne_zero hq.1.ne' (f_pos (domPow hq)).ne')

private theorem dU_cont {q : ℝ} (hq : domain q) : ContinuousAt dU q :=
  ((u_deriv hq).continuousAt.mul (K_cont hq)).div_const 5

private theorem A_cont {q : ℝ} (hq : domain q) : ContinuousAt A q := by
  have hm := (mu_deriv hq).continuousAt
  exact (hm.mul hm.sqrt).mul (K_cont hq)

private theorem B_cont {q : ℝ} (hq : domain q) : ContinuousAt B q :=
  (K_cont hq).div (mu_deriv hq).continuousAt.sqrt (Real.sqrt_pos.2 (mu_pos hq)).ne'

private theorem u_mono : MonotoneOn u (Ioo (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · exact fun x hx => (u_deriv hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    exact fun x hx => (u_deriv hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]
    intro x hx
    rw [(u_deriv hx).deriv]
    exact (dU_pos hx).le

-- A finite-interval exhaustion proves endpoint integrability without assuming
-- that the totalized integral agrees with an improper integral.
private theorem endpoint_integrable (g : ℝ → ℝ) (a b M : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hM : 0 ≤ M)
    (hc : ∀ t, domain t → ContinuousAt g t)
    (hbound : ∀ t ∈ Ioo a b, 0 ≤ g t ∧ g t ≤ M*dU t) :
    IntervalIntegrable g volume a b := by
  let l : ℕ → ℝ := fun n => a+(b-a)/((n:ℝ)+3)
  let r : ℕ → ℝ := fun n => b-(b-a)/((n:ℝ)+3)
  have hends (n : ℕ) : a < l n ∧ l n ≤ r n ∧ r n < b := by
    have hden : 0 < (n:ℝ)+3 := by positivity
    have hp : 0 < (b-a)/((n:ℝ)+3) := div_pos (sub_pos.mpr hab) hden
    have hm : 2*((b-a)/((n:ℝ)+3)) ≤ b-a := by
      have hh : (b-a)/((n:ℝ)+3) ≤ (b-a)/2 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) (by linarith [show 0 ≤ (n:ℝ) by positivity])
      linarith
    dsimp [l,r]
    exact ⟨by linarith,by linarith,by linarith⟩
  have hdom (n : ℕ) (t : ℝ) (ht : t ∈ Icc (l n) (r n)) : domain t :=
    ⟨ha.trans_lt ((hends n).1.trans_le ht.1),
      (ht.2.trans_lt (hends n).2.2).trans_le hb⟩
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+3) atTop atTop := by
    apply tendsto_atTop.2
    intro c
    obtain ⟨N,hN⟩ := exists_nat_gt c
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hzero : Tendsto (fun n : ℕ => (b-a)/((n:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hl : Tendsto l atTop (𝓝 a) := by
    simpa only [l,add_zero] using tendsto_const_nhds.add hzero
  have hr : Tendsto r atTop (𝓝 b) := by
    simpa only [r,sub_zero] using tendsto_const_nhds.sub hzero
  have hgi (n : ℕ) : IntervalIntegrable g volume (l n) (r n) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hends n).2.1]
    exact fun t ht => (hc t (hdom n t ht)).continuousWithinAt
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded
    (I := M) (a := l) (b := r)
    (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hends n).2.1).1 (hgi n)) hl hr
  apply Eventually.of_forall
  intro n
  have hle := (hends n).2.1
  have hdi : IntervalIntegrable dU volume (l n) (r n) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hle]
    exact fun t ht => (dU_cont (hdom n t ht)).continuousWithinAt
  have hni : IntervalIntegrable (fun t => ‖g t‖) volume (l n) (r n) := (hgi n).norm
  have hm := intervalIntegral.integral_mono_on hle hni (hdi.const_mul M)
    (fun t ht => by
      have hh := hbound t ⟨(hends n).1.trans_le ht.1, ht.2.trans_lt (hends n).2.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
      exact hh.2)
  have hf : (∫ t in l n..r n, dU t) = u (r n)-u (l n) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hdi
    rw [uIcc_of_le hle]
    exact fun t ht => u_deriv (hdom n t ht)
  rw [intervalIntegral.integral_const_mul, hf] at hm
  rw [← intervalIntegral.integral_of_le hle]
  exact hm.trans (by
    have h1 := u_lt_one (hdom n (r n) ⟨hle,le_rfl⟩)
    have h2 := u_pos (hdom n (l n) ⟨le_rfl,hle⟩)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show u (r n)-u (l n) ≤ 1 by linarith) hM)

private theorem A_integrable {q : ℝ} (hq : domain q) :
    IntervalIntegrable A volume 0 q := by
  let M := (1-u q-(u q)^2)⁻¹
  have hM : 0 < M := inv_pos.mpr (gap_pos hq)
  apply endpoint_integrable A 0 q (5*M*(1+M)) le_rfl hq.1 hq.2.le (by positivity)
    (fun t ht => A_cont ht)
  intro t ht
  have htd : domain t := ⟨ht.1, ht.2.trans hq.2⟩
  have hu := u_pos htd
  have hm := mu_pos htd
  have hk := K_pos htd
  have hle := u_mono htd hq ht.2.le
  have hgap : 1-u q-(u q)^2 ≤ 1-u t-(u t)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hu.le (u_pos hq).le)]
  have hratio : mu t/u t ≤ M := by
    have he : mu t/u t = (1-u t-(u t)^2)⁻¹ := by
      rw [gap_eq htd]
      field_simp [hu.ne',hm.ne'] <;> ring
    rw [he]
    exact (inv_le_inv₀ (gap_pos htd) (gap_pos hq)).2 hgap
  have hmu : mu t ≤ M := by
    have h := (div_le_iff₀ hu).1 hratio
    exact h.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (u_lt_one htd).le hM.le)
  have hsqrt : Real.sqrt (mu t) ≤ 1+M := by
    have hs := Real.sq_sqrt hm.le
    nlinarith [sq_nonneg (Real.sqrt (mu t)-1)]
  have hmul : mu t ≤ M*u t := (div_le_iff₀ hu).1 hratio
  constructor
  · unfold A
    positivity
  · unfold A dU
    calc
      mu t*Real.sqrt (mu t)*K t ≤ (M*u t)*(1+M)*K t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hmul hsqrt (Real.sqrt_nonneg _) (by positivity)) hk.le
      _ = 5*M*(1+M)*(u t*K t/5) := by ring

private theorem B_integrable {q : ℝ} (hq : domain q) :
    IntervalIntegrable B volume q 1 := by
  have hqU := u_pos hq
  apply endpoint_integrable B q 1 (5/(u q)^2) hq.1.le hq.2 le_rfl (by positivity)
    (fun t ht => B_cont ht)
  intro t ht
  have htd : domain t := ⟨hq.1.trans ht.1,ht.2⟩
  have hu := u_pos htd
  have hm := mu_pos htd
  have hk := K_pos htd
  have hs := Real.sqrt_pos.2 hm
  have hle := u_mono hq htd ht.1.le
  have hmu : u t ≤ mu t := by
    have hh : u t/mu t ≤ 1 := by
      rw [← gap_eq htd]
      linarith [sq_nonneg (u t)]
    simpa only [one_mul] using (div_le_iff₀ hm).1 hh
  have hsqrt : u q ≤ Real.sqrt (mu t) := by
    have hu2 : (u q)^2 ≤ u q := by nlinarith [mul_nonneg hqU.le (sub_nonneg.mpr (u_lt_one hq).le)]
    have hh := Real.sqrt_le_sqrt (hu2.trans (hle.trans hmu))
    rwa [Real.sqrt_sq_eq_abs,abs_of_pos hqU] at hh
  have hprod : (u q)^2 ≤ u t*Real.sqrt (mu t) := by
    simpa only [pow_two] using mul_le_mul hle hsqrt hqU.le hu.le
  constructor
  · unfold B
    exact div_nonneg hk.le hs.le
  · unfold B dU
    have h := mul_le_mul_of_nonneg_left hprod hk.le
    apply (div_le_iff₀ hs).2
    have hq2 : 0 < (u q)^2 := pow_pos hqU _
    -- Clear the fixed positive denominator in the actual goal.
    calc
      K t ≤ (u t*Real.sqrt (mu t)*K t)/(u q)^2 := by
        apply (le_div_iff₀ hq2).2
        nlinarith [h]
      _ = (5/(u q)^2*(u t*K t/5))*Real.sqrt (mu t) := by ring

private theorem A_eq {q : ℝ} (hq : domain q) :
    A q = Real.rpow (mu q) (3/2)*f q^5/(q*f (q^5)) := by
  have he : Real.rpow (mu q) (3/2) = mu q*Real.sqrt (mu q) := by
    change (mu q)^((3:ℝ)/2) = mu q*Real.sqrt (mu q)
    rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add (mu_pos hq),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [he]
  unfold A K
  ring

private theorem B_eq {q : ℝ} (hq : domain q) :
    B q = Real.rpow (mu q) (-1/2)*f q^5/(q*f (q^5)) := by
  have he : Real.rpow (mu q) (-1/2) = (Real.sqrt (mu q))⁻¹ := by
    change (mu q)^((-1:ℝ)/2) = (Real.sqrt (mu q))⁻¹
    rw [show (-1/2:ℝ)=-(1/2) by ring, Real.rpow_neg (mu_pos hq).le,
      ← Real.sqrt_eq_rpow]
  rw [he]
  unfold B K
  ring

private theorem integral_A {q : ℝ} (hq : domain q) :
    (∫ t in (0:ℝ)..q, A t) =
      ∫ t in (0:ℝ)..q, Real.rpow (mu t) (3/2)*f t^5/(t*f (t^5)) := by
  rw [intervalIntegral.integral_of_le hq.1.le, intervalIntegral.integral_of_le hq.1.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact A_eq ⟨ht.1,ht.2.trans_lt hq.2⟩

private theorem integral_B {q : ℝ} (hq : domain q) :
    (∫ t in q..(1:ℝ), B t) =
      ∫ t in q..(1:ℝ), Real.rpow (mu t) (-1/2)*f t^5/(t*f (t^5)) := by
  rw [intervalIntegral.integral_of_le hq.2.le, intervalIntegral.integral_of_le hq.2.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact B_eq ⟨hq.1.trans ht.1,ht.2⟩

private theorem H_diff {a b : ℝ} (ha : domain a) (hb : domain b) :
    H b-H a = 5*(∫ t in a..b, A t)-(∫ t in a..b, B t) := by
  have hIA := (A_integrable ha).symm.trans (A_integrable hb)
  have hIB := (B_integrable ha).trans (B_integrable hb).symm
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := H) (f' := fun t => 5*A t-B t)
    (a := a) (b := b) (fun t ht => H_deriv (by
      rw [uIcc] at ht
      exact ⟨(lt_min ha.1 hb.1).trans_le ht.1,
        ht.2.trans_lt (max_lt ha.2 hb.2)⟩)) ((hIA.const_mul 5).sub hIB)
  rw [intervalIntegral.integral_sub (hIA.const_mul 5) hIB,
    intervalIntegral.integral_const_mul] at hh
  exact hh.symm

/-- Entry 15.6.3: `entry_15_6_3` holds for all parameters. -/
theorem entry_15_6_3  : RNotes.PartI.Chapter15.entry_15_6_3  := by
  unfold RNotes.PartI.Chapter15.entry_15_6_3
  let a : ℝ := 1/2
  have ha : domain a := by constructor <;> norm_num [a]
  refine ⟨H a-5*(∫ t in (0:ℝ)..a, A t)-(∫ t in a..(1:ℝ), B t), ?_⟩
  intro q hq
  have hd := H_diff ha hq
  have hIA := (A_integrable ha).symm.trans (A_integrable hq)
  have hIB := (B_integrable ha).trans (B_integrable hq).symm
  have h1 := intervalIntegral.integral_add_adjacent_intervals (A_integrable ha) hIA
  have h2 := intervalIntegral.integral_add_adjacent_intervals hIB (B_integrable hq)
  have he : H q = H a-5*(∫ t in (0:ℝ)..a, A t)-(∫ t in a..(1:ℝ), B t) +
      5*(∫ t in (0:ℝ)..q, A t)+(∫ t in q..(1:ℝ), B t) := by
    linarith
  rw [integral_A hq, integral_B hq] at he
  have hs : Real.sqrt (mu q) ≠ 0 := (Real.sqrt_pos.2 (mu_pos hq)).ne'
  -- The statement at the new pin has two separate interval integrals.
  change u q + (u q)⁻¹ = 1/(10*Real.sqrt (mu q)) *
    (H a-5*(∫ t in (0:ℝ)..a, A t)-(∫ t in a..(1:ℝ), B t) +
      5*(∫ t in (0:ℝ)..q, Real.rpow (mu t) (3/2)*f t^5/(t*f (t^5))) +
      (∫ t in q..(1:ℝ), Real.rpow (mu t) (-1/2)*f t^5/(t*f (t^5))))
  rw [← he]
  unfold H
  field_simp [hs] <;> ring


/-- The two endpoint integrals in Entry 15.6.3 are interval integrable.
The endpoint values do not affect interval integrability for Lebesgue measure. -/
theorem entry_15_6_3_integrable {q : ℝ} (hq : domain q) :
    IntervalIntegrable
      (fun t : ℝ => Real.rpow (mu t) (3 / 2 : ℝ) * f t ^ 5 / (t * f (t ^ 5)))
      volume 0 q ∧
    IntervalIntegrable
      (fun t : ℝ => Real.rpow (mu t) (-1 / 2 : ℝ) * f t ^ 5 / (t * f (t ^ 5)))
      volume q 1 := by
  constructor
  · apply (A_integrable hq).congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le hq.1.le] at ht
    exact A_eq ⟨ht.1, ht.2.trans hq.2⟩
  · apply (B_integrable hq).congr_uIoo
    intro t ht
    rw [Set.uIoo_of_le hq.2.le] at ht
    exact B_eq ⟨hq.1.trans ht.1, ht.2⟩

end

end RNotes.PartI.Chapter15.Entry_15_6_3


