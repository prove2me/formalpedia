-- Prove2me | Definitions.hex_c7.hex_dd.Def_RNotes_PartI_Chapter15_Entry_15_6_1
-- name    : RNotes_PartI_Chapter15_Entry_15_6_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:23:27.492505+00:00
-- url     : https://prove2.me/theorems/c7dd05db-c599-5bfd-9bcd-0df62b69f8dc
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_6_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 57 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_6_1 of the rnote repository at 10f18208.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 15.6.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.6.1.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_6_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_6_1

open RNotes RNotes.PartI.Chapter15
open Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open RNotes.PartI.Chapter02 (qPochR qPochR_pos qPochR_multipliable)

noncomputable section

private abbrev fm := RNotes.PartI.Chapter03.fm
private abbrev FC := RNotes.PartI.Chapter03.F
private abbrev LC := RNotes.PartI.Chapter03.lambert
private abbrev UR := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR

private theorem abs_disk (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    |t| < 1 := by rwa [abs_of_nonneg h0]

private theorem complex_disk (t : ℝ) (h : |t| < 1) :
    ‖(t : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

private theorem fifth_domain (t : ℝ) (h : domain t) : domain (t^5) :=
  ⟨pow_pos h.1 _,pow_lt_one₀ h.1.le h.2 (by decide)⟩

private theorem f_eq_real (t : ℝ) (h : |t| < 1) :
    f t = qPochR t t := by
  have hc := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h
  unfold f
  rw [← hc,Complex.ofReal_re]

private theorem f_cast (t : ℝ) (h : |t| < 1) :
    (f t : ℂ) = fm (t : ℂ) := by
  rw [f_eq_real t h]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t h

private theorem f_pos (t : ℝ) (h : |t| < 1) : 0 < f t := by
  rw [f_eq_real t h]
  exact qPochR_pos t t h h

private theorem f_pos_dom (t : ℝ) (h : domain t) : 0 < f t :=
  f_pos t (abs_disk t h.1.le h.2)

private theorem f5_cast (t : ℝ) (h : domain t) :
    (f (t^5) : ℂ) = fm ((t:ℂ)^5) := by
  have h5 := fifth_domain t h
  simpa only [Complex.ofReal_pow] using
    f_cast (t^5) (abs_disk _ h5.1.le h5.2)

private theorem f_cont (t : ℝ) (h : |t| < 1) : ContinuousAt f t := by
  have hd := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm
    (complex_disk t h)
  exact hd.real_of_complex.continuousAt

private theorem f_one : f 1 = 0 := by
  unfold f
  have hz : qPochhammerInfinity (1:ℂ) 1 = 0 := by
    unfold qPochhammerInfinity
    apply tprod_of_exists_eq_zero
    exact ⟨0,by simp [qPochhammerFactor]⟩
  simpa only [Complex.ofReal_one,Complex.zero_re] using congrArg Complex.re hz

private theorem FC_cast (t : ℝ) (h : domain t) :
    FC (t:ℂ) = (UR t:ℂ) := by
  have ha := abs_disk t h.1.le h.2
  exact (RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC _ (complex_disk t ha)).trans
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t ha).symm

private theorem u_eq_unit (t : ℝ) (h : domain t) :
    u t = Real.rpow t (1/5)*UR t := by
  have hc := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast t
    (abs_disk t h.1.le h.2)
  unfold RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC at hc
  change (UR t:ℂ) =
    qPochhammerInfinity (t:ℂ) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^4) ((t:ℂ)^5) /
    (qPochhammerInfinity ((t:ℂ)^2) ((t:ℂ)^5) *
      qPochhammerInfinity ((t:ℂ)^3) ((t:ℂ)^5)) at hc
  simp only [u,Complex.ofReal_pow]
  rw [← hc,Complex.ofReal_re]

private theorem u_eq_old (t : ℝ) (h : domain t) :
    u t = RNotes.PartI.Chapter02.R t := by
  rw [u_eq_unit t h]
  change t^((1:ℝ)/5)*RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR t =
    RNotes.PartI.Chapter02.R t
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit t h.1 h.2).symm

private theorem u_pos (t : ℝ) (h : domain t) : 0 < u t := by
  rw [u_eq_unit t h]
  exact mul_pos (Real.rpow_pos_of_pos h.1 _)
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_pos t
      (abs_disk t h.1.le h.2))

private theorem u5_cast (t : ℝ) (h : domain t) :
    ((u t^5 : ℝ) : ℂ) = (t:ℂ)*(FC (t:ℂ))^5 := by
  have hroot : (Real.rpow t (1/5))^5 = t := by
    change (t^((1:ℝ)/5))^5 = t
    exact RNotes.PartI.Chapter02.T1RRAnalytic.fifth_root t h.1
  rw [u_eq_unit t h,mul_pow,hroot]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,FC_cast t h]

/-! ## Differential equation of the auxiliary positive coordinate. -/

private def L (t : ℝ) : ℝ := (LC (t:ℂ)).re

private def S (t : ℝ) : ℝ := (u t)^5 + ((u t)^5)⁻¹

private theorem S_pos (t : ℝ) (h : domain t) : 0 < S t := by
  unfold S
  exact add_pos (pow_pos (u_pos t h) _) (inv_pos.mpr (pow_pos (u_pos t h) _))

private def w (t : ℝ) : ℝ := t * f (t^5)^6 / f t^6

private def v (t : ℝ) : ℝ := Real.sqrt t * f (t^5)^3 / f t^3

private theorem w_pos (t : ℝ) (h : domain t) : 0 < w t := by
  unfold w
  exact div_pos (mul_pos h.1 (pow_pos (f_pos_dom _ (fifth_domain t h)) _))
    (pow_pos (f_pos_dom t h) _)

private theorem v_pos (t : ℝ) (h : domain t) : 0 < v t := by
  unfold v
  exact div_pos (mul_pos (Real.sqrt_pos.2 h.1)
      (pow_pos (f_pos_dom _ (fifth_domain t h)) _))
    (pow_pos (f_pos_dom t h) _)

private theorem v_sq (t : ℝ) (h : domain t) : v t^2 = w t := by
  unfold v w
  rw [div_pow,mul_pow,Real.sq_sqrt h.1.le]
  field_simp [(f_pos_dom t h).ne'] <;> ring

/-- Use the real part of the complex Lambert sum, so no second
termwise-differentiation or Lambert convergence proof is needed. -/
private theorem f_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt f (-f t*L t/t) t := by
  have ha := abs_disk t h.1.le h.2
  have hn := complex_disk t ha
  have hd0 := RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_fm hn
  have hd : HasDerivAt fm (deriv fm (t:ℂ)) (t:ℂ) :=
    hd0.differentiableAt.hasDerivAt
  have hl : (t:ℂ)*deriv fm (t:ℂ) = -fm (t:ℂ)*LC (t:ℂ) :=
    RNotes.PartI.Chapter02.ProductDerivative.mul_deriv_fm hn
  rw [← f_cast t ha] at hl
  have he' : t*(deriv fm (t:ℂ)).re = -f t*L t := by
    simpa [L,Complex.mul_re,Complex.neg_re,Complex.neg_im] using
      congrArg Complex.re hl
  have hc : (deriv fm (t:ℂ)).re = -f t*L t/t := by
    apply (eq_div_iff h.1.ne').2
    simpa only [mul_comm] using he'
  have hr := hd.real_of_complex
  change HasDerivAt f (deriv fm (t:ℂ)).re t at hr
  rw [hc] at hr
  exact hr

private theorem f5_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt (fun y : ℝ => f (y^5))
      (-5*f (t^5)*L (t^5)/t) t := by
  have hp : HasDerivAt (fun y : ℝ => y^5) (5*t^4) t := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub] using (hasDerivAt_pow 5 t)
  have hh := (f_hasDerivAt (t^5) (fifth_domain t h)).comp
    (h := fun y : ℝ => y^5) t hp
  have he : (-f (t^5)*L (t^5)/t^5)*(5*t^4) =
      -5*f (t^5)*L (t^5)/t := by
    field_simp [h.1.ne'] <;> ring
  change HasDerivAt (fun y : ℝ => f (y^5))
    ((-f (t^5)*L (t^5)/t^5)*(5*t^4)) t at hh
  rwa [he] at hh

private theorem scalar_real (t : ℝ) (h : domain t) :
    1+6*(L t-5*L (t^5)) = t*S t*f (t^5)^5/f t := by
  have hn := complex_disk t (abs_disk t h.1.le h.2)
  have hn0 : (t:ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hc := RNotes.PartI.Chapter03.RRQuinticLambertBridge.scalar_identity
    (t:ℂ) hn hn0
  have hu : ((u t:ℂ)^5) = (t:ℂ)*(FC (t:ℂ))^5 := by
    simpa only [Complex.ofReal_pow] using u5_cast t h
  have hcast : ((t*S t*f (t^5)^5/f t : ℝ):ℂ) =
      (t:ℂ)*(1/((t:ℂ)*(FC (t:ℂ))^5)+(t:ℂ)*(FC (t:ℂ))^5)*
        fm ((t:ℂ)^5)^5/fm (t:ℂ) := by
    unfold S
    push_cast
    rw [hu, f5_cast t h, f_cast t (abs_disk t h.1.le h.2)]
    simp only [one_div]
    ring
  have hc' : ((t*S t*f (t^5)^5/f t : ℝ):ℂ) =
      1+6*(LC (t:ℂ)-5*LC ((t:ℂ)^5)) := hcast.trans hc
  have hr := congrArg Complex.re hc'
  have hL5 : (LC ((t:ℂ)^5)).re = L (t^5) := by
    simp only [L,Complex.ofReal_pow]
  simpa [Complex.add_re,Complex.sub_re,Complex.mul_re,L,hL5,
    ← Complex.ofReal_pow] using hr.symm

private theorem w_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt w (w t*S t*f (t^5)^5/f t) t := by
  let a := f t
  let b := f (t^5)
  let da := -a*L t/t
  let db := -5*b*L (t^5)/t
  have ha : HasDerivAt f da t := f_hasDerivAt t h
  have hb : HasDerivAt (fun y : ℝ => f (y^5)) db t := f5_hasDerivAt t h
  have ha0 : a ≠ 0 := (f_pos_dom t h).ne'
  have hb0 : b ≠ 0 := (f_pos_dom _ (fifth_domain t h)).ne'
  have hd := ((hasDerivAt_id t).mul (hb.pow 6)).div (ha.pow 6)
    (pow_ne_zero 6 ha0)
  have hc : HasDerivAt w
      (((b^6+t*(6*b^5*db))*a^6-t*b^6*(6*a^5*da))/(a^6)^2) t := by
    convert hd using 1 <;> (try rfl) <;> simp [w,a,b] <;> ring
  have he :
      ((b^6+t*(6*b^5*db))*a^6-t*b^6*(6*a^5*da))/(a^6)^2 =
        w t*S t*f (t^5)^5/f t := by
    calc
      _ = (w t/t)*(1+6*(L t-5*L (t^5))) := by
        unfold w
        dsimp only [a,b,da,db]
        field_simp [(f_pos_dom t h).ne',h.1.ne'] <;> ring
      _ = _ := by
        rw [scalar_real t h]
        field_simp [(f_pos_dom t h).ne',h.1.ne'] <;> ring
  rwa [he] at hc

/-! ## Algebraic primitive from the fifth-power identity. -/

private theorem w_inv (t : ℝ) (h : domain t) :
    (w t)⁻¹ = f t^6/(t*f (t^5)^6) := by
  unfold w
  field_simp [h.1.ne',(f_pos_dom t h).ne',
    (f_pos_dom _ (fifth_domain t h)).ne'] <;> ring

private theorem quintic_diff (t : ℝ) (h : domain t) :
    ((u t)^5)⁻¹-(u t)^5=11+(w t)⁻¹ := by
  have hh := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t h.1 h.2
  rw [← u_eq_old t h] at hh
  have h5 := fifth_domain t h
  have hf : RNotes.PartI.Chapter02.T1RRAnalytic.E t=f t :=
    (f_eq_real t (abs_disk t h.1.le h.2)).symm
  have hf5 : RNotes.PartI.Chapter02.T1RRAnalytic.E (t^5)=f (t^5) :=
    (f_eq_real _ (abs_disk _ h5.1.le h5.2)).symm
  rw [hf,hf5,← w_inv t h,one_div] at hh
  linarith only [hh]

private theorem S_sq (t : ℝ) (h : domain t) :
    S t^2=(11+(w t)⁻¹)^2+4 := by
  have hx := pow_ne_zero 5 (u_pos t h).ne'
  have hm : (u t)^5 * ((u t)^5)⁻¹ = 1 := mul_inv_cancel₀ hx
  calc
    _ = (((u t)^5)⁻¹-(u t)^5)^2+4 := by
      unfold S
      linear_combination 4*hm
    _ = _ := by rw [quintic_diff t h]

private def rad (t : ℝ) : ℝ := 125*w t+22+(w t)⁻¹

private def H (t : ℝ) : ℝ := 2*Real.sqrt (rad t)

private theorem rad_pos (t : ℝ) (h : domain t) : 0 < rad t := by
  have hw := w_pos t h
  unfold rad
  positivity

private theorem sqrt_rad (t : ℝ) (h : domain t) :
    Real.sqrt (rad t)=v t*S t := by
  have hh : (v t*S t)^2=rad t := by
    rw [mul_pow,v_sq t h,S_sq t h,rad]
    field_simp [(w_pos t h).ne'] <;> ring
  rw [← hh,Real.sqrt_sq (mul_nonneg (v_pos t h).le (S_pos t h).le)]

private theorem H_eq (t : ℝ) (h : domain t) : H t=2*v t*S t := by
  rw [H,sqrt_rad t h]
  ring

/-- Use a cube of the positive square root in the internal integrand.
The literal rpow denominator is recovered below on the closed interval. -/
private def I1 (t : ℝ) : ℝ := f t^8/f (t^5)^4/(Real.sqrt t)^3

private def I2 (t : ℝ) : ℝ := f (t^5)^8/f t^4*Real.sqrt t

private theorem rpow_three_halves (t : ℝ) (ht : 0 < t) :
    Real.rpow t (3/2) = (Real.sqrt t)^3 := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul ht.le]
  norm_num

private theorem H_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt H (125*I2 t-I1 t) t := by
  let dw := w t*S t*f (t^5)^5/f t
  have hw : HasDerivAt w dw t := w_hasDerivAt t h
  have hrad : HasDerivAt rad (125*dw-dw/(w t)^2) t := by
    have hadd := (hw.const_mul (125:ℝ)).add (hasDerivAt_const t (22:ℝ))
    have hh := hadd.add (hw.inv (w_pos t h).ne')
    convert hh using 1 <;> (try rfl) <;> simp [rad] <;> ring
  have hsqrt := (Real.hasDerivAt_sqrt (rad_pos t h).ne').comp (h := rad) t hrad
  have hh := hsqrt.const_mul (2:ℝ)
  have hcoef :
      2*(1/(2*Real.sqrt (rad t))*(125*dw-dw/(w t)^2)) =
        125*I2 t-I1 t := by
    calc
      _ = (125*v t-(v t^3)⁻¹)*f (t^5)^5/f t := by
        rw [sqrt_rad t h]
        dsimp only [dw]
        rw [← v_sq t h]
        field_simp [(v_pos t h).ne',(S_pos t h).ne',
          (f_pos_dom t h).ne'] <;> ring
      _ = _ := by
        unfold v I1 I2
        field_simp [(Real.sqrt_pos.2 h.1).ne',(f_pos_dom t h).ne',
          (f_pos_dom _ (fifth_domain t h)).ne'] <;> ring
  rw [hcoef] at hh
  first | (have hsimpa_aux := hh; simp only [H,Function.comp_def] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hh; simp only [H,Function.comp_def] at hsimpa_aux ⊢; exact hsimpa_aux) | exact hh | (delta H; simpa only [H,Function.comp_def] using hh) | (delta Function.comp_def; simpa only [H,Function.comp_def] using hh) | simpa only [H,Function.comp_def] using hh

/-! ## Endpoint bounds and genuine interval integrability. -/

/-- Every factor of the positive real Euler product lies in [0,1]. -/
private theorem factor_bounds (t : ℝ) (h : domain t) (n : ℕ) :
    0 ≤ 1-t*t^n ∧ 1-t*t^n ≤ 1 := by
  have hn : t^n ≤ 1 := pow_le_one₀ h.1.le h.2.le
  have hmul : t*t^n ≤ t := mul_le_of_le_one_right h.1.le hn
  have hp : 0 ≤ t*t^n := mul_nonneg h.1.le (pow_nonneg h.1.le _)
  exact ⟨sub_nonneg.mpr (hmul.trans h.2.le), sub_le_self _ hp⟩

private theorem f_le_first (t : ℝ) (h : domain t) : f t ≤ 1-t := by
  rw [f_eq_real t (abs_disk t h.1.le h.2)]
  have hb (n : ℕ) :
      (∏ k ∈ Finset.range (n+1), (1-t*t^k)) ≤ 1-t := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_of_le_one_right
          (Finset.prod_nonneg (fun k _ => (factor_bounds t h k).1))
          (factor_bounds t h (n+1)).2).trans ih
  have hm := qPochR_multipliable t t (abs_disk t h.1.le h.2)
  have ht : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1-t*t^k))
      atTop (𝓝 (qPochR t t)) := hm.hasProd.tendsto_prod_nat
  exact le_of_tendsto (ht.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hb)

private theorem f_le_five (t : ℝ) (h : domain t) : f t ≤ f (t^5) := by
  have h5 := fifth_domain t h
  have hab : t^5 ≤ t := by
    calc
      t^5 = t^4*t := by ring
      _ ≤ 1*t := mul_le_mul_of_nonneg_right (pow_le_one₀ h.1.le h.2.le) h.1.le
      _ = _ := one_mul _
  rw [f_eq_real t (abs_disk t h.1.le h.2),
      f_eq_real (t^5) (abs_disk _ h5.1.le h5.2)]
  have hm := qPochR_multipliable t t (abs_disk t h.1.le h.2)
  have hn := qPochR_multipliable (t^5) (t^5) (abs_disk _ h5.1.le h5.2)
  have ht : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1-t*t^k))
      atTop (𝓝 (qPochR t t)) := hm.hasProd.tendsto_prod_nat
  have hs : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1-t^5*(t^5)^k))
      atTop (𝓝 (qPochR (t^5) (t^5))) := hn.hasProd.tendsto_prod_nat
  apply le_of_tendsto_of_tendsto ht hs
  apply Eventually.of_forall
  intro n
  apply Finset.prod_le_prod
  · intro k _
    exact (factor_bounds t h k).1
  · intro k _
    have hk := pow_le_pow_left₀ h5.1.le hab k
    have he := mul_le_mul hab hk (pow_nonneg h5.1.le _) h.1.le
    linarith

private theorem I1_one : I1 1=0 := by
  simp [I1,f_one]

private theorem I1_bound (t : ℝ) (h : domain t) :
    0 ≤ I1 t ∧ I1 t ≤ (1-t)^4/(Real.sqrt t)^3 := by
  have ha := f_pos_dom t h
  have hb := f_pos_dom (t^5) (fifth_domain t h)
  have hs := Real.sqrt_pos.2 h.1
  have hr0 : 0 ≤ f t/f (t^5) := (div_pos ha hb).le
  have hr1 : f t/f (t^5) ≤ 1 := (div_le_one hb).2 (f_le_five t h)
  have hh : f t^8/f (t^5)^4 ≤ (1-t)^4 := by
    calc
      _ = f t^4*(f t/f (t^5))^4 := by
        rw [div_pow]
        ring
      _ ≤ f t^4*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) (pow_nonneg ha.le _)
      _ ≤ _ := by
        rw [mul_one]
        exact pow_le_pow_left₀ ha.le (f_le_first t h) _
  unfold I1
  exact ⟨by positivity, div_le_div_of_nonneg_right hh (pow_nonneg hs.le _)⟩

private theorem I1_cont (t : ℝ) (h : domain t) : ContinuousAt I1 t := by
  have h5 := fifth_domain t h
  have ha := f_cont t (abs_disk t h.1.le h.2)
  have hp : ContinuousAt (fun x : ℝ => x^5) t := continuousAt_id.pow 5
  have hb : ContinuousAt (fun x : ℝ => f (x^5)) t :=
    (f_cont (t^5) (abs_disk _ h5.1.le h5.2)).comp_of_eq hp rfl
  have hs : ContinuousAt (fun x : ℝ => Real.sqrt x) t :=
    Real.continuous_sqrt.continuousAt
  exact ((ha.pow 8).div (hb.pow 4)
      (pow_ne_zero _ (f_pos_dom _ h5).ne')).div (hs.pow 3)
    (pow_ne_zero _ (Real.sqrt_pos.2 h.1).ne')

private theorem I1_cont_on (q : ℝ) (h : domain q) :
    ContinuousOn I1 (Icc q 1) := by
  intro t ht
  by_cases he : t=1
  · subst t
    have hb : ∀ᶠ x in 𝓝[Icc q 1] (1:ℝ),
        0 ≤ I1 x ∧ I1 x ≤ (1-x)^4/(Real.sqrt x)^3 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_cases hx1 : x=1
      · subst x
        simp [I1_one]
      · exact I1_bound x
          ⟨h.1.trans_le hx.1,lt_of_le_of_ne hx.2 hx1⟩
    have hu0 : ContinuousAt (fun x : ℝ => (1-x)^4/(Real.sqrt x)^3) 1 :=
      ((continuousAt_const.sub continuousAt_id).pow 4).div
        (Real.continuous_sqrt.continuousAt.pow 3) (by norm_num)
    have hu : Tendsto (fun x : ℝ => (1-x)^4/(Real.sqrt x)^3)
        (𝓝[Icc q 1] 1) (𝓝 0) := by
      simpa using hu0.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto I1 (𝓝[Icc q 1] 1) (𝓝 (I1 1))
    rw [I1_one]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu (hb.mono fun _ hx => hx.1) (hb.mono fun _ hx => hx.2)
  · exact (I1_cont t ⟨h.1.trans_le ht.1,lt_of_le_of_ne ht.2 he⟩).continuousWithinAt

private theorem I2_cont_on (q : ℝ) (h : domain q) :
    ContinuousOn I2 (Icc 0 q) := by
  intro t ht
  have h0 : 0 ≤ t := ht.1
  have h1 : t < 1 := ht.2.trans_lt h.2
  have h5 : |t^5| < 1 := abs_disk _ (pow_nonneg h0 _)
    (pow_lt_one₀ h0 h1 (by decide))
  have ha := f_cont t (abs_disk t h0 h1)
  have hp : ContinuousAt (fun x : ℝ => x^5) t := continuousAt_id.pow 5
  have hb : ContinuousAt (fun x : ℝ => f (x^5)) t :=
    (f_cont (t^5) h5).comp_of_eq hp rfl
  have hs : ContinuousAt (fun x : ℝ => Real.sqrt x) t :=
    Real.continuous_sqrt.continuousAt
  exact (((hb.pow 8).div (ha.pow 4)
      (pow_ne_zero _ (f_pos t (abs_disk t h0 h1)).ne')).mul hs).continuousWithinAt

private theorem I1_integrable (q : ℝ) (h : domain q) :
    IntervalIntegrable I1 volume q 1 :=
  (I1_cont_on q h).intervalIntegrable_of_Icc h.2.le

private theorem I2_integrable (q : ℝ) (h : domain q) :
    IntervalIntegrable I2 volume 0 q :=
  (I2_cont_on q h).intervalIntegrable_of_Icc h.1.le

private theorem integral_I1_source (q : ℝ) (h : domain q) :
    (∫ t in q..1, f t^8/f (t^5)^4/Real.rpow t (3/2)) =
      ∫ t in q..1, I1 t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h.2.le] at ht
  change f t^8/f (t^5)^4/Real.rpow t (3/2) = I1 t
  rw [I1,rpow_three_halves t (h.1.trans_le ht.1)]

/-! ## A single constant works on the whole positive nome interval. -/

private theorem assembled (r q : ℝ) (hr : domain r) (hq : domain q) :
    H q = (H r-(∫ t in r..1, I1 t)-125*(∫ t in 0..r, I2 t))+
      (∫ t in q..1, I1 t)+125*(∫ t in 0..q, I2 t) := by
  have h1rq : IntervalIntegrable I1 volume r q :=
    (I1_integrable r hr).trans (I1_integrable q hq).symm
  have h2rq : IntervalIntegrable I2 volume r q :=
    (I2_integrable r hr).symm.trans (I2_integrable q hq)
  have hd (t : ℝ) (ht : t ∈ uIcc r q) :
      HasDerivAt H (125*I2 t-I1 t) t := by
    change min r q ≤ t ∧ t ≤ max r q at ht
    exact H_hasDerivAt t
      ⟨(lt_min hr.1 hq.1).trans_le ht.1,
        ht.2.trans_lt (max_lt hr.2 hq.2)⟩
  have hi : IntervalIntegrable (fun t : ℝ => 125*I2 t-I1 t) volume r q :=
    (h2rq.const_mul (125:ℝ)).sub h1rq
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_sub (h2rq.const_mul (125:ℝ)) h1rq,
    intervalIntegral.integral_const_mul] at hFTC
  have hA := intervalIntegral.integral_add_adjacent_intervals h1rq
    (I1_integrable q hq)
  have hB := intervalIntegral.integral_add_adjacent_intervals
    (I2_integrable r hr) h2rq
  linarith only [hFTC,hA,hB]

/-- Entry 15.6.1: `entry_15_6_1` holds for all parameters. -/
theorem entry_15_6_1  : RNotes.PartI.Chapter15.entry_15_6_1  := by
  unfold RNotes.PartI.Chapter15.entry_15_6_1
  let r : ℝ := 1/2
  have hr : domain r := by norm_num [domain,r]
  let C : ℝ := H r-(∫ t in r..1, I1 t)-125*(∫ t in 0..r, I2 t)
  refine ⟨C,?_⟩
  intro q hq
  change S q = (1/(2*Real.sqrt q))*f q^3/f (q^5)^3*
    (C+(∫ t in q..1, f t^8/f (t^5)^4/Real.rpow t (3/2))+
      125*(∫ t in 0..q, I2 t))
  rw [integral_I1_source q hq]
  have he : C+(∫ t in q..1, I1 t)+125*(∫ t in 0..q, I2 t)=H q :=
    (assembled r q hr hq).symm
  rw [he,H_eq q hq]
  unfold v
  field_simp [(Real.sqrt_pos.2 hq.1).ne',(f_pos_dom q hq).ne',
    (f_pos_dom _ (fifth_domain q hq)).ne'] <;> ring

/-- The two literal kernels in Entry 15.6.1 are interval integrable,
including their totalized values at the endpoints. -/
theorem entry_15_6_1_integrability (q : ℝ) (hq : domain q) :
    IntervalIntegrable
      (fun t : ℝ => f t ^ 8 / (f (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ)))
      volume q 1 ∧
    IntervalIntegrable
      (fun t : ℝ => f (t ^ 5) ^ 8 / f t ^ 4 * Real.sqrt t)
      volume 0 q := by
  refine ⟨?_, I2_integrable q hq⟩
  apply (intervalIntegrable_congr (f := I1)
    (g := fun t : ℝ => f t ^ 8 / (f (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ)))
    ?_).1 (I1_integrable q hq)
  intro t ht
  rw [uIoc_of_le hq.2.le] at ht
  change I1 t = f t ^ 8 / (f (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ))
  rw [I1, rpow_three_halves t (hq.1.trans ht.1), div_div]


end

end RNotes.PartI.Chapter15.Entry_15_6_1


