-- Prove2me | Definitions.hex_ca.hex_bc.Def_RNotes_PartI_Chapter15_Entry_15_6_1_d2
-- name    : RNotes_PartI_Chapter15_Entry_15_6_1_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:12:55.886284+00:00
-- url     : https://prove2.me/theorems/cabcefcf-895c-5dbd-8272-a82f65bf9a3a
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_6_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_6_1 of the rnote repository at 968ff9e5.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_fe.hex_68.Def_RNotes_PartI_Chapter03_RRQuinticLambertBridge
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Definitions.hex_c7.hex_dd.Def_RNotes_PartI_Chapter15_Entry_15_6_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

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

private theorem sqrt_rad (t : ℝ) (h : domain t) :
    Real.sqrt (rad t)=v t*S t := by
  have hh : (v t*S t)^2=rad t := by
    rw [mul_pow,v_sq t h,S_sq t h,rad]
    field_simp [(w_pos t h).ne'] <;> ring
  rw [← hh,Real.sqrt_sq (mul_nonneg (v_pos t h).le (S_pos t h).le)]

/-- Differential equation in the positive lambda coordinate. -/
theorem lambda_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt (fun x : ℝ => x * f (x^5)^6 / f x^6)
      (Real.sqrt t * f t^2 * f (t^5)^2 *
        Real.sqrt (125 * (t * f (t^5)^6 / f t^6)^3 +
          22 * (t * f (t^5)^6 / f t^6)^2 +
          (t * f (t^5)^6 / f t^6)) / t) t := by
  have hw := w_pos t h
  have ha := f_pos_dom t h
  have hb := f_pos_dom (t^5) (fifth_domain t h)
  have hs := Real.sqrt_pos.2 h.1
  have hsq : 125 * w t^3 + 22 * w t^2 + w t =
      (w t)^2 * rad t := by
    unfold rad
    field_simp [hw.ne'] <;> ring
  have hroot : Real.sqrt (125 * w t^3 + 22 * w t^2 + w t) =
      w t * (v t * S t) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg (w t)), Real.sqrt_sq hw.le,
      sqrt_rad t h]
  change HasDerivAt w
    (Real.sqrt t * f t^2 * f (t^5)^2 *
      Real.sqrt (125 * w t^3 + 22 * w t^2 + w t) / t) t
  rw [hroot]
  have hc : Real.sqrt t * f t^2 * f (t^5)^2 *
      (w t * (v t * S t)) / t = w t * S t * f (t^5)^5 / f t := by
    unfold v
    have hh : Real.sqrt t * Real.sqrt t = t := by
      rw [← pow_two, Real.sq_sqrt h.1.le]
    calc
      _ = (Real.sqrt t * Real.sqrt t) *
          (w t * S t * f (t^5)^5 / f t) / t := by
        field_simp [h.1.ne', ha.ne'] <;> ring
      _ = _ := by rw [hh]; field_simp [h.1.ne'] <;> ring
  rw [hc]
  exact w_hasDerivAt t h

end

end RNotes.PartI.Chapter15.Entry_15_6_1


