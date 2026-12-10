-- Prove2me | Definitions.hex_5c.hex_a8.Def_RNotes_PartI_Chapter15_Entry_15_8_1_d2
-- name    : RNotes_PartI_Chapter15_Entry_15_8_1_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:10:33.407224+00:00
-- url     : https://prove2.me/theorems/5ca8568b-72be-5e4c-9fdd-3a37e3da5139
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_8_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_8_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_8_1 of the rnote repository at 968ff9e5.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_cd.hex_61.Def_RNotes_PartI_Chapter15_Entry_15_8_1_Modular
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Definitions.hex_b0.hex_52.Def_RNotes_PartI_Chapter15_Entry_15_8_1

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

private theorem P_pos {x : ℝ} (hx : 0<x) (hxq : x<qStar) : 0<P (vNat x) := by
  have hx1 := hxq.trans qStar_lt_one
  have h := square_derivative hx hx1
  have hd := deriv_pos_on_branch hx hxq
  by_contra! hn
  have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J x)) hn
  linarith only [h,hm,pow_pos hd 2]

private lemma positive_square_eq {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a^2=b^2) :
    a=b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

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


