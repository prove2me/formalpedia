-- Prove2me | Definitions.hex_f8.hex_d0.Def_RNotes_PartI_Chapter14_Entry_14_4_2
-- name    : RNotes_PartI_Chapter14_Entry_14_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:57:54.691486+00:00
-- url     : https://prove2.me/theorems/f8d0962a-a2ca-595f-a607-d4a8447efbd5
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_4_2
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 50 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_4_2 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_d8.hex_23.Def_RNotes_PartI_Chapter03_CharacterLambertFive
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.4.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.4.2.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_4_2` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_4_2

open RNotes RNotes.PartI.Chapter14

open MeasureTheory Set intervalIntegral
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity)
open RNotes.PartI.Chapter02.ProductDerivative
open RNotes.PartI.Chapter03.CharacterLambertFive (character_lambert_five_core)

local notation "RR" => RNotes.PartI.Chapter14.R

private noncomputable def root5 (x : ℝ) : ℝ := x ^ (1 / 5 : ℝ)
private noncomputable def eReal (x : ℝ) : ℝ := (eulerFunction (x : ℂ)).re
private noncomputable def uReal (x : ℝ) : ℝ := (U (x : ℂ)).re
private noncomputable def kernel (x : ℝ) : ℝ :=
  eReal x ^ 5 / (eReal (root5 x) * x ^ (4 / 5 : ℝ))

private theorem abs_disk {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : |x| < 1 := by
  simpa only [abs_of_nonneg h0] using h1

private theorem complex_disk {x : ℝ} (hx : |x| < 1) : ‖(x : ℂ)‖ < 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hx

private theorem root5_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ root5 x :=
  Real.rpow_nonneg hx _

private theorem root5_lt_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : root5 x < 1 :=
  Real.rpow_lt_one h0 h1 (by norm_num)

private theorem root5_pow {x : ℝ} (hx : 0 ≤ x) : root5 x ^ 5 = x := by
  unfold root5
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem root5_zero : root5 0 = 0 := by
  unfold root5
  exact Real.zero_rpow (by norm_num)

private theorem RR_eq (x : ℝ) : RR x = root5 x * uReal x := by
  simp [RNotes.PartI.Chapter14.R, root5, uReal, U, residueProduct]

private theorem RR_zero : RR 0 = 0 := by rw [RR_eq, root5_zero, zero_mul]

-- Use the established real/complex product bridge, not an assumption that
-- arbitrary totalized complex infinite products have positive real part.
private theorem e_real_bridge (x : ℝ) (hx : |x| < 1) :
    (RNotes.PartI.Chapter02.qPochR x x : ℂ) = eulerFunction (x : ℂ) := by
  simpa [eulerFunction] using
    RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast x x hx

private theorem eReal_eq (x : ℝ) (hx : |x| < 1) :
    eReal x = RNotes.PartI.Chapter02.qPochR x x := by
  simpa only [eReal, Complex.ofReal_re] using
    (congrArg Complex.re (e_real_bridge x hx)).symm

private theorem eReal_cast (x : ℝ) (hx : |x| < 1) :
    (eReal x : ℂ) = eulerFunction (x : ℂ) := by
  rw [eReal_eq x hx]
  exact e_real_bridge x hx

private theorem eReal_pos (x : ℝ) (hx : |x| < 1) : 0 < eReal x := by
  rw [eReal_eq x hx]
  exact RNotes.PartI.Chapter02.qPochR_pos x x hx hx

private theorem u_real_bridge (x : ℝ) (hx : |x| < 1) :
    (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR x : ℂ) = U (x : ℂ) := by
  simpa [RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC, U, residueProduct] using
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast x hx

private theorem uReal_eq (x : ℝ) (hx : |x| < 1) :
    uReal x = RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR x := by
  simpa only [uReal, Complex.ofReal_re] using
    (congrArg Complex.re (u_real_bridge x hx)).symm

private theorem uReal_cast (x : ℝ) (hx : |x| < 1) :
    (uReal x : ℂ) = U (x : ℂ) := by
  rw [uReal_eq x hx]
  exact u_real_bridge x hx

private theorem uReal_pos (x : ℝ) (hx : |x| < 1) : 0 < uReal x := by
  rw [uReal_eq x hx]
  exact RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_pos x hx

private noncomputable def lam (z : ℂ) : ℂ :=
  movingLambertSum 1 5 z + movingLambertSum 4 5 z -
    movingLambertSum 2 5 z - movingLambertSum 3 5 z

-- Differentiate the four product factors directly. This also gives
-- differentiability at zero, without dividing by the base.
private theorem U_deriv_raw {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt U (U z * (-lam z)) z := by
  have h1 := hasDerivAt_residue_one hz
  have h2 := hasDerivAt_residue_two hz
  have h3 := hasDerivAt_residue_three hz
  have h4 := hasDerivAt_residue_four hz
  have hn2 := movingProduct_ne_zero 2 5 (by decide) (by decide) hz
  have hn3 := movingProduct_ne_zero 3 5 (by decide) (by decide) hz
  have hd := (h1.mul h4).div (h2.mul h3) (mul_ne_zero hn2 hn3)
  change HasDerivAt
    (fun w => (movingProduct 1 5 w * movingProduct 4 5 w) /
      (movingProduct 2 5 w * movingProduct 3 5 w))
    ((movingProduct 1 5 z * movingProduct 4 5 z) /
      (movingProduct 2 5 z * movingProduct 3 5 z) *
      (-(movingLambertSum 1 5 z + movingLambertSum 4 5 z -
        movingLambertSum 2 5 z - movingLambertSum 3 5 z))) z
  convert hd using 1 <;> (try rfl) <;> simp only [Pi.mul_apply, Pi.div_apply] <;>
    field_simp [hn2, hn3] <;> ring

private theorem U_deriv {z : ℂ} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt U
      (U z * ((eulerFunction z ^ 5 / eulerFunction (z ^ 5) - 1) /
        (5 * z))) z := by
  have h := character_lambert_five_core z hz
  change 5 * z * lam z = 1 - eulerFunction z ^ 5 / eulerFunction (z ^ 5) at h
  have hl : -lam z =
      (eulerFunction z ^ 5 / eulerFunction (z ^ 5) - 1) / (5 * z) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5 : ℂ) ≠ 0) hz0)).2
    linear_combination -h
  simpa only [hl] using U_deriv_raw hz

private theorem eReal_cont (x : ℝ) (hx : |x| < 1) :
    ContinuousAt eReal x := by
  exact (hasDerivAt_fm (complex_disk hx)).real_of_complex.continuousAt

private theorem uReal_cont (x : ℝ) (hx : |x| < 1) :
    ContinuousAt uReal x :=
  (U_deriv_raw (complex_disk hx)).real_of_complex.continuousAt

private theorem RR_cont (x : ℝ) (hx : |x| < 1) :
    ContinuousAt RR x := by
  have hfun : RR = fun t => root5 t * uReal t := funext RR_eq
  rw [hfun]
  exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).continuousAt.mul
    (uReal_cont x hx)

private theorem abs_disk_pow_five (x : ℝ) (hx : |x| < 1) : |x ^ 5| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)

private theorem uReal_deriv (x : ℝ) (hx : |x| < 1) (h0 : x ≠ 0) :
    HasDerivAt uReal
      (uReal x * ((eReal x ^ 5 / eReal (x ^ 5) - 1) / (5 * x))) x := by
  have h := U_deriv (complex_disk hx) (by exact_mod_cast h0 : (x : ℂ) ≠ 0)
  have hc :
      ((uReal x * ((eReal x ^ 5 / eReal (x ^ 5) - 1) / (5 * x)) : ℝ) : ℂ) =
        U (x : ℂ) * ((eulerFunction (x : ℂ) ^ 5 /
          eulerFunction ((x : ℂ) ^ 5) - 1) / (5 * (x : ℂ))) := by
    push_cast
    rw [uReal_cast x hx, eReal_cast x hx,
      eReal_cast (x ^ 5) (abs_disk_pow_five x hx)]
    push_cast <;> rfl
  rw [← hc] at h
  first | (have hsimpa_aux := h.real_of_complex; simp only [uReal, Complex.ofReal_re] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := h.real_of_complex; simp only [uReal, Complex.ofReal_re] at hsimpa_aux ⊢; exact hsimpa_aux)
        | exact h.real_of_complex
        | (delta uReal; simpa only [uReal, Complex.ofReal_re] using h.real_of_complex)
        | (delta Complex.ofReal_re; simpa only [uReal, Complex.ofReal_re] using h.real_of_complex)
        | simpa only [uReal, Complex.ofReal_re] using h.real_of_complex

-- The reciprocal dissection, specialized at the positive fifth root.
-- This identity is valid also at x = 0; no cancellation by x occurs.
private theorem defect_eq (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    1 - RR x - RR x ^ 2 =
      uReal x * (eReal (root5 x) / eReal (x ^ 5)) := by
  have hx := abs_disk h0 h1
  have hr := abs_disk (root5_nonneg h0) (root5_lt_one h0 h1)
  have hx5 := abs_disk_pow_five x hx
  have hp := root5_pow h0
  have hp25 : root5 x ^ 25 = x ^ 5 := by
    rw [show (25 : ℕ) = 5 * 5 by norm_num, pow_mul, hp]
  have hc := reciprocal_identity (root5 x : ℂ) (complex_disk hr)
  simp only [← Complex.ofReal_pow, hp, hp25] at hc
  rw [← eReal_cast (root5 x) hr, ← eReal_cast (x ^ 5) hx5,
    ← uReal_cast x hx] at hc
  have he : eReal (root5 x) = eReal (x ^ 5) *
      (1 / uReal x - root5 x - root5 x ^ 2 * uReal x) := by
    exact_mod_cast hc
  have heq : 1 / uReal x - root5 x - root5 x ^ 2 * uReal x =
      eReal (root5 x) / eReal (x ^ 5) := by
    apply (eq_div_iff (eReal_pos _ hx5).ne').2
    rw [mul_comm]
    exact he.symm
  rw [RR_eq]
  calc
    1 - root5 x * uReal x - (root5 x * uReal x) ^ 2 =
        uReal x * (1 / uReal x - root5 x - root5 x ^ 2 * uReal x) := by
      field_simp [(uReal_pos x hx).ne'] <;> ring
    _ = _ := by rw [heq]

private theorem RR_deriv (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt RR ((1 - RR x - RR x ^ 2) * kernel x / 5) x := by
  have hx := abs_disk h0.le h1
  have hr := abs_disk (root5_nonneg h0.le) (root5_lt_one h0.le h1)
  have hx5 := abs_disk_pow_five x hx
  have hU := uReal_deriv x hx h0.ne'
  have hpow : x ^ ((1 / 5 : ℝ) - 1) = root5 x / x := by
    rw [Real.rpow_sub h0, Real.rpow_one, root5]
  have hquot : root5 x / x = (x ^ (4 / 5 : ℝ))⁻¹ := by
    rw [← hpow, ← Real.rpow_neg h0.le]
    congr 1 <;> norm_num
  have hroot : HasDerivAt root5 ((1 / 5 : ℝ) * (root5 x / x)) x := by
    rw [← hpow]
    exact Real.hasDerivAt_rpow_const (Or.inl h0.ne')
  have hfun : root5 * uReal = RR := funext (fun t => (RR_eq t).symm)
  have hd := hroot.mul hU
  rw [hfun] at hd
  have hn := (Real.rpow_pos_of_pos h0 (4 / 5 : ℝ)).ne'
  have he5 := (eReal_pos _ hx5).ne'
  have her := (eReal_pos _ hr).ne'
  have hcoef :
      (1 - RR x - RR x ^ 2) * kernel x / 5 =
        (1 / 5 : ℝ) * (root5 x / x) * uReal x +
          root5 x * (uReal x *
            ((eReal x ^ 5 / eReal (x ^ 5) - 1) / (5 * x))) := by
    calc
      (1 - RR x - RR x ^ 2) * kernel x / 5 =
          uReal x * (eReal x ^ 5 / eReal (x ^ 5)) * (root5 x / x) / 5 := by
        rw [defect_eq x h0.le h1, kernel, hquot]
        field_simp [hn, he5, her] <;> ring
      _ = _ := by field_simp [h0.ne', he5] <;> ring
  rw [hcoef]
  exact hd

private noncomputable def goldA : ℝ := (Real.sqrt 5 - 1) / 2
private noncomputable def goldB : ℝ := (-1 - Real.sqrt 5) / 2

private theorem sqrt5_sq : (Real.sqrt 5) ^ 2 = (5 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)

private theorem sqrt5_gt_one : 1 < Real.sqrt 5 := by
  by_contra! h
  have hh := mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg 5)
  nlinarith [sqrt5_sq]

private theorem goldA_pos : 0 < goldA := by
  unfold goldA
  linarith [sqrt5_gt_one]

private theorem goldB_neg : goldB < 0 := by
  unfold goldB
  linarith [sqrt5_pos]

private theorem gold_diff : goldA - goldB = Real.sqrt 5 := by
  unfold goldA goldB
  ring

private theorem factor (y : ℝ) :
    1 - y - y ^ 2 = (goldA - y) * (y - goldB) := by
  unfold goldA goldB
  nlinarith only [sqrt5_sq]

private theorem RR_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    0 < RR x - goldB ∧ 0 < goldA - RR x := by
  have hx := abs_disk h0 h1
  have hr := abs_disk (root5_nonneg h0) (root5_lt_one h0 h1)
  have hR : 0 ≤ RR x := by
    rw [RR_eq]
    exact mul_nonneg (root5_nonneg h0) (uReal_pos x hx).le
  have hb : 0 < RR x - goldB := by linarith [goldB_neg]
  have hd : 0 < 1 - RR x - RR x ^ 2 := by
    rw [defect_eq x h0 h1]
    exact mul_pos (uReal_pos x hx) (div_pos (eReal_pos _ hr)
      (eReal_pos _ (abs_disk_pow_five x hx)))
  rw [factor] at hd
  refine ⟨hb, ?_⟩
  by_contra! ha
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha hb.le)) hd

private noncomputable def logRatio (x : ℝ) : ℝ :=
  Real.log (RR x - goldB) - Real.log (goldA - RR x)

private theorem logRatio_cont (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    ContinuousAt logRatio x := by
  have hR := RR_cont x (abs_disk h0 h1)
  have hb := RR_bounds x h0 h1
  have hm : ContinuousAt (fun t : ℝ => RR t - goldB) x :=
    hR.sub (continuousAt_const : ContinuousAt (fun _ : ℝ => goldB) x)
  have hp : ContinuousAt (fun t : ℝ => goldA - RR t) x :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => goldA) x).sub hR
  have hlm : ContinuousAt (fun t : ℝ => Real.log (RR t - goldB)) x :=
    ContinuousAt.log (f := fun t : ℝ => RR t - goldB) (a := x) hm hb.1.ne'
  have hlp : ContinuousAt (fun t : ℝ => Real.log (goldA - RR t)) x :=
    ContinuousAt.log (f := fun t : ℝ => goldA - RR t) (a := x) hp hb.2.ne'
  exact hlm.sub hlp

private theorem logRatio_deriv (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt logRatio (kernel x / Real.sqrt 5) x := by
  let d := (1 - RR x - RR x ^ 2) * kernel x / 5
  have hd : HasDerivAt RR d x := RR_deriv x h0 h1
  have hb := RR_bounds x h0.le h1
  have h1' : HasDerivAt (fun t => Real.log (RR t - goldB))
      (d / (RR x - goldB)) x := (hd.sub_const goldB).log hb.1.ne'
  have h2' : HasDerivAt (fun t => Real.log (goldA - RR t))
      (-d / (goldA - RR x)) x := by
    first | (have hsimpa_aux := ((hasDerivAt_const x goldA).sub hd).log hb.2.ne'; simp only [zero_sub] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := ((hasDerivAt_const x goldA).sub hd).log hb.2.ne'; simp only [zero_sub] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact ((hasDerivAt_const x goldA).sub hd).log hb.2.ne'
          | (delta zero_sub; simpa only [zero_sub] using ((hasDerivAt_const x goldA).sub hd).log hb.2.ne')
          | simpa only [zero_sub] using ((hasDerivAt_const x goldA).sub hd).log hb.2.ne'
  have h := h1'.sub h2'
  change HasDerivAt logRatio (d / (RR x - goldB) - -d / (goldA - RR x)) x at h
  have hc : d / (RR x - goldB) - -d / (goldA - RR x) =
      kernel x / Real.sqrt 5 := by
    calc
      _ = (goldA - goldB) * kernel x / 5 := by
        dsimp [d]
        rw [factor]
        field_simp [hb.1.ne', hb.2.ne'] <;> ring
      _ = _ := by
        rw [gold_diff]
        field_simp [sqrt5_pos.ne']
        linear_combination kernel x * sqrt5_sq
  rwa [hc] at h

-- The printed integrand is singular at zero. The regular factor is
-- continuous on the closed interval, and t^(-4/5) is interval integrable.
private theorem kernel_integrable (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    IntervalIntegrable kernel volume 0 q := by
  have hc : ContinuousOn (fun t => eReal t ^ 5 / eReal (root5 t)) (uIcc 0 q) := by
    rw [uIcc_of_le h0]
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 h1
    have hroot := abs_disk (root5_nonneg ht.1) (root5_lt_one ht.1 ht1)
    have he := (eReal_cont t (abs_disk ht.1 ht1)).pow 5
    have hrootc : ContinuousAt root5 t :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 5)).continuousAt
    exact (he.div ((eReal_cont _ hroot).comp hrootc)
      (eReal_pos _ hroot).ne').continuousWithinAt
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(4 / 5) : ℝ)) volume 0 q :=
    intervalIntegrable_rpow' (by norm_num)
  have hi := hp.continuousOn_mul hc
  apply (intervalIntegrable_congr (f := fun t : ℝ =>
    (eReal t ^ 5 / eReal (root5 t)) * t ^ (-(4 / 5) : ℝ)) (g := kernel) ?_).1 hi
  intro t ht
  rw [uIoc_of_le h0] at ht
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 h1
  have hroot := abs_disk (root5_nonneg ht.1.le) (root5_lt_one ht.1.le ht1)
  change (eReal t ^ 5 / eReal (root5 t)) * t ^ (-(4 / 5) : ℝ) = kernel t
  rw [Real.rpow_neg ht.1.le, kernel]
  field_simp [(eReal_pos _ hroot).ne',
    (Real.rpow_pos_of_pos ht.1 (4 / 5 : ℝ)).ne'] <;> ring

private theorem exp_logRatio (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    Real.exp (logRatio x) = (RR x - goldB) / (goldA - RR x) := by
  have hb := RR_bounds x h0 h1
  rw [logRatio, Real.exp_sub, Real.exp_log hb.1, Real.exp_log hb.2]

private theorem exp_logRatio_zero :
    Real.exp (logRatio 0) = (3 + Real.sqrt 5) / 2 := by
  rw [exp_logRatio 0 (by norm_num) (by norm_num), RR_zero, zero_sub, sub_zero]
  field_simp [goldA_pos.ne']
  unfold goldA goldB
  nlinarith only [sqrt5_sq]

private theorem real_formula (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    RR q = goldA - Real.sqrt 5 /
      (1 + (3 + Real.sqrt 5) / 2 *
        Real.exp ((∫ t in (0 : ℝ)..q, kernel t) / Real.sqrt 5)) := by
  have hcont : ContinuousOn logRatio (Icc 0 q) := by
    intro t ht
    exact (logRatio_cont t ht.1 (lt_of_le_of_lt ht.2 h1)).continuousWithinAt
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le h0 hcont
    (fun t ht => logRatio_deriv t ht.1 (lt_trans ht.2 h1))
    ((kernel_integrable q h0 h1).div_const (Real.sqrt 5))
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const] at hFTC
  have hP : logRatio q = logRatio 0 + (∫ t in (0 : ℝ)..q, kernel t) / Real.sqrt 5 := by
    simp only [div_eq_mul_inv]
    linarith only [hFTC]
  let W := (3 + Real.sqrt 5) / 2 *
    Real.exp ((∫ t in (0 : ℝ)..q, kernel t) / Real.sqrt 5)
  have hW : (RR q - goldB) / (goldA - RR q) = W := by
    rw [← exp_logRatio q h0 h1, hP, Real.exp_add, exp_logRatio_zero]
  have hWpos : 0 < W := by
    dsimp [W]
    exact mul_pos (by linarith [sqrt5_pos]) (Real.exp_pos _)
  have hb := RR_bounds q h0 h1
  have hw := (div_eq_iff hb.2.ne').1 hW
  have hmul : (goldA - RR q) * (1 + W) = Real.sqrt 5 := by
    calc
      _ = (goldA - RR q) + W * (goldA - RR q) := by ring
      _ = goldA - goldB := by rw [← hw]; ring
      _ = _ := gold_diff
  have hdiv := (eq_div_iff (by linarith : (1 + W) ≠ 0)).2 hmul
  change RR q = goldA - Real.sqrt 5 / (1 + W)
  linarith only [hdiv]

private theorem integral_cast (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    (∫ t in (0 : ℝ)..q, fMinus t ^ 5 /
      (fMinus (Real.rpow t (1 / 5)) * Real.rpow t (4 / 5))) =
      ((∫ t in (0 : ℝ)..q, kernel t) : ℂ) := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h0]
  intro t ht
  have ht1 : t < 1 := lt_of_le_of_lt ht.2 h1
  have hroot := abs_disk (root5_nonneg ht.1) (root5_lt_one ht.1 ht1)
  change eulerFunction (t : ℂ) ^ 5 /
      (eulerFunction (root5 t : ℂ) * (t ^ (4 / 5 : ℝ) : ℝ)) =
      (kernel t : ℂ)
  rw [← eReal_cast t (abs_disk ht.1 ht1), ← eReal_cast (root5 t) hroot]
  unfold kernel
  push_cast <;> rfl

/-- Entry 14.4.2: `entry_14_4_2` holds for all parameters. -/
theorem entry_14_4_2 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_4_2 q := by
  unfold RNotes.PartI.Chapter14.entry_14_4_2
  intro hq
  have h := real_formula q hq.1 hq.2
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  unfold goldA at hc
  rw [integral_cast q hq.1 hq.2]
  push_cast at hc ⊢
  simpa only [intervalIntegral.integral_ofReal, Complex.ofReal_exp,
    div_eq_mul_inv, one_mul, mul_comm] using hc

/-- Real form of Entry 14.4.2, including the analytic conditions needed
when using the open-interval integral. The endpoint singularity is covered
by the existing integrability proof for the kernel. -/
theorem entry_14_4_2_real_conditions (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    (∀ t : ℝ, t ∈ Ioo 0 q →
      (eulerFunction (Real.rpow t (1 / 5 : ℝ) : ℂ)).re ≠ 0) ∧
    IntegrableOn
      (fun t : ℝ => (eulerFunction (t : ℂ)).re ^ 5 /
        ((eulerFunction (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
          Real.rpow t (4 / 5 : ℝ))) (Ioo 0 q) ∧
    RR q = (Real.sqrt 5 - 1) / 2 - Real.sqrt 5 /
      (1 + (3 + Real.sqrt 5) / 2 *
        Real.exp ((1 / Real.sqrt 5) *
          ∫ t in Ioo 0 q,
            (eulerFunction (t : ℂ)).re ^ 5 /
              ((eulerFunction (Real.rpow t (1 / 5 : ℝ) : ℂ)).re *
                Real.rpow t (4 / 5 : ℝ)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change eReal (root5 t) ≠ 0
    exact (eReal_pos _ (abs_disk (root5_nonneg ht.1.le)
      (root5_lt_one ht.1.le (ht.2.trans h1)))).ne'
  · change IntegrableOn kernel (Ioo 0 q)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp
      (kernel_integrable q h0 h1)).mono_set Ioo_subset_Ioc_self
  · change RR q = goldA - Real.sqrt 5 /
      (1 + (3 + Real.sqrt 5) / 2 *
        Real.exp ((1 / Real.sqrt 5) * (∫ t in Ioo 0 q, kernel t)))
    have hf := real_formula q h0 h1
    rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo] at hf
    have he : (∫ t in Ioo 0 q, kernel t) / Real.sqrt 5 =
        (1 / Real.sqrt 5) * (∫ t in Ioo 0 q, kernel t) := by ring
    rw [he] at hf
    exact hf

end RNotes.PartI.Chapter14.Entry_14_4_2


