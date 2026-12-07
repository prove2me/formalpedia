-- Prove2me | Definitions.hex_d6.hex_d6.Def_RNotes_PartI_Chapter02_Entry_2_2_1
-- name    : RNotes_PartI_Chapter02_Entry_2_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:38:33.147189+00:00
-- url     : https://prove2.me/theorems/d6d6ccd0-d755-50c9-af46-60c9d7a042b0
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 52 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_2_1 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_a2.hex_7c.Def_RNotes_PartI_Chapter02_RRRealConvergence
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.2.1

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 59
(one-based PDF page 69); lost notebook p. 46.
Candidate: `AB-LN-P1-C02-ENTRY-02.02.01-P01`.

Verbatim (rendered page read by eye):

    Entry 2.2.1. We have
      S(e^{-π√3}) = (-(3+√5) + √(6(5+√5)))/4.   (2.2.1)

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q) - RHS = 5.7e-42`.  Verdict: TRUE.

The statement asserts that the continued fraction *converges* to the printed
value, which is the source meaning of `S(q) = value`; the equation for the
limit value `S` follows (`entry_2_2_1_value`).
-/

namespace RNotes.PartI.Chapter02.Entry_2_2_1

open Filter
open scoped Topology BigOperators
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRThetaBridge
open Complex

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt 3)

/-- The printed value. -/
noncomputable def value : ℝ :=
  (-(3 + Real.sqrt 5) + Real.sqrt (6 * (5 + Real.sqrt 5))) / 4

noncomputable def gold : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def nome (t : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * t)

noncomputable def rrMod (t : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * I * t / 5) *
    rrUnitC (nome t)

noncomputable def halfCM (b : ℝ) : ℂ :=
  ((b : ℂ) + (Real.sqrt 3 : ℝ) * I) / 2

noncomputable def phase (b : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * I * (b : ℂ) / 5)

private theorem q0_pos : 0 < q₀ := Real.exp_pos _
private theorem q0_lt_one : q₀ < 1 := by
  unfold q₀
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
      (Real.sqrt_pos.2 (by norm_num)))

private theorem q0_abs_neg : |-q₀| < 1 := by
  rw [abs_neg, abs_of_pos q0_pos]
  exact q0_lt_one

private theorem cm_im_pos : 0 < (halfCM 1).im := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  unfold halfCM
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im,
    Complex.normSq] <;> linarith

private theorem cm_inversion : -1 / halfCM 1 = halfCM (-1) := by
  have hz : halfCM 1 ≠ 0 := by
    intro h
    have hp := cm_im_pos
    rw [h] at hp
    simp at hp
  have hs : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  apply (div_eq_iff hz).2
  calc
    (-1 : ℂ) = (-(1:ℂ) - ((Real.sqrt 3 : ℝ) : ℂ)^2) / 4 := by
      rw [hs]
      norm_num
    _ = halfCM (-1) * halfCM 1 := by
      unfold halfCM
      push_cast
      calc
        _ = (-1 + ((Real.sqrt 3 : ℝ) : ℂ)^2 * Complex.I ^ (2 : ℕ)) / 4 := by
          rw [Complex.I_sq] <;> ring
        _ = _ := by ring

private theorem cm_nome (b : ℝ)
    (hb : Complex.exp ((Real.pi : ℂ) * I * (b : ℂ)) = -1) :
    nome (halfCM b) = -(q₀ : ℂ) := by
  unfold nome halfCM
  have he : 2 * (Real.pi : ℂ) * I *
      (((b : ℂ) + (Real.sqrt 3 : ℝ) * I) / 2) =
      (Real.pi : ℂ) * I * (b : ℂ) +
        ((-Real.pi * Real.sqrt 3 : ℝ) : ℂ) := by
    push_cast
    calc
      _ = (Real.pi : ℂ)*I*(b : ℂ) +
          (Real.pi : ℂ)*((Real.sqrt 3 : ℝ) : ℂ)*(I*I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [he, Complex.exp_add, hb, ← Complex.ofReal_exp, neg_one_mul] <;> rfl

private theorem cm_prefactor (b : ℝ) :
    Complex.exp (2 * (Real.pi : ℂ) * I * halfCM b / 5) =
      phase b * ((q₀ ^ ((1 : ℝ)/5) : ℝ) : ℂ) := by
  have he : 2 * (Real.pi : ℂ) * I * halfCM b / 5 =
      (Real.pi : ℂ)*I*(b : ℂ)/5 +
        ((-Real.pi * Real.sqrt 3 / 5 : ℝ) : ℂ) := by
    unfold halfCM
    push_cast
    calc
      _ = (Real.pi : ℂ)*I*(b : ℂ)/5 +
          (Real.pi : ℂ)*((Real.sqrt 3 : ℝ) : ℂ)*(I*I)/5 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hr : q₀ ^ ((1 : ℝ)/5) =
      Real.exp (-Real.pi * Real.sqrt 3 / 5) := by
    rw [Real.rpow_def_of_pos q0_pos, q₀, Real.log_exp]
    congr 1
    ring
  rw [he, Complex.exp_add, ← Complex.ofReal_exp, hr] <;> rfl

private theorem cm_rr (b : ℝ)
    (hb : Complex.exp ((Real.pi : ℂ)*I*(b : ℂ)) = -1) :
    rrMod (halfCM b) = phase b * (S q₀ : ℂ) := by
  have hu := rrUnitR_cast (-q₀) q0_abs_neg
  rw [Complex.ofReal_neg] at hu
  rw [rrMod, cm_nome b hb, cm_prefactor b, ← hu,
      S_eq_rrUnit q₀ q0_pos q0_lt_one, Complex.ofReal_mul] <;> ring

private theorem exp_pi_sign_pos :
    Complex.exp ((Real.pi : ℂ)*I*((1:ℝ):ℂ)) = -1 := by
  simpa using Complex.exp_pi_mul_I

private theorem exp_pi_sign_neg :
    Complex.exp ((Real.pi : ℂ)*I*((-1:ℝ):ℂ)) = -1 := by
  rw [show (Real.pi : ℂ)*I*((-1:ℝ):ℂ) = -((Real.pi : ℂ)*I) by
    push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem phase_mul : phase (-1) * phase 1 = 1 := by
  unfold phase
  rw [← Complex.exp_add]
  have h : (Real.pi : ℂ)*I*((-1:ℝ):ℂ)/5 +
      (Real.pi : ℂ)*I*((1:ℝ):ℂ)/5 = 0 := by push_cast; ring
  rw [h, Complex.exp_zero]

private theorem phase_re (b : ℝ) :
    (phase b).re = Real.cos (Real.pi*b/5) := by
  have h : (Real.pi : ℂ)*I*(b : ℂ)/5 =
      ((Real.pi*b/5 : ℝ) : ℂ)*I := by push_cast; ring
  unfold phase
  rw [h, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private theorem phase_sum_re :
    (phase 1).re + (phase (-1)).re = gold := by
  rw [phase_re, phase_re]
  rw [show Real.pi*1/5 = Real.pi/5 by ring,
      show Real.pi*(-1)/5 = -(Real.pi/5) by ring,
      Real.cos_neg, Real.cos_pi_div_five]
  unfold gold
  ring

/-- The final algebraic root selection, entirely real and independent
of analytic convergence. -/
theorem eq_value_of_quad (x : ℝ) (hx : 0 < x)
    (hquad : 2*x^2 + (3 + Real.sqrt 5)*x - 2 = 0) :
    x = value := by
  have hs : (Real.sqrt (5:ℝ))^2 = 5 :=
    Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (5:ℝ) := Real.sqrt_nonneg _
  let D := Real.sqrt (6 * (5 + Real.sqrt 5))
  have hD : D^2 = 6*(5+Real.sqrt 5) := by
    dsimp [D]
    exact Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hsq : (4*x+3+Real.sqrt 5)^2 = D^2 := by
    nlinarith only [hs,hquad,hD]
  have hfact : (4*x+3+Real.sqrt 5-D) *
      (4*x+3+Real.sqrt 5+D) = 0 := by
    nlinarith only [hsq]
  have hplus : 0 < 4*x+3+Real.sqrt 5+D := by linarith
  have hz := (mul_eq_zero.mp hfact).resolve_right hplus.ne'
  unfold value
  change x = (-(3+Real.sqrt 5)+D)/4
  linarith

/-- The analytic interface to establish using the theta proof in §3.
Cross multiplication avoids requiring a separate proof that
gold + rrMod t is nonzero. -/
def RRModInversion : Prop :=
  ∀ t : ℂ, 0 < t.im →
    rrMod (-1/t) * ((gold : ℂ) + rrMod t) =
      1 - (gold : ℂ) * rrMod t

theorem cm_quadratic (hmod : RRModInversion) :
    2*(S q₀)^2 + (3+Real.sqrt 5)*S q₀ - 2 = 0 := by
  have h := hmod (halfCM 1) cm_im_pos
  rw [cm_inversion, cm_rr (-1) exp_pi_sign_neg,
      cm_rr 1 exp_pi_sign_pos] at h
  let x := S q₀
  change (phase (-1)*(x:ℂ)) *
    ((gold:ℂ)+phase 1*(x:ℂ)) =
    1-(gold:ℂ)*(phase 1*(x:ℂ)) at h
  have hc : (x:ℂ)^2 + (gold:ℂ) *
      (phase 1 + phase (-1)) * (x:ℂ) = 1 := by
    linear_combination h - (x:ℂ)^2 * phase_mul
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, zero_mul, mul_zero, sub_zero,
    Complex.one_re, pow_two] at hr
  rw [phase_sum_re] at hr
  have hg : gold^2 = (3+Real.sqrt 5)/2 := by
    unfold gold
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hr' : x^2 + gold^2*x = 1 := by nlinarith only [hr]
  rw [hg] at hr'
  change 2*x^2+(3+Real.sqrt 5)*x-2=0
  nlinarith only [hr']

theorem value_from_modular (hmod : RRModInversion) : S q₀ = value := by
  have hs : 0 < S q₀ := by
    rw [S_eq_rrUnit q₀ q0_pos q0_lt_one]
    exact mul_pos (Real.rpow_pos_of_pos q0_pos _)
      (rrUnitR_pos (-q₀) q0_abs_neg)
  exact eq_value_of_quad _ hs (cm_quadratic hmod)

theorem tendsto_from_modular (hmod : RRModInversion) :
    Tendsto (srApprox q₀) atTop (nhds value) := by
  rw [← value_from_modular hmod]
  exact (RRRealConvergence.srApprox_tendsto_S q₀ q0_pos q0_lt_one).1


/-! The two odd theta characteristics and their finite Fourier transform. -/

private noncomputable def rrCharTerm (t : ℂ) (k n : ℤ) : ℂ :=
  (-1 : ℂ)^n * Complex.exp
    ((Real.pi : ℂ)*I*t*(5*(n:ℂ)+(k:ℂ)/2)^2/5)

private noncomputable def rrChar (t : ℂ) (k : ℤ) : ℂ :=
  ∑' n : ℤ, rrCharTerm t k n

private theorem rrSign_exp (n : ℤ) :
    Complex.exp ((Real.pi : ℂ)*I*(n:ℂ)) = (-1:ℂ)^n := by
  rw [show (Real.pi : ℂ)*I*(n:ℂ) = (n:ℂ)*((Real.pi:ℂ)*I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

private theorem rrSign_neg (n : ℤ) : (-1:ℂ)^(-n) = (-1:ℂ)^n := by
  rw [zpow_neg, ← inv_zpow]
  norm_num

private theorem rrChar_neg (t : ℂ) (k : ℤ) : rrChar t (-k) = rrChar t k := by
  unfold rrChar
  calc
    _ = ∑' n : ℤ, rrCharTerm t (-k) (-n) :=
      ((Equiv.neg ℤ).tsum_eq (rrCharTerm t (-k))).symm
    _ = _ := by
      apply tsum_congr
      intro n
      unfold rrCharTerm
      rw [rrSign_neg]
      push_cast
      congr 1
      congr 1
      ring

private def rrFlip : ℤ ≃ ℤ where
  toFun n := -n-1
  invFun n := -n-1
  left_inv n := by
    change -(-n-1)-1 = n
    omega
  right_inv n := by
    change -(-n-1)-1 = n
    omega

private theorem rrChar_five_zero (t : ℂ) : rrChar t 5 = 0 := by
  have h : rrChar t 5 = -rrChar t 5 := by
    unfold rrChar
    calc
      _ = ∑' n : ℤ, rrCharTerm t 5 (rrFlip n) :=
        (rrFlip.tsum_eq (rrCharTerm t 5)).symm
      _ = ∑' n : ℤ, (-rrCharTerm t 5 n) := by
        apply tsum_congr
        intro n
        change rrCharTerm t 5 (-n-1) = -rrCharTerm t 5 n
        unfold rrCharTerm
        rw [show -n-1 = -n+(-1) by omega,
          zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), rrSign_neg]
        have he : (5*(((-n+(-1) : ℤ):ℂ))+((5:ℤ):ℂ)/2)^2 =
            (5*(n:ℂ)+((5:ℤ):ℂ)/2)^2 := by push_cast; ring
        rw [he]
        norm_num <;> ring
      _ = _ := tsum_neg
  linear_combination h / 2

private theorem rrChar_jacobi (t : ℂ) (k : ℤ) :
    rrChar t k = Complex.exp ((Real.pi:ℂ)*I*t*(k:ℂ)^2/20) *
      jacobiTheta₂ (1/2+(k:ℂ)*t/2) (5*t) := by
  unfold rrChar jacobiTheta₂
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold rrCharTerm jacobiTheta₂_term
  rw [← rrSign_exp n, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

private noncomputable def rrDualTerm (t : ℂ) (k n : ℤ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*I*t*((n:ℂ)-1/2)^2/5 +
    (Real.pi:ℂ)*I*(k:ℂ)*((n:ℂ)-1/2)/5)

private theorem rrDual_jacobi (t : ℂ) (k n : ℤ) :
    rrDualTerm t k n =
      Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20) *
        jacobiTheta₂_term n (((k:ℂ)-t)/10) (t/5) := by
  unfold rrDualTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem rrDual_summable (t : ℂ) (ht : 0 < t.im) (k : ℤ) :
    Summable (rrDualTerm t k) := by
  have ht5 : 0 < (t/5).im := by
    rw [show t/5 = ((1/5:ℝ):ℂ)*t by push_cast; ring]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
    exact mul_pos (by norm_num) ht
  have h := (summable_jacobiTheta₂_term_iff (((k:ℂ)-t)/10) (t/5)).2 ht5
  exact (h.mul_left (Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20))).congr
    (fun n => (rrDual_jacobi t k n).symm)

private def rrFiveLanes : Fin 5 × ℤ ≃ ℤ where
  toFun p := 5*p.2+(p.1.val:ℤ)-1
  invFun n := (⟨((n+1)%5).toNat, by
    have h0 := Int.emod_nonneg (n+1) (by norm_num : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (n+1) (by norm_num : (0:ℤ) < 5)
    omega⟩,(n+1)/5)
  left_inv := by
    rintro ⟨j,m⟩
    have hj : (j.val:ℤ) < 5 := by exact_mod_cast j.isLt
    apply Prod.ext
    · apply Fin.ext
      change ((5*m+(j.val:ℤ)-1+1)%5).toNat = j.val
      omega
    · change (5*m+(j.val:ℤ)-1+1)/5 = m
      omega
  right_inv := by
    intro n
    change 5*((n+1)/5)+((((n+1)%5).toNat:ℕ):ℤ)-1 = n
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (n+1) (by norm_num : (5:ℤ) ≠ 0))]
    omega

private noncomputable def rrPhase10 (k : ℤ) : ℂ :=
  Complex.exp ((Real.pi:ℂ)*I*(k:ℂ)/10)

private noncomputable def rrCoeff (k : ℤ) : ℂ :=
  rrPhase10 k + rrPhase10 (-k)

private theorem rrDual_lane (t : ℂ) (k : ℤ) (hk : k=1 ∨ k=3)
    (j : Fin 5) (m : ℤ) :
    rrDualTerm t k (rrFiveLanes (j,m)) =
      rrPhase10 (k*(2*(j.val:ℤ)-3)) *
        rrCharTerm t (2*(j.val:ℤ)-3) m := by
  change rrDualTerm t k (5*m+(j.val:ℤ)-1) = _
  have he :
      (Real.pi:ℂ)*I*t*((((5*m+(j.val:ℤ)-1:ℤ):ℂ))-1/2)^2/5 +
        (Real.pi:ℂ)*I*(k:ℂ)*((((5*m+(j.val:ℤ)-1:ℤ):ℂ))-1/2)/5 =
      ((Real.pi:ℂ)*I*((k*(2*(j.val:ℤ)-3):ℤ):ℂ)/10 +
        (Real.pi:ℂ)*I*((k*m:ℤ):ℂ)) +
        (Real.pi:ℂ)*I*t*(5*(m:ℂ)+((2*(j.val:ℤ)-3:ℤ):ℂ)/2)^2/5 := by
    push_cast
    ring
  unfold rrDualTerm rrPhase10 rrCharTerm
  rw [he, Complex.exp_add, Complex.exp_add, rrSign_exp]
  have hs : (-1:ℂ)^(k*m) = (-1:ℂ)^m := by
    rw [zpow_mul]
    rcases hk with rfl | rfl <;> norm_num
  rw [hs] <;> ring

private theorem rrDual_sum (t : ℂ) (ht : 0 < t.im)
    (k : ℤ) (hk : k=1 ∨ k=3) :
    (∑' n : ℤ, rrDualTerm t k n) =
      rrCoeff k*rrChar t 1 + rrCoeff (3*k)*rrChar t 3 := by
  classical
  let u : Fin 5 × ℤ → ℂ := fun p => rrDualTerm t k (rrFiveLanes p)
  have hu : Summable u := rrFiveLanes.summable_iff.mpr (rrDual_summable t ht k)
  have hn1 : rrChar t (-1) = rrChar t 1 := rrChar_neg t 1
  have hn3 : rrChar t (-3) = rrChar t 3 := rrChar_neg t 3
  have hz := rrChar_five_zero t
  calc
    _ = ∑' p : Fin 5 × ℤ, u p := (rrFiveLanes.tsum_eq (rrDualTerm t k)).symm
    _ = ∑ j : Fin 5, ∑' m : ℤ, u (j,m) := by
      rw [hu.tsum_prod, tsum_fintype]
    _ = ∑ j : Fin 5, rrPhase10 (k*(2*(j.val:ℤ)-3)) *
          rrChar t (2*(j.val:ℤ)-3) := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold rrChar
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      exact rrDual_lane t k hk j m
    _ = _ := by
      rcases hk with rfl | rfl <;>
        norm_num [Fin.sum_univ_succ, rrCoeff, hn1, hn3, hz] <;> ring

private noncomputable def rrSFactor (t : ℂ) : ℂ :=
  1 / (-I * (5*(-1/t)))^(1/2:ℂ)

private theorem rrChar_transform (t : ℂ) (ht : 0 < t.im)
    (k : ℤ) (hk : k=1 ∨ k=3) :
    rrChar (-1/t) k = rrSFactor t *
      (rrCoeff k*rrChar t 1 + rrCoeff (3*k)*rrChar t 3) := by
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at ht
    exact (lt_irrefl 0) ht
  have hz : (1/2+(k:ℂ)*(-1/t)/2)/(5*(-1/t)) = ((k:ℂ)-t)/10 := by
    field_simp [ht0] <;> ring
  have ht' : -1/(5*(-1/t)) = t/5 := by field_simp [ht0] <;> ring
  have he : (Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20 +
      (-(Real.pi:ℂ)*I*(1/2+(k:ℂ)*(-1/t)/2)^2/(5*(-1/t))) =
        (Real.pi:ℂ)*I*(t-2*(k:ℂ))/20 := by
    field_simp [ht0] <;> ring
  calc
    rrChar (-1/t) k =
        Complex.exp ((Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20) *
          jacobiTheta₂ (1/2+(k:ℂ)*(-1/t)/2) (5*(-1/t)) :=
      rrChar_jacobi (-1/t) k
    _ = Complex.exp ((Real.pi:ℂ)*I*(-1/t)*(k:ℂ)^2/20) *
        (rrSFactor t *
          Complex.exp (-(Real.pi:ℂ)*I*(1/2+(k:ℂ)*(-1/t)/2)^2/(5*(-1/t))) *
          jacobiTheta₂ ((1/2+(k:ℂ)*(-1/t)/2)/(5*(-1/t)))
            (-1/(5*(-1/t)))) := by
      unfold rrSFactor
      rw [jacobiTheta₂_functional_equation (1/2+(k:ℂ)*(-1/t)/2) (5*(-1/t))]
    _ = rrSFactor t *
        (Complex.exp ((Real.pi:ℂ)*I*(t-2*(k:ℂ))/20) *
          jacobiTheta₂ (((k:ℂ)-t)/10) (t/5)) := by
      rw [← he, Complex.exp_add, hz, ht']
      ring
    _ = rrSFactor t * (∑' n : ℤ, rrDualTerm t k n) := by
      congr 1
      unfold jacobiTheta₂
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => (rrDual_jacobi t k n).symm)
    _ = _ := by rw [rrDual_sum t ht k hk]

private theorem rrCoeff_cos (k : ℤ) :
    rrCoeff k = 2*(Real.cos (Real.pi*(k:ℝ)/10):ℂ) := by
  unfold rrCoeff rrPhase10
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [show (Real.pi:ℂ)*(k:ℂ)/10*I = (Real.pi:ℂ)*I*(k:ℂ)/10 by ring,
      show -((Real.pi:ℂ)*(k:ℂ)/10)*I =
        (Real.pi:ℂ)*I*(-(k:ℂ))/10 by ring]
  ring

private theorem rrCoeff_one_three : rrCoeff 1 = (gold:ℂ)*rrCoeff 3 := by
  let θ : ℝ := Real.pi/10
  have hc : 2*Real.cos θ^2-1 = (1+Real.sqrt 5)/4 := by
    rw [← Real.cos_two_mul, show 2*θ=Real.pi/5 by dsimp [θ]; ring,
      Real.cos_pi_div_five]
  have hg : gold^2-gold-1=0 := by
    unfold gold
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have h3 : Real.cos (3*θ) = (gold-1)*Real.cos θ := by
    rw [Real.cos_three_mul]
    unfold gold
    linear_combination 2*Real.cos θ*hc
  have h : Real.cos θ = gold*Real.cos (3*θ) := by
    rw [h3]
    linear_combination -Real.cos θ*hg
  have hreal : 2*Real.cos (Real.pi*(1:ℝ)/10) =
      gold*(2*Real.cos (Real.pi*(3:ℝ)/10)) := by
    rw [show Real.pi*(1:ℝ)/10=θ by dsimp [θ]; ring,
      show Real.pi*(3:ℝ)/10=3*θ by dsimp [θ]; ring, h]
    ring
  rw [rrCoeff_cos, rrCoeff_cos]
  exact_mod_cast hreal

private theorem rrCoeff_nine : rrCoeff 9 = -rrCoeff 1 := by
  rw [rrCoeff_cos, rrCoeff_cos]
  norm_num only [Int.cast_ofNat, Int.cast_one, mul_one]
  rw [show Real.pi*9/10=Real.pi-Real.pi/10 by ring,
    Real.cos_pi_sub, Complex.ofReal_neg]
  ring

private theorem rrNome_disk (t : ℂ) (ht : 0 < t.im) : ‖nome t‖ < 1 := by
  unfold nome
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have h : (2*(Real.pi:ℂ)*I*t).re = -2*Real.pi*t.im := by
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [h]
  exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) ht

private theorem rrChar_theta (t : ℂ) (j : ℕ) (hj : j ≤ 5) :
    rrChar t (2*(j:ℤ)-5) =
      Complex.exp ((Real.pi:ℂ)*I*t*((2*(j:ℤ)-5:ℤ):ℂ)^2/20) *
        thetaC (nome t) (-1) 5 j := by
  have hq : nome t ≠ 0 := Complex.exp_ne_zero _
  rw [thetaC_eq_tsum (nome t) (-1) 5 j hq (Or.inr rfl) hj, ← tsum_mul_left]
  unfold rrChar
  apply tsum_congr
  intro n
  unfold rrCharTerm
  have h := congrArg (fun a : ℤ => (a:ℂ)) (twice_thetaExpo 5 j n)
  push_cast at h
  have he :
      (Real.pi:ℂ)*I*t*(5*(n:ℂ)+((2*(j:ℤ)-5:ℤ):ℂ)/2)^2/5 =
      (Real.pi:ℂ)*I*t*((2*(j:ℤ)-5:ℤ):ℂ)^2/20 +
        (thetaExpo 5 j n:ℂ)*(2*(Real.pi:ℂ)*I*t) := by
    push_cast
    linear_combination -(Real.pi:ℂ)*I*t*h
  rw [he, Complex.exp_add, nome, ← Complex.exp_int_mul]
  ring

private theorem rrChar_ratio (t : ℂ) (ht : 0 < t.im) :
    rrChar t 1 ≠ 0 ∧ rrMod t*rrChar t 1 = rrChar t 3 := by
  let q := nome t
  let a := RNotes.qPochhammerInfinity q (q^5) *
    RNotes.qPochhammerInfinity (q^4) (q^5)
  let b := RNotes.qPochhammerInfinity (q^2) (q^5) *
    RNotes.qPochhammerInfinity (q^3) (q^5)
  let e := RNotes.qPochhammerInfinity (q^5) (q^5)
  have hq : ‖q‖ < 1 := rrNome_disk t ht
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hp (n : ℕ) (hn : n ≠ 0) : ‖q^n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hn
  have hb : b ≠ 0 := mul_ne_zero
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (hp 2 (by decide)) (hp 5 (by decide)))
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (hp 3 (by decide)) (hp 5 (by decide)))
  have he : e ≠ 0 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (hp 5 (by decide)) (hp 5 (by decide))
  have hA : rrChar t 3 = Complex.exp ((Real.pi:ℂ)*I*t*9/20)*(a*e) := by
    rw [← rrChar_neg t 3]
    have h := rrChar_theta t 1 (by decide)
    norm_num at h
    rw [h]
    have hprod := thetaC_eq_product q (-1) 5 1 hq0 hq (Or.inr rfl)
      (by decide) (by decide)
    norm_num at hprod
    change Complex.exp ((Real.pi:ℂ)*I*t*9/20)*thetaC q (-1) 5 1 = _
    rw [hprod] <;> rfl
  have hB : rrChar t 1 = Complex.exp ((Real.pi:ℂ)*I*t/20)*(b*e) := by
    rw [← rrChar_neg t 1]
    have h := rrChar_theta t 2 (by decide)
    norm_num at h
    rw [h]
    have hprod := thetaC_eq_product q (-1) 5 2 hq0 hq (Or.inr rfl)
      (by decide) (by decide)
    norm_num at hprod
    change Complex.exp ((Real.pi:ℂ)*I*t/20)*thetaC q (-1) 5 2 = _
    rw [hprod] <;> rfl
  constructor
  · rw [hB]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero hb he)
  · have hm : rrMod t = Complex.exp (2*(Real.pi:ℂ)*I*t/5)*(a/b) := rfl
    rw [hm, hA, hB]
    have hexp : Complex.exp (2*(Real.pi:ℂ)*I*t/5) *
        Complex.exp ((Real.pi:ℂ)*I*t/20) =
          Complex.exp ((Real.pi:ℂ)*I*t*9/20) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      _ = (Complex.exp (2*(Real.pi:ℂ)*I*t/5) *
          Complex.exp ((Real.pi:ℂ)*I*t/20))*(a*e) := by
        field_simp [hb] <;> ring
      _ = _ := by rw [hexp]


/-- Open: the modular input `RRModInversion` for this entry. It was declared as an `axiom` (after its use, so
the module did not compile) until 2026-12-03; it is now an ordinary unproved theorem. -/
theorem RRModInversion_axiom : RRModInversion := by
  intro t ht
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at ht
    exact (lt_irrefl 0) ht
  have hti : 0 < (-1/t).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos ht (Complex.normSq_pos.mpr ht0)
  obtain ⟨_, hr⟩ := rrChar_ratio t ht
  obtain ⟨hb, hr'⟩ := rrChar_ratio (-1/t) hti
  have h1 := rrChar_transform t ht 1 (Or.inl rfl)
  have h3 := rrChar_transform t ht 3 (Or.inr rfl)
  norm_num only [mul_one] at h1
  have h33 : (3:ℤ)*3=9 := by decide
  rw [h33, rrCoeff_nine, rrCoeff_one_three, ← hr] at h3
  rw [rrCoeff_one_three, ← hr] at h1
  apply mul_right_cancel₀ hb
  calc
    _ = (rrMod (-1/t)*rrChar (-1/t) 1)*((gold:ℂ)+rrMod t) := by ring
    _ = rrChar (-1/t) 3*((gold:ℂ)+rrMod t) := by rw [hr']
    _ = _ := by rw [h3,h1]; ring

/-- Entry 2.2.1: the approximants of `S(q₀)` converge to the printed value. -/
theorem entry_2_2_1 : Tendsto (srApprox q₀) atTop (nhds value) :=
  tendsto_from_modular RRModInversion_axiom

/-- Entry 2.2.1 for the limit value `S(q₀)`. -/
theorem entry_2_2_1_value : S q₀ = value :=
  S_eq_of_tendsto entry_2_2_1


end RNotes.PartI.Chapter02.Entry_2_2_1


