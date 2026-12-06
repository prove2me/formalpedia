-- Prove2me | Definitions.hex_7c.hex_14.Def_RNotes_PartI_Chapter02_EtaRealInversion
-- name    : RNotes_PartI_Chapter02_EtaRealInversion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:19:40.078826+00:00
-- url     : https://prove2.me/theorems/7c146ea1-7dae-5733-8a47-d350c11d7b6c
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.EtaRealInversion
-- statement:
--   Support module `RNotes.PartI.Chapter02.EtaRealInversion` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.EtaRealInversion of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Real eta inversion, Part I Chapter 2 (Q16895)

The eta norm at (1+i*a)/2 is the positive real Euler product F(a).
The word T S T² S sends this point to (1+i/a)/2.
Only the absolute square of the S multiplier is needed.

Key results:
1. F: the positive real Euler product parameterization
2. F_pos: positivity of F
3. eulerProduct_ofReal: genuine convergent real product embedded in ℂ
4. tau: the point (1+i*a)/2 in the upper half-plane
5. etaProduct_tau: the phase-correct eta identity at tau(a)
6. norm_etaProduct_tau: the norm identity
7. inversion_word: algebra of T S T² S
8. etaNorm_inversion_sq: the squared inversion formula
9. F_inversion: F(1/a) = √a * F(a)
10. F_inversion_one: regression at the fixed point a=1
-/

namespace RNotes.PartI.Chapter02.EtaRealInversion

open RNotes.PartIII.Chapter06
open scoped BigOperators

noncomputable def F (a : ℝ) : ℝ :=
  Real.exp (-Real.pi * a / 24) *
    RNotes.PartI.Chapter02.f (Real.exp (-Real.pi * a))

noncomputable def tau (a : ℝ) : ℂ :=
  (1 + (a : ℂ) * Complex.I) / 2

private theorem nome_pos (a : ℝ) :
    0 < Real.exp (-Real.pi * a) := Real.exp_pos _

private theorem nome_lt_one {a : ℝ} (ha : 0 < a) :
    Real.exp (-Real.pi * a) < 1 := by
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  linarith [mul_pos Real.pi_pos ha]

theorem F_pos {a : ℝ} (ha : 0 < a) : 0 < F a := by
  have hx := nome_lt_one ha
  have hx0 := nome_pos a
  have hbase : |-(Real.exp (-Real.pi * a))| < 1 := by
    rw [abs_neg, abs_of_pos hx0]
    exact hx
  unfold F RNotes.PartI.Chapter02.f
  exact mul_pos (Real.exp_pos _)
    (RNotes.PartI.Chapter02.qPochR_pos _ _ hbase hbase)

/-- Genuine convergent real product, embedded in the complex numbers. -/
theorem eulerProduct_ofReal (x : ℝ) (hx : |x| < 1) :
    EtaProductPhase.eulerProduct (x : ℂ) =
      (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
  have hmul := RNotes.PartI.Chapter02.qPochR_multipliable x x hx
  have hmap := hmul.map_tprod Complex.ofRealHom Complex.continuous_ofReal
  calc
    EtaProductPhase.eulerProduct (x : ℂ) =
        ∏' n : ℕ, Complex.ofRealHom (1 - x * x^n) := by
      unfold EtaProductPhase.eulerProduct
      apply tprod_congr
      intro n
      simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        pow_succ]
      ring
    _ = (RNotes.PartI.Chapter02.qPochR x x : ℂ) := by
      exact hmap.symm

theorem tau_im (a : ℝ) : (tau a).im = a/2 := by
  unfold tau
  rw [show (1 + (a : ℂ)*Complex.I)/2 =
      (1/2 : ℂ) + ((a/2 : ℝ) : ℂ)*Complex.I by
    push_cast
    ring]
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im,
    Complex.normSq]

theorem tau_im_pos {a : ℝ} (ha : 0 < a) :
    0 < (tau a).im := by
  rw [tau_im]
  positivity

private theorem etaExponent_tau (a : ℝ) :
    (Real.pi : ℂ)*Complex.I*tau a/12 =
      ((Real.pi/24 : ℝ) : ℂ)*Complex.I +
        ((-Real.pi*a/24 : ℝ) : ℂ) := by
  calc
    _ = (Real.pi : ℂ)*Complex.I/24 +
        (Real.pi : ℂ)*(a : ℂ)*(Complex.I*Complex.I)/24 := by
      unfold tau
      ring
    _ = _ := by
      rw [Complex.I_mul_I]
      push_cast
      ring

theorem nome_tau (a : ℝ) :
    EtaProductPhase.q (tau a) =
      -(Real.exp (-Real.pi*a) : ℂ) := by
  have harg : 2*(Real.pi : ℂ)*Complex.I*tau a =
      (Real.pi : ℂ)*Complex.I + ((-Real.pi*a : ℝ) : ℂ) := by
    calc
      _ = (Real.pi : ℂ)*Complex.I +
          (Real.pi : ℂ)*(a : ℂ)*(Complex.I*Complex.I) := by
        unfold tau
        ring
      _ = _ := by
        rw [Complex.I_mul_I]
        push_cast
        ring
  unfold EtaProductPhase.q
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp]
  ring

private theorem norm_exp_real_I (b : ℝ) :
    ‖Complex.exp ((b : ℂ)*Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- The stronger, phase-correct identity, also useful for eta35. -/
theorem etaProduct_tau {a : ℝ} (ha : 0 < a) :
    EtaProductPhase.etaProduct (tau a) =
      Complex.exp (((Real.pi/24 : ℝ) : ℂ)*Complex.I) * (F a : ℂ) := by
  have hx0 := nome_pos a
  have hx := nome_lt_one ha
  have hbase : |-(Real.exp (-Real.pi*a))| < 1 := by
    rw [abs_neg, abs_of_pos hx0]
    exact hx
  have hprod := eulerProduct_ofReal (-(Real.exp (-Real.pi*a))) hbase
  unfold EtaProductPhase.etaProduct
  rw [etaExponent_tau, Complex.exp_add, nome_tau]
  rw [← Complex.ofReal_neg]
  rw [hprod, ← Complex.ofReal_exp]
  unfold F RNotes.PartI.Chapter02.f
  push_cast
  ring

theorem norm_etaProduct_tau {a : ℝ} (ha : 0 < a) :
    ‖EtaProductPhase.etaProduct (tau a)‖ = F a := by
  rw [etaProduct_tau ha, norm_mul, norm_exp_real_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (F_pos ha)]

/-- Same adapter as EtaSUnconditional.etaProduct_S, without importing
its unrelated cusp files. -/
private theorem etaProduct_S {z : ℂ} (hz : 0 < z.im) :
    EtaProductPhase.etaProduct (-1/z) =
      EtaSPhase.sFactor z * EtaProductPhase.etaProduct z := by
  simpa only [← EtaSTTransform.eta_eq_etaProduct, EtaSPhase.sFactor]
    using EtaSTTransform.eta_S hz

private theorem norm_eta_T (z : ℂ) :
    ‖EtaProductPhase.etaProduct (z+1)‖ =
      ‖EtaProductPhase.etaProduct z‖ := by
  rw [EtaProductPhase.etaProduct_T, norm_mul]
  have ht : ‖EtaProductPhase.tFactor‖ = 1 := by
    unfold EtaProductPhase.tFactor
    rw [show (Real.pi : ℂ)*Complex.I/12 =
      ((Real.pi/12 : ℝ) : ℂ)*Complex.I by push_cast; ring]
    exact norm_exp_real_I _
  rw [ht, one_mul]

private theorem norm_eta_T2 (z : ℂ) :
    ‖EtaProductPhase.etaProduct (z+2)‖ =
      ‖EtaProductPhase.etaProduct z‖ := by
  calc
    _ = ‖EtaProductPhase.etaProduct ((z+1)+1)‖ := by
      congr 2
      ring
    _ = ‖EtaProductPhase.etaProduct (z+1)‖ := norm_eta_T (z+1)
    _ = _ := norm_eta_T z

private theorem norm_sFactor_sq (z : ℂ) :
    ‖EtaSPhase.sFactor z‖^2 = ‖z‖ := by
  rw [← norm_pow, EtaSPhase.sFactor_sq, norm_mul, norm_neg,
    Complex.norm_I, one_mul]

private theorem norm_eta_S_sq {z : ℂ} (hz : 0 < z.im) :
    ‖EtaProductPhase.etaProduct (-1/z)‖^2 =
      ‖z‖ * ‖EtaProductPhase.etaProduct z‖^2 := by
  rw [etaProduct_S hz, norm_mul, mul_pow, norm_sFactor_sq]

/-- Pure algebra of T S T² S: z*w=ia and final point=tau(1/a). -/
private theorem inversion_word {a : ℝ} (ha : 0 < a) :
    let z := tau a
    let w := -1/z+2
    z*w = (a : ℂ)*Complex.I ∧
      -1/w+1 = tau (1/a) := by
  dsimp only
  let z := tau a
  let w := -1/z+2
  change z*w = (a : ℂ)*Complex.I ∧ -1/w+1 = tau (1/a)
  have hz := tau_im_pos ha
  have hz0 : z ≠ 0 := by
    intro h
    have hz' : 0 < z.im := hz
    rw [h] at hz'
    simpa using hz'
  have hw : 0 < w.im := by
    change 0 < (-1/z+2).im
    simpa using EtaSPhase.inversion_im_pos (z := z) hz
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simpa using hw
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hzw : z*w = (a : ℂ)*Complex.I := by
    calc
      z*w = 2*z-1 := by
        dsimp only [w]
        field_simp [hz0] <;> ring
      _ = _ := by
        dsimp [z, tau]
        ring
  have hprod : (z*w)*(tau (1/a)-1) = -z := by
    rw [hzw]
    calc
      (a : ℂ)*Complex.I*(tau (1/a)-1) =
          (Complex.I*Complex.I-(a : ℂ)*Complex.I)/2 := by
        unfold tau
        push_cast
        field_simp [haC] <;> ring
      _ = -z := by
        rw [Complex.I_mul_I]
        dsimp [z, tau]
        ring
  have hcancel : w*(tau (1/a)-1) = -1 := by
    apply mul_left_cancel₀ hz0
    rw [← mul_assoc, hprod]
    ring
  have hdiv : tau (1/a)-1 = -1/w := by
    apply (eq_div_iff hw0).2
    rw [mul_comm]
    exact hcancel
  refine ⟨hzw, ?_⟩
  calc
    -1/w+1 = (tau (1/a)-1)+1 := by rw [hdiv]
    _ = tau (1/a) := by ring

theorem etaNorm_inversion_sq {a : ℝ} (ha : 0 < a) :
    ‖EtaProductPhase.etaProduct (tau (1/a))‖^2 =
      a * ‖EtaProductPhase.etaProduct (tau a)‖^2 := by
  let z := tau a
  let w := -1/z+2
  have hz : 0 < z.im := tau_im_pos ha
  have hw : 0 < w.im := by
    change 0 < (-1/z+2).im
    simpa using EtaSPhase.inversion_im_pos hz
  obtain ⟨hzw, hword⟩ := inversion_word ha
  change z*w = (a : ℂ)*Complex.I at hzw
  change -1/w+1 = tau (1/a) at hword
  change ‖EtaProductPhase.etaProduct (tau (1/a))‖^2 =
      a * ‖EtaProductPhase.etaProduct z‖^2
  have hnorm : ‖z‖ * ‖w‖ = a := by
    rw [← norm_mul, hzw, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ = ‖EtaProductPhase.etaProduct (-1/w+1)‖^2 := by rw [hword]
    _ = ‖EtaProductPhase.etaProduct (-1/w)‖^2 := by rw [norm_eta_T]
    _ = ‖w‖ * ‖EtaProductPhase.etaProduct w‖^2 := norm_eta_S_sq hw
    _ = ‖w‖ * ‖EtaProductPhase.etaProduct (-1/z)‖^2 := by
      have hTw : ‖EtaProductPhase.etaProduct w‖ =
          ‖EtaProductPhase.etaProduct (-1/z)‖ := norm_eta_T2 (-1/z)
      rw [hTw]
    _ = ‖w‖ * (‖z‖ * ‖EtaProductPhase.etaProduct z‖^2) := by
      rw [norm_eta_S_sq hz]
    _ = a * ‖EtaProductPhase.etaProduct z‖^2 := by
      rw [show ‖w‖*(‖z‖*‖EtaProductPhase.etaProduct z‖^2) =
        (‖z‖*‖w‖)*‖EtaProductPhase.etaProduct z‖^2 by ring,
        hnorm]

/-- Requested real inversion, with the positive real square root. -/
theorem F_inversion (a : ℝ) (ha : 0 < a) :
    F (1/a) = Real.sqrt a * F a := by
  have hai : 0 < 1/a := one_div_pos.mpr ha
  have h := etaNorm_inversion_sq ha
  rw [norm_etaProduct_tau hai, norm_etaProduct_tau ha] at h
  have hs : (Real.sqrt a * F a)^2 = a * (F a)^2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hf : (F (1/a)-Real.sqrt a*F a) *
      (F (1/a)+Real.sqrt a*F a) = 0 := by
    nlinarith only [h, hs]
  have hp : 0 < F (1/a)+Real.sqrt a*F a :=
    add_pos (F_pos hai) (mul_pos (Real.sqrt_pos.2 ha) (F_pos ha))
  rcases mul_eq_zero.mp hf with hzero | hzero
  · linarith
  · exact False.elim (hp.ne' hzero)

/-- Requested regression at the fixed point a=1. -/
theorem F_inversion_one : F (1/1) = Real.sqrt 1 * F 1 :=
  F_inversion 1 (by norm_num)

end RNotes.PartI.Chapter02.EtaRealInversion


