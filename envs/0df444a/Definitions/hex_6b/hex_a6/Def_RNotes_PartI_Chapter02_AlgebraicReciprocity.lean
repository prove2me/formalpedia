-- Prove2me | Definitions.hex_6b.hex_a6.Def_RNotes_PartI_Chapter02_AlgebraicReciprocity
-- name    : RNotes_PartI_Chapter02_AlgebraicReciprocity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:05:56.551866+00:00
-- url     : https://prove2.me/theorems/6ba61570-c287-564d-8b66-770519177fad
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.AlgebraicReciprocity
-- statement:
--   Support module `RNotes.PartI.Chapter02.AlgebraicReciprocity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.AlgebraicReciprocity of the rnote repository at 70aab5fc.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_06.hex_77.Def_RNotes_PartIII_Chapter06_EtaNormalizedMatrix
import Definitions.hex_12.hex_63.Def_RNotes_PartIII_Chapter06_EtaSTTransform

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Algebraic reciprocity for eta quotients (Q16908)

This file provides the algebraic reciprocity machinery for eta quotients
used in class invariant computations and special values.

The key results:
1. F_inversion, H_inversion: half-line inversion formulas from eta S-transform
2. weberG_inversion, G_reciprocity: Weber class invariant reciprocity
3. A_reciprocity, K_reciprocity: degree-five eta quotient reciprocity

All proofs use norm elimination to avoid cpow branch selection.
-/

namespace RNotes.PartI.Chapter02.AlgebraicReciprocity

open RNotes.PartIII.Chapter06
open scoped BigOperators

/-- Nome parameterization: q(a) = exp(-πa). -/
noncomputable def q (a : ℝ) : ℝ := Real.exp (-Real.pi*a)

/-- F(a) = exp(-πa/24) * f(q(a)) where f(x) = (-x;-x)_∞. -/
noncomputable def F (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*a/24) * f (q a)

/-- H(a) = exp(-πa/12) * (q(2a);q(2a))_∞. -/
noncomputable def H (a : ℝ) : ℝ :=
  Real.exp (-Real.pi*a/12) * qPochR (q (2*a)) (q (2*a))

/-- τ(a) = (1 + ai)/2 in the upper half-plane. -/
noncomputable def tau (a : ℝ) : ℂ :=
  (1 + (a : ℂ)*Complex.I)/2

/-- ia(a) = ai on the imaginary axis. -/
noncomputable def ia (a : ℝ) : ℂ := (a : ℂ)*Complex.I

private theorem q_pos (a : ℝ) : 0 < q a := Real.exp_pos _

private theorem q_lt_one {a : ℝ} (ha : 0 < a) : q a < 1 := by
  unfold q
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) ha)

private theorem q_abs {a : ℝ} (ha : 0 < a) : |q a| < 1 := by
  rw [abs_of_pos (q_pos a)]
  exact q_lt_one ha

/-- Positivity of F. -/
theorem F_pos {a : ℝ} (ha : 0 < a) : 0 < F a := by
  have h : |-(q a)| < 1 := by simpa only [abs_neg] using q_abs ha
  unfold F f
  exact mul_pos (Real.exp_pos _) (qPochR_pos _ _ h h)

/-- Positivity of H. -/
theorem H_pos {a : ℝ} (ha : 0 < a) : 0 < H a := by
  have h := q_abs (show 0 < 2*a by positivity)
  unfold H
  exact mul_pos (Real.exp_pos _) (qPochR_pos _ _ h h)

/-- Cast of Euler product to complex. -/
private theorem euler_cast (x : ℝ) (hx : |x| < 1) :
    EtaProductPhase.eulerProduct (x : ℂ) = (qPochR x x : ℂ) := by
  have hm := (qPochR_multipliable x x hx).map_tprod
    Complex.ofRealHom Complex.continuous_ofReal
  calc
    EtaProductPhase.eulerProduct (x : ℂ) =
        ∏' n : ℕ, Complex.ofRealHom (1-x*x^n) := by
      unfold EtaProductPhase.eulerProduct
      apply tprod_congr
      intro n
      simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
        pow_succ]
      ring
    _ = (qPochR x x : ℂ) := hm.symm

/-- Eta S-transform in terms of etaProduct. -/
private theorem etaS {z : ℂ} (hz : 0 < z.im) :
    EtaProductPhase.etaProduct (-1/z) =
      EtaSPhase.sFactor z * EtaProductPhase.etaProduct z := by
  simpa only [← EtaSTTransform.eta_eq_etaProduct, EtaSPhase.sFactor]
    using EtaSTTransform.eta_S hz

/-- Norm of sFactor. -/
private theorem norm_sFactor_sq (z : ℂ) :
    ‖EtaSPhase.sFactor z‖^2 = ‖z‖ := by
  rw [← norm_pow, EtaSPhase.sFactor_sq, norm_mul, norm_neg,
    Complex.norm_I, one_mul]

/-- Norm of phase factor. -/
private theorem norm_phase (b : ℝ) :
    ‖Complex.exp ((b : ℂ)*Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- Imaginary part of τ. -/
private theorem tau_im (a : ℝ) : (tau a).im = a/2 := by
  unfold tau
  rw [show (1+(a:ℂ)*Complex.I)/2 =
    (1/2:ℂ)+((a/2:ℝ):ℂ)*Complex.I by push_cast; ring]
  norm_num [Complex.add_im, Complex.mul_im, Complex.div_im, Complex.normSq]

/-- Norm of etaProduct at τ(a). -/
private theorem eta_norm_tau {a : ℝ} (ha : 0 < a) :
    ‖EtaProductPhase.etaProduct (tau a)‖ = F a := by
  have harg : 2*(Real.pi:ℂ)*Complex.I*tau a =
      (Real.pi:ℂ)*Complex.I + ((-Real.pi*a:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*Complex.I +
          (Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I) := by
        unfold tau
        ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq : EtaProductPhase.q (tau a) = (-(q a) : ℝ) := by
    unfold EtaProductPhase.q q
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I,
      ← Complex.ofReal_exp]
    push_cast
    ring
  have he : (Real.pi:ℂ)*Complex.I*tau a/12 =
      ((Real.pi/24:ℝ):ℂ)*Complex.I + ((-Real.pi*a/24:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*Complex.I/24 +
          (Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I)/24 := by
        unfold tau
        ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hprod := euler_cast (-(q a))
    (by simpa only [abs_neg] using q_abs ha)
  have hphase : EtaProductPhase.etaProduct (tau a) =
      Complex.exp (((Real.pi/24:ℝ):ℂ)*Complex.I) * (F a:ℂ) := by
    unfold EtaProductPhase.etaProduct
    rw [he, Complex.exp_add, hq, hprod, ← Complex.ofReal_exp]
    unfold F f
    push_cast
    ring
  rw [hphase, norm_mul, norm_phase, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (F_pos ha)]

/-- Norm of etaProduct at ia(a). -/
private theorem eta_norm_ia {a : ℝ} (ha : 0 < a) :
    ‖EtaProductPhase.etaProduct (ia a)‖ = H a := by
  have he : (Real.pi:ℂ)*Complex.I*ia a/12 =
      ((-Real.pi*a/12:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I)/12 := by
        unfold ia; ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hq : EtaProductPhase.q (ia a) = (q (2*a):ℂ) := by
    have hh : 2*(Real.pi:ℂ)*Complex.I*ia a =
        ((-Real.pi*(2*a):ℝ):ℂ) := by
      calc
        _ = 2*(Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I) := by
          unfold ia; ring
        _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
    unfold EtaProductPhase.q q
    rw [hh, ← Complex.ofReal_exp]
  have hp := euler_cast (q (2*a)) (q_abs (show 0 < 2*a by positivity))
  have hcast : EtaProductPhase.etaProduct (ia a) = (H a:ℂ) := by
    unfold EtaProductPhase.etaProduct
    rw [he, ← Complex.ofReal_exp, hq, hp]
    unfold H
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (H_pos ha)]

/-- Positive root lemma. -/
private theorem positive_root {a x y : ℝ}
    (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (h : x^2=a*y^2) : x=Real.sqrt a*y := by
  have hs : (Real.sqrt a*y)^2=a*y^2 := by
    rw [mul_pow, Real.sq_sqrt ha.le]
  have hf : (x-Real.sqrt a*y)*(x+Real.sqrt a*y)=0 := by
    nlinarith only [h,hs]
  have hp : 0 < x+Real.sqrt a*y :=
    add_pos hx (mul_pos (Real.sqrt_pos.2 ha) hy)
  rcases mul_eq_zero.mp hf with hz | hz
  · linarith
  · exact False.elim (hp.ne' hz)

/-- Half-line inversion for F from the eta S-transform. -/
theorem F_inversion (a : ℝ) (ha : 0 < a) :
    F (1/a) = Real.sqrt a*F a := by
  let z := tau a
  have hz : 0 < z.im := by
    change 0 < (tau a).im
    rw [tau_im]
    positivity
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hden : (2:ℂ)*z-1=(a:ℂ)*Complex.I := by
    dsimp [z,tau]
    ring
  have hd0 : (2:ℂ)*z-1 ≠ 0 := by
    rw [hden]
    exact mul_ne_zero haC Complex.I_ne_zero
  have hpoint : EtaSCocycle.mobius 1 (-1) 2 (-1) z = tau (1/a) := by
    unfold EtaSCocycle.mobius
    push_cast
    simp only [one_mul, ← sub_eq_add_neg]
    apply (div_eq_iff hd0).2
    rw [hden]
    dsimp [z,tau]
    push_cast
    field_simp [haC] <;> ring_nf <;>
      simp [Complex.I_sq, Complex.I_mul_I] <;> ring
  have h := EtaEuclideanArithmetic.etaProduct_normalized_of_S
    (fun w hw => etaS hw)
    (a := 1) (c := 2) (b := -1) (d := -1)
    (by norm_num) (by norm_num) (by norm_num) hz
  have h' : EtaProductPhase.etaProduct (tau (1/a)) =
      EtaEuclideanArithmetic.phaseFactor 1 2 (-1) *
        EtaSPhase.sFactor (2*z-1) * EtaProductPhase.etaProduct z := by
    norm_num at h
    rw [hpoint] at h
    simpa only [sub_eq_add_neg] using h
  have hphase : ‖EtaEuclideanArithmetic.phaseFactor 1 2 (-1)‖=1 := by
    unfold EtaEuclideanArithmetic.phaseFactor
    rw [show (Real.pi:ℂ)*Complex.I*
        (EtaEuclideanArithmetic.phase 1 2 (-1):ℂ) =
        ((Real.pi*EtaEuclideanArithmetic.phase 1 2 (-1):ℝ):ℂ)*
          Complex.I by push_cast; ring]
    exact norm_phase _
  have hsq := congrArg (fun v : ℂ => ‖v‖^2) h'
  simp only [norm_mul, hphase, one_mul, mul_pow, norm_sFactor_sq] at hsq
  rw [hden, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha] at hsq
  have hi : 0 < 1/a := one_div_pos.mpr ha
  change ‖EtaProductPhase.etaProduct (tau (1/a))‖^2 =
    a*‖EtaProductPhase.etaProduct (tau a)‖^2 at hsq
  rw [eta_norm_tau hi, eta_norm_tau ha] at hsq
  exact positive_root ha (F_pos hi) (F_pos ha) hsq

/-- Inversion for H. -/
theorem H_inversion (a : ℝ) (ha : 0 < a) :
    H (1/a) = Real.sqrt a*H a := by
  have hz : 0 < (ia a).im := by simpa [ia,Complex.mul_im] using ha
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hiC : (ia a) ≠ 0 := mul_ne_zero haC Complex.I_ne_zero
  have hpoint : -1/ia a = ia (1/a) := by
    apply (div_eq_iff hiC).2
    unfold ia
    push_cast
    field_simp [haC] <;> simp [Complex.I_mul_I] <;> ring
  have h := congrArg (fun v : ℂ => ‖v‖^2) (etaS hz)
  change ‖EtaProductPhase.etaProduct (-1/ia a)‖^2 =
    ‖EtaSPhase.sFactor (ia a) * EtaProductPhase.etaProduct (ia a)‖^2 at h
  rw [hpoint, norm_mul, mul_pow, norm_sFactor_sq] at h
  have hn : ‖ia a‖=a := by
    unfold ia
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
  rw [hn, eta_norm_ia (one_div_pos.mpr ha), eta_norm_ia ha] at h
  exact positive_root ha (H_pos (one_div_pos.mpr ha)) (H_pos ha) h

/-- Weber's class invariant in the square-root parameter a. -/
noncomputable def weberG (a : ℝ) : ℝ :=
  (2:ℝ)^(-(1:ℝ)/4) * (F a/H a)

/-- Inversion formula for Weber G. -/
theorem weberG_inversion (a : ℝ) (ha : 0 < a) :
    weberG (1/a) = weberG a := by
  unfold weberG
  rw [F_inversion a ha,H_inversion a ha]
  field_simp [(Real.sqrt_pos.2 ha).ne',(H_pos ha).ne']

/-- Source notation (2.3.4); the sqrt parameter is n. -/
noncomputable def G (n : ℝ) : ℝ := weberG (Real.sqrt n)

/-- Reciprocity for G. -/
theorem G_reciprocity (n : ℝ) (hn : 0 < n) :
    G (1/n)=G n := by
  unfold G
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
  exact weberG_inversion _ (Real.sqrt_pos.2 hn)

/-- Degree-five normalized eta quotient. -/
noncomputable def A (a : ℝ) : ℝ := F a/F (5*a)
noncomputable def K (a : ℝ) : ℝ := A a ^ 6

/-- Positivity of A. -/
theorem A_pos {a : ℝ} (ha : 0 < a) : 0 < A a :=
  div_pos (F_pos ha) (F_pos (by positivity))

/-- Positivity of K. -/
theorem K_pos {a : ℝ} (ha : 0 < a) : 0 < K a := by
  unfold K
  exact pow_pos (A_pos ha) _

/-- Reciprocity for A. -/
theorem A_reciprocity (a : ℝ) (ha : 0 < a) :
    A a * A (1/(5*a)) = Real.sqrt 5 := by
  have h5a : 0 < 5*a := by positivity
  have hscale : 5*(1/(5*a))=1/a := by
    field_simp [ha.ne'] <;> ring
  have hroot : Real.sqrt (5*a)=Real.sqrt 5*Real.sqrt a :=
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5) a
  unfold A
  rw [hscale,F_inversion (5*a) h5a,F_inversion a ha,hroot]
  field_simp [(F_pos ha).ne',(F_pos h5a).ne',
    (Real.sqrt_pos.2 ha).ne'] <;> ring

/-- Reciprocity for K. -/
theorem K_reciprocity (a : ℝ) (ha : 0 < a) :
    K a * K (1/(5*a)) = 125 := by
  unfold K
  rw [← mul_pow,A_reciprocity a ha,
    show (6:ℕ)=2*3 by decide,pow_mul,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  norm_num

/-- Euler product normalization in (2.2.15). -/
noncomputable def J (a : ℝ) : ℝ := F (5*a) / F a

/-- Positivity of J. -/
theorem J_pos {a : ℝ} (ha : 0 < a) : 0 < J a :=
  div_pos (F_pos (by positivity)) (F_pos ha)

/-- Relation between J and A. -/
theorem J_eq_invA (a : ℝ) (ha : 0 < a) : J a = 1 / A a := by
  unfold J A
  field_simp [(F_pos ha).ne', (F_pos (by positivity)).ne']

/-- Reciprocity for J. -/
theorem J_reciprocity (a : ℝ) (ha : 0 < a) :
    J a * J (1/(5*a)) = 1 / Real.sqrt 5 := by
  rw [J_eq_invA a ha, J_eq_invA _ (by positivity),
    one_div_mul_one_div, A_reciprocity a ha]

end RNotes.PartI.Chapter02.AlgebraicReciprocity


