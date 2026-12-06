-- Prove2me | Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
-- name    : RNotes_PartII_Chapter01_QPochhammerLogDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:12:40.329937+00:00
-- url     : https://prove2.me/theorems/3c24dadb-92f8-553e-979e-e56ab9d9d303
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.QPochhammerLogDerivative
-- statement:
--   Support module `RNotes.PartII.Chapter01.QPochhammerLogDerivative` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.QPochhammerLogDerivative of the rnote repository at 10f18208.

import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Logarithmic derivative of the infinite q-Pochhammer product

For a base in the open unit disk, the product `(z;Q)_infinity` is locally
uniform in `z`.  Mathlib's logarithmic-derivative theorem for locally uniform
infinite products therefore identifies its derivative with the corresponding
Lambert series.  The formulation below is restricted to `‖z‖ < 1`, which is
exactly the regular region needed by Entry 3.4.3 and gives a uniform lower
bound for every denominator.
-/

namespace RNotes.PartII.Chapter01.QPochhammerLogDerivative

open RNotes
open Filter

/-- The logarithmic-derivative summand for `(z;Q)_infinity`. -/
noncomputable def lambertTerm (z Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ n / (1 - z * Q ^ n)

/-- The logarithmic-derivative Lambert series is absolutely summable in the
open bidisk. -/
theorem lambertTerm_summable {z Q : ℂ}
    (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    Summable (lambertTerm z Q) := by
  let c : ℝ := 1 - ‖z‖
  have hc : 0 < c := by
    dsimp [c]
    exact sub_pos.mpr hz
  have hgeom : Summable (fun n : ℕ => ‖Q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg Q) hQ
  have hmajor : Summable (fun n : ℕ => (1 / c) * ‖Q‖ ^ n) :=
    hgeom.mul_left (1 / c)
  apply hmajor.of_norm_bounded
  intro n
  have hQpow : ‖Q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  have hmul : ‖z * Q ^ n‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow]
    simpa using mul_le_of_le_one_right (norm_nonneg z) hQpow
  have hdenLower : c ≤ ‖1 - z * Q ^ n‖ := by
    calc
      c ≤ 1 - ‖z * Q ^ n‖ := by
        dsimp [c]
        exact sub_le_sub_left hmul 1
      _ = ‖(1 : ℂ)‖ - ‖z * Q ^ n‖ := by simp
      _ ≤ ‖1 - z * Q ^ n‖ :=
        norm_sub_norm_le (1 : ℂ) (z * Q ^ n)
  have hdenPos : 0 < ‖1 - z * Q ^ n‖ := hc.trans_le hdenLower
  rw [lambertTerm, norm_div, norm_pow]
  calc
    ‖Q‖ ^ n / ‖1 - z * Q ^ n‖ ≤ ‖Q‖ ^ n / c :=
      div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg Q) n)
        hc hdenLower
    _ = (1 / c) * ‖Q‖ ^ n := by ring

/-- No factor of `(z;Q)_infinity` vanishes in the open bidisk. -/
theorem qPochhammerFactor_ne_zero_of_norm_lt_one {z Q : ℂ}
    (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    qPochhammerFactor z Q n ≠ 0 := by
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro h
  have hQpow : ‖Q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  have hlt : ‖z * Q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) hQpow).trans_lt hz
  have hone : ‖z * Q ^ n‖ = 1 := by rw [← h, norm_one]
  exact (ne_of_lt hlt) hone

/-- The logarithmic derivative of a single q-Pochhammer factor. -/
theorem logDeriv_qPochhammerFactor (z Q : ℂ) (n : ℕ) :
    logDeriv (fun w : ℂ => qPochhammerFactor w Q n) z =
      -lambertTerm z Q n := by
  have hd : HasDerivAt
      (fun w : ℂ => qPochhammerFactor w Q n) (-Q ^ n) z := by
    unfold qPochhammerFactor
    convert (hasDerivAt_const z (1 : ℂ)).sub
      ((hasDerivAt_id z).mul_const (Q ^ n)) using 1 <;> (try rfl) <;> ring
  rw [logDeriv_apply, hd.deriv]
  unfold lambertTerm qPochhammerFactor
  ring

/-- A single q-Pochhammer factor is an affine entire function. -/
theorem differentiable_qPochhammerFactor (Q : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ => qPochhammerFactor z Q n) := by
  intro z
  unfold qPochhammerFactor
  fun_prop

/-- The infinite q-Pochhammer product converges locally uniformly on the
open unit disk in its first parameter. -/
theorem multipliableLocallyUniformlyOn_qPochhammerFactor (Q : ℂ)
    (hQ : ‖Q‖ < 1) :
    MultipliableLocallyUniformlyOn
      (fun n : ℕ => fun z : ℂ => qPochhammerFactor z Q n)
      (Metric.ball 0 1) := by
  have hgeom : Summable (fun n : ℕ => ‖Q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg Q) hQ
  have hbound :
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖-(z * Q ^ n)‖ ≤ ‖Q‖ ^ n := by
    filter_upwards with n
    intro z hz
    have hzle : ‖z‖ ≤ 1 := by
      have hzlt : ‖z‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      exact hzlt.le
    rw [norm_neg, norm_mul, norm_pow]
    simpa using mul_le_of_le_one_left (pow_nonneg (norm_nonneg Q) n) hzle
  have hprod := Summable.multipliableLocallyUniformlyOn_nat_one_add
    (f := fun n : ℕ => fun z : ℂ => -(z * Q ^ n))
    Metric.isOpen_ball hgeom hbound (fun n => by fun_prop)
  simpa [qPochhammerFactor, sub_eq_add_neg] using hprod

/-- Exact logarithmic derivative of `(z;Q)_infinity` in the open bidisk. -/
theorem logDeriv_qPochhammerInfinity {z Q : ℂ}
    (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    logDeriv (fun w : ℂ => qPochhammerInfinity w Q) z =
      -∑' n : ℕ, lambertTerm z Q n := by
  let s : Set ℂ := Metric.ball 0 1
  let x : s := ⟨z, by
    simpa [s, Metric.mem_ball, dist_zero_right] using hz⟩
  have hf : ∀ n : ℕ, qPochhammerFactor z Q n ≠ 0 :=
    fun n => qPochhammerFactor_ne_zero_of_norm_lt_one hz hQ n
  have hm : Summable (fun n : ℕ =>
      logDeriv (fun w : ℂ => qPochhammerFactor w Q n) z) := by
    exact (lambertTerm_summable hz hQ).neg.congr
      (fun n => (logDeriv_qPochhammerFactor z Q n).symm)
  have htend : MultipliableLocallyUniformlyOn
      (fun n : ℕ => fun w : ℂ => qPochhammerFactor w Q n) s := by
    simpa [s] using multipliableLocallyUniformlyOn_qPochhammerFactor Q hQ
  have hnez : qPochhammerInfinity z Q ≠ 0 :=
    qPochhammerInfinity_ne_zero z Q hQ hf
  have hlog := logDeriv_tprod_eq_tsum
    (f := fun n : ℕ => fun w : ℂ => qPochhammerFactor w Q n)
    (x := x) (by simpa [s] using Metric.isOpen_ball)
    (by simpa [x] using x.property)
    (fun n => by simpa [x] using hf n)
    (fun n => (differentiable_qPochhammerFactor Q n).differentiableOn)
      hm htend (by
      simpa [qPochhammerInfinity, x] using hnez)
  have hsum :
      (∑' n : ℕ,
        logDeriv (fun w : ℂ => qPochhammerFactor w Q n) z) =
        -∑' n : ℕ, lambertTerm z Q n := by
    rw [← tsum_neg]
    apply tsum_congr
    exact fun n => logDeriv_qPochhammerFactor z Q n
  simpa [qPochhammerInfinity, x, hsum] using hlog

/-- Derivative form of the logarithmic-derivative identity. -/
theorem hasDerivAt_qPochhammerInfinity {z Q : ℂ}
    (hz : ‖z‖ < 1) (hQ : ‖Q‖ < 1) :
    HasDerivAt (fun w : ℂ => qPochhammerInfinity w Q)
      (-qPochhammerInfinity z Q * ∑' n : ℕ, lambertTerm z Q n) z := by
  let s : Set ℂ := Metric.ball 0 1
  have hzmem : z ∈ s := by
    simpa [s, Metric.mem_ball, dist_zero_right] using hz
  have htend : MultipliableLocallyUniformlyOn
      (fun n : ℕ => fun w : ℂ => qPochhammerFactor w Q n) s := by
    simpa [s] using multipliableLocallyUniformlyOn_qPochhammerFactor Q hQ
  have hpartial :
      ∀ᶠ t : Finset ℕ in atTop,
        DifferentiableOn ℂ
          (fun w : ℂ => ∏ n ∈ t, qPochhammerFactor w Q n) s := by
    filter_upwards with t
    exact DifferentiableOn.fun_finset_prod
      (fun n _ => (differentiable_qPochhammerFactor Q n).differentiableOn)
  have hdiffOn : DifferentiableOn ℂ
      (fun w : ℂ => qPochhammerInfinity w Q) s := by
    change DifferentiableOn ℂ
      (fun w : ℂ => ∏' n : ℕ, qPochhammerFactor w Q n) s
    exact htend.hasProdLocallyUniformlyOn.differentiableOn hpartial
      (by simpa [s] using Metric.isOpen_ball)
  have hsOpen : IsOpen s := by
    simpa [s] using Metric.isOpen_ball
  have hdiffAt : DifferentiableAt ℂ
      (fun w : ℂ => qPochhammerInfinity w Q) z :=
    hdiffOn.differentiableAt
      (hsOpen.mem_nhds hzmem)
  have hnez : qPochhammerInfinity z Q ≠ 0 :=
    qPochhammerInfinity_ne_zero z Q hQ
      (fun n => qPochhammerFactor_ne_zero_of_norm_lt_one hz hQ n)
  have hlog := logDeriv_qPochhammerInfinity hz hQ
  rw [logDeriv_apply] at hlog
  have hderiv : deriv (fun w : ℂ => qPochhammerInfinity w Q) z =
      -qPochhammerInfinity z Q * ∑' n : ℕ, lambertTerm z Q n := by
    apply (div_eq_iff hnez).mp at hlog
    calc
      deriv (fun w : ℂ => qPochhammerInfinity w Q) z =
          (-∑' n : ℕ, lambertTerm z Q n) *
            qPochhammerInfinity z Q := hlog
      _ = -qPochhammerInfinity z Q *
          ∑' n : ℕ, lambertTerm z Q n := by ring
  rw [← hderiv]
  exact hdiffAt.hasDerivAt

/-- Continuity of an infinite q-Pochhammer after a continuous change of its
first parameter, provided the value at the base point lies in the open unit
disk. -/
theorem continuousAt_qPochhammerInfinity_comp
    {f : ℂ → ℂ} {x Q : ℂ}
    (hf : ContinuousAt f x) (hfx : ‖f x‖ < 1) (hQ : ‖Q‖ < 1) :
    ContinuousAt (fun z : ℂ => qPochhammerInfinity (f z) Q) x := by
  exact (hasDerivAt_qPochhammerInfinity hfx hQ).continuousAt.comp hf

end RNotes.PartII.Chapter01.QPochhammerLogDerivative


