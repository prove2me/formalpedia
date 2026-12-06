-- Prove2me | Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
-- name    : RNotes_PartII_Chapter01_EntirePochSeries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:30:32.519591+00:00
-- url     : https://prove2.me/theorems/da18002b-61e4-530d-9683-8d9528a05691
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.EntirePochSeries
-- statement:
--   Support module `RNotes.PartII.Chapter01.EntirePochSeries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.EntirePochSeries of the rnote repository at 163a232e.

import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib.Analysis.Calculus.SmoothSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entire q-series with polynomial q-Pochhammer coefficients

This file supplies the local derivative bounds used for analytic continuation
in the Chapter 1 corollaries.  A finite q-Pochhammer whose parameter depends
linearly on a complex variable is treated as an explicit polynomial.  Its
derivative grows at most exponentially in the truncation length, so a
quadratic q-power makes the resulting function series locally normally
convergent.
-/

namespace RNotes.PartII.Chapter01.EntirePochSeries

open RNotes
open Filter
open scoped Topology

/-- The derivative, in the parameter `z`, of `(z*c;Q)_n`. -/
noncomputable def parameterDeriv (c Q : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z =>
      parameterDeriv c Q n z * (1 - z * c * Q ^ n) +
        RNotes.Upstream.finiteQPoch (z * c) Q n * (-(c * Q ^ n))

/-- The recursive expression above is the actual complex derivative. -/
theorem hasDerivAt_finiteQPoch_parameter (c Q z : ℂ) (n : ℕ) :
    HasDerivAt
      (fun w : ℂ => RNotes.Upstream.finiteQPoch (w * c) Q n)
      (parameterDeriv c Q n z) z := by
  induction n with
  | zero =>
      simpa [parameterDeriv] using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
      have hfactor :
          HasDerivAt (fun w : ℂ => 1 - w * c * Q ^ n)
            (-(c * Q ^ n)) z := by
        convert
          (hasDerivAt_const z (1 : ℂ)).sub
            (((hasDerivAt_id z).mul_const c).mul_const (Q ^ n)) using 1 <;> (try rfl)
        ring
      first | exact ih.mul hfactor | (have hsimpa_aux := ih.mul hfactor; simp [RNotes.Upstream.finiteQPoch_succ, parameterDeriv, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ih.mul hfactor; simp [RNotes.Upstream.finiteQPoch_succ, parameterDeriv, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [RNotes.Upstream.finiteQPoch_succ, parameterDeriv, mul_assoc] using ih.mul hfactor

/-- Elementary exponential bound for `(z*c;Q)_n` on a closed disk. -/
theorem norm_finiteQPoch_parameter_le (c Q z : ℂ) (R : ℝ)
    (hQ : ‖Q‖ < 1) (_hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ ≤
      (1 + R * ‖c‖) ^ n := by
  have heq :
      RNotes.Upstream.finiteQPoch (z * c) Q n =
        Entry_1_3_2.scaledFinitePoch 1 (-(z * c)) Q n := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-(z * c)) Q (one_ne_zero : (1 : ℂ) ≠ 0) n
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-(z * c)) Q hQ n
  rw [heq]
  rw [norm_neg, norm_mul, norm_one] at hbound
  have hzc : ‖z‖ * ‖c‖ ≤ R * ‖c‖ :=
    mul_le_mul_of_nonneg_right hz (norm_nonneg c)
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hzc 1) n)

/-- Exponential derivative bound for `(z*c;Q)_n` on a closed disk. -/
theorem norm_parameterDeriv_le (c Q z : ℂ) (R : ℝ)
    (hQ : ‖Q‖ < 1) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖parameterDeriv c Q n z‖ ≤
      (n : ℝ) * ‖c‖ * (1 + R * ‖c‖) ^ n := by
  let M : ℝ := 1 + R * ‖c‖
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hR (norm_nonneg c)]
  have hM0 : 0 ≤ M := le_trans (by norm_num) hM1
  induction n with
  | zero =>
      simp [parameterDeriv]
  | succ n ih =>
      rw [parameterDeriv]
      have hQpow : ‖Q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg Q) hQ.le
      have hlinear : ‖z * c * Q ^ n‖ ≤ R * ‖c‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        calc
          ‖z‖ * ‖c‖ * ‖Q‖ ^ n ≤ R * ‖c‖ * ‖Q‖ ^ n := by
            gcongr
          _ ≤ R * ‖c‖ * 1 :=
            mul_le_mul_of_nonneg_left hQpow
              (mul_nonneg hR (norm_nonneg c))
          _ = R * ‖c‖ := by ring
      have hfactor : ‖1 - z * c * Q ^ n‖ ≤ M := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖z * c * Q ^ n‖ := norm_sub_le _ _
          _ ≤ 1 + R * ‖c‖ := by simpa using add_le_add_left hlinear 1
          _ = M := rfl
      have hderivFactor : ‖-(c * Q ^ n)‖ ≤ ‖c‖ := by
        rw [norm_neg, norm_mul, norm_pow]
        simpa using mul_le_of_le_one_right (norm_nonneg c) hQpow
      have hfinite := norm_finiteQPoch_parameter_le c Q z R hQ hR hz n
      change
        ‖parameterDeriv c Q n z * (1 - z * c * Q ^ n) +
            RNotes.Upstream.finiteQPoch (z * c) Q n *
              (-(c * Q ^ n))‖ ≤
          ((n + 1 : ℕ) : ℝ) * ‖c‖ * M ^ (n + 1)
      calc
        _ ≤ ‖parameterDeriv c Q n z‖ * ‖1 - z * c * Q ^ n‖ +
              ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ *
                ‖-(c * Q ^ n)‖ := by
          simpa only [norm_mul] using norm_add_le
            (parameterDeriv c Q n z * (1 - z * c * Q ^ n))
            (RNotes.Upstream.finiteQPoch (z * c) Q n *
              (-(c * Q ^ n)))
        _ ≤ ((n : ℝ) * ‖c‖ * M ^ n) * M + M ^ n * ‖c‖ := by
          exact add_le_add
            (mul_le_mul ih hfactor (norm_nonneg _) (by positivity))
            (mul_le_mul hfinite hderivFactor (norm_nonneg _)
              (pow_nonneg hM0 n))
        _ ≤ ((n : ℝ) * ‖c‖ * M ^ n) * M +
              (M ^ n * ‖c‖) * M := by
          exact add_le_add_right
            (le_mul_of_one_le_right
              (mul_nonneg (pow_nonneg hM0 n) (norm_nonneg c)) hM1) _
        _ = ((n + 1 : ℕ) : ℝ) * ‖c‖ * M ^ (n + 1) := by
          rw [pow_succ, Nat.cast_succ]
          ring

/-! ## A reusable entire finite-Pochhammer series

Many notebook entries contain a series whose `n`th coefficient is a fixed
rapidly decaying weight multiplied by `(z*c;Q)_n`.  The next construction
isolates the common analytic argument: finite q-Pochhammers grow at most
exponentially on compact `z`-disks, while the supplied weight absorbs every
exponential and the extra linear factor arising after differentiation.
-/

/-- A finite-q-Pochhammer series with a linearly varying parameter.  The
sequence `weight` contains all factors independent of `z`, including fixed
denominators and the quadratic q-power that supplies normal convergence. -/
noncomputable def linearPochSeriesTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (z * c) Q n * weight n

/-- The sum of the linearly parameterized finite-q-Pochhammer terms. -/
noncomputable def linearPochSeries
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, linearPochSeriesTerm c Q weight z n

/-- The termwise derivative of `linearPochSeriesTerm`. -/
noncomputable def linearPochSeriesDerivTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  parameterDeriv c Q n z * weight n

/-- Each term of a linearly parameterized finite-q-Pochhammer series has the
recursive derivative supplied by `parameterDeriv`. -/
theorem hasDerivAt_linearPochSeriesTerm
    (c Q : ℂ) (weight : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    HasDerivAt (fun w : ℂ => linearPochSeriesTerm c Q weight w n)
      (linearPochSeriesDerivTerm c Q weight z n) z := by
  unfold linearPochSeriesTerm linearPochSeriesDerivTerm
  exact (hasDerivAt_finiteQPoch_parameter c Q z n).mul_const (weight n)

/-- A finite-q-Pochhammer series is entire when its fixed weights absorb
every exponential, both with and without the linear derivative factor.  This
is the normal-convergence engine used by later parameter-continuation proofs;
the two summability hypotheses are stated independently so callers can use
the most natural quadratic q-tail majorant for each source series. -/
theorem differentiable_linearPochSeries
    (c Q : ℂ) (weight : ℕ → ℂ) (hQ : ‖Q‖ < 1)
    (hsum : ∀ K : ℝ, 0 ≤ K →
      Summable (fun n : ℕ => K ^ n * ‖weight n‖))
    (hderiv : ∀ K : ℝ, 0 ≤ K →
      Summable (fun n : ℕ => (n : ℝ) * K ^ n * ‖weight n‖)) :
    Differentiable ℂ (linearPochSeries c Q weight) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  let K : ℝ := 1 + R * ‖c‖
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hzR : ‖z‖ ≤ R := by
    dsimp [R]
    linarith
  have hzball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  have htermMajor := hsum K hK0
  have hderivMajor := (hderiv K hK0).mul_left ‖c‖
  have hsumz : Summable (fun n : ℕ =>
      linearPochSeriesTerm c Q weight z n) := by
    apply htermMajor.of_norm_bounded
    intro n
    rw [linearPochSeriesTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_finiteQPoch_parameter_le c Q z R hQ hR0 hzR n)
      (norm_nonneg (weight n))
  have hbound :
      ∀ n : ℕ, ∀ y : ℂ, y ∈ Metric.ball (0 : ℂ) R →
        ‖linearPochSeriesDerivTerm c Q weight y n‖ ≤
          ‖c‖ * ((n : ℝ) * K ^ n * ‖weight n‖) := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      have hymem := Metric.mem_ball.mp hy
      simpa [dist_zero_left] using hymem.le
    have hd := norm_parameterDeriv_le c Q y R hQ hR0 hyR n
    rw [linearPochSeriesDerivTerm, norm_mul]
    calc
      ‖parameterDeriv c Q n y‖ * ‖weight n‖ ≤
          ((n : ℝ) * ‖c‖ * K ^ n) * ‖weight n‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg (weight n))
      _ = ‖c‖ * ((n : ℝ) * K ^ n * ‖weight n‖) := by ring
  change DifferentiableAt ℂ
    (fun z : ℂ => ∑' n : ℕ, linearPochSeriesTerm c Q weight z n) z
  exact
    (hasDerivAt_tsum_of_isPreconnected hderivMajor Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun n y _hy => hasDerivAt_linearPochSeriesTerm c Q weight y n)
      hbound hzball hsumz hzball).differentiableAt

/-- Derivative of a finite q-Pochhammer with quadratic parameter. -/
theorem hasDerivAt_finiteQPoch_square_parameter (c Q z : ℂ) (n : ℕ) :
    HasDerivAt
      (fun w : ℂ => RNotes.Upstream.finiteQPoch (w ^ 2 * c) Q n)
      (parameterDeriv c Q n (z ^ 2) * (2 * z)) z := by
  convert
    (hasDerivAt_finiteQPoch_parameter c Q (z ^ 2) n).comp z
      ((hasDerivAt_id z).pow 2) using 1 <;> (try rfl)
  simp only [id_eq]
  ring

/-- Local derivative bound for a finite q-Pochhammer with quadratic parameter. -/
theorem norm_squareParameterDeriv_le (c Q z : ℂ) (R : ℝ)
    (hQ : ‖Q‖ < 1) (_hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖parameterDeriv c Q n (z ^ 2) * (2 * z)‖ ≤
      ((n : ℝ) * ‖c‖ * (1 + R ^ 2 * ‖c‖) ^ n) * (2 * R) := by
  have hzsq : ‖z ^ 2‖ ≤ R ^ 2 := by
    rw [norm_pow]
    gcongr
  have hderiv := norm_parameterDeriv_le c Q (z ^ 2) (R ^ 2)
    hQ (sq_nonneg R) hzsq n
  rw [norm_mul]
  calc
    _ ≤ ((n : ℝ) * ‖c‖ * (1 + R ^ 2 * ‖c‖) ^ n) *
          ‖2 * z‖ :=
      mul_le_mul_of_nonneg_right hderiv (norm_nonneg (2 * z))
    _ ≤ ((n : ℝ) * ‖c‖ * (1 + R ^ 2 * ‖c‖) ^ n) *
          (2 * R) := by
      gcongr
      simpa using hz

/-- A linear-exponential factor times a theta tail is summable. -/
theorem summable_natCast_mul_pow_mul_triangular
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (n : ℝ) * K ^ n *
        ‖q ^ RNotesQseries.triangular n‖) := by
  let c : ℂ := ((2 * K : ℝ) : ℂ) * q
  have hs :
      Summable (fun n : ℕ =>
        (2 * K) ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
    have ht := (summable_thetaNatTerm c q hq).norm
    have hc : ‖c‖ = (2 * K) * ‖q‖ := by
      dsimp [c]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (by norm_num) hK)]
    apply ht.congr
    intro n
    rw [thetaNatTerm, norm_mul, norm_pow, hc, norm_pow,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add, norm_mul, norm_pow,
      mul_pow]
    simp only [norm_pow]
    ring
  refine hs.of_nonneg_of_le (fun n => by positivity) ?_
  intro n
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_lt n.lt_two_pow_self
  have hpow : K ^ n ≥ 0 := pow_nonneg hK n
  have hmain : (n : ℝ) * K ^ n ≤ (2 * K) ^ n := by
    calc
      (n : ℝ) * K ^ n ≤ (2 : ℝ) ^ n * K ^ n :=
        mul_le_mul_of_nonneg_right hn hpow
      _ = (2 * K) ^ n := by rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hmain (norm_nonneg _)

/-- An exponential factor times a triangular q-tail is summable. -/
theorem summable_pow_mul_triangular
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      K ^ n * ‖q ^ RNotesQseries.triangular n‖) := by
  let c : ℂ := ((K : ℝ) : ℂ) * q
  have ht := (summable_thetaNatTerm c q hq).norm
  have hc : ‖c‖ = K * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK]
  apply ht.congr
  intro n
  rw [thetaNatTerm, norm_mul, norm_pow, hc, norm_pow,
    RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add, norm_mul, norm_pow,
    mul_pow]
  simp only [norm_pow]
  ring

end RNotes.PartII.Chapter01.EntirePochSeries


