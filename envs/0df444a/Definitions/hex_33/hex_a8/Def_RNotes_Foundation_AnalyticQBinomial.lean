-- Prove2me | Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
-- name    : RNotes_Foundation_AnalyticQBinomial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:05:05.161437+00:00
-- url     : https://prove2.me/theorems/33a81a08-4bfb-55b6-91e4-fe5cffba444c
-- title:
--   Lost Notebook formalization support module Foundation.AnalyticQBinomial
-- statement:
--   Support module `RNotes.Foundation.AnalyticQBinomial` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.AnalyticQBinomial of the rnote repository at 163a232e.

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-binomial theorem

This file develops the analytic series

`sum n >= 0, (a;q)_n / (q;q)_n * z^n`

from the finite q-Pochhammer interface. Convergence and denominator
nonvanishing are explicit; no totalized quotient is used as evidence that the
source expression is defined.
-/

namespace RNotes

open Filter
open scoped Topology

/-- The coefficient `(a;q)_n / (q;q)_n` in the analytic q-binomial series. -/
noncomputable def qBinomialCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch a q n / Upstream.finiteQPoch q q n

/-- A term of the analytic q-binomial series. -/
noncomputable def qBinomialTerm (a q z : ℂ) (n : ℕ) : ℂ :=
  qBinomialCoefficient a q n * z ^ n

/-- The totalized value of the analytic q-binomial series. -/
noncomputable def qBinomialSeries (a q z : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialTerm a q z n

@[simp] theorem qBinomialCoefficient_zero (a q : ℂ) :
    qBinomialCoefficient a q 0 = 1 := by
  simp [qBinomialCoefficient]

@[simp] theorem qBinomialTerm_zero (a q z : ℂ) :
    qBinomialTerm a q z 0 = 1 := by
  simp [qBinomialTerm]

/--
For `‖q‖ < 1`, q-binomial coefficients converge to the quotient of the two
analytic q-Pochhammer products.
-/
theorem tendsto_qBinomialCoefficient (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qBinomialCoefficient a q) atTop
      (𝓝 (qPochhammerInfinity a q / qPochhammerInfinity q q)) := by
  exact
    (tendsto_finiteQPoch_atTop a q hq).div
      (tendsto_finiteQPoch_atTop q q hq)
      (eulerPochhammerInfinity_ne_zero q hq)

/-- The q-binomial coefficients are uniformly bounded when `‖q‖ < 1`. -/
theorem exists_qBinomialCoefficient_norm_bound (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖qBinomialCoefficient a q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (qBinomialCoefficient a q)
      (tendsto_qBinomialCoefficient a q hq)).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The analytic q-binomial series is absolutely summable for `‖z‖ < 1`. -/
theorem qBinomialSeries_summable (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (qBinomialTerm a q z) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hgeom : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  refine hgeom.of_norm_bounded ?_
  intro n
  rw [qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg z) n)

/-- The q-binomial series converges absolutely on `‖z‖ < 1`.  This
norm-valued form is the interface needed when two q-binomial expansions are
multiplied and their Cauchy product is reindexed. -/
theorem qBinomialSeries_norm_summable (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖qBinomialTerm a q z n‖) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hgeom : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hgeom
  intro n
  rw [qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg z) n)

/--
The coefficient recurrence underlying the analytic q-binomial functional
equation.
-/
theorem one_sub_qpow_mul_qBinomialCoefficient_succ
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * qBinomialCoefficient a q (n + 1) =
      (1 - a * q ^ n) * qBinomialCoefficient a q n := by
  have hqn := finiteEulerPochhammer_ne_zero q hq n
  have hfactor : 1 - q ^ (n + 1) ≠ 0 := by
    simpa [qPochhammerFactor, ← pow_succ'] using
      eulerPochhammerFactor_ne_zero q hq n
  rw [qBinomialCoefficient, qBinomialCoefficient,
    Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hqn, hfactor]

/--
The analytic q-Pochhammer product satisfies its one-step shift equation in
denominator-cleared form.
-/
theorem qPochhammerInfinity_one_step (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q =
      (1 - a) * qPochhammerInfinity (a * q) q := by
  simpa [Upstream.finiteQPoch, qPochhammerFactor] using
    qPochhammerInfinity_eq_finite_mul_shift a q hq 1

/-! ## Functional equation and iteration -/

/--
The analytic q-binomial series satisfies
`(1-z) F(z) = (1-a*z) F(q*z)`.
-/
theorem qBinomialSeries_functional (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * qBinomialSeries a q z =
      (1 - a * z) * qBinomialSeries a q (q * z) := by
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg q, norm_nonneg z]
  have hsz := qBinomialSeries_summable a q z hq hz
  have hsqz := qBinomialSeries_summable a q (q * z) hq hqz
  let leftTerm : ℕ → ℂ := fun n =>
    qBinomialTerm a q z n - qBinomialTerm a q (q * z) n
  let rightTerm : ℕ → ℂ := fun n =>
    z * qBinomialTerm a q z n -
      (a * z) * qBinomialTerm a q (q * z) n
  have hleft : Summable leftTerm := hsz.sub hsqz
  have hterm (n : ℕ) : leftTerm (n + 1) = rightTerm n := by
    have hrec :=
      one_sub_qpow_mul_qBinomialCoefficient_succ a q hq n
    simp only [leftTerm, rightTerm, qBinomialTerm, mul_pow]
    rw [pow_succ]
    linear_combination z ^ (n + 1) * hrec
  have hseries :
      qBinomialSeries a q z - qBinomialSeries a q (q * z) =
        z * qBinomialSeries a q z -
          (a * z) * qBinomialSeries a q (q * z) := by
    calc
      qBinomialSeries a q z - qBinomialSeries a q (q * z) =
          ∑' n : ℕ, leftTerm n := by
            rw [qBinomialSeries, qBinomialSeries]
            exact (hsz.tsum_sub hsqz).symm
      _ = leftTerm 0 + ∑' n : ℕ, leftTerm (n + 1) :=
        hleft.tsum_eq_zero_add
      _ = ∑' n : ℕ, leftTerm (n + 1) := by
        simp [leftTerm]
      _ = ∑' n : ℕ, rightTerm n := tsum_congr hterm
      _ = z * qBinomialSeries a q z -
          (a * z) * qBinomialSeries a q (q * z) := by
            change
              (∑' n : ℕ,
                (z * qBinomialTerm a q z n -
                  (a * z) * qBinomialTerm a q (q * z) n)) =
                _
            rw [(hsz.mul_left z).tsum_sub (hsqz.mul_left (a * z))]
            rw [hsz.tsum_mul_left, hsqz.tsum_mul_left]
            rfl
  linear_combination hseries

/--
Along the geometric orbit `q^N*z`, the analytic q-binomial series tends to
its constant term `1`.
-/
theorem tendsto_qBinomialSeries_qpow (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ => qBinomialSeries a q (q ^ N * z))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (qBinomialCoefficient a q 0)).trans (hC 0)
  have hbound : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => qBinomialTerm a q (q ^ N * z) n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simp [qBinomialTerm, limitTerm]
    | succ n =>
        have hqpow : ‖q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
        have ht :=
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow).mul_const
            (z ^ (n + 1))
        have hc :
            Tendsto
              (fun _ : ℕ => qBinomialCoefficient a q (n + 1))
              atTop
              (𝓝 (qBinomialCoefficient a q (n + 1))) :=
          tendsto_const_nhds
        have hscaled :
            Tendsto
              (fun N : ℕ =>
                qBinomialCoefficient a q (n + 1) *
                  ((q ^ (n + 1)) ^ N * z ^ (n + 1)))
              atTop (𝓝 0) :=
          by simpa using hc.mul ht
        have hpow (N : ℕ) :
            (q ^ N) ^ (n + 1) = (q ^ (n + 1)) ^ N := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        simpa only [qBinomialTerm, limitTerm, Nat.succ_ne_zero, if_false,
          mul_pow, hpow] using hscaled
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖qBinomialTerm a q (q ^ N * z) n‖ ≤ C * ‖z‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have harg : ‖q ^ N * z‖ ≤ ‖z‖ := by
        rw [norm_mul]
        nlinarith [norm_nonneg z]
      rw [qBinomialTerm, norm_mul, norm_pow]
      exact mul_le_mul (hC n)
        (pow_le_pow_left₀ (norm_nonneg _) harg n)
        (pow_nonneg (norm_nonneg _) n) hC_nonneg
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [qBinomialSeries, limitTerm] using ht

/--
Iterating the functional equation gives the finite-product identity used to
pass to the analytic q-binomial theorem.
-/
theorem qBinomialSeries_iterate (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (N : ℕ) :
    Upstream.finiteQPoch z q N * qBinomialSeries a q z =
      Upstream.finiteQPoch (a * z) q N *
        qBinomialSeries a q (q ^ N * z) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hzN : ‖q ^ N * z‖ < 1 := by
        rw [norm_mul, norm_pow]
        have hqN := pow_le_one₀ (norm_nonneg q) hq.le (n := N)
        nlinarith [norm_nonneg z]
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      calc
        (Upstream.finiteQPoch z q N * (1 - z * q ^ N)) *
              qBinomialSeries a q z =
            (1 - z * q ^ N) *
              (Upstream.finiteQPoch z q N *
                qBinomialSeries a q z) := by ring
        _ = (1 - z * q ^ N) *
              (Upstream.finiteQPoch (a * z) q N *
                qBinomialSeries a q (q ^ N * z)) := by rw [ih]
        _ = Upstream.finiteQPoch (a * z) q N *
              ((1 - q ^ N * z) *
                qBinomialSeries a q (q ^ N * z)) := by ring
        _ = Upstream.finiteQPoch (a * z) q N *
              ((1 - a * (q ^ N * z)) *
                qBinomialSeries a q (q * (q ^ N * z))) := by
                  rw [qBinomialSeries_functional a q (q ^ N * z) hq hzN]
        _ = (Upstream.finiteQPoch (a * z) q N *
              (1 - a * z * q ^ N)) *
                qBinomialSeries a q (q ^ (N + 1) * z) := by
                  rw [pow_succ']
                  ring_nf

/-! ## Analytic q-binomial theorem -/

/--
Denominator-cleared analytic q-binomial theorem. This form does not hide the
product denominator behind totalized division.
-/
theorem qBinomialTheorem_crossMultiplied (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qPochhammerInfinity z q * qBinomialSeries a q z =
      qPochhammerInfinity (a * z) q := by
  have hleft :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch z q N * qBinomialSeries a q z)
        atTop
        (𝓝 (qPochhammerInfinity z q * qBinomialSeries a q z)) :=
    (tendsto_finiteQPoch_atTop z q hq).mul_const
      (qBinomialSeries a q z)
  have hright :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch (a * z) q N *
            qBinomialSeries a q (q ^ N * z))
        atTop
        (𝓝 (qPochhammerInfinity (a * z) q)) := by
    simpa using
      (tendsto_finiteQPoch_atTop (a * z) q hq).mul
        (tendsto_qBinomialSeries_qpow a q z hq hz)
  have hleft' :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch (a * z) q N *
            qBinomialSeries a q (q ^ N * z))
        atTop
        (𝓝 (qPochhammerInfinity z q * qBinomialSeries a q z)) :=
    hleft.congr' <|
      Eventually.of_forall fun N =>
        qBinomialSeries_iterate a q z hq hz N
  exact tendsto_nhds_unique hleft' hright

/--
If both the product parameter and the base have norm less than one, the
analytic q-Pochhammer product is nonzero.
-/
theorem qPochhammerInfinity_ne_zero_of_norm_lt_one
    (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q ≠ 0 := by
  apply qPochhammerInfinity_ne_zero a q hq
  intro n
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖a‖ * ‖q‖ ^ n = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hqpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hlt : ‖a‖ * ‖q‖ ^ n < 1 := by
    nlinarith [norm_nonneg a, norm_nonneg q,
      pow_nonneg (norm_nonneg q) n]
  exact (ne_of_lt hlt) hnorm

/-- The analytic q-binomial theorem in quotient form. -/
theorem qBinomialTheorem (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qBinomialSeries a q z =
      qPochhammerInfinity (a * z) q /
        qPochhammerInfinity z q := by
  apply (eq_div_iff ?_).mpr
  · simpa [mul_comm] using
      qBinomialTheorem_crossMultiplied a q z hq hz
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one z q hz hq

end RNotes


