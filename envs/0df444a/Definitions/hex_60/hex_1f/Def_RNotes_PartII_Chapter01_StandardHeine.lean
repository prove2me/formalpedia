-- Prove2me | Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
-- name    : RNotes_PartII_Chapter01_StandardHeine
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:15:38.594436+00:00
-- url     : https://prove2.me/theorems/601f842b-5a33-5c5e-9ba8-d712a384b830
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.StandardHeine
-- statement:
--   Support module `RNotes.PartII.Chapter01.StandardHeine` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.StandardHeine of the rnote repository at 163a232e.

import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The standard Heine transformation

This is the `h = 1` companion to `Heine.lean`.  It is proved directly from
two q-binomial expansions and an absolutely summable double series:

    (c;q)_infinity (t;q)_infinity
      sum (a;q)_n (b;q)_n t^n / ((q;q)_n (c;q)_n)
    =
    (b;q)_infinity (a*t;q)_infinity
      sum (c/b;q)_n (t;q)_n b^n / ((q;q)_n (a*t;q)_n).

All finite denominator hypotheses are explicit.  This denominator-cleared
form is suitable for later analytic continuation across removable
intermediate poles.
-/

namespace RNotes.PartII.Chapter01.StandardHeine

open RNotes
open Filter
open scoped Topology

def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

noncomputable def leftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch b q n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch c q n) * t ^ n

noncomputable def leftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q t n

noncomputable def rightTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q n *
      RNotes.Upstream.finiteQPoch t q n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (a * t) q n) * b ^ n

noncomputable def rightSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b c q t n

noncomputable def doubleTerm (a b c q t : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm a q t n *
    qBinomialTerm (c / b) q (b * q ^ n) m

theorem norm_mul_pow_lt_one (z q : ℂ)
    (hz : ‖z‖ < 1) (hq : chapterDomain q) (n : ℕ) :
    ‖z * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow := pow_le_one₀ (norm_nonneg q) hq.le (n := n)
  calc
    ‖z‖ * ‖q‖ ^ n ≤ ‖z‖ * 1 := by gcongr
    _ < 1 := by simpa using hz

theorem doubleTerm_rearrange (a b c q t : ℂ) (n m : ℕ) :
    doubleTerm a b c q t n m =
      qBinomialTerm (c / b) q b m *
        qBinomialTerm a q (t * q ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, mul_pow]
  have hpow : (q ^ n) ^ m = (q ^ m) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpow]
  ring

theorem doubleTerm_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b c q t)) := by
  obtain ⟨Ca, hCa⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  obtain ⟨Cc, hCc⟩ := exists_qBinomialCoefficient_norm_bound (c / b) q hq
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (qBinomialCoefficient a q 0)).trans (hCa 0)
  have hCc0 : 0 ≤ Cc :=
    (norm_nonneg (qBinomialCoefficient (c / b) q 0)).trans (hCc 0)
  have hgeomT : Summable (fun n : ℕ => Ca * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left Ca
  have hgeomB : Summable (fun n : ℕ => Cc * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left Cc
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (Ca * ‖t‖ ^ p.1) * (Cc * ‖b‖ ^ p.2)) :=
    hgeomT.mul_of_nonneg hgeomB
      (fun n => mul_nonneg hCa0 (pow_nonneg (norm_nonneg t) n))
      (fun n => mul_nonneg hCc0 (pow_nonneg (norm_nonneg b) n))
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hleft :
      ‖qBinomialCoefficient a q n‖ * ‖t‖ ^ n ≤ Ca * ‖t‖ ^ n :=
    mul_le_mul_of_nonneg_right (hCa n) (pow_nonneg (norm_nonneg t) n)
  have hright :
      ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
          ‖q‖ ^ (n * m) ≤ Cc * ‖b‖ ^ m := by
    calc
      _ ≤ (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m) * 1 := by
        gcongr
      _ = ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m := by ring
      _ ≤ Cc * ‖b‖ ^ m :=
        mul_le_mul_of_nonneg_right (hCc m) (pow_nonneg (norm_nonneg b) m)
  calc
    ‖Function.uncurry (doubleTerm a b c q t) (n, m)‖ =
        (‖qBinomialCoefficient a q n‖ * ‖t‖ ^ n) *
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
            ‖q‖ ^ (n * m)) := by
      simp only [Function.uncurry_apply_pair, doubleTerm, qBinomialTerm,
        norm_mul, norm_pow, mul_pow]
      rw [← pow_mul]
      ring
    _ ≤ (Ca * ‖t‖ ^ n) * (Cc * ‖b‖ ^ m) :=
      mul_le_mul hleft hright (by positivity) (by positivity)

theorem leftTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) (n : ℕ) :
    qPochhammerInfinity c q * leftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a q t n *
          qBinomialSeries (c / b) q (b * q ^ n)) := by
  have harg := norm_mul_pow_lt_one b q hb hq n
  have hseries := qBinomialTheorem_crossMultiplied
    (c / b) q (b * q ^ n) hq harg
  have hparameter : (c / b) * (b * q ^ n) = c * q ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit := qPochhammerInfinity_eq_finite_mul_shift b q hq n
  have hcSplit := qPochhammerInfinity_eq_finite_mul_shift c q hq n
  rw [hbSplit, hcSplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  have hcFinite := hc n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  field_simp [hcFinite, hEuler]
  rw [show q ^ n * b = b * q ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch b q n * t ^ n) * hseries

theorem rightTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) q) (m : ℕ) :
    qPochhammerInfinity t q *
        (qBinomialTerm (c / b) q b m *
          qBinomialSeries a q (t * q ^ m)) =
      qPochhammerInfinity (a * t) q * rightTerm a b c q t m := by
  have harg := norm_mul_pow_lt_one t q ht hq m
  have hseries := qBinomialTheorem_crossMultiplied
    a q (t * q ^ m) hq harg
  have hparameter : a * (t * q ^ m) = (a * t) * q ^ m := by ring
  rw [hparameter] at hseries
  have htSplit := qPochhammerInfinity_eq_finite_mul_shift t q hq m
  have hatSplit := qPochhammerInfinity_eq_finite_mul_shift (a * t) q hq m
  rw [htSplit, hatSplit]
  unfold rightTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hat m
  have hatFinite' : RNotes.Upstream.finiteQPoch (t * a) q m ≠ 0 := by
    simpa [mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  field_simp [hatFinite, hatFinite', hEuler]
  rw [show t * q ^ m * a = a * t * q ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t q m * b ^ m) * hseries

theorem left_product_eq_double_sum (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) :
    qPochhammerInfinity c q * leftSeries a b c q t =
      qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
  calc
    qPochhammerInfinity c q * leftSeries a b c q t =
        ∑' n : ℕ, qPochhammerInfinity c q * leftTerm a b c q t n := by
      rw [leftSeries, tsum_mul_left]
    _ = ∑' n : ℕ, qPochhammerInfinity b q *
          (∑' m : ℕ, doubleTerm a b c q t n m) := by
      apply tsum_congr
      intro n
      rw [leftTerm_product_bridge a b c q t hq hb hb0 hc n]
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      rfl
    _ = qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
      rw [tsum_mul_left]

theorem double_sum_comm (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
      ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m :=
  (doubleTerm_summable a b c q t hq hb ht).tsum_comm.symm

theorem double_sum_product_eq_right (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) q) :
    qPochhammerInfinity t q *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      qPochhammerInfinity (a * t) q * rightSeries a b c q t := by
  calc
    qPochhammerInfinity t q *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
        ∑' m : ℕ, qPochhammerInfinity t q *
          (∑' n : ℕ, doubleTerm a b c q t n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
          qPochhammerInfinity (a * t) q * rightTerm a b c q t m := by
      apply tsum_congr
      intro m
      have hinner :
          (∑' n : ℕ, doubleTerm a b c q t n m) =
            qBinomialTerm (c / b) q b m *
              qBinomialSeries a q (t * q ^ m) := by
        calc
          (∑' n : ℕ, doubleTerm a b c q t n m) =
              ∑' n : ℕ, qBinomialTerm (c / b) q b m *
                qBinomialTerm a q (t * q ^ m) n := by
            exact tsum_congr fun n => doubleTerm_rearrange a b c q t n m
          _ = qBinomialTerm (c / b) q b m *
                qBinomialSeries a q (t * q ^ m) := by
            rw [qBinomialSeries, tsum_mul_left]
      rw [hinner, rightTerm_product_bridge a b c q t hq ht hat m]
    _ = qPochhammerInfinity (a * t) q * rightSeries a b c q t := by
      rw [rightSeries, tsum_mul_left]

/-- The denominator-cleared standard Heine transformation. -/
theorem transformation_crossMultiplied (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1) (hc : DenominatorAdmissible c q)
    (hat : DenominatorAdmissible (a * t) q) :
    qPochhammerInfinity c q * qPochhammerInfinity t q *
        leftSeries a b c q t =
      qPochhammerInfinity b q * qPochhammerInfinity (a * t) q *
        rightSeries a b c q t := by
  have hleft := left_product_eq_double_sum a b c q t hq hb hb0 hc
  have hcomm := double_sum_comm a b c q t hq hb ht
  have hright := double_sum_product_eq_right a b c q t hq ht hat
  calc
    qPochhammerInfinity c q * qPochhammerInfinity t q *
          leftSeries a b c q t =
        qPochhammerInfinity t q *
          (qPochhammerInfinity c q * leftSeries a b c q t) := by ring
    _ = qPochhammerInfinity t q *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) := by
      rw [hleft]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t q *
            (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m)) := by ring
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t q *
            (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m)) := by
      rw [hcomm]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity (a * t) q * rightSeries a b c q t) := by
      rw [hright]
    _ = qPochhammerInfinity b q * qPochhammerInfinity (a * t) q *
          rightSeries a b c q t := by ring

/-! ## Denominator-free product-tail form

The finite denominators involving `c` and `a*t` above are artifacts of
writing an infinite product divided by a finite prefix.  Retaining the
corresponding infinite tail gives a transformation valid even when one of
those temporary prefixes vanishes. -/

noncomputable def extendedLeftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch b q n /
    RNotes.Upstream.finiteQPoch q q n * t ^ n *
      qPochhammerInfinity (c * q ^ n) q

noncomputable def extendedLeftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, extendedLeftTerm a b c q t n

noncomputable def extendedRightTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t q m /
    RNotes.Upstream.finiteQPoch q q m * b ^ m *
      qPochhammerInfinity ((a * t) * q ^ m) q

noncomputable def extendedRightSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, extendedRightTerm a b c q t m

theorem extendedLeftTerm_eq_row (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (n : ℕ) :
    extendedLeftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a q t n *
          qBinomialSeries (c / b) q (b * q ^ n)) := by
  have harg := norm_mul_pow_lt_one b q hb hq n
  have hseries := qBinomialTheorem_crossMultiplied
    (c / b) q (b * q ^ n) hq harg
  have hparameter : (c / b) * (b * q ^ n) = c * q ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit := qPochhammerInfinity_eq_finite_mul_shift b q hq n
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  rw [hbSplit]
  unfold extendedLeftTerm qBinomialTerm qBinomialCoefficient
  field_simp [hEuler]
  rw [show q ^ n * b = b * q ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch b q n * t ^ n) * hseries

theorem column_eq_extendedRightTerm (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) (m : ℕ) :
    qPochhammerInfinity t q *
        (qBinomialTerm (c / b) q b m *
          qBinomialSeries a q (t * q ^ m)) =
      extendedRightTerm a b c q t m := by
  have harg := norm_mul_pow_lt_one t q ht hq m
  have hseries := qBinomialTheorem_crossMultiplied
    a q (t * q ^ m) hq harg
  have hparameter : a * (t * q ^ m) = (a * t) * q ^ m := by ring
  rw [hparameter] at hseries
  have htSplit := qPochhammerInfinity_eq_finite_mul_shift t q hq m
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  rw [htSplit]
  unfold extendedRightTerm qBinomialTerm qBinomialCoefficient
  field_simp [hEuler]
  rw [show t * q ^ m * a = (a * t) * q ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t q m * b ^ m) * hseries

theorem extendedLeftSeries_eq_double_sum (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) :
    extendedLeftSeries a b c q t =
      qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
  rw [extendedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [extendedLeftTerm_eq_row a b c q t hq hb hb0 n]
  congr 1
  rw [qBinomialSeries, ← tsum_mul_left]
  rfl

theorem double_sum_eq_extendedRightSeries (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    qPochhammerInfinity t q *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      extendedRightSeries a b c q t := by
  rw [extendedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro m
  have hinner :
      (∑' n : ℕ, doubleTerm a b c q t n m) =
        qBinomialTerm (c / b) q b m *
          qBinomialSeries a q (t * q ^ m) := by
    calc
      (∑' n : ℕ, doubleTerm a b c q t n m) =
          ∑' n : ℕ, qBinomialTerm (c / b) q b m *
            qBinomialTerm a q (t * q ^ m) n := by
        exact tsum_congr fun n => doubleTerm_rearrange a b c q t n m
      _ = qBinomialTerm (c / b) q b m *
            qBinomialSeries a q (t * q ^ m) := by
        rw [qBinomialSeries, tsum_mul_left]
  rw [hinner]
  exact column_eq_extendedRightTerm a b c q t hq ht m

/-- Standard Heine in product-tail form.  It has no admissibility hypotheses
for the temporary parameters `c` and `a*t`. -/
theorem transformation_extended (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1) :
    qPochhammerInfinity t q * extendedLeftSeries a b c q t =
      qPochhammerInfinity b q * extendedRightSeries a b c q t := by
  rw [extendedLeftSeries_eq_double_sum a b c q t hq hb hb0]
  calc
    qPochhammerInfinity t q *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t q *
            (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m)) := by ring
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t q *
            (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m)) := by
      rw [double_sum_comm a b c q t hq hb ht]
    _ = qPochhammerInfinity b q * extendedRightSeries a b c q t := by
      rw [double_sum_eq_extendedRightSeries a b c q t hq ht]

end RNotes.PartII.Chapter01.StandardHeine


