-- Prove2me | Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine
-- name    : RNotes_PartII_Chapter01_Heine
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:25:59.422698+00:00
-- url     : https://prove2.me/theorems/6ba26a76-8846-52de-bb74-61f8fb52e517
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Heine
-- statement:
--   Support module `RNotes.PartII.Chapter01.Heine` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Heine of the rnote repository at 163a232e.

import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The `h = 2` Heine transformation

Theorem 1.2.1 of Andrews--Berndt Part II is a generalized Heine
transformation.  The corollaries beginning with Entry 1.4.1 repeatedly use
its `h = 2` case.  This file proves that analytic transformation from the
q-binomial theorem.

The proof expands one quotient of shifted infinite products by the
q-binomial theorem, proves absolute summability of the resulting double
series, interchanges its two indices, and applies the q-binomial theorem a
second time.  Finite denominator admissibility is explicit throughout.
-/

namespace RNotes.PartII.Chapter01.Heine

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/--
Every finite prefix of `(a;q)_∞` is nonzero.  This is the analytic
admissibility condition for a q-Pochhammer symbol occurring in a denominator.
-/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

/--
The left summand of Theorem 1.2.1 at `h = 2`:
`(a;q²)_n (b;q)_{2n} t^n / ((q²;q²)_n (c;q)_{2n})`.
-/
noncomputable def leftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch c q (2 * n)) *
    t ^ n

/-- The series on the left side of the `h = 2` Heine transformation. -/
noncomputable def leftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q t n

/--
The right summand after extracting the four infinite products:
`(c/b;q)_m (t;q²)_m b^m / ((q;q)_m (a*t;q²)_m)`.
-/
noncomputable def rightTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch (a * t) (q ^ 2) m) *
    b ^ m

/-- The transformed series on the right side of Theorem 1.2.1. -/
noncomputable def rightSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, rightTerm a b c q t m

/--
The absolutely convergent double-series term appearing between the two
q-binomial expansions.
-/
noncomputable def doubleTerm (a b c q t : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm a (q ^ 2) t n *
    qBinomialTerm (c / b) q (b * (q ^ 2) ^ n) m

/-- Squaring a base of norm less than one preserves the chapter domain. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/--
The shifted q-binomial argument `b*(q²)^n` remains in the open unit disk.
-/
theorem norm_mul_sq_pow_lt_one (b q : ℂ)
    (hb : ‖b‖ < 1) (hq : chapterDomain q) (n : ℕ) :
    ‖b * (q ^ 2) ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hq2le : ‖q ^ 2‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_sq_lt_one q hq).le
  nlinarith [norm_nonneg b, pow_nonneg (norm_nonneg (q ^ 2)) n]

/--
The two presentations of the double-series term agree.  Algebraically this
is the symmetry `q^(2nm) = q^(2mn)` that permits the Fubini interchange.
-/
theorem doubleTerm_rearrange (a b c q t : ℂ) (n m : ℕ) :
    doubleTerm a b c q t n m =
      qBinomialTerm (c / b) q b m *
        qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, mul_pow]
  have hpow : ((q ^ 2) ^ n) ^ m = ((q ^ 2) ^ m) ^ n := by
    have hp (x y : ℕ) :
        ((q ^ 2) ^ x) ^ y = q ^ (2 * (x * y)) := by
      rw [← pow_mul, ← pow_mul]
    calc
      ((q ^ 2) ^ n) ^ m = q ^ (2 * (n * m)) := hp n m
      _ = q ^ (2 * (m * n)) := by rw [Nat.mul_comm n m]
      _ = ((q ^ 2) ^ m) ^ n := (hp m n).symm
  rw [hpow]
  ring

/--
The intermediate double series is absolutely summable when both Heine
arguments `b` and `t` lie in the open unit disk.  Uniform bounds for the two
q-binomial coefficient sequences reduce the estimate to a product of two
geometric series; the mixed factor `q^(2nm)` has norm at most one.
-/
theorem doubleTerm_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b c q t)) := by
  obtain ⟨Ca, hCa⟩ :=
    exists_qBinomialCoefficient_norm_bound a (q ^ 2) (norm_sq_lt_one q hq)
  obtain ⟨Cc, hCc⟩ :=
    exists_qBinomialCoefficient_norm_bound (c / b) q hq
  have hCa_nonneg : 0 ≤ Ca :=
    (norm_nonneg (qBinomialCoefficient a (q ^ 2) 0)).trans (hCa 0)
  have hCc_nonneg : 0 ≤ Cc :=
    (norm_nonneg (qBinomialCoefficient (c / b) q 0)).trans (hCc 0)
  have hgeomT : Summable (fun n : ℕ => Ca * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left Ca
  have hgeomB : Summable (fun m : ℕ => Cc * ‖b‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left Cc
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        (Ca * ‖t‖ ^ p.1) * (Cc * ‖b‖ ^ p.2)) :=
    hgeomT.mul_of_nonneg hgeomB
      (fun n => mul_nonneg hCa_nonneg (pow_nonneg (norm_nonneg t) n))
      (fun m => mul_nonneg hCc_nonneg (pow_nonneg (norm_nonneg b) m))
  refine hmajor.of_norm_bounded ?_
  rintro ⟨n, m⟩
  have hqpow : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_sq_lt_one q hq).le
  have hleft :
      ‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n ≤
        Ca * ‖t‖ ^ n :=
    mul_le_mul_of_nonneg_right (hCa n) (pow_nonneg (norm_nonneg t) n)
  have hright :
      ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
          ‖q ^ 2‖ ^ (n * m) ≤
        Cc * ‖b‖ ^ m := by
    calc
      _ ≤
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hqpow
          (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg b) m))
      _ = ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m := by ring
      _ ≤ Cc * ‖b‖ ^ m :=
        mul_le_mul_of_nonneg_right (hCc m)
          (pow_nonneg (norm_nonneg b) m)
  calc
    ‖Function.uncurry (doubleTerm a b c q t) (n, m)‖ =
        (‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n) *
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
            ‖q ^ 2‖ ^ (n * m)) := by
      simp only [Function.uncurry_apply_pair, doubleTerm, qBinomialTerm,
        norm_mul, norm_pow, mul_pow]
      rw [← pow_mul]
      ring
    _ ≤ (Ca * ‖t‖ ^ n) * (Cc * ‖b‖ ^ m) :=
      mul_le_mul hleft hright
        (by positivity)
        (by positivity)

/-! ## First q-binomial expansion -/

/--
After multiplying by `(c;q)_∞`, a left summand becomes the corresponding
outer q-binomial term times the shifted q-binomial series in the second
index.  This is the first product-tail cancellation in Heine's proof.
-/
theorem leftTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) (n : ℕ) :
    qPochhammerInfinity c q * leftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * (q ^ 2) ^ n)) := by
  have harg := norm_mul_sq_pow_lt_one b q hb hq n
  have hseries :=
    qBinomialTheorem_crossMultiplied
      (c / b) q (b * (q ^ 2) ^ n) hq harg
  have hparameter :
      (c / b) * (b * (q ^ 2) ^ n) = c * (q ^ 2) ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit :=
    qPochhammerInfinity_eq_finite_mul_shift b q hq (2 * n)
  have hcSplit :=
    qPochhammerInfinity_eq_finite_mul_shift c q hq (2 * n)
  rw [pow_mul] at hbSplit hcSplit
  rw [hbSplit, hcSplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  have hcFinite := hc (2 * n)
  have hq2 := norm_sq_lt_one q hq
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  field_simp [hcFinite, hEuler]
  rw [show (q ^ 2) ^ n * b = b * (q ^ 2) ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) * t ^ n) * hseries

/-! ## Second q-binomial expansion -/

/--
After the Fubini interchange, multiplying an inner q-binomial series by
`(t;q²)_∞` converts it to the finite ratio in the transformed summand.  This
is the second product-tail cancellation in Heine's proof.
-/
theorem rightTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) (m : ℕ) :
    qPochhammerInfinity t (q ^ 2) *
        (qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        rightTerm a b c q t m := by
  have hq2 := norm_sq_lt_one q hq
  have harg := norm_mul_sq_pow_lt_one t q ht hq m
  have hseries :=
    qBinomialTheorem_crossMultiplied
      a (q ^ 2) (t * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * (t * (q ^ 2) ^ m) = (a * t) * (q ^ 2) ^ m := by
    ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift t (q ^ 2) hq2 m
  have hatSplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * t) (q ^ 2) hq2 m
  rw [htSplit, hatSplit]
  unfold rightTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hat m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  field_simp [hatFinite, hatFinite', hEuler]
  rw [show t * (q ^ 2) ^ m * a = a * t * (q ^ 2) ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m * b ^ m) * hseries

/-! ## Fubini assembly -/

/--
The first q-binomial expansion identifies the product of `(c;q)_∞` with the
left series as `(b;q)_∞` times the row-wise double sum.
-/
theorem left_product_eq_double_sum (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) :
    qPochhammerInfinity c q * leftSeries a b c q t =
      qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
  calc
    qPochhammerInfinity c q * leftSeries a b c q t =
        ∑' n : ℕ,
          qPochhammerInfinity c q * leftTerm a b c q t n := by
      rw [leftSeries, tsum_mul_left]
    _ = ∑' n : ℕ,
          qPochhammerInfinity b q *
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

/--
Absolute summability permits the two q-binomial indices to be interchanged.
-/
theorem double_sum_comm (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
      ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m := by
  exact (doubleTerm_summable a b c q t hq hb ht).tsum_comm.symm

/--
After the Fubini interchange, the second q-binomial expansion turns the
column-wise double sum into `(a*t;q²)_∞` times the transformed series.
-/
theorem double_sum_product_eq_right (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        rightSeries a b c q t := by
  calc
    qPochhammerInfinity t (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
        ∑' m : ℕ,
          qPochhammerInfinity t (q ^ 2) *
            (∑' n : ℕ, doubleTerm a b c q t n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
          qPochhammerInfinity (a * t) (q ^ 2) *
            rightTerm a b c q t m := by
      apply tsum_congr
      intro m
      have hinner :
          (∑' n : ℕ, doubleTerm a b c q t n m) =
            qBinomialTerm (c / b) q b m *
              qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
        calc
          (∑' n : ℕ, doubleTerm a b c q t n m) =
              ∑' n : ℕ,
                qBinomialTerm (c / b) q b m *
                  qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
            apply tsum_congr
            intro n
            exact doubleTerm_rearrange a b c q t n m
          _ = qBinomialTerm (c / b) q b m *
                qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
            rw [qBinomialSeries, tsum_mul_left]
      rw [hinner,
        rightTerm_product_bridge a b c q t hq ht hat m]
    _ = qPochhammerInfinity (a * t) (q ^ 2) *
          rightSeries a b c q t := by
      rw [rightSeries, tsum_mul_left]

/-! ## The `h = 2` Heine transformation -/

/--
The displayed series on the left of the transformation is absolutely
summable on the explicit analytic domain.
-/
theorem leftSeries_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1) (hc : DenominatorAdmissible c q) :
    Summable (leftTerm a b c q t) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  have hrows :
      Summable (fun n : ℕ =>
        qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * (q ^ 2) ^ n)) := by
    apply hdouble.prod.congr
    intro n
    rw [qBinomialSeries, ← tsum_mul_left]
    rfl
  have hcInf :
      qPochhammerInfinity c q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch c q hq hc
  have hscaled :=
    hrows.mul_left
      ((qPochhammerInfinity c q)⁻¹ * qPochhammerInfinity b q)
  apply hscaled.congr
  intro n
  have hbridge :=
    leftTerm_product_bridge a b c q t hq hb hb0 hc n
  field_simp [hcInf]
  linear_combination -hbridge

/--
The transformed series is absolutely summable when its finite
`(a*t;q²)_m` denominators are admissible.
-/
theorem rightSeries_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    Summable (rightTerm a b c q t) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  have hcolumns :
      Summable (fun m : ℕ =>
        ∑' n : ℕ, doubleTerm a b c q t n m) := by
    simpa [Function.comp_def] using hdouble.prod_symm.prod
  have hinner :
      Summable (fun m : ℕ =>
        qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m)) := by
    apply hcolumns.congr
    intro m
    calc
      (∑' n : ℕ, doubleTerm a b c q t n m) =
          ∑' n : ℕ,
            qBinomialTerm (c / b) q b m *
              qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
        apply tsum_congr
        intro n
        exact doubleTerm_rearrange a b c q t n m
      _ = qBinomialTerm (c / b) q b m *
            qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
        rw [qBinomialSeries, tsum_mul_left]
  have hatInf :
      qPochhammerInfinity (a * t) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * t) (q ^ 2) (norm_sq_lt_one q hq) hat
  have hscaled :=
    hinner.mul_left
      ((qPochhammerInfinity (a * t) (q ^ 2))⁻¹ *
        qPochhammerInfinity t (q ^ 2))
  apply hscaled.congr
  intro m
  have hbridge :=
    rightTerm_product_bridge a b c q t hq ht hat m
  field_simp [hatInf]
  linear_combination hbridge

/--
The denominator-cleared analytic `h = 2` Heine transformation.  It is the
reusable engine behind the first family of corollaries in Part II, Chapter 1.
The finite denominator assumptions are precisely those used by the displayed
summands; all infinite-product factors remain on the cleared sides.
-/
theorem transformation_crossMultiplied (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1)
    (hc : DenominatorAdmissible c q)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity c q * qPochhammerInfinity t (q ^ 2) *
        leftSeries a b c q t =
      qPochhammerInfinity b q *
        qPochhammerInfinity (a * t) (q ^ 2) *
        rightSeries a b c q t := by
  have hleft := left_product_eq_double_sum a b c q t hq hb hb0 hc
  have hcomm := double_sum_comm a b c q t hq hb ht
  have hright := double_sum_product_eq_right a b c q t hq ht hat
  calc
    qPochhammerInfinity c q * qPochhammerInfinity t (q ^ 2) *
          leftSeries a b c q t =
        qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity c q * leftSeries a b c q t) := by ring
    _ = qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) := by
      rw [hleft]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m)) := by ring
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m)) := by
      rw [hcomm]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity (a * t) (q ^ 2) *
            rightSeries a b c q t) := by
      rw [hright]
    _ = qPochhammerInfinity b q *
          qPochhammerInfinity (a * t) (q ^ 2) *
          rightSeries a b c q t := by ring

/-! ## Denominator-free product-tail form

Keeping the infinite tails after the finite prefixes removes the temporary
`c` and `a*t` denominators from the `h=2` transformation. -/

noncomputable def extendedLeftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n * t ^ n *
      qPochhammerInfinity (c * (q ^ 2) ^ n) q

noncomputable def extendedLeftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, extendedLeftTerm a b c q t n

noncomputable def extendedRightTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m /
    RNotes.Upstream.finiteQPoch q q m * b ^ m *
      qPochhammerInfinity ((a * t) * (q ^ 2) ^ m) (q ^ 2)

noncomputable def extendedRightSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, extendedRightTerm a b c q t m

theorem extendedLeftTerm_eq_row (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (n : ℕ) :
    extendedLeftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * (q ^ 2) ^ n)) := by
  have harg := norm_mul_sq_pow_lt_one b q hb hq n
  have hseries := qBinomialTheorem_crossMultiplied
    (c / b) q (b * (q ^ 2) ^ n) hq harg
  have hparameter :
      (c / b) * (b * (q ^ 2) ^ n) = c * (q ^ 2) ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit :=
    qPochhammerInfinity_eq_finite_mul_shift b q hq (2 * n)
  rw [pow_mul] at hbSplit
  have hEuler := finiteEulerPochhammer_ne_zero
    (q ^ 2) (norm_sq_lt_one q hq) n
  rw [hbSplit]
  unfold extendedLeftTerm qBinomialTerm qBinomialCoefficient
  field_simp [hEuler]
  rw [show (q ^ 2) ^ n * b = b * (q ^ 2) ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) * t ^ n) * hseries

theorem column_eq_extendedRightTerm (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) (m : ℕ) :
    qPochhammerInfinity t (q ^ 2) *
        (qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m)) =
      extendedRightTerm a b c q t m := by
  have hq2 := norm_sq_lt_one q hq
  have harg := norm_mul_sq_pow_lt_one t q ht hq m
  have hseries := qBinomialTheorem_crossMultiplied
    a (q ^ 2) (t * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * (t * (q ^ 2) ^ m) = (a * t) * (q ^ 2) ^ m := by ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift t (q ^ 2) hq2 m
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  rw [htSplit]
  unfold extendedRightTerm qBinomialTerm qBinomialCoefficient
  field_simp [hEuler]
  rw [show t * (q ^ 2) ^ m * a = (a * t) * (q ^ 2) ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m * b ^ m) * hseries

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
    qPochhammerInfinity t (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      extendedRightSeries a b c q t := by
  rw [extendedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro m
  have hinner :
      (∑' n : ℕ, doubleTerm a b c q t n m) =
        qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
    calc
      (∑' n : ℕ, doubleTerm a b c q t n m) =
          ∑' n : ℕ, qBinomialTerm (c / b) q b m *
            qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
        exact tsum_congr fun n => doubleTerm_rearrange a b c q t n m
      _ = qBinomialTerm (c / b) q b m *
            qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
        rw [qBinomialSeries, tsum_mul_left]
  rw [hinner]
  exact column_eq_extendedRightTerm a b c q t hq ht m

/-- The `h=2` transformation with all temporary finite denominators removed
in favor of analytic product tails. -/
theorem transformation_extended (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1) :
    qPochhammerInfinity t (q ^ 2) * extendedLeftSeries a b c q t =
      qPochhammerInfinity b q * extendedRightSeries a b c q t := by
  rw [extendedLeftSeries_eq_double_sum a b c q t hq hb hb0]
  calc
    qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m)) := by ring
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m)) := by
      rw [double_sum_comm a b c q t hq hb ht]
    _ = qPochhammerInfinity b q * extendedRightSeries a b c q t := by
      rw [double_sum_eq_extendedRightSeries a b c q t hq ht]

end RNotes.PartII.Chapter01.Heine


