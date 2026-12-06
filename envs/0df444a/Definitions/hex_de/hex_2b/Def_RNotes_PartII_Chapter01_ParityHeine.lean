-- Prove2me | Definitions.hex_de.hex_2b.Def_RNotes_PartII_Chapter01_ParityHeine
-- name    : RNotes_PartII_Chapter01_ParityHeine
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:26:41.260822+00:00
-- url     : https://prove2.me/theorems/de2b78b2-ccfc-5db6-b25a-934d11b98dcc
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.ParityHeine
-- statement:
--   Support module `RNotes.PartII.Chapter01.ParityHeine` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.ParityHeine of the rnote repository at 163a232e.

import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The parity-split Heine transformation

Theorem 1.2.2 of Andrews--Berndt Part II applies Heine's method and then
separates the second summation index into its even and odd parts.  Entries
1.4.6--1.4.8 use precisely this transformation.

This file proves the denominator-cleared analytic theorem.  As in
`Heine.lean`, the proof expands a quotient of shifted infinite products,
justifies the double-series interchange by absolute summability, and applies
the q-binomial theorem to the even and odd columns separately.
-/

namespace RNotes.PartII.Chapter01.ParityHeine

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Every finite prefix of `(a;q)_∞` is nonzero. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

/--
The left summand of Theorem 1.2.2:
`(a;q²)_n (b;q)_n t^n / ((q²;q²)_n (c;q)_n)`.
-/
noncomputable def leftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch c q n) *
    t ^ n

/-- The series on the left side of Theorem 1.2.2. -/
noncomputable def leftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q t n

/--
The even transformed summand:
`(c/b;q)_{2m} (t;q²)_m b^{2m} /
  ((q;q)_{2m} (a*t;q²)_m)`.
-/
noncomputable def evenTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q (2 * m) *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q (2 * m) *
      RNotes.Upstream.finiteQPoch (a * t) (q ^ 2) m) *
    b ^ (2 * m)

/-- The even transformed series. -/
noncomputable def evenSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, evenTerm a b c q t m

/--
The odd transformed summand:
`(c/b;q)_{2m+1} (t*q;q²)_m b^{2m+1} /
  ((q;q)_{2m+1} (a*t*q;q²)_m)`.
-/
noncomputable def oddTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (t * q) (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (a * t * q) (q ^ 2) m) *
    b ^ (2 * m + 1)

/-- The odd transformed series. -/
noncomputable def oddSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, oddTerm a b c q t m

/-- The absolutely convergent double-series term in Heine's method. -/
noncomputable def doubleTerm (a b c q t : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm a (q ^ 2) t n *
    qBinomialTerm (c / b) q (b * q ^ n) m

/-- Multiplying a power of `q` preserves the open-unit-disk bound on `b`. -/
theorem norm_mul_pow_lt_one (b q : ℂ)
    (hb : ‖b‖ < 1) (hq : chapterDomain q) (n : ℕ) :
    ‖b * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hqpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖b‖ * ‖q‖ ^ n ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hqpow (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hb

/--
The double term is symmetric after interchanging the two indices.  The only
nontrivial algebra is `q^(n*m) = q^(m*n)`.
-/
theorem doubleTerm_rearrange (a b c q t : ℂ) (n m : ℕ) :
    doubleTerm a b c q t n m =
      qBinomialTerm (c / b) q b m *
        qBinomialTerm a (q ^ 2) (t * q ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, mul_pow]
  have hpow : (q ^ n) ^ m = (q ^ m) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n m]
  rw [hpow]
  ring

/--
Uniform coefficient bounds reduce absolute summability of the double series
to two geometric series.  The mixed factor `q^(n*m)` has norm at most one.
-/
theorem doubleTerm_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b c q t)) := by
  obtain ⟨Ca, hCa⟩ :=
    exists_qBinomialCoefficient_norm_bound
      a (q ^ 2) (Heine.norm_sq_lt_one q hq)
  obtain ⟨Cc, hCc⟩ :=
    exists_qBinomialCoefficient_norm_bound (c / b) q hq
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (qBinomialCoefficient a (q ^ 2) 0)).trans (hCa 0)
  have hCc0 : 0 ≤ Cc :=
    (norm_nonneg (qBinomialCoefficient (c / b) q 0)).trans (hCc 0)
  have hgeomT : Summable (fun n : ℕ => Ca * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left Ca
  have hgeomB : Summable (fun m : ℕ => Cc * ‖b‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left Cc
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        (Ca * ‖t‖ ^ p.1) * (Cc * ‖b‖ ^ p.2)) :=
    hgeomT.mul_of_nonneg hgeomB
      (fun n => mul_nonneg hCa0 (pow_nonneg (norm_nonneg t) n))
      (fun m => mul_nonneg hCc0 (pow_nonneg (norm_nonneg b) m))
  refine hmajor.of_norm_bounded ?_
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hleft :
      ‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n ≤
        Ca * ‖t‖ ^ n :=
    mul_le_mul_of_nonneg_right (hCa n)
      (pow_nonneg (norm_nonneg t) n)
  have hright :
      ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
          ‖q‖ ^ (n * m) ≤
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
            ‖q‖ ^ (n * m)) := by
      simp only [Function.uncurry_apply_pair, doubleTerm, qBinomialTerm,
        norm_mul, norm_pow, mul_pow]
      rw [← pow_mul]
      ring
    _ ≤ (Ca * ‖t‖ ^ n) * (Cc * ‖b‖ ^ m) :=
      mul_le_mul hleft hright (by positivity) (by positivity)

/-! ## First q-binomial expansion -/

/--
Multiplying a left summand by `(c;q)_∞` exposes the first q-binomial
series.
-/
theorem leftTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) (n : ℕ) :
    qPochhammerInfinity c q * leftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * q ^ n)) := by
  have harg := norm_mul_pow_lt_one b q hb hq n
  have hseries :=
    qBinomialTheorem_crossMultiplied
      (c / b) q (b * q ^ n) hq harg
  have hparameter : (c / b) * (b * q ^ n) = c * q ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit :=
    qPochhammerInfinity_eq_finite_mul_shift b q hq n
  have hcSplit :=
    qPochhammerInfinity_eq_finite_mul_shift c q hq n
  rw [hbSplit, hcSplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  have hcFinite := hc n
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (Heine.norm_sq_lt_one q hq) n
  field_simp [hcFinite, hEuler]
  rw [show q ^ n * b = b * q ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q n * t ^ n) * hseries

/-- The first expansion identifies the left series with the row-wise sum. -/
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

/-- Absolute summability permits interchange of the two indices. -/
theorem double_sum_comm (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
      ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m := by
  exact (doubleTerm_summable a b c q t hq hb ht).tsum_comm.symm

/-! ## Even and odd column transformations -/

/-- The inner column is the second q-binomial series. -/
theorem column_eq (a b c q t : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b c q t n m) =
      qBinomialTerm (c / b) q b m *
        qBinomialSeries a (q ^ 2) (t * q ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b c q t n m) =
        ∑' n : ℕ,
          qBinomialTerm (c / b) q b m *
            qBinomialTerm a (q ^ 2) (t * q ^ m) n := by
      apply tsum_congr
      intro n
      exact doubleTerm_rearrange a b c q t n m
    _ = qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * q ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/--
The q-binomial theorem transforms an even column after multiplication by
`(t;q²)_∞`.
-/
theorem even_column_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) (m : ℕ) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b c q t n (2 * m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        evenTerm a b c q t m := by
  rw [column_eq]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : q ^ (2 * m) = (q ^ 2) ^ m := by
    rw [← pow_mul]
  rw [hpow]
  have harg := Heine.norm_mul_sq_pow_lt_one t q ht hq m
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
  unfold evenTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hat m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq (2 * m)
  field_simp [hatFinite, hatFinite', hEuler]
  rw [show t * (q ^ 2) ^ m * a = a * t * (q ^ 2) ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q (2 * m) *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m * b ^ (2 * m)) *
      hseries

/--
The q-binomial theorem transforms an odd column after multiplication by
`(t*q;q²)_∞`.
-/
theorem odd_column_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q)
    (htq : ‖t * q‖ < 1)
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2))
    (m : ℕ) :
    qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) =
      qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddTerm a b c q t m := by
  rw [column_eq]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by
    rw [pow_add, ← pow_mul]
    ring
  rw [hpow]
  have harg :=
    Heine.norm_mul_sq_pow_lt_one (t * q) q htq hq m
  have hseries :=
    qBinomialTheorem_crossMultiplied
      a (q ^ 2) ((t * q) * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * ((t * q) * (q ^ 2) ^ m) =
        (a * t * q) * (q ^ 2) ^ m := by
    ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (t * q) (q ^ 2) hq2 m
  have hatSplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (a * t * q) (q ^ 2) hq2 m
  rw [htSplit, hatSplit]
  unfold oddTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hatq m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * q * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq (2 * m + 1)
  field_simp [hatFinite, hatFinite', hEuler]
  have hargument :
      t * q * (q ^ 2) ^ m * a =
        a * t * q * (q ^ 2) ^ m := by
    ring
  rw [hargument]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (t * q) (q ^ 2) m *
      b ^ (2 * m + 1)) * hseries

/-- The column sums are summable after the Fubini interchange. -/
theorem columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n m) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  simpa [Function.comp_def] using hdouble.prod_symm.prod

/-- The even subsequence of column sums is summable. -/
theorem even_columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n (2 * m)) :=
  (columns_summable a b c q t hq hb ht).comp_injective
    (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))

/-- The odd subsequence of column sums is summable. -/
theorem odd_columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) := by
  apply (columns_summable a b c q t hq hb ht).comp_injective
  intro x y hxy
  exact Nat.mul_left_cancel (by norm_num)
    (Nat.add_right_cancel hxy)

/-- Summing the even column bridges gives the even transformed series. -/
theorem even_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ,
          doubleTerm a b c q t n (2 * m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        evenSeries a b c q t := by
  calc
    _ = ∑' m : ℕ,
        qPochhammerInfinity t (q ^ 2) *
          (∑' n : ℕ, doubleTerm a b c q t n (2 * m)) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
        qPochhammerInfinity (a * t) (q ^ 2) *
          evenTerm a b c q t m := by
      apply tsum_congr
      exact even_column_product_bridge a b c q t hq ht hat
    _ = qPochhammerInfinity (a * t) (q ^ 2) *
        evenSeries a b c q t := by
      rw [evenSeries, tsum_mul_left]

/-- The product argument `t*q` remains inside the open unit disk. -/
theorem norm_tq_lt_one (q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    ‖t * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖t‖ * ‖q‖ ≤ ‖t‖ * 1 :=
      mul_le_mul_of_nonneg_left hq.le (norm_nonneg t)
    _ = ‖t‖ := by ring
    _ < 1 := ht

/-- Summing the odd column bridges gives the odd transformed series. -/
theorem odd_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ,
          doubleTerm a b c q t n (2 * m + 1)) =
      qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddSeries a b c q t := by
  calc
    _ = ∑' m : ℕ,
        qPochhammerInfinity (t * q) (q ^ 2) *
          (∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
        qPochhammerInfinity (a * t * q) (q ^ 2) *
          oddTerm a b c q t m := by
      apply tsum_congr
      exact odd_column_product_bridge a b c q t hq
        (norm_tq_lt_one q t hq ht) hatq
    _ = qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddSeries a b c q t := by
      rw [oddSeries, tsum_mul_left]

/-- A summable sequence is the sum of its even and odd subsequences. -/
theorem columns_eq_even_add_odd (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      (∑' m : ℕ, ∑' n : ℕ,
        doubleTerm a b c q t n (2 * m)) +
      (∑' m : ℕ, ∑' n : ℕ,
        doubleTerm a b c q t n (2 * m + 1)) := by
  let f : ℕ → ℂ :=
    fun m => ∑' n : ℕ, doubleTerm a b c q t n m
  have he : Summable (fun m : ℕ => f (2 * m)) := by
    simpa only [f] using
      even_columns_summable a b c q t hq hb ht
  have ho : Summable (fun m : ℕ => f (2 * m + 1)) := by
    simpa only [f] using
      odd_columns_summable a b c q t hq hb ht
  have hsplit := tsum_even_add_odd (f := f) he ho
  simpa only [f] using hsplit.symm

/--
After the Fubini interchange, splitting the columns by parity and applying
the q-binomial theorem produces the two transformed series.
-/
theorem split_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2))
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      qPochhammerInfinity (a * t) (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          evenSeries a b c q t +
        qPochhammerInfinity (a * t * q) (q ^ 2) *
          qPochhammerInfinity t (q ^ 2) *
          oddSeries a b c q t := by
  have hsplit := columns_eq_even_add_odd a b c q t hq hb ht
  have hevenBridge :=
    even_double_sum_product a b c q t hq ht hat
  have hoddBridge :=
    odd_double_sum_product a b c q t hq ht hatq
  calc
    qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          ((∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n (2 * m)) +
            (∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n (2 * m + 1))) := by
        rw [hsplit]
    _ =
        qPochhammerInfinity (t * q) (q ^ 2) *
            (qPochhammerInfinity t (q ^ 2) *
              (∑' m : ℕ, ∑' n : ℕ,
                doubleTerm a b c q t n (2 * m))) +
          qPochhammerInfinity t (q ^ 2) *
            (qPochhammerInfinity (t * q) (q ^ 2) *
              (∑' m : ℕ, ∑' n : ℕ,
                doubleTerm a b c q t n (2 * m + 1))) := by
      ring
    _ =
        qPochhammerInfinity (t * q) (q ^ 2) *
            (qPochhammerInfinity (a * t) (q ^ 2) *
              evenSeries a b c q t) +
          qPochhammerInfinity t (q ^ 2) *
            (qPochhammerInfinity (a * t * q) (q ^ 2) *
              oddSeries a b c q t) := by
      rw [hevenBridge, hoddBridge]
    _ =
        qPochhammerInfinity (a * t) (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            evenSeries a b c q t +
          qPochhammerInfinity (a * t * q) (q ^ 2) *
            qPochhammerInfinity t (q ^ 2) *
            oddSeries a b c q t := by
      ring

/-! ## Theorem 1.2.2 -/

/--
The denominator-cleared parity-split Heine transformation, Theorem 1.2.2.
All finite denominator conditions occurring in the three displayed series
are explicit.
-/
theorem transformation_crossMultiplied (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1)
    (hc : DenominatorAdmissible c q)
    (hat : DenominatorAdmissible (a * t) (q ^ 2))
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity c q *
        qPochhammerInfinity t (q ^ 2) *
        qPochhammerInfinity (t * q) (q ^ 2) *
        leftSeries a b c q t =
      qPochhammerInfinity b q *
        (qPochhammerInfinity (a * t) (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            evenSeries a b c q t +
          qPochhammerInfinity (a * t * q) (q ^ 2) *
            qPochhammerInfinity t (q ^ 2) *
            oddSeries a b c q t) := by
  have hleft :=
    left_product_eq_double_sum a b c q t hq hb hb0 hc
  have hcomm := double_sum_comm a b c q t hq hb ht
  have hright :=
    split_double_sum_product a b c q t hq hb ht hat hatq
  calc
    qPochhammerInfinity c q *
          qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          leftSeries a b c q t =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (qPochhammerInfinity c q * leftSeries a b c q t) := by
      ring
    _ =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) := by
      rw [hleft]
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ,
              doubleTerm a b c q t n m)) := by
      ring
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n m)) := by
      rw [hcomm]
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity (a * t) (q ^ 2) *
              qPochhammerInfinity (t * q) (q ^ 2) *
              evenSeries a b c q t +
            qPochhammerInfinity (a * t * q) (q ^ 2) *
              qPochhammerInfinity t (q ^ 2) *
              oddSeries a b c q t) := by
      rw [hright]

end RNotes.PartII.Chapter01.ParityHeine


