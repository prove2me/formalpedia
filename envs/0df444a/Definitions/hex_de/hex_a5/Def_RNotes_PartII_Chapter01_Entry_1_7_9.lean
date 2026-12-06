-- Prove2me | Definitions.hex_de.hex_a5.Def_RNotes_PartII_Chapter01_Entry_1_7_9
-- name    : RNotes_PartII_Chapter01_Entry_1_7_9
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:21:41.758438+00:00
-- url     : https://prove2.me/theorems/dea5e760-c2d0-5716-a97f-ca37f258ce8b
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_9
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_9` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_9 of the rnote repository at 10f18208.

import Definitions.hex_de.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_7_8

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.9

Entry 1.7.9, notebook page 35 and printed page 35, states

    sum n>=0 (-1)^n q^(n(n+1)/2) /
        ((q;q)_n (1-q^(2n+1))) = f(q^3,q^5).

The source expands the last denominator geometrically, interchanges the two
sums, and evaluates the inner sum by Euler's identity.  We follow that
elementary route with an explicit absolute-summability certificate.  The
final step reuses equation (1.7.17), proved in Entry 1.7.8 by even-coefficient
projection and direct theta reindexing.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_9

open RNotes
open scoped Topology

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.9. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n * (1 - q ^ (2 * n + 1)))

/-- The series printed on the left of Entry 1.7.9. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.9 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = ramanujanTheta (q ^ 3) (q ^ 5)

/-! ## The geometric double series -/

/-- The kernel obtained by expanding `1/(1-q^(2n+1))` geometrically. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q (-1) n *
    (q ^ (2 * n + 1)) ^ m

/-- The Euler coefficient is the printed numerator divided by `(q;q)_n`. -/
theorem eulerParameterTerm_neg_one (q : ℂ) (n : ℕ) :
    Entry_1_4_6.eulerParameterTerm q (-1) n =
      (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
        RNotes.Upstream.finiteQPoch q q n := by
  rfl

/-- Every geometric ratio used in a row lies in the open unit disk. -/
theorem geometricRatio_norm_lt_one (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (2 * n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hGeometric : Summable (fun m : ℕ => ‖q ^ m‖) := by
    simpa [norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm q (-1) p.1‖ * ‖q ^ p.2‖) :=
    hEuler.norm.mul_of_nonneg hGeometric
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hmixed : ‖(q ^ (2 * n + 1)) ^ m‖ ≤ ‖q ^ m‖ := by
    rw [← pow_mul, norm_pow, norm_pow]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    calc
      m = 1 * m := by omega
      _ ≤ (2 * n + 1) * m := Nat.mul_le_mul_right m (by omega)
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul]
  exact mul_le_mul_of_nonneg_left hmixed (norm_nonneg _)

/-! ## Row and column evaluations -/

/-- Summing a row reconstructs the printed denominator. -/
theorem row_eq_leftTerm (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) = leftTerm q n := by
  have hratio := geometricRatio_norm_lt_one q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  have hfactor : 1 - q ^ (2 * n + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hnorm := congrArg norm heq
    simp only [norm_one] at hnorm
    exact (ne_of_lt hratio) hnorm.symm
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        Entry_1_4_6.eulerParameterTerm q (-1) n *
          (∑' m : ℕ, (q ^ (2 * n + 1)) ^ m) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m => rfl
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          (1 - q ^ (2 * n + 1))⁻¹ := by
      rw [tsum_geometric_of_norm_lt_one hratio]
    _ = leftTerm q n := by
      rw [eulerParameterTerm_neg_one]
      unfold leftTerm
      field_simp [hfinite, hfactor]

/-- A double-series term can instead be read as an Euler coefficient in the
first index. -/
theorem doubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      q ^ m * Entry_1_4_6.eulerParameterTerm q (-(q ^ (2 * m))) n := by
  have hpower :
      (-1 : ℂ) ^ n * (q ^ (2 * n + 1)) ^ m =
        q ^ m * (-(q ^ (2 * m))) ^ n := by
    have hnegative :
        (-(q ^ (2 * m))) ^ n =
          (-1 : ℂ) ^ n * (q ^ (2 * m)) ^ n := by
      rw [show -(q ^ (2 * m)) = (-1 : ℂ) * q ^ (2 * m) by ring,
        mul_pow]
    rw [hnegative, ← pow_mul, ← pow_mul]
    calc
      (-1 : ℂ) ^ n * q ^ ((2 * n + 1) * m) =
          (-1 : ℂ) ^ n * q ^ (m + (2 * m) * n) := by
        congr 2
        ring
      _ = q ^ m * ((-1 : ℂ) ^ n * q ^ ((2 * m) * n)) := by
        rw [pow_add]
        ring
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    ((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
          (RNotes.Upstream.finiteQPoch q q n)⁻¹) *
          (q ^ (2 * n + 1)) ^ m =
        ((-1 : ℂ) ^ n * (q ^ (2 * n + 1)) ^ m) *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by ring
    _ = (q ^ m * (-(q ^ (2 * m))) ^ n) *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by rw [hpower]
    _ = q ^ m *
        ((-(q ^ (2 * m))) ^ n *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹) := by ring

/-- Euler's identity evaluates a column as a shifted infinite product. -/
theorem column_eq (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      q ^ m * qPochhammerInfinity (q ^ (2 * m + 1)) q := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        q ^ m *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ (2 * m))) := by
      rw [Entry_1_4_6.eulerParameterSeries, ← tsum_mul_left]
      exact tsum_congr fun n => doubleTerm_eq_column q n m
    _ = q ^ m *
          qPochhammerInfinity (-(-(q ^ (2 * m))) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (-(q ^ (2 * m))) hq]
    _ = q ^ m * qPochhammerInfinity (q ^ (2 * m + 1)) q := by
      congr 2
      rw [neg_neg, pow_succ]

/-- Finite-prefix factorization converts a column into the corresponding
summand of equation (1.7.17). -/
theorem column_eq_evenDenominatorTerm
    (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      qPochhammerInfinity q q * Entry_1_7_8.evenDenominatorTerm q m := by
  have hfinite := finiteEulerPochhammer_ne_zero q hq (2 * m)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq (2 * m)
  have htail : q * q ^ (2 * m) = q ^ (2 * m + 1) := by
    rw [pow_succ]
    ring
  rw [column_eq q hq m, hsplit, htail]
  unfold Entry_1_7_8.evenDenominatorTerm
  field_simp [hfinite]

/-! ## Fubini and the source identity -/

/-- The geometric expansion, justified by absolute convergence, gives the
exact intermediate series in the source proof. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      qPochhammerInfinity q q * Entry_1_7_8.evenDenominatorSeries q := by
  have hdouble := doubleTerm_summable q hq
  calc
    leftSeries q = ∑' n : ℕ, ∑' m : ℕ, doubleTerm q n m := by
      rw [leftSeries]
      exact tsum_congr fun n => (row_eq_leftTerm q hq n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, doubleTerm q n m := hdouble.tsum_comm.symm
    _ = ∑' m : ℕ,
          qPochhammerInfinity q q *
            Entry_1_7_8.evenDenominatorTerm q m := by
      exact tsum_congr fun m => column_eq_evenDenominatorTerm q hq m
    _ = qPochhammerInfinity q q *
          Entry_1_7_8.evenDenominatorSeries q := by
      rw [Entry_1_7_8.evenDenominatorSeries, tsum_mul_left]

/-- The exact source architecture: geometric expansion followed by the
auxiliary even-denominator identity (1.7.17). -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
        qPochhammerInfinity q q * Entry_1_7_8.evenDenominatorSeries q ∧
      qPochhammerInfinity q q * Entry_1_7_8.evenDenominatorSeries q =
        ramanujanTheta (q ^ 3) (q ^ 5) := by
  exact ⟨sourceTransformation q hq,
    Entry_1_7_8.evenDenominatorIdentity q hq⟩

/-- Entry 1.7.9 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [statement, sourceTransformation q hq]
  exact Entry_1_7_8.evenDenominatorIdentity q hq

end RNotes.PartII.Chapter01.Entry_1_7_9


