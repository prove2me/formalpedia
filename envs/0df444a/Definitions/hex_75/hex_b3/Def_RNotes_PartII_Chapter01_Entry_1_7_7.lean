-- Prove2me | Definitions.hex_75.hex_b3.Def_RNotes_PartII_Chapter01_Entry_1_7_7
-- name    : RNotes_PartII_Chapter01_Entry_1_7_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:26.812437+00:00
-- url     : https://prove2.me/theorems/75b371bb-694c-5964-baee-1566790cf190
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_7
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_7 of the rnote repository at 10f18208.

import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.7

Entry 1.7.7, notebook page 35 and printed pages 33--34, states

    sum n>=0 (-1)^n q^((n+1)(n+2)/2) /
        ((q;q)_n (1-q^(2n+1))) = q f(q,q^7).

The source expands the last denominator geometrically, interchanges the two
sums, and evaluates the inner sum by Euler's identity.  We follow exactly
that elementary route, with an explicit absolute-summability majorant as the
certificate for the interchange.  The final step reuses equation (1.7.14),
which was proved directly in Entry 1.7.6 by odd-coefficient projection and
integer reindexing.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_7

open RNotes
open scoped Topology

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the left of Entry 1.7.7. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular (n + 1) /
    (RNotes.Upstream.finiteQPoch q q n * (1 - q ^ (2 * n + 1)))

/-- The series printed on the left of Entry 1.7.7. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.7 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = q * ramanujanTheta q (q ^ 7)

/-! ## The geometric double series -/

/-- The kernel obtained by expanding `1/(1-q^(2n+1))` geometrically. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  q * Entry_1_4_6.eulerParameterTerm q (-q) n *
    (q ^ (2 * n + 1)) ^ m

/-- The coefficient outside the geometric series is the printed numerator
divided by `(q;q)_n`. -/
theorem q_mul_eulerParameterTerm (q : ℂ) (n : ℕ) :
    q * Entry_1_4_6.eulerParameterTerm q (-q) n =
      (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular (n + 1) /
        RNotes.Upstream.finiteQPoch q q n := by
  unfold Entry_1_4_6.eulerParameterTerm
  rw [neg_pow, RNotesQseries.triangular_succ, pow_add, pow_succ']
  ring

/-- Every geometric ratio used in a row lies in the open unit disk. -/
theorem geometricRatio_norm_lt_one (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    ‖q ^ (2 * n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

/-- The common double series is absolutely summable.  Its mixed power is
bounded by the geometric factor `‖q‖^m`, while Euler's coefficient supplies
quadratic decay in `n`. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hEuler :
      Summable (fun n : ℕ =>
        q * Entry_1_4_6.eulerParameterTerm q (-q) n) :=
    (Entry_1_4_8.eulerParameterSeries_summable q (-q) hq).mul_left q
  have hGeometric : Summable (fun m : ℕ => ‖q ^ m‖) := by
    simpa [norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖q * Entry_1_4_6.eulerParameterTerm q (-q) p.1‖ *
          ‖q ^ p.2‖) :=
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
        q * Entry_1_4_6.eulerParameterTerm q (-q) n *
          (∑' m : ℕ, (q ^ (2 * n + 1)) ^ m) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m => rfl
    _ = q * Entry_1_4_6.eulerParameterTerm q (-q) n *
          (1 - q ^ (2 * n + 1))⁻¹ := by
      rw [tsum_geometric_of_norm_lt_one hratio]
    _ = leftTerm q n := by
      rw [q_mul_eulerParameterTerm]
      unfold leftTerm
      field_simp [hfinite, hfactor]

/-- A double-series term can instead be read as an Euler coefficient in the
first index. -/
theorem doubleTerm_eq_column (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      q ^ (m + 1) *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ (2 * m + 1))) n := by
  have hpower :
      q * (-q) ^ n * (q ^ (2 * n + 1)) ^ m =
        q ^ (m + 1) * (-(q ^ (2 * m + 1))) ^ n := by
    have hnegq : (-q) ^ n = (-1 : ℂ) ^ n * q ^ n := by
      rw [show -q = (-1 : ℂ) * q by ring, mul_pow]
    have hnegqm :
        (-(q ^ (2 * m + 1))) ^ n =
          (-1 : ℂ) ^ n * (q ^ (2 * m + 1)) ^ n := by
      rw [show -(q ^ (2 * m + 1)) =
        (-1 : ℂ) * q ^ (2 * m + 1) by ring, mul_pow]
    rw [hnegq, hnegqm, ← pow_mul, ← pow_mul]
    calc
      q * ((-1 : ℂ) ^ n * q ^ n) * q ^ ((2 * n + 1) * m) =
          (-1 : ℂ) ^ n *
            (q * q ^ n * q ^ ((2 * n + 1) * m)) := by ring
      _ = (-1 : ℂ) ^ n *
            (q ^ (n + 1) * q ^ ((2 * n + 1) * m)) := by
          rw [pow_succ]
          ring
      _ = (-1 : ℂ) ^ n *
            q ^ ((n + 1) + (2 * n + 1) * m) := by
          congr 1
          exact (pow_add q (n + 1) ((2 * n + 1) * m)).symm
      _ = (-1 : ℂ) ^ n *
            q ^ ((m + 1) + (2 * m + 1) * n) := by
          congr 2
          ring
      _ = q ^ (m + 1) *
            ((-1 : ℂ) ^ n * q ^ ((2 * m + 1) * n)) := by
          rw [pow_add]
          ring
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    q * ((-q) ^ n * q ^ RNotesQseries.triangular n *
          (RNotes.Upstream.finiteQPoch q q n)⁻¹) *
          (q ^ (2 * n + 1)) ^ m =
        (q * (-q) ^ n * (q ^ (2 * n + 1)) ^ m) *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by ring
    _ = (q ^ (m + 1) * (-(q ^ (2 * m + 1))) ^ n) *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹ := by rw [hpower]
    _ = q ^ (m + 1) *
        ((-(q ^ (2 * m + 1))) ^ n *
          q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n)⁻¹) := by ring

/-- Euler's identity evaluates a column as a shifted infinite product. -/
theorem column_eq (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      q ^ (m + 1) * qPochhammerInfinity (q ^ (2 * m + 2)) q := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        q ^ (m + 1) *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ (2 * m + 1))) := by
      rw [Entry_1_4_6.eulerParameterSeries, ← tsum_mul_left]
      exact tsum_congr fun n => doubleTerm_eq_column q n m
    _ = q ^ (m + 1) *
          qPochhammerInfinity (-(-(q ^ (2 * m + 1))) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (-(q ^ (2 * m + 1))) hq]
    _ = q ^ (m + 1) * qPochhammerInfinity (q ^ (2 * m + 2)) q := by
      congr 2
      rw [neg_neg, ← pow_succ]

/-- Finite-prefix factorization converts a column into the corresponding
summand of equation (1.7.14). -/
theorem column_eq_oddDenominatorTerm
    (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      q * qPochhammerInfinity q q * Entry_1_7_6.oddDenominatorTerm q m := by
  have hfinite := finiteEulerPochhammer_ne_zero q hq (2 * m + 1)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q q hq (2 * m + 1)
  have htail : q * q ^ (2 * m + 1) = q ^ (2 * m + 2) := by
    rw [← pow_succ']
  rw [column_eq q hq m, hsplit, htail]
  unfold Entry_1_7_6.oddDenominatorTerm
  field_simp [hfinite]
  rw [pow_succ']
  ring

/-! ## Fubini and the source identity -/

/-- The geometric expansion, justified by absolute convergence, gives the
exact intermediate series in the source proof. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      q * qPochhammerInfinity q q * Entry_1_7_6.oddDenominatorSeries q := by
  have hdouble := doubleTerm_summable q hq
  calc
    leftSeries q = ∑' n : ℕ, ∑' m : ℕ, doubleTerm q n m := by
      rw [leftSeries]
      exact tsum_congr fun n => (row_eq_leftTerm q hq n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, doubleTerm q n m := hdouble.tsum_comm.symm
    _ = ∑' m : ℕ,
          q * qPochhammerInfinity q q *
            Entry_1_7_6.oddDenominatorTerm q m := by
      exact tsum_congr fun m => column_eq_oddDenominatorTerm q hq m
    _ = q * qPochhammerInfinity q q *
          Entry_1_7_6.oddDenominatorSeries q := by
      rw [Entry_1_7_6.oddDenominatorSeries, tsum_mul_left]

/-- The exact source architecture: geometric expansion followed by the
auxiliary odd-denominator identity (1.7.14). -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
        q * qPochhammerInfinity q q * Entry_1_7_6.oddDenominatorSeries q ∧
      qPochhammerInfinity q q * Entry_1_7_6.oddDenominatorSeries q =
        ramanujanTheta q (q ^ 7) := by
  exact ⟨sourceTransformation q hq,
    Entry_1_7_6.oddDenominatorIdentity q hq⟩

/-- Entry 1.7.7 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [statement, sourceTransformation q hq]
  calc
    q * qPochhammerInfinity q q * Entry_1_7_6.oddDenominatorSeries q =
        q * (qPochhammerInfinity q q *
          Entry_1_7_6.oddDenominatorSeries q) := by ring
    _ = q * ramanujanTheta q (q ^ 7) := by
      rw [Entry_1_7_6.oddDenominatorIdentity q hq]

end RNotes.PartII.Chapter01.Entry_1_7_7


