-- Prove2me | Definitions.hex_40.hex_74.Def_RNotes_PartII_Chapter01_Entry_1_6_5
-- name    : RNotes_PartII_Chapter01_Entry_1_6_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:11:33.038462+00:00
-- url     : https://prove2.me/theorems/40747870-51aa-5f57-be83-8b326104a9c7
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_5
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_5 of the rnote repository at 163a232e.

import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.5

Entry 1.6.5, printed page 26 and notebook page 38, states for arbitrary
complex `a`

    ∑ m≥0 a^m q^(m(m+1)) / ((q²;q²)_m (1+a*q^(2m+1)))
      = (-a*q²;q²)∞
          ∑ n≥0 (-a)^n q^(n(n+1)/2) / (-a*q;q)_n.

The arbitrary-parameter statement permits zero denominators.  The source's
first proof actually works first under `|a*q|<1`: expand the exceptional
factor geometrically, interchange two sums, apply Euler's product theorem,
and finish with Entry 1.6.4.  This file makes that elementary argument fully
rigorous by proving absolute summability before the interchange.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_5

open RNotes
open scoped BigOperators Topology

/-! ## Source and repaired domains -/

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The domain on which the source's geometric-series proof is literal. -/
def safeDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a * q‖ < 1

/-- Explicit regularity of both denominator families printed in the entry. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  (∀ m : ℕ, 1 + a * q ^ (2 * m + 1) ≠ 0) ∧
  (∀ n : ℕ, RNotes.Upstream.finiteQPoch (-a * q) q n ≠ 0)

noncomputable def leftTerm (a q : ℂ) (m : ℕ) : ℂ :=
  a ^ m * q ^ (2 * RNotesQseries.triangular m) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
      (1 + a * q ^ (2 * m + 1)))

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' m : ℕ, leftTerm a q m

noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-a) ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-a * q) q n

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) * rightSeries a q

/-- The repaired theorem strengthens the source's arbitrary parameter to the
disk on which every quotient and every interchange is directly justified. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  literalStatement a q

/-- The printed arbitrary parameter permits `q=1/2, a=-2`, where already
the `m=0` scalar denominator and the `n=1` finite denominator vanish. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a q : ℂ, chapterDomain q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨-2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h.1 0
    norm_num at hbad

/-- On the safe disk every printed denominator is nonzero. -/
theorem safeDomain_denominatorAdmissible (a q : ℂ)
    (hsafe : safeDomain a q) : DenominatorAdmissible a q := by
  constructor
  · intro m hzero
    have heq : a * q ^ (2 * m + 1) = -1 := by
      linear_combination hzero
    have hnorm : ‖a * q‖ * ‖q‖ ^ (2 * m) = 1 := by
      have hpow : a * q ^ (2 * m + 1) =
          (a * q) * q ^ (2 * m) := by rw [pow_succ']; ring
      rw [hpow] at heq
      rw [← norm_pow, ← norm_mul, heq]
      norm_num
    have hqpow : ‖q‖ ^ (2 * m) ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hsafe.1.le
    have hlt : ‖a * q‖ * ‖q‖ ^ (2 * m) < 1 := by
      calc
        _ ≤ ‖a * q‖ * 1 :=
          mul_le_mul_of_nonneg_left hqpow (norm_nonneg (a * q))
        _ = ‖a * q‖ := by ring
        _ < 1 := hsafe.2
    exact (ne_of_lt hlt) hnorm
  · exact Entry_1_6_4.rightDenominatorAdmissible a q hsafe

/-! ## The absolutely summable double series -/

/-- The common kernel in the source's geometric/Euler interchange. -/
noncomputable def doubleTerm (a q : ℂ) (m n : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) a m *
    (-a * q) ^ n * (q ^ 2) ^ (m * n)

/-- The common double series is absolutely summable on the safe disk. -/
theorem doubleTerm_summable (a q : ℂ) (hsafe : safeDomain a q) :
    Summable (Function.uncurry (doubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hsafe.1
  have heuler := Entry_1_4_8.eulerParameterSeries_summable
    (q ^ 2) a hq2
  have hgeom := summable_geometric_of_lt_one
    (norm_nonneg (a * q)) hsafe.2
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) a p.1‖ *
        ‖a * q‖ ^ p.2) :=
    heuler.norm.mul_of_nonneg hgeom
      (fun _ => norm_nonneg _) (fun _ => pow_nonneg (norm_nonneg _) _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, n⟩
  simp only [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_pow]
  have hcross : ‖q ^ 2‖ ^ (m * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  simpa only [norm_mul, norm_neg, norm_pow, mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm (q ^ 2) a m))
        (pow_nonneg (norm_nonneg (a * q)) n)))

/-- A row is the source-left summand by the geometric-series formula. -/
theorem row_eq_leftTerm (a q : ℂ) (m : ℕ)
    (hsafe : safeDomain a q) :
    (∑' n : ℕ, doubleTerm a q m n) = leftTerm a q m := by
  have hratio : ‖(-a * q) * (q ^ 2) ^ m‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hpow : ‖q ^ 2‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ 2))
        (Entry_1_4_14.norm_q_sq_lt_one q hsafe.1).le
    have hbase : ‖-a * q‖ = ‖a * q‖ := by
      rw [norm_mul, norm_neg, norm_mul]
    rw [hbase]
    calc
      ‖a * q‖ * ‖q ^ 2‖ ^ m ≤ ‖a * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg (a * q))
      _ = ‖a * q‖ := by ring
      _ < 1 := hsafe.2
  have hgeom := tsum_geometric_of_norm_lt_one hratio
  calc
    (∑' n : ℕ, doubleTerm a q m n) =
        ∑' n : ℕ, Entry_1_4_6.eulerParameterTerm (q ^ 2) a m *
          (((-a * q) * (q ^ 2) ^ m) ^ n) := by
      apply tsum_congr
      intro n
      unfold doubleTerm
      rw [mul_pow, ← pow_mul]
      ring
    _ = Entry_1_4_6.eulerParameterTerm (q ^ 2) a m *
          (1 - ((-a * q) * (q ^ 2) ^ m))⁻¹ := by
      rw [tsum_mul_left, hgeom]
    _ = leftTerm a q m := by
      unfold Entry_1_4_6.eulerParameterTerm leftTerm
      have hqpow : (q ^ 2) ^ RNotesQseries.triangular m =
          q ^ (2 * RNotesQseries.triangular m) := by
        rw [← pow_mul]
      have hratio' : (-a * q) * (q ^ 2) ^ m =
          -a * q ^ (2 * m + 1) := by
        rw [← pow_mul, pow_succ']
        ring
      rw [hqpow, hratio']
      have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2)
        (Entry_1_4_14.norm_q_sq_lt_one q hsafe.1) m
      have hscalar := (safeDomain_denominatorAdmissible a q hsafe).1 m
      field_simp [hEuler, hscalar]
      ring

/-- Moving the mixed power into Euler's parameter identifies a column. -/
theorem doubleTerm_eq_columnTerm (a q : ℂ) (m n : ℕ) :
    doubleTerm a q m n =
      (-a * q) ^ n *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) (a * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's theorem evaluates one column as a shifted even-base product. -/
theorem column_eq (a q : ℂ) (n : ℕ) (hsafe : safeDomain a q) :
    (∑' m : ℕ, doubleTerm a q m n) =
      (-a * q) ^ n *
        qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hsafe.1
  calc
    (∑' m : ℕ, doubleTerm a q m n) =
        ∑' m : ℕ, (-a * q) ^ n *
          Entry_1_4_6.eulerParameterTerm
            (q ^ 2) (a * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_columnTerm a q · n)
    _ = (-a * q) ^ n *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) (a * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = (-a * q) ^ n *
          qPochhammerInfinity
            (-(a * (q ^ 2) ^ n) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) (a * (q ^ 2) ^ n) hq2]
    _ = (-a * q) ^ n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
      congr 2
      rw [← pow_mul]
      ring

/-- Multiplying an Entry 1.6.4 left term by the global even product leaves
the same shifted tail as the evaluated column. -/
theorem product_mul_entry164_leftTerm (a q : ℂ) (n : ℕ)
    (hsafe : safeDomain a q) :
    qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        Entry_1_6_4.leftTerm a q n =
      (-a * q) ^ n *
        qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hsafe.1
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ 2) (q ^ 2) hq2 n
  have hden := Entry_1_6_4.leftDenominatorAdmissible a q hsafe n
  unfold Entry_1_6_4.leftTerm
  rw [hsplit]
  have htail : (-a * q ^ 2) * (q ^ 2) ^ n =
      -a * q ^ (2 * n + 2) := by
    rw [← pow_mul]
    ring
  rw [htail]
  rw [div_eq_mul_inv]
  calc
    RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) *
          ((-a * q) ^ n *
            (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) =
        (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (RNotes.Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) *
          ((-a * q) ^ n *
            qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2)) := by ring
    _ = (-a * q) ^ n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
      rw [mul_inv_cancel₀ hden, one_mul]

/-! ## Assembly of the rigorous disk theorem -/

/-- The source-left series is the iterated row sum. -/
theorem leftSeries_eq_doubleSeries (a q : ℂ) (hsafe : safeDomain a q) :
    leftSeries a q = ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 := by
  have hdouble := doubleTerm_summable a q hsafe
  have hiter : HasSum (fun m : ℕ => ∑' n : ℕ, doubleTerm a q m n)
      (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun m =>
      (hdouble.prod_factor m).hasSum
  rw [leftSeries]
  calc
    (∑' m : ℕ, leftTerm a q m) =
        ∑' m : ℕ, ∑' n : ℕ, doubleTerm a q m n := by
      exact tsum_congr fun m => (row_eq_leftTerm a q m hsafe).symm
    _ = ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 := hiter.tsum_eq

/-- Interchanging the common double series gives the product-multiplied
left side of Entry 1.6.4. -/
theorem doubleSeries_eq_product_mul_entry164 (a q : ℂ)
    (hsafe : safeDomain a q) :
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        Entry_1_6_4.leftSeries a q := by
  have hdouble := doubleTerm_summable a q hsafe
  calc
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q m n := by
      rw [hdouble.tsum_comm]
      exact (hdouble.hasSum.prod_fiberwise fun m =>
        (hdouble.prod_factor m).hasSum).tsum_eq.symm
    _ = ∑' n : ℕ, (-a * q) ^ n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
      exact tsum_congr fun n => column_eq a q n hsafe
    _ = ∑' n : ℕ,
          qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
            Entry_1_6_4.leftTerm a q n := by
      exact tsum_congr fun n => (product_mul_entry164_leftTerm a q n hsafe).symm
    _ = qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          Entry_1_6_4.leftSeries a q := by
      rw [Entry_1_6_4.leftSeries, tsum_mul_left]

/-- The right core is literally the right series of Entry 1.6.4. -/
theorem rightSeries_eq_entry164 (a q : ℂ) :
    rightSeries a q = Entry_1_6_4.rightSeries a q := by
  rw [rightSeries, Entry_1_6_4.rightSeries]
  apply tsum_congr
  intro n
  unfold rightTerm Entry_1_6_4.rightTerm
  rw [show (-a) ^ n = (-1 : ℂ) ^ n * a ^ n by rw [neg_pow]]

/-- The domain-strengthened, fully rigorous version of Entry 1.6.5. -/
theorem correctedIdentity (a q : ℂ) (hsafe : safeDomain a q) :
    correctedStatement a q := by
  rw [correctedStatement, literalStatement, rightSeries_eq_entry164]
  calc
    leftSeries a q = ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 :=
      leftSeries_eq_doubleSeries a q hsafe
    _ = qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          Entry_1_6_4.leftSeries a q :=
      doubleSeries_eq_product_mul_entry164 a q hsafe
    _ = qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
          Entry_1_6_4.rightSeries a q := by
      rw [Entry_1_6_4.relationToSource a q hsafe]

/-- Explicit regularity can be carried alongside the safe-domain theorem. -/
theorem regularLocusIdentity (a q : ℂ) (hsafe : safeDomain a q)
    (_hden : DenominatorAdmissible a q) : literalStatement a q :=
  correctedIdentity a q hsafe

/-- The formal proof is the source's first proof before its invalid literal
extension to arbitrary singular parameters. -/
theorem relationToSource (a q : ℂ) (hsafe : safeDomain a q) :
    leftSeries a q =
      qPochhammerInfinity (-a * q ^ 2) (q ^ 2) *
        Entry_1_6_4.rightSeries a q := by
  simpa [correctedStatement, literalStatement, rightSeries_eq_entry164] using
    correctedIdentity a q hsafe

end RNotes.PartII.Chapter01.Entry_1_6_5


