-- Prove2me | Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
-- name    : RNotes_PartII_Chapter01_Entry_1_5_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:59:39.266453+00:00
-- url     : https://prove2.me/theorems/1285b76e-b406-5b68-a2c7-a7276dead58f
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_5_3
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_5_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_5_3 of the rnote repository at 163a232e.

import Definitions.hex_11.hex_eb.Def_RNotes_PartII_Chapter01_Entry_1_5_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.3

Andrews--Berndt, Part II, Entry 1.5.3, printed page 23 (one-based chapter
PDF page 19), states

    (q;q²)∞ ∑ n≥0 q^(2n²+n)/(q²;q²)_n
      = ∑ n≥0 (-1)^n q^(n(n+1)/2)/(q²;q²)_n.

The source obtains this identity from Entry 1.5.2 by replacing its base with
`sqrt(q)`, setting its parameter to `-sqrt(q)`, and simplifying with Euler's
identity.  We make every part of that simplification explicit.  The finite
sign-pair identity

    (q²;q²)_n = (q;q)_n (-q;q)_n

converts the specialized continued summand, while the infinite counterpart

    (-q;q)∞ (q;q²)∞ = 1

removes the remaining product.  Existence of a complex square root then
turns the doubled-base specialization into the source's statement.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_3

open RNotes
open scoped BigOperators

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand in Entry 1.5.3. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n ^ 2 + n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The left series in the entry. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The alternating summand on the right. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The alternating right series. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 1.5.3 exactly as printed. -/
noncomputable def statement (q : ℂ) : Prop :=
  qPochhammerInfinity q (q ^ 2) * leftSeries q = rightSeries q

/-! ## Elementary product identities -/

/-- Pairing the factors `1-q^(j+1)` and `1+q^(j+1)` gives the base-`q²`
Euler product. -/
theorem finiteSignPair_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n :=
  Entry_1_5_1.finiteEulerSquare_split q n

/-- The infinite sign-pair product and the even--odd splitting show that
`(q;q²)∞` is the reciprocal of `(-q;q)∞`. -/
theorem reciprocalProduct (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q *
        qPochhammerInfinity q (q ^ 2) = 1 := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hmul := qPochhammerInfinity_mul_neg q q hq
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hnonzero :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  apply mul_right_cancel₀ hnonzero
  calc
    (qPochhammerInfinity (-q) q *
          qPochhammerInfinity q (q ^ 2)) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) =
      (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        qPochhammerInfinity (-q) q := by ring
    _ = qPochhammerInfinity q q *
          qPochhammerInfinity (-q) q := by rw [← hsplit']
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      simpa [pow_two] using hmul
    _ = 1 * qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring

/-! ## The specialized continued expression -/

/-- The continued summand obtained from Entry 1.5.2 after the formal
substitution `a*r=-q` and `r²=q`. -/
noncomputable def transformedRightTerm (q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-q * q ^ n) q *
    ((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n) /
      RNotes.Upstream.finiteQPoch q q n

/-- The corresponding transformed series. -/
noncomputable def transformedRightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, transformedRightTerm q n

/-- Finite-prefix factorization converts one transformed continued summand
into the global product times the source's right summand. -/
theorem transformedRightTerm_eq_product_rightTerm (q : ℂ) (n : ℕ)
    (hq : chapterDomain q) :
    transformedRightTerm q n =
      qPochhammerInfinity (-q) q * rightTerm q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hq2den := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hsplitFinite := finiteSignPair_split q n
  have hnegden : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    rw [hsplitFinite, hz, mul_zero] at hq2den
    exact hq2den rfl
  have hsplitInfinity :=
    qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
  rw [hsplitInfinity]
  unfold transformedRightTerm rightTerm
  rw [finiteSignPair_split]
  field_simp [hqden, hnegden]

/-- The whole transformed series is the source's right series multiplied by
`(-q;q)∞`. -/
theorem transformedRightSeries_eq_product_rightSeries
    (q : ℂ) (hq : chapterDomain q) :
    transformedRightSeries q =
      qPochhammerInfinity (-q) q * rightSeries q := by
  rw [transformedRightSeries, rightSeries, ← tsum_mul_left]
  exact tsum_congr fun n =>
    transformedRightTerm_eq_product_rightTerm q n hq

/-! ## Square-root specialization of Entry 1.5.2 -/

/-- The specialized monomial on the left of Entry 1.5.2 depends only on
`q=r²`. -/
theorem specializedLeftTerm (r q : ℂ) (n : ℕ) (hr : r ^ 2 = q) :
    Entry_1_5_2.leftTerm (-r) r n = leftTerm q n := by
  have heven : (-r) ^ (2 * n) = r ^ (2 * n) := by
    rw [(by simp : Even (2 * n)).neg_pow]
  have hnum :
      r ^ (2 * n) * r ^ (4 * n ^ 2) =
        (r ^ 2) ^ (2 * n ^ 2 + n) := by
    rw [← pow_add, ← pow_mul]
    congr 1
    ring
  have hbase : r ^ 4 = q ^ 2 := by
    rw [← hr]
    ring
  unfold Entry_1_5_2.leftTerm leftTerm
  rw [heven, hnum, hr, hbase]

/-- Hence the two specialized left series agree term by term. -/
theorem specializedLeftSeries (r q : ℂ) (hr : r ^ 2 = q) :
    Entry_1_5_2.leftSeries (-r) r = leftSeries q := by
  rw [Entry_1_5_2.leftSeries, leftSeries]
  exact tsum_congr fun n => specializedLeftTerm r q n hr

/-- The specialized numerator on the continued side is the alternating
triangular monomial in the source. -/
theorem specializedRightMonomial (r q : ℂ) (n : ℕ) (hr : r ^ 2 = q) :
    (-r) ^ n * r ^ (n ^ 2) =
      (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n := by
  have htri :
      2 * RNotesQseries.triangular n = n ^ 2 + n := by
    rw [RNotesQseries.two_mul_triangular]
    ring
  rw [show -r = (-1 : ℂ) * r by ring, mul_pow]
  calc
    ((-1 : ℂ) ^ n * r ^ n) * r ^ (n ^ 2) =
        (-1 : ℂ) ^ n * r ^ (n + n ^ 2) := by
      rw [pow_add]
      ring
    _ = (-1 : ℂ) ^ n *
          r ^ (2 * RNotesQseries.triangular n) := by
      rw [show n + n ^ 2 =
        2 * RNotesQseries.triangular n by omega]
    _ = (-1 : ℂ) ^ n *
          (r ^ 2) ^ RNotesQseries.triangular n := by
      rw [pow_mul]
    _ = (-1 : ℂ) ^ n *
          q ^ RNotesQseries.triangular n := by rw [hr]

/-- A specialized continued summand of Entry 1.5.2 is exactly the
transformed summand above. -/
theorem specializedExtendedRightTerm (r q : ℂ) (n : ℕ)
    (hr : r ^ 2 = q) :
    Entry_1_5_2.extendedRightTerm (-r) r n =
      transformedRightTerm q n := by
  have hmono := specializedRightMonomial r q n hr
  have hparam :
      -r * r * (r ^ 2) ^ n = -q * q ^ n := by
    calc
      -r * r * (r ^ 2) ^ n = -(r ^ 2) * (r ^ 2) ^ n := by ring
      _ = -q * q ^ n := by rw [hr]
  unfold Entry_1_5_2.extendedRightTerm transformedRightTerm
  rw [hparam, hr]
  calc
    qPochhammerInfinity (-q * q ^ n) q * (-r) ^ n * r ^ (n ^ 2) /
          RNotes.Upstream.finiteQPoch q q n =
        qPochhammerInfinity (-q * q ^ n) q *
            ((-r) ^ n * r ^ (n ^ 2)) /
          RNotes.Upstream.finiteQPoch q q n := by ring
    _ = qPochhammerInfinity (-q * q ^ n) q *
            ((-1 : ℂ) ^ n *
              q ^ RNotesQseries.triangular n) /
          RNotes.Upstream.finiteQPoch q q n := by rw [hmono]

/-- Hence the specialized continued series is the transformed series. -/
theorem specializedExtendedRightSeries (r q : ℂ) (hr : r ^ 2 = q) :
    Entry_1_5_2.extendedRightSeries (-r) r =
      transformedRightSeries q := by
  rw [Entry_1_5_2.extendedRightSeries, transformedRightSeries]
  exact tsum_congr fun n => specializedExtendedRightTerm r q n hr

/-- A square root of a point in the open unit disk is again in the open unit
disk. -/
theorem squareRoot_chapterDomain (r q : ℂ)
    (hq : chapterDomain q) (hr : r ^ 2 = q) :
    Entry_1_5_2.chapterDomain r := by
  have hnorm : ‖r‖ ^ 2 = ‖q‖ := by
    rw [← norm_pow, hr]
  unfold Entry_1_5_2.chapterDomain chapterDomain at *
  nlinarith [norm_nonneg r]

/-! ## Source identity -/

/-- Entry 1.5.3.  The proof retains the source's square-root substitution but
replaces its phrase "using Euler's identity" by explicit finite and infinite
sign-pair product lemmas. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
  have hrDomain := squareRoot_chapterDomain r q hq hr
  have hentry := Entry_1_5_2.correctedIdentity (-r) r hrDomain
  rw [Entry_1_5_2.correctedStatement,
    specializedLeftSeries r q hr,
    specializedExtendedRightSeries r q hr,
    transformedRightSeries_eq_product_rightSeries q hq] at hentry
  rw [statement, hentry]
  calc
    qPochhammerInfinity q (q ^ 2) *
          (qPochhammerInfinity (-q) q * rightSeries q) =
        (qPochhammerInfinity (-q) q *
          qPochhammerInfinity q (q ^ 2)) * rightSeries q := by ring
    _ = rightSeries q := by rw [reciprocalProduct q hq, one_mul]

/-- The formal statement uses exactly the source's two series and product;
the helper constructions only expand the source's stated derivation. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * leftSeries q = rightSeries q :=
  identity q hq

end RNotes.PartII.Chapter01.Entry_1_5_3


