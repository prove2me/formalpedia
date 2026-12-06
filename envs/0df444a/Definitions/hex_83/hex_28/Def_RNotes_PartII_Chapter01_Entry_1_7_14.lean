-- Prove2me | Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
-- name    : RNotes_PartII_Chapter01_Entry_1_7_14
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:35:04.388916+00:00
-- url     : https://prove2.me/theorems/832888de-6c8d-5b74-89d4-19476fcccb29
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_14
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_14` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_14 of the rnote repository at 10f18208.

import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.14

Entry 1.7.14, notebook page 34 and printed page 38, states

    sum n>=0 (-1;q)_n q^(n(n+1)/2) / (q;q)_n
      = phi(-q^2) / phi(-q).

The source first derives Lebesgue's parameter identity from Heine's
transformation by setting `a=-q/t`, `c=-b*t`, and letting `t` tend to zero.
It then specializes `b=-1` and simplifies the resulting products with
Euler's identity.

The formal proof uses a different elementary route already present in the
repository.  Entry 1.6.1 was proved by an absolutely summable double series
and the finite q-binomial theorem.  Its direct specialization at `a=-1` and
`b=1` has the present left side as its polynomially continued right series.
The corresponding left series collapses, by sign pairing, to Euler's entire
series with base `q^2`, hence to `(-q;q^2)_infinity`.  One final Euler sign
pairing gives the same product quotient as Entry 1.7.13.  Thus no new
parameter-limit argument is required.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_14

open RNotes

/-- The standing chapter hypothesis `|q|<1`, which guarantees convergence
and nonvanishing of every finite and infinite Euler product used below. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th summand printed in Entry 1.7.14.  Its finite numerator starts
with the factor two and is the `b=-1` specialization of Lebesgue's identity. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-1) q n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The analytic left side of the source identity.  Absolute summability is
inherited below from the elementary Entry 1.6.1 specialization. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- Entry 1.7.14 in the repository's notation `phiNeg q = phi(-q)`. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = Entry_1_4_9.phiNeg (q ^ 2) / Entry_1_4_9.phiNeg q

/-! ## Specializing the elementary Entry 1.6.1 transformation -/

/-- At `a=-1`, `b=1`, the homogeneous product from Entry 1.6.1 is
`(-1)^n(-1;q)_n`.  The extra sign is precisely cancelled by the Euler sign
already present in that entry's corrected right summand. -/
theorem affinePochhammer_neg_one_one (q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (-1) 1 q n =
      (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-1) q n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ,
        RNotes.Upstream.finiteQPoch_succ, ih, pow_succ]
      ring

/-- The corrected right term of Entry 1.6.1 specializes termwise to the
source summand.  This is the bridge that replaces the source's limiting
Heine transformation by an existing finite-q-binomial theorem. -/
theorem correctedRightTerm_eq_leftTerm (q : ℂ) (n : ℕ) :
    Entry_1_6_1.correctedRightTerm (-1) 1 q n = leftTerm q n := by
  unfold Entry_1_6_1.correctedRightTerm leftTerm
  rw [affinePochhammer_neg_one_one]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℂ) ^ n *
          ((-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-1) q n) *
          q ^ RNotesQseries.triangular n /
            RNotes.Upstream.finiteQPoch q q n =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          (RNotes.Upstream.finiteQPoch (-1) q n *
            q ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch q q n) := by ring
    _ = RNotes.Upstream.finiteQPoch (-1) q n *
          q ^ RNotesQseries.triangular n /
            RNotes.Upstream.finiteQPoch q q n := by rw [hsign, one_mul]

/-- Consequently the whole polynomially continued right series of Entry
1.6.1 is exactly the left series printed in Entry 1.7.14. -/
theorem correctedRightSeries_eq_leftSeries (q : ℂ) :
    Entry_1_6_1.correctedRightSeries (-1) 1 q = leftSeries q := by
  rw [Entry_1_6_1.correctedRightSeries, leftSeries]
  exact tsum_congr fun n => correctedRightTerm_eq_leftTerm q n

/-! ## The square Euler series on the other side -/

/-- After pairing `(q;q)_n` with `(-q;q)_n`, the left series of Entry 1.6.1
reduces to this base-`q^2` square series. -/
noncomputable def squareTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The square series whose Euler-product value supplies
`(-q;q^2)_infinity`. -/
noncomputable def squareSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, squareTerm q n

/-- The literal left term of Entry 1.6.1 at `a=-1`, `b=1` is `squareTerm`.
The proof uses the finite sign pairing
`(q;q)_n(-q;q)_n=(q^2;q^2)_n`, with all factors proved nonzero. -/
theorem literalLeftTerm_eq_squareTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    Entry_1_6_1.literalLeftTerm (-1) 1 q n = squareTerm q n := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hnegden :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq n
  have heven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hpair := Entry_1_4_9.rightFiniteDenominator q n
  unfold Entry_1_6_1.literalLeftTerm squareTerm
  simp only [one_pow, one_mul, neg_mul, one_mul]
  field_simp [hqden, hnegden, heven]
  rw [hpair]
  ring

/-- The specialized literal series of Entry 1.6.1 is the square series. -/
theorem literalLeftSeries_eq_squareSeries
    (q : ℂ) (hq : chapterDomain q) :
    Entry_1_6_1.literalLeftSeries (-1) 1 q = squareSeries q := by
  rw [Entry_1_6_1.literalLeftSeries, squareSeries]
  exact tsum_congr fun n => literalLeftTerm_eq_squareTerm q n hq

/-- For `q != 0`, the square term is Euler's base-`q^2` parameter term at
`a=q^{-1}`.  The exponent calculation
`q^{-n}q^{n(n+1)}=q^{n^2}` makes the square transparent. -/
theorem eulerParameterTerm_eq_squareTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    Entry_1_4_6.eulerParameterTerm (q ^ 2) q⁻¹ n = squareTerm q n := by
  have hpower :
      (q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (n ^ 2) := by
    rw [inv_pow, ← pow_mul,
      RNotesQseries.two_mul_triangular]
    calc
      (q ^ n)⁻¹ * q ^ (n * (n + 1)) =
          (q ^ n)⁻¹ * (q ^ n * q ^ (n ^ 2)) := by
        congr 1
        rw [← pow_add]
        congr 1
        ring
      _ = q ^ (n ^ 2) := by
        field_simp [pow_ne_zero n hq0]
  unfold Entry_1_4_6.eulerParameterTerm squareTerm
  rw [hpower]

/-- The square series has Euler product `(-q;q^2)_infinity` on the full
chapter disk.  The inverse-parameter proof handles `q != 0`, while the zero
base is evaluated as a one-term series. -/
theorem squareSeries_eq_product (q : ℂ) (hq : chapterDomain q) :
    squareSeries q = qPochhammerInfinity (-q) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    rw [squareSeries, tsum_eq_single 0]
    · simp [squareTerm, qPochhammerInfinity, qPochhammerFactor]
    · intro n hn
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      unfold squareTerm
      have hexponent : 0 < (n + 1) ^ 2 := by positivity
      rw [zero_pow hexponent.ne']
      ring
  · have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
    have heuler := Entry_1_4_6.eulerParameterSeries_eq_product
      (q ^ 2) q⁻¹ hq2
    have hseries :
        Entry_1_4_6.eulerParameterSeries (q ^ 2) q⁻¹ =
          squareSeries q := by
      rw [Entry_1_4_6.eulerParameterSeries, squareSeries]
      exact tsum_congr fun n => eulerParameterTerm_eq_squareTerm q hq0 n
    rw [hseries] at heuler
    convert heuler using 1 <;> (try rfl)
    field_simp [hq0]

/-- Every finite `(-q;q)_n` denominator needed for the literal left side of
Entry 1.6.1 is nonzero on the chapter disk. -/
theorem negDenominatorAdmissible
    (q : ℂ) (hq : chapterDomain q) :
    Entry_1_6_1.DenominatorAdmissible (-1) q := by
  intro n
  simpa using
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq n

/-! ## Product evaluation and theta quotient -/

/-- Specializing the elementary corrected theorem for Entry 1.6.1 evaluates
the source series as
`(-q;q)_infinity*(-q;q^2)_infinity`.  This is Lebesgue's product at `b=-1`,
obtained here without the source's new parameter limit. -/
theorem sourceSeries_eq_product (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-q) (q ^ 2) := by
  have hcorrected := Entry_1_6_1.correctedIdentity (-1) 1 q hq
  rw [Entry_1_6_1.correctedStatement] at hcorrected
  have hliteral := Entry_1_6_1.product_mul_literalLeftSeries
    (-1) 1 q hq (negDenominatorAdmissible q hq)
  have hliteral' :
      qPochhammerInfinity (-q) q *
          Entry_1_6_1.literalLeftSeries (-1) 1 q =
        Entry_1_6_1.extendedLeftSeries (-1) 1 q := by
    simpa using hliteral
  calc
    leftSeries q = Entry_1_6_1.correctedRightSeries (-1) 1 q :=
      (correctedRightSeries_eq_leftSeries q).symm
    _ = Entry_1_6_1.extendedLeftSeries (-1) 1 q := hcorrected.symm
    _ = qPochhammerInfinity (-q) q *
          Entry_1_6_1.literalLeftSeries (-1) 1 q := hliteral'.symm
    _ = qPochhammerInfinity (-q) q * squareSeries q := by
      rw [literalLeftSeries_eq_squareSeries q hq]
    _ = qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q) (q ^ 2) := by
      rw [squareSeries_eq_product q hq]

/-- Euler sign pairing implies
`(q;q^2)_infinity*(-q;q)_infinity=1`.  This normalization converts
Lebesgue's product to the odd-product quotient already used in Entry 1.7.13. -/
theorem oddProduct_mul_negProduct (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) *
        qPochhammerInfinity (-q) q = 1 := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_even_odd q q hq
  have hsplit' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hsplit
  have hsign := qPochhammerInfinity_mul_neg q q hq
  have hsign' :
      qPochhammerInfinity q q * qPochhammerInfinity (-q) q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    exact hsign
  have heven0 := eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  apply mul_right_cancel₀ heven0
  calc
    (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) =
      (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        qPochhammerInfinity (-q) q := by ring
    _ = qPochhammerInfinity q q * qPochhammerInfinity (-q) q := by
      rw [← hsplit']
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := hsign'
    _ = 1 * qPochhammerInfinity (q ^ 2) (q ^ 2) := by ring

/-- Lebesgue's product is exactly the odd-product quotient from Entry
1.7.13.  The proved normalization performs the only cancellation. -/
theorem product_eq_oddProductRatio (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q *
        qPochhammerInfinity (-q) (q ^ 2) =
      qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hodd0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hq2
  apply (eq_div_iff hodd0).2
  rw [show qPochhammerInfinity (-q) q *
      qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity q (q ^ 2) =
      qPochhammerInfinity (-q) (q ^ 2) *
        (qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) q) by ring,
    oddProduct_mul_negProduct q hq, mul_one]

/-- A source-fidelity certificate for Entry 1.7.14.  The first conjunct is
the `b=-1` Lebesgue product derived from the elementary Entry 1.6.1 theorem;
the second is the same product-to-theta simplification printed by the book.
The formal route differs only in replacing the source's limiting Heine step. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
        qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q) (q ^ 2) ∧
      qPochhammerInfinity (-q) q *
          qPochhammerInfinity (-q) (q ^ 2) =
        Entry_1_4_9.phiNeg (q ^ 2) / Entry_1_4_9.phiNeg q := by
  exact ⟨sourceSeries_eq_product q hq,
    (product_eq_oddProductRatio q hq).trans
      (Entry_1_7_13.productRatio_eq_phiRatio q hq)⟩

/-- Entry 1.7.14 on the full chapter domain.  Absolute convergence and all
finite cancellations come from Entry 1.6.1; the denominator `phi(-q)` is
nonzero by `Entry_1_7_13.phiNeg_ne_zero`. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [statement, sourceSeries_eq_product q hq,
    product_eq_oddProductRatio q hq,
    Entry_1_7_13.productRatio_eq_phiRatio q hq]

end RNotes.PartII.Chapter01.Entry_1_7_14


