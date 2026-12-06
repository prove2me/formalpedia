-- Prove2me | Definitions.hex_08.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_6_7
-- name    : RNotes_PartII_Chapter01_Entry_1_6_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:13:16.06161+00:00
-- url     : https://prove2.me/theorems/08447f31-38d0-5ab3-a75e-fdfb51721742
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_6_7
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_6_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_6_7 of the rnote repository at 163a232e.

import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.6.7

Entry 1.6.7, printed page 27 and notebook page 40, states for `|a|<1`

    (a;q)infinity * sum n>=0 a^n / ((q;q)_n (b*q;q)_n)
      = sum n>=0 a^n*b^n*q^(n^2) / ((q;q)_n (b*q;q)_n).

The printed formula leaves `b` unrestricted, so its common finite
denominator may vanish.  We first multiply both sides by `(b*q;q)infinity`
and prove the resulting denominator-free continuation for every `b`.

The proof is elementary.  A common absolutely summable double series has
Euler rows and q-binomial columns.  Row evaluation gives the shifted product
that remains after cancellation of `(b*q;q)_n`; column evaluation turns the
outside `(a;q)infinity` into the finite prefix `(a;q)_m`.  The resulting
series is exactly the homogeneous finite-q-binomial continuation already
proved for Entry 1.6.1.
-/

namespace RNotes.PartII.Chapter01.Entry_1_6_7

open RNotes
open scoped Topology

/-! ## Source statement and denominator-free continuation -/

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def sourceDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a‖ < 1

/-- Regularity of the finite denominator family omitted from the printed
parameter conditions. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (b * q) q n ≠ 0

noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * b ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

noncomputable def literalStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity a q * literalLeftSeries a b q =
    literalRightSeries a b q

/-- Cancelling the common finite denominator against `(b*q;q)infinity`
leaves this shifted-product term on the left. -/
noncomputable def continuedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((b * q) * q ^ n) q *
    (a ^ n / RNotes.Upstream.finiteQPoch q q n)

noncomputable def continuedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedLeftTerm a b q n

/-- The analogous shifted-product continuation of the printed right term. -/
noncomputable def continuedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity ((b * q) * q ^ n) q *
    (a ^ n * b ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch q q n)

noncomputable def continuedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, continuedRightTerm a b q n

/-- The denominator-free identity obtained by multiplying the source by
`(b*q;q)infinity`. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity a q * continuedLeftSeries a b q =
    continuedRightSeries a b q

/-- The printed `b`-domain contains a zero denominator already at `n=1`. -/
theorem printedDomain_not_denominatorAdmissible :
    ∃ a b q : ℂ, sourceDomain a q ∧
      ¬ DenominatorAdmissible b q := by
  refine ⟨0, 2, (1 / 2 : ℂ), ?_, ?_⟩
  · norm_num [sourceDomain, chapterDomain, Complex.norm_real]
  · intro h
    have hbad := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at hbad

/-! ## An Euler/q-binomial double series -/

/-- The common kernel.  The mixed power transfers either into the Euler
parameter (rows) or the q-binomial argument (columns). -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q a n *
    Entry_1_4_6.eulerParameterTerm q (-b) m * q ^ (n * m)

/-- The double series is absolutely summable: the `n`-majorant is the
q-binomial series at `a`, the `m`-majorant is an entire Euler series, and the
mixed q-power has norm at most one. -/
theorem doubleTerm_summable (a b q : ℂ) (hsource : sourceDomain a q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hbinomial := qBinomialSeries_summable 0 q a hsource.1 hsource.2
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q (-b) hsource.1
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm 0 q a p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q (-b) p.2‖) :=
    hbinomial.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  simp only [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (qBinomialTerm 0 q a n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q (-b) m))))

/-- Moving the mixed power into the Euler parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      qBinomialTerm 0 q a n *
        Entry_1_4_6.eulerParameterTerm q (-b * q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product theorem evaluates a row as the shifted product in the
continued left term. -/
theorem row_eq_continuedLeftTerm (a b q : ℂ) (n : ℕ)
    (hsource : sourceDomain a q) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      continuedLeftTerm a b q n := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ, qBinomialTerm 0 q a n *
          Entry_1_4_6.eulerParameterTerm q (-b * q ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = qBinomialTerm 0 q a n *
          Entry_1_4_6.eulerParameterSeries q (-b * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q a n *
          qPochhammerInfinity (-(-b * q ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (-b * q ^ n) hsource.1]
    _ = continuedLeftTerm a b q n := by
      unfold qBinomialTerm qBinomialCoefficient continuedLeftTerm
      rw [Entry_1_3_2.finiteQPoch_zero_parameter]
      rw [show -(-b * q ^ n) * q = (b * q) * q ^ n by ring]
      ring

/-- Moving the mixed power into the q-binomial argument identifies a
column. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialTerm 0 q (a * q ^ m) n := by
  have hpower : (a * q ^ m) ^ n = a ^ n * q ^ (n * m) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm m n]
  unfold doubleTerm qBinomialTerm qBinomialCoefficient
  rw [hpower]
  ring

theorem column_eq (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialSeries 0 q (a * q ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b q n m) =
        ∑' n : ℕ, Entry_1_4_6.eulerParameterTerm q (-b) m *
          qBinomialTerm 0 q (a * q ^ m) n :=
      tsum_congr fun n => doubleTerm_eq_columnTerm a b q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-b) m *
          qBinomialSeries 0 q (a * q ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/-! ## Column cancellation and reuse of Entry 1.6.1 -/

/-- Factoring `b` from every homogeneous factor specializes Entry 1.6.1's
affine product to `b^m (a;q)_m`, including `b=0`. -/
theorem affinePochhammer_specialization (a b q : ℂ) (m : ℕ) :
    Entry_1_6_1.affinePochhammer b (a * b) q m =
      b ^ m * RNotes.Upstream.finiteQPoch a q m := by
  induction m with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ m ih =>
      rw [Entry_1_6_1.affinePochhammer_succ,
        RNotes.Upstream.finiteQPoch_succ, ih, pow_succ]
      ring

/-- Multiplication by `(a;q)infinity` cancels a q-binomial column and leaves
the finite prefix that appears in Entry 1.6.1's corrected right series. -/
theorem product_mul_column (a b q : ℂ) (m : ℕ)
    (hsource : sourceDomain a q) :
    qPochhammerInfinity a q * (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_6_1.correctedRightTerm b (a * b) q m := by
  have harg : ‖a * q ^ m‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hpow : ‖q‖ ^ m ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hsource.1.le
    calc
      ‖a‖ * ‖q‖ ^ m ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg a)
      _ = ‖a‖ := by ring
      _ < 1 := hsource.2
  have hseries := qBinomialTheorem_crossMultiplied
    0 q (a * q ^ m) hsource.1 harg
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  simp only [zero_mul] at hseries
  rw [hzero] at hseries
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    a q hsource.1 m
  rw [column_eq, hsplit]
  calc
    RNotes.Upstream.finiteQPoch a q m *
          qPochhammerInfinity (a * q ^ m) q *
        (Entry_1_4_6.eulerParameterTerm q (-b) m *
          qBinomialSeries 0 q (a * q ^ m)) =
        RNotes.Upstream.finiteQPoch a q m *
          Entry_1_4_6.eulerParameterTerm q (-b) m *
            (qPochhammerInfinity (a * q ^ m) q *
              qBinomialSeries 0 q (a * q ^ m)) := by ring
    _ = RNotes.Upstream.finiteQPoch a q m *
          Entry_1_4_6.eulerParameterTerm q (-b) m := by
      rw [hseries]
      ring
    _ = Entry_1_6_1.correctedRightTerm b (a * b) q m := by
      unfold Entry_1_4_6.eulerParameterTerm
        Entry_1_6_1.correctedRightTerm
      rw [affinePochhammer_specialization]
      rw [show (-b) ^ m = (-1 : ℂ) ^ m * b ^ m by rw [neg_pow]]
      ring

/-- Row evaluation identifies the continued left series with the common
double series. -/
theorem continuedLeftSeries_eq_doubleSeries (a b q : ℂ)
    (hsource : sourceDomain a q) :
    continuedLeftSeries a b q =
      ∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2 := by
  have hdouble := doubleTerm_summable a b q hsource
  have hiter : HasSum
      (fun n : ℕ => ∑' m : ℕ, doubleTerm a b q n m)
      (∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2) :=
    hdouble.hasSum.prod_fiberwise fun n =>
      (hdouble.prod_factor n).hasSum
  rw [continuedLeftSeries]
  calc
    (∑' n : ℕ, continuedLeftTerm a b q n) =
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b q n m := by
      exact tsum_congr fun n => (row_eq_continuedLeftTerm a b q n hsource).symm
    _ = ∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2 :=
      hiter.tsum_eq

/-- Summing the evaluated columns converts the product-weighted continued
left side into Entry 1.6.1's homogeneous right continuation. -/
theorem product_mul_continuedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain a q) :
    qPochhammerInfinity a q * continuedLeftSeries a b q =
      Entry_1_6_1.correctedRightSeries b (a * b) q := by
  have hdouble := doubleTerm_summable a b q hsource
  rw [continuedLeftSeries_eq_doubleSeries a b q hsource,
    Entry_1_6_1.correctedRightSeries]
  calc
    qPochhammerInfinity a q *
          (∑' p : ℕ × ℕ, doubleTerm a b q p.1 p.2) =
        qPochhammerInfinity a q *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b q n m) := by
      congr 1
      rw [hdouble.tsum_comm]
      exact (hdouble.hasSum.prod_fiberwise fun n =>
        (hdouble.prod_factor n).hasSum).tsum_eq.symm
    _ = ∑' m : ℕ, qPochhammerInfinity a q *
          (∑' n : ℕ, doubleTerm a b q n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
          Entry_1_6_1.correctedRightTerm b (a * b) q m := by
      exact tsum_congr fun m => product_mul_column a b q m hsource

/-- The continued right side is literally Entry 1.6.1's extended left side
after setting its two parameters to `b` and `a*b`. -/
theorem continuedRightSeries_eq_entry161 (a b q : ℂ) :
    continuedRightSeries a b q =
      Entry_1_6_1.extendedLeftSeries b (a * b) q := by
  rw [continuedRightSeries, Entry_1_6_1.extendedLeftSeries]
  apply tsum_congr
  intro n
  unfold continuedRightTerm Entry_1_6_1.extendedLeftTerm
  rw [mul_pow]

/-! ## Corrected theorem and exact source bridge -/

/-- The denominator-free continuation holds for every complex `b`. -/
theorem correctedIdentity (a b q : ℂ) (hsource : sourceDomain a q) :
    correctedStatement a b q := by
  have h161 := Entry_1_6_1.correctedIdentity b (a * b) q hsource.1
  rw [Entry_1_6_1.correctedStatement] at h161
  rw [correctedStatement, continuedRightSeries_eq_entry161]
  exact (product_mul_continuedLeftSeries a b q hsource).trans h161.symm

/-- On the regular locus, the common infinite product cancels the finite
denominators in the printed left series. -/
theorem product_mul_literalLeftSeries (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q * literalLeftSeries a b q =
      continuedLeftSeries a b q := by
  rw [literalLeftSeries, continuedLeftSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (b * q) q hq n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hbden := hden n
  rw [hsplit]
  unfold literalLeftTerm continuedLeftTerm
  field_simp [hqden, hbden]

/-- The same cancellation converts the printed right series to its
continued form. -/
theorem product_mul_literalRightSeries (a b q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q * literalRightSeries a b q =
      continuedRightSeries a b q := by
  rw [literalRightSeries, continuedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (b * q) q hq n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hbden := hden n
  rw [hsplit]
  unfold literalRightTerm continuedRightTerm
  field_simp [hqden, hbden]

/-- Wherever the source quotients are regular, cancellation recovers Entry
1.6.7 exactly as printed. -/
theorem regularLocusIdentity (a b q : ℂ) (hsource : sourceDomain a q)
    (hden : DenominatorAdmissible b q) : literalStatement a b q := by
  have hcorrected := correctedIdentity a b q hsource
  rw [correctedStatement] at hcorrected
  have hleft := product_mul_literalLeftSeries a b q hsource.1 hden
  have hright := product_mul_literalRightSeries a b q hsource.1 hden
  have hproduct := qPochhammerInfinity_ne_zero_of_finiteQPoch
    (b * q) q hsource.1 hden
  rw [literalStatement]
  apply mul_left_cancel₀ hproduct
  calc
    qPochhammerInfinity (b * q) q *
          (qPochhammerInfinity a q * literalLeftSeries a b q) =
        qPochhammerInfinity a q *
          (qPochhammerInfinity (b * q) q * literalLeftSeries a b q) := by
      ring
    _ = qPochhammerInfinity a q * continuedLeftSeries a b q := by
      rw [hleft]
    _ = continuedRightSeries a b q := hcorrected
    _ = qPochhammerInfinity (b * q) q *
          literalRightSeries a b q := hright.symm

/-- These two finite-prefix cancellations state the precise relationship
between the printed quotients and the denominator-free theorem. -/
theorem relationToSource (a b q : ℂ) (hq : chapterDomain q)
    (hden : DenominatorAdmissible b q) :
    qPochhammerInfinity (b * q) q * literalLeftSeries a b q =
        continuedLeftSeries a b q ∧
      qPochhammerInfinity (b * q) q * literalRightSeries a b q =
        continuedRightSeries a b q :=
  ⟨product_mul_literalLeftSeries a b q hq hden,
    product_mul_literalRightSeries a b q hq hden⟩

end RNotes.PartII.Chapter01.Entry_1_6_7


