-- Prove2me | Definitions.hex_13.hex_62.Def_RNotes_PartII_Chapter05_Entry_5_4_3
-- name    : RNotes_PartII_Chapter05_Entry_5_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:20:36.067549+00:00
-- url     : https://prove2.me/theorems/13625112-da95-56ec-ab9b-13204b9d8b24
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_3
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_3 of the rnote repository at 10f18208.

import Definitions.hex_cf.hex_e8.Def_RNotes_PartII_Chapter05_Entry_5_4_1_Finite
import Definitions.hex_91.hex_a5.Def_RNotes_Foundation_FiniteBaileyTransform
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_a6.hex_a5.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Summability

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.4.3: finite semantics of a divergent identity

The source explicitly labels (5.4.6) formal and notes that its left side does
not converge.  Consequently this module does not assign that side an ordinary
`tsum`.  It first records a term-test certificate at `a=1,q=0`, then
specializes the finite Bailey transform at `rho₁=q,rho₂=-q`.

The finite theorem retains the exact boundary normalization.  Its beta-side
kernel has fixed-index limit one, while its alpha-side kernel has fixed-index
limit `1/2`.  Dominated convergence on the absolutely summable alpha row then
gives a rigorous Bailey-boundary value for the formal left side.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_3

open RNotes

noncomputable section

/-- The natural parameter disk for the printed formal identity. -/
def sourceDomain (a q : ℂ) : Prop :=
  a ≠ 0 ∧ ‖q‖ < 1

/-- One summand of the complete printed left side, including its parameter
prefactor. -/
noncomputable def printedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (1 + 1 / a) *
    (((-1 : ℂ) ^ n * Upstream.finiteQPoch (-a * q) q n *
        Upstream.finiteQPoch (-q / a) q n) /
      Upstream.finiteQPoch q (q ^ 2) (n + 1))

/-- The printed right-side coefficient before its global factor `1/2`. -/
noncomputable def printedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) *
    q ^ RNotesQseries.triangular n

private abbrev sourceAlpha (a q : ℂ) : ℕ → ℂ :=
  Entry_5_4_1.rawAlpha a⁻¹ q

private abbrev sourceBeta (a q : ℂ) : ℕ → ℂ :=
  Entry_5_4_1.rawBeta a⁻¹ q

/-! ## Ordinary convergence is unavailable -/

private theorem finiteQPoch_zero_zero (n : ℕ) :
    Upstream.finiteQPoch (0 : ℂ) 0 n = 1 := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih]
      simp

private theorem finiteEuler_zero (n : ℕ) :
    Upstream.finiteQPochhammer (0 : ℂ) n = 1 := by
  induction n with
  | zero => simp [Upstream.finiteQPochhammer]
  | succ n ih =>
      simp [Upstream.finiteQPochhammer, Nat.succ_eq_add_one, ih]

/-- At `a=1,q=0`, every printed finite product and denominator is one. -/
theorem printedLeft_denominator_one (n : ℕ) :
    Upstream.finiteQPoch (0 : ℂ) (0 ^ 2) (n + 1) = 1 := by
  simpa using finiteQPoch_zero_zero (n + 1)

/-- The printed left summand specializes to twice the Grandi sequence. -/
theorem printedLeftTerm_one_zero (n : ℕ) :
    printedLeftTerm 1 0 n = 2 * (-1 : ℂ) ^ n := by
  rw [printedLeftTerm, printedLeft_denominator_one]
  simp [finiteEuler_zero]
  norm_num

/-- The specialization used by the term test belongs to the source disk. -/
theorem sourceDomain_one_zero : sourceDomain 1 0 := by
  norm_num [sourceDomain]

/-- The printed left side has no ordinary `tsum` semantics already at the
source-admissible specialization `a=1,q=0`. -/
theorem printedLeftTerm_one_zero_not_summable :
    ¬ Summable (printedLeftTerm 1 0) := by
  intro hs
  have ht : Filter.Tendsto (fun n : ℕ => ‖printedLeftTerm 1 0 n‖)
      Filter.atTop (nhds 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ≤ ‖printedLeftTerm 1 0 n‖ :=
    Filter.Eventually.of_forall fun n => by
      rw [printedLeftTerm_one_zero, norm_mul, norm_pow]
      norm_num
  have htwo : Filter.Tendsto (fun _n : ℕ => (2 : ℝ))
      Filter.atTop (nhds 2) := tendsto_const_nhds
  have : (2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto htwo ht hbound
  norm_num at this

/-! ## The finite Bailey producer -/

/-- The odd finite producer is exactly a Bailey pair relative to `q` in
base `q`, through every requested cutoff. -/
theorem sourcePairUpTo (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    Upstream.Bailey.IsPairUpTo q q (sourceAlpha a q) (sourceBeta a q) N := by
  intro n _hn
  change Entry_5_4_1.rawBeta a⁻¹ q n =
    Upstream.Bailey.Beta q q (Entry_5_4_1.rawAlpha a⁻¹ q) n
  rw [Entry_5_4_1.rawBeta_eq_rawBaileySum_of_ne_zero
    a⁻¹ q (inv_ne_zero ha) hq hq0 n]
  rw [Upstream.Bailey.beta_eq_sum]
  simp only [Entry_5_4_1.rawBaileySum]
  apply Finset.sum_congr rfl
  intro k _hk
  change Entry_5_4_1.rawAlpha a⁻¹ q k /
      (RNotesQseries.qPoch q q (n - k) *
        RNotesQseries.qPoch (q ^ 2) q (n + k)) =
    Entry_5_4_1.rawAlpha a⁻¹ q k /
      (RNotesQseries.qPochhammer q (n - k) *
        RNotesQseries.qPoch (q * q) q (n + k))
  rw [show q * q = q ^ 2 by ring,
    RNotesQseries.qPoch_q_eq_qPochhammer]

private theorem one_sub_qpow_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : 0 < k) : 1 - q ^ k ≠ 0 := by
  rw [sub_ne_zero]
  intro heq
  have hp : ‖q‖ ^ k < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
  have hn : ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← heq, norm_one]
  exact (ne_of_lt hp) hn

private theorem one_add_qpow_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) : 1 + q ^ k ≠ 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · intro hzero
    have heq : q ^ k = -1 := by
      apply (eq_neg_iff_add_eq_zero).2
      simpa [add_comm] using hzero
    have hp : ‖q‖ ^ k < 1 :=
      pow_lt_one₀ (norm_nonneg q) hq hk
    have hn : ‖q‖ ^ k = 1 := by
      rw [← norm_pow, heq, norm_neg, norm_one]
    exact (ne_of_lt hp) hn

/-- Every denominator in the finite transform is regular at
`rho₁=q,rho₂=-q` on the punctured source disk. -/
theorem transformRegular_q_negq (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    Foundation.FiniteBaileyTransform.TransformRegular q q q (-q) N := by
  have hdiv1 : q * q / q = q := by field_simp
  have hdiv2 : q * q / (-q) = -q := by field_simp
  have hdiv12 : q * q / (q * -q) = -1 := by field_simp
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [Foundation.FiniteBaileyTransform.TransformRegular]
  refine ⟨hq0, neg_ne_zero.mpr hq0, hq0, hq0, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro n _hn
    rw [hdiv1]
    exact finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  · intro n _hn
    rw [hdiv2]
    exact finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n
  · intro j _hj
    rw [show q * q ^ j = q ^ (j + 1) by rw [pow_succ]; ring]
    exact one_sub_qpow_ne_zero q hq (j + 1) (by omega)
  · intro j _hj
    rw [show -q * q ^ j = -(q ^ (j + 1)) by rw [pow_succ]; ring,
      sub_neg_eq_add]
    exact one_add_qpow_ne_zero q hq (j + 1)
  · intro m hm _hmN
    exact one_sub_qpow_ne_zero q hq m hm
  · intro m _hm
    rw [show q * q * q ^ m = q ^ (m + 2) by rw [pow_add]; ring]
    exact one_sub_qpow_ne_zero q hq (m + 2) (by omega)
  · intro m _hm
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero q hq m
  · intro m _hm
    rw [show q * q = q ^ 2 by ring]
    exact finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq m
  · intro m _hm
    rw [hdiv12, neg_one_mul, sub_neg_eq_add]
    exact one_add_qpow_ne_zero q hq m
  · intro n _hn j _hj
    rw [hdiv1, hdiv2]
    refine mul_ne_zero
      (pow_ne_zero j (mul_ne_zero hq0 (neg_ne_zero.mpr hq0))) ?_
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact finiteQPoch_ne_zero_of_norm_lt_one q q hq hq j
    · exact finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq j
    · simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
        finiteEulerPochhammer_ne_zero q hq (n - j)
    · rw [show q * q = q ^ 2 by ring]
      exact finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq (n + j)

/-- The transformed alpha row is exactly the signed raw row, before the
later boundary normalization by `1/2`. -/
theorem transformAlpha_specialized (a q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    Upstream.Bailey.TransformAlpha q q q (-q) (sourceAlpha a q) n =
      (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n := by
  have hqP : Upstream.finiteQPoch q q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n
  have hnP : Upstream.finiteQPoch (-q) q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq n
  have hdiv1 : q * q / q = q := by field_simp
  have hdiv2 : q * q / (-q) = -q := by field_simp
  have hdiv12 : q * q / (q * -q) = -1 := by field_simp
  change
    Upstream.finiteQPoch q q n * Upstream.finiteQPoch (-q) q n *
          (q * q / (q * -q)) ^ n /
        (Upstream.finiteQPoch (q * q / q) q n *
          Upstream.finiteQPoch (q * q / -q) q n) *
          Entry_5_4_1.rawAlpha a⁻¹ q n = _
  rw [hdiv1, hdiv2, hdiv12]
  field_simp [hqP, hnP]

/-- Unconditional finite transformed pair on the punctured source disk. -/
theorem finiteTransformPairUpTo_of_disk (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    Upstream.Bailey.IsPairUpTo q q
      (fun n => (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n)
      (Upstream.Bailey.TransformBeta q q q (-q) (sourceBeta a q)) N := by
  have hpair := Foundation.FiniteBaileyTransform.transformPairUpTo
    q q q (-q) (sourceAlpha a q) (sourceBeta a q) N
    (sourcePairUpTo a q ha hq hq0 N)
    (transformRegular_q_negq q hq hq0 N)
  have halpha :
      Upstream.Bailey.TransformAlpha q q q (-q) (sourceAlpha a q) =
        fun n => (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n := by
    funext n
    exact transformAlpha_specialized a q hq hq0 n
  simpa only [halpha] using hpair

/-- Exact finite identity at cutoff `N`. -/
theorem finiteTransformAtCutoff_of_disk (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    Upstream.Bailey.TransformBeta q q q (-q) (sourceBeta a q) N =
      Upstream.Bailey.Beta q q
        (fun n => (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n) N :=
  finiteTransformPairUpTo_of_disk a q ha hq hq0 N N le_rfl

/-! ## Boundary normalization -/

/-- Finite normalizer selected so the beta kernel tends pointwise to one and
the alpha kernel tends pointwise to `1/2`. -/
noncomputable def boundaryNormalizer (q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch q q N * Upstream.finiteQPoch q q N *
      Upstream.finiteQPoch (-q) q N /
    Upstream.finiteQPoch (-1) q N

noncomputable def normalizedFiniteLeft (a q : ℂ) (N : ℕ) : ℂ :=
  boundaryNormalizer q N / (1 - q) *
    Upstream.Bailey.TransformBeta q q q (-q) (sourceBeta a q) N

noncomputable def normalizedFiniteRight (a q : ℂ) (N : ℕ) : ℂ :=
  boundaryNormalizer q N / (1 - q) *
    Upstream.Bailey.Beta q q
      (fun n => (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n) N

/-- Exact finite identity with the source's boundary normalization displayed. -/
theorem normalizedFiniteIdentity (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ) :
    normalizedFiniteLeft a q N = normalizedFiniteRight a q N := by
  unfold normalizedFiniteLeft normalizedFiniteRight
  rw [finiteTransformAtCutoff_of_disk a q ha hq hq0 N]

/-! ## Source-facing expansion of the beta boundary -/

/-- The residual beta-side boundary weight at cutoff `N`.  For every fixed
`k`, this is the factor which must tend to one in the later analytic layer. -/
noncomputable def betaBoundaryKernel (q : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch q q N /
      Upstream.finiteQPoch q q (N - k) *
    Upstream.finiteQPoch (-1) q (N - k) /
      Upstream.finiteQPoch (-1) q N

/-- The residual alpha-side boundary weight at cutoff `N`.  Its fixed-index
limit is the source's global factor `1/2`. -/
noncomputable def alphaBoundaryKernel (q : ℂ) (N k : ℕ) : ℂ :=
  boundaryNormalizer q N / (1 - q) /
    (Upstream.finiteQPoch q q (N - k) *
      Upstream.finiteQPoch (q ^ 2) q (N + k))

private noncomputable def rawPrintedLeftTerm (x q : ℂ) (n : ℕ) : ℂ :=
  (1 + x) * (-1 : ℂ) ^ n *
    Upstream.finiteQPoch (-x * q) q n *
      Upstream.finiteQPoch (-q / x) q n /
        Upstream.finiteQPoch q (q ^ 2) (n + 1)

private theorem finiteQPoch_neg_one_ne_zero
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (-1) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro j
  rw [qPochhammerFactor]
  cases j with
  | zero => norm_num
  | succ j =>
      simp only [neg_mul, one_mul, sub_neg_eq_add]
      intro hzero
      have hpow : q ^ (j + 1) = -1 :=
        eq_neg_of_add_eq_zero_right hzero
      have hnorm := congrArg norm hpow
      rw [norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖q‖ ^ (j + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith

/-- Odd Euler products split into the odd and even residue classes. -/
theorem finiteEuler_odd_split (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n + 1) =
      Upstream.finiteQPoch q (q ^ 2) (n + 1) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  rw [Upstream.finiteQPoch_succ, finiteQPoch_even_odd,
    Upstream.finiteQPoch_succ]
  have hpow : q * q ^ (2 * n) = q * (q ^ 2) ^ n := by
    rw [← pow_mul]
  rw [hpow]
  ring_nf

private theorem weightedRawBeta_eq_rawPrintedLeftTerm
    (x q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) :
    Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (-q) q n * (-1 : ℂ) ^ n *
          Entry_5_4_1.rawBeta x q n /
        (1 - q) =
      rawPrintedLeftTerm x q n := by
  have hOne : (1 - q : ℂ) ≠ 0 := by
    intro hz
    have : q = 1 := by linear_combination -hz
    subst q
    norm_num at hq
  have hOdd : Upstream.finiteQPoch q (q ^ 2) (n + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) _
  have hEven : Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) _
  have hAll : Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq _
  have hsign := Chapter01.Entry_1_5_3.finiteSignPair_split q n
  have hoddSplit := finiteEuler_odd_split q n
  unfold Entry_5_4_1.rawBeta rawPrintedLeftTerm
  rw [← hsign]
  field_simp [hOne, hOdd, hEven, hAll]
  rw [hoddSplit]
  ring

private theorem rawPrintedLeftTerm_inv_eq_printedLeftTerm
    (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    rawPrintedLeftTerm a⁻¹ q n = printedLeftTerm a q n := by
  unfold rawPrintedLeftTerm printedLeftTerm
  have hdiv : -q / a⁻¹ = -a * q := by field_simp
  rw [hdiv]
  field_simp [ha]

private theorem normalizedTransformCoeff_eq_boundaryTerm
    (a q : ℂ) (N k : ℕ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    boundaryNormalizer q N *
          RNotesQseries.PartII.Ch09.baileyTransformCoeff
            q q q (-q) N k * Entry_5_4_1.rawBeta a⁻¹ q k /
        (1 - q) =
      betaBoundaryKernel q N k * printedLeftTerm a q k := by
  have hqN : Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N
  have hqTail : Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (N - k)
  have hnegN : Upstream.finiteQPoch (-q) q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa) hq N
  have hminusN : Upstream.finiteQPoch (-1) q N ≠ 0 :=
    finiteQPoch_neg_one_ne_zero q hq N
  have hdivPos : q * q / q = q := by field_simp
  have hdivNeg : q * q / (-q) = -q := by field_simp
  have hratio : q * q / (q * -q) = (-1 : ℂ) := by field_simp
  have hweighted := weightedRawBeta_eq_rawPrintedLeftTerm a⁻¹ q k hq
  rw [← rawPrintedLeftTerm_inv_eq_printedLeftTerm a q ha k,
    ← hweighted]
  unfold boundaryNormalizer betaBoundaryKernel
  unfold RNotesQseries.PartII.Ch09.baileyTransformCoeff
  rw [hdivPos, hdivNeg, hratio,
    ← RNotesQseries.qPoch_q_eq_qPochhammer]
  field_simp [hqN, hqTail, hnegN, hminusN]

/-- The normalized finite beta side is exactly the printed left coefficients
weighted by the explicit boundary kernel. -/
theorem normalizedFiniteLeft_eq_boundarySum
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    normalizedFiniteLeft a q N =
      ∑ k ∈ Finset.range (N + 1),
        betaBoundaryKernel q N k * printedLeftTerm a q k := by
  change boundaryNormalizer q N / (1 - q) *
      RNotesQseries.PartII.Ch09.BaileyTransformBeta
        q q q (-q) (Entry_5_4_1.rawBeta a⁻¹ q) N = _
  rw [RNotesQseries.PartII.Ch09.BaileyTransformBeta_eq_sum_coeff,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  simpa only [div_mul_eq_mul_div, mul_assoc] using
    normalizedTransformCoeff_eq_boundaryTerm a q N k ha hq hq0

private theorem signedRawAlpha_inv_eq_printedRightTerm
    (a q : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Entry_5_4_1.rawAlpha a⁻¹ q n =
      printedRightTerm a q n := by
  unfold Entry_5_4_1.rawAlpha printedRightTerm
  simp only [inv_inv]
  ring

/-- The normalized finite alpha side is the printed right row weighted by
the explicit alpha boundary kernel. -/
theorem normalizedFiniteRight_eq_boundarySum (a q : ℂ) (N : ℕ) :
    normalizedFiniteRight a q N =
      ∑ k ∈ Finset.range (N + 1),
        alphaBoundaryKernel q N k * printedRightTerm a q k := by
  unfold normalizedFiniteRight
  rw [Upstream.Bailey.beta_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [← signedRawAlpha_inv_eq_printedRightTerm]
  unfold alphaBoundaryKernel Upstream.Bailey.Term
    RNotesQseries.PartII.Ch09.BaileyTerm
  rw [← RNotesQseries.qPoch_q_eq_qPochhammer,
    show q * q = q ^ 2 by ring]
  ring_nf

/-- Source-facing finite form: the boundary-weighted printed left sum equals
the correspondingly normalized Bailey alpha row. -/
theorem finiteBoundaryIdentity
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
        betaBoundaryKernel q N k * printedLeftTerm a q k) =
      normalizedFiniteRight a q N := by
  rw [← normalizedFiniteLeft_eq_boundarySum a q N ha hq hq0]
  exact normalizedFiniteIdentity a q ha hq hq0 N

/-! ## Pointwise beta-kernel limit -/

/-- For each fixed printed coefficient, the residual beta-side boundary
weight tends to one.  This is the first analytic half of the source's formal
limiting step; it does not assert an interchange of limit and infinite sum. -/
theorem tendsto_betaBoundaryKernel (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => betaBoundaryKernel q N k)
      Filter.atTop (nhds 1) := by
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hminusInf : qPochhammerInfinity (-1) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-1) q hq
      (finiteQPoch_neg_one_ne_zero q hq)
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hqSub := hqN.comp (Filter.tendsto_sub_atTop_nat k)
  have hminusN := tendsto_finiteQPoch_atTop (-1) q hq
  have hminusSub := hminusN.comp (Filter.tendsto_sub_atTop_nat k)
  have hlimit := (hqN.div hqSub hqInf).mul
    (hminusSub.div hminusN hminusInf)
  have hone :
      qPochhammerInfinity q q / qPochhammerInfinity q q *
          (qPochhammerInfinity (-1) q /
            qPochhammerInfinity (-1) q) = (1 : ℂ) := by
    field_simp [hqInf, hminusInf]
  rw [← hone]
  apply hlimit.congr'
  filter_upwards with N
  simp only [betaBoundaryKernel, div_eq_mul_inv, Function.comp_apply,
    Pi.mul_apply, Pi.inv_apply]
  ring

/-- For each fixed transformed alpha coefficient, the boundary weight tends
to the factor `1/2` printed by the source. -/
theorem tendsto_alphaBoundaryKernel (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => alphaBoundaryKernel q N k)
      Filter.atTop (nhds ((1 : ℂ) / 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hOne : (1 - q : ℂ) ≠ 0 := by
    intro hz
    have : q = 1 := by linear_combination -hz
    subst q
    norm_num at hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hnegInf : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hminusInf : qPochhammerInfinity (-1) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-1) q hq
      (finiteQPoch_neg_one_ne_zero q hq)
  have hq2Inf : qPochhammerInfinity (q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hnegN := tendsto_finiteQPoch_atTop (-q) q hq
  have hminusN := tendsto_finiteQPoch_atTop (-1) q hq
  have hqSub := hqN.comp (Filter.tendsto_sub_atTop_nat k)
  have hq2Add := (tendsto_finiteQPoch_atTop (q ^ 2) q hq).comp
    (Filter.tendsto_add_atTop_nat k)
  have hnormalizer := ((hqN.mul hqN).mul hnegN).div hminusN hminusInf
  have hmain := (hnormalizer.div_const (1 - q)).div
    (hqSub.mul hq2Add) (mul_ne_zero hqInf hq2Inf)
  have hqSplit := qPochhammerInfinity_eq_finite_mul_shift q q hq 1
  have hminusSplit := qPochhammerInfinity_eq_finite_mul_shift (-1) q hq 1
  have hqRelation :
      qPochhammerInfinity q q =
        (1 - q) * qPochhammerInfinity (q ^ 2) q := by
    simpa [Upstream.finiteQPoch, pow_two] using hqSplit
  have hminusRelation :
      qPochhammerInfinity (-1) q =
        2 * qPochhammerInfinity (-q) q := by
    norm_num [Upstream.finiteQPoch] at hminusSplit ⊢
    exact hminusSplit
  have hlimit :
      ((qPochhammerInfinity q q * qPochhammerInfinity q q *
            qPochhammerInfinity (-q) q /
          qPochhammerInfinity (-1) q) /
          (1 - q)) /
        (qPochhammerInfinity q q * qPochhammerInfinity (q ^ 2) q) =
          (1 : ℂ) / 2 := by
    rw [hqRelation, hminusRelation]
    field_simp [hOne, hnegInf, hq2Inf]
  rw [← hlimit]
  apply hmain.congr'
  filter_upwards with N
  simp only [alphaBoundaryKernel, boundaryNormalizer, div_eq_mul_inv,
    Function.comp_apply, Pi.mul_apply, Pi.inv_apply]

/-! ## Alpha-side dominated convergence -/

/-- The printed right row is absolutely summable throughout the unit disk. -/
theorem printedRightTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (printedRightTerm a q) := by
  let G : ℝ := RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth a
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth_nonneg a
  have hG1 : 1 ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haG : ‖a‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haiG : ‖a⁻¹‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have hbase : Summable
      (fun n : ℕ => 2 * G *
        (G ^ n * ‖q‖ ^ RNotesQseries.triangular n)) := by
    simpa only [norm_pow] using
      (Chapter04.Entry_4_3_1.entry431_summable_pow_mul_triangular
        G q hG0 hq).mul_left (2 * G)
  apply hbase.of_norm_bounded
  intro n
  have hGn : G ^ n ≤ G ^ (n + 1) := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hG1 (pow_nonneg hG0 n)
  have hA : ‖a‖ ^ n ≤ G ^ (n + 1) :=
    (pow_le_pow_left₀ (norm_nonneg a) haG n).trans hGn
  have hI : ‖a⁻¹‖ ^ (n + 1) ≤ G ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg a⁻¹) haiG (n + 1)
  have hsum :
      ‖a ^ n + (a⁻¹) ^ (n + 1)‖ ≤ 2 * G ^ (n + 1) := by
    calc
      ‖a ^ n + (a⁻¹) ^ (n + 1)‖ ≤
          ‖a‖ ^ n + ‖a⁻¹‖ ^ (n + 1) := by
        simpa only [norm_pow] using
          norm_add_le (a ^ n) ((a⁻¹) ^ (n + 1))
      _ ≤ G ^ (n + 1) + G ^ (n + 1) := add_le_add hA hI
      _ = 2 * G ^ (n + 1) := by ring
  rw [printedRightTerm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖a ^ n + (a⁻¹) ^ (n + 1)‖ *
          ‖q‖ ^ RNotesQseries.triangular n ≤
        (2 * G ^ (n + 1)) *
          ‖q‖ ^ RNotesQseries.triangular n :=
      mul_le_mul_of_nonneg_right hsum (pow_nonneg (norm_nonneg q) _)
    _ = 2 * G *
        (G ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
      rw [pow_succ]
      ring

/-- Zero-extended alpha boundary coefficient, so a finite Bailey row can be
handled as an ordinary `tsum`. -/
noncomputable def alphaCutoffKernel (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then alphaBoundaryKernel q N k else 0

noncomputable def alphaCutoffTerm (a q : ℂ) (N k : ℕ) : ℂ :=
  alphaCutoffKernel q N k * printedRightTerm a q k

theorem tendsto_alphaCutoffKernel (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => alphaCutoffKernel q N k)
      Filter.atTop (nhds ((1 : ℂ) / 2)) := by
  have hevent : ∀ᶠ N : ℕ in Filter.atTop,
      alphaCutoffKernel q N k = alphaBoundaryKernel q N k := by
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    simp [alphaCutoffKernel, hN]
  exact (tendsto_alphaBoundaryKernel q hq k).congr'
    (hevent.mono fun _ h => h.symm)

/-- The zero-extended alpha kernels have one bound independent of both the
cutoff and the coefficient index. -/
theorem exists_alphaCutoffKernel_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N k : ℕ, ‖alphaCutoffKernel q N k‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hnegInf : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hminusInf : qPochhammerInfinity (-1) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (-1) q hq
      (finiteQPoch_neg_one_ne_zero q hq)
  have hq2Inf : qPochhammerInfinity (q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hnegN := tendsto_finiteQPoch_atTop (-q) q hq
  have hminusInv := (tendsto_finiteQPoch_atTop (-1) q hq).inv₀ hminusInf
  have hqInv := hqN.inv₀ hqInf
  have hq2Inv := (tendsto_finiteQPoch_atTop (q ^ 2) q hq).inv₀ hq2Inf
  obtain ⟨Cq, hCq⟩ :=
    (Metric.isBounded_range_of_tendsto _ hqN).exists_norm_le
  obtain ⟨Cneg, hCneg⟩ :=
    (Metric.isBounded_range_of_tendsto _ hnegN).exists_norm_le
  obtain ⟨CminusInv, hCminusInv⟩ :=
    (Metric.isBounded_range_of_tendsto _ hminusInv).exists_norm_le
  obtain ⟨CqInv, hCqInv⟩ :=
    (Metric.isBounded_range_of_tendsto _ hqInv).exists_norm_le
  obtain ⟨Cq2Inv, hCq2Inv⟩ :=
    (Metric.isBounded_range_of_tendsto _ hq2Inv).exists_norm_le
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans
      (hCq _ ⟨0, rfl⟩)
  have hCneg0 : 0 ≤ Cneg :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans
      (hCneg _ ⟨0, rfl⟩)
  have hCminusInv0 : 0 ≤ CminusInv :=
    (norm_nonneg (Upstream.finiteQPoch (-1) q 0)⁻¹).trans
      (hCminusInv _ ⟨0, rfl⟩)
  have hCqInv0 : 0 ≤ CqInv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans
      (hCqInv _ ⟨0, rfl⟩)
  have hCq2Inv0 : 0 ≤ Cq2Inv :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) q 0)⁻¹).trans
      (hCq2Inv _ ⟨0, rfl⟩)
  let C := Cq * Cq * Cneg * CminusInv * ‖(1 - q)⁻¹‖ *
    CqInv * Cq2Inv
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, fun N k => ?_⟩
  unfold alphaCutoffKernel
  split_ifs
  · unfold alphaBoundaryKernel boundaryNormalizer
    simp only [div_eq_mul_inv, mul_inv, norm_mul]
    have bq : ‖Upstream.finiteQPoch q q N‖ ≤ Cq :=
      hCq _ ⟨N, rfl⟩
    have bneg : ‖Upstream.finiteQPoch (-q) q N‖ ≤ Cneg :=
      hCneg _ ⟨N, rfl⟩
    have bminus : ‖(Upstream.finiteQPoch (-1) q N)⁻¹‖ ≤ CminusInv :=
      hCminusInv _ ⟨N, rfl⟩
    have bqinv : ‖(Upstream.finiteQPoch q q (N - k))⁻¹‖ ≤ CqInv :=
      hCqInv _ ⟨N - k, rfl⟩
    have bq2inv : ‖(Upstream.finiteQPoch (q ^ 2) q (N + k))⁻¹‖ ≤ Cq2Inv :=
      hCq2Inv _ ⟨N + k, rfl⟩
    have b1 :
        ‖Upstream.finiteQPoch q q N‖ *
            ‖Upstream.finiteQPoch q q N‖ ≤ Cq * Cq :=
      mul_le_mul bq bq (norm_nonneg _) hCq0
    have b2 :
        (‖Upstream.finiteQPoch q q N‖ *
            ‖Upstream.finiteQPoch q q N‖) *
              ‖Upstream.finiteQPoch (-q) q N‖ ≤
          (Cq * Cq) * Cneg :=
      mul_le_mul b1 bneg (norm_nonneg _) (mul_nonneg hCq0 hCq0)
    have b3 :
        ((‖Upstream.finiteQPoch q q N‖ *
            ‖Upstream.finiteQPoch q q N‖) *
              ‖Upstream.finiteQPoch (-q) q N‖) *
                ‖(Upstream.finiteQPoch (-1) q N)⁻¹‖ ≤
          ((Cq * Cq) * Cneg) * CminusInv :=
      mul_le_mul b2 bminus (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCq0 hCq0) hCneg0)
    have b4 := mul_le_mul_of_nonneg_right b3 (norm_nonneg (1 - q)⁻¹)
    have b5 := mul_le_mul b4 bqinv (norm_nonneg _)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hCq0 hCq0) hCneg0)
          hCminusInv0) (norm_nonneg (1 - q)⁻¹))
    have b6 := mul_le_mul b5 bq2inv (norm_nonneg _)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg hCq0 hCq0) hCneg0)
            hCminusInv0) (norm_nonneg (1 - q)⁻¹)) hCqInv0)
    simpa only [C, mul_assoc] using b6
  · simpa using hC0

theorem alphaCutoffTerm_tendsto (a q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => alphaCutoffTerm a q N k)
      Filter.atTop (nhds (((1 : ℂ) / 2) * printedRightTerm a q k)) := by
  exact (tendsto_alphaCutoffKernel q hq k).mul_const
    (printedRightTerm a q k)

theorem alphaCutoffTerm_tsum_tendsto (a q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, alphaCutoffTerm a q N k)
      Filter.atTop
      (nhds (∑' k : ℕ, ((1 : ℂ) / 2) * printedRightTerm a q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_alphaCutoffKernel_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖printedRightTerm a q k‖) :=
    (printedRightTerm_summable a q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => alphaCutoffTerm_tendsto a q hq k)
  exact Filter.Eventually.of_forall fun N k => by
    rw [alphaCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

/-- The finite normalized alpha row is exactly its zero-extended cutoff
`tsum`. -/
theorem normalizedFiniteRight_eq_cutoff_tsum (a q : ℂ) (N : ℕ) :
    normalizedFiniteRight a q N =
      ∑' k : ℕ, alphaCutoffTerm a q N k := by
  rw [normalizedFiniteRight_eq_boundarySum,
    tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    simp [alphaCutoffTerm, alphaCutoffKernel, hkN]
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [alphaCutoffTerm, alphaCutoffKernel, hkN]

/-- The source's formal left side has a rigorous Bailey-boundary value: the
normalized finite rows converge to one half of the absolutely convergent
printed right series. -/
theorem normalizedFiniteRight_tendsto_printedRight
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun N : ℕ => normalizedFiniteRight a q N)
      Filter.atTop
      (nhds (((1 : ℂ) / 2) * (∑' k : ℕ, printedRightTerm a q k))) := by
  have hlimit := alphaCutoffTerm_tsum_tendsto a q hq
  rw [tsum_mul_left] at hlimit
  exact hlimit.congr' (Filter.Eventually.of_forall fun N =>
    (normalizedFiniteRight_eq_cutoff_tsum a q N).symm)

/-- Corrected analytic reading of the formal identity on the punctured unit
disk.  The left side is interpreted by its exact finite Bailey boundary
regularization, not by ordinary summation. -/
theorem boundaryRegularized_identity (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Filter.Tendsto (fun N : ℕ => normalizedFiniteLeft a q N)
      Filter.atTop
      (nhds (((1 : ℂ) / 2) * (∑' k : ℕ, printedRightTerm a q k))) := by
  exact (normalizedFiniteRight_tendsto_printedRight a q hq).congr'
    (Filter.Eventually.of_forall fun N =>
      (normalizedFiniteIdentity a q ha hq hq0 N).symm)

end


end RNotes.PartII.Chapter05.Entry_5_4_3


