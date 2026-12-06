-- Prove2me | Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
-- name    : RNotes_PartII_Chapter01_QGauss
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:28:02.429837+00:00
-- url     : https://prove2.me/theorems/2df3c689-f625-5ad2-87c4-c36958c6e558
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.QGauss
-- statement:
--   Support module `RNotes.PartII.Chapter01.QGauss` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.QGauss of the rnote repository at 163a232e.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.3.1: q-Gauss summation

The source quotient and the denominator-cleared analytic identity are kept
distinct. The proof derives a telescoping q-difference equation for the
series, iterates it, and passes to the analytic product limit by dominated
convergence.
-/

namespace RNotes.PartII.Chapter01.QGauss

open RNotes
open Filter
open scoped Topology

noncomputable def term (a b c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n /
    (RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch q q n) *
    (a * b * c) ^ n

noncomputable def series (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, term a b c q n

def SeriesSummable (a b c q : ℂ) : Prop :=
  Summable (term a b c q)

/-- The hypotheses printed locally with Entry 1.3.1. -/
def printedLocalDomain (a b c : ℂ) : Prop :=
  ‖a * b * c‖ < 1 ∧ b * c ≠ 0

/-- The chapter-wide convention, stated in Section 1.1 rather than at the entry. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- No finite denominator `(a;q)_n` in the summand vanishes. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

def sourceDomain (a b c q : ℂ) : Prop :=
  chapterDomain q ∧ printedLocalDomain a b c

/-! ## Analytic admissibility and convergence -/

/--
The chapter-wide condition `‖q‖ < 1` makes every finite Euler denominator
`(q;q)_n` nonzero.
-/
theorem finiteEulerDenominator_ne_zero (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
  finiteEulerPochhammer_ne_zero q hq n

/--
Finite denominator admissibility for `(a;q)_n` implies nonvanishing of the
analytic denominator `(a;q)_∞`.
-/
theorem analyticDenominator_ne_zero (a q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    qPochhammerInfinity a q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch a q hq ha

/--
On the source domain, with the finite `(a;q)_n` poles excluded, the q-Gauss
summand series is absolutely summable. The non-geometric coefficient converges
to a quotient of four analytic q-Pochhammer products and is therefore bounded;
comparison with `‖a*b*c‖^n` then proves summability.
-/
theorem seriesSummable (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    SeriesSummable a b c q := by
  rcases hsource with ⟨hq, hr, _hbc⟩
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch (1 / b) q n *
        RNotes.Upstream.finiteQPoch (1 / c) q n /
      (RNotes.Upstream.finiteQPoch a q n *
        RNotes.Upstream.finiteQPoch q q n)
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity (1 / b) q *
              qPochhammerInfinity (1 / c) q) /
            (qPochhammerInfinity a q *
              qPochhammerInfinity q q))) := by
    apply
      ((tendsto_finiteQPoch_atTop (1 / b) q hq).mul
        (tendsto_finiteQPoch_atTop (1 / c) q hq)).div
        ((tendsto_finiteQPoch_atTop a q hq).mul
          (tendsto_finiteQPoch_atTop q q hq))
    exact mul_ne_zero
      (analyticDenominator_ne_zero a q hq ha)
      (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_norm_le
  have hgeom : Summable (fun n : ℕ => C * ‖a * b * c‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * b * c)) hr).mul_left C
  refine hgeom.of_norm_bounded ?_
  intro n
  rw [term, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (hC (coefficient n) ⟨n, rfl⟩)
    (pow_nonneg (norm_nonneg (a * b * c)) n)

/-! ## q-difference equation -/

/-- Finite denominator admissibility is preserved by `a ↦ a*q`. -/
theorem denominatorAdmissible_shift (a q : ℂ)
    (ha : DenominatorAdmissible a q) :
    DenominatorAdmissible (a * q) q :=
  finiteQPoch_shift_ne_zero a q ha

/--
Changing `a` to `a*q` shifts the finite `(a;q)_n` denominator and introduces
the expected factor `q^n`.
-/
theorem term_parameter_shift (a b c q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a * q ^ n) * term (a * q) b c q n =
      q ^ n * (1 - a) * term a b c q n := by
  have han := ha n
  have hasn := denominatorAdmissible_shift a q ha n
  have hqn := finiteEulerDenominator_ne_zero q hq n
  have hshift := finiteQPoch_parameter_shift a q n
  have hpow :
      (a * q * b * c) ^ n = q ^ n * (a * b * c) ^ n := by
    rw [show a * q * b * c = q * (a * b * c) by ring, mul_pow]
  have hratio :
      (1 - a * q ^ n) / RNotes.Upstream.finiteQPoch (a * q) q n =
        (1 - a) / RNotes.Upstream.finiteQPoch a q n := by
    apply (div_eq_div_iff hasn han).mpr
    simpa [mul_comm] using hshift.symm
  unfold term
  rw [hpow]
  field_simp [han, hasn, hqn] at hratio ⊢
  linear_combination
    (RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n *
      q ^ n * (a * b * c) ^ n) * hratio

/-- The first-order recurrence for consecutive q-Gauss summands. -/
theorem term_recurrence (a b c q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a * q ^ n) * (1 - q ^ (n + 1)) *
        term a b c q (n + 1) =
      (1 - (1 / b) * q ^ n) * (1 - (1 / c) * q ^ n) *
        (a * b * c) * term a b c q n := by
  have han := ha n
  have hasn := ha (n + 1)
  have hqn := finiteEulerDenominator_ne_zero q hq n
  have hqsn := finiteEulerDenominator_ne_zero q hq (n + 1)
  unfold term
  field_simp [han, hasn, hqn, hqsn]
  rw [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ]
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  rw [pow_succ]
  ring

/--
The difference between the two sides of the q-Gauss functional equation is
the difference of consecutive telescoping terms.
-/
theorem term_functional_telescope (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a) * (1 - a * b * c) * term a b c q n -
        (1 - a * c) * (1 - a * b) * term (a * q) b c q n =
      (1 - a) * (1 - q ^ n) * term a b c q n -
        (1 - a) * (1 - q ^ (n + 1)) * term a b c q (n + 1) := by
  rcases hsource with ⟨hq, _hz, hbc⟩
  have hb : b ≠ 0 := fun hb => hbc (by simp [hb])
  have hc : c ≠ 0 := fun hc => hbc (by simp [hc])
  have hfactorA : 1 - a * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch a q ha n
  have hfactorQ : 1 - q ^ (n + 1) ≠ 0 := by
    simpa [qPochhammerFactor, ← pow_succ'] using
      eulerPochhammerFactor_ne_zero q hq n
  have hshift := term_parameter_shift a b c q hq ha n
  have hrec := term_recurrence a b c q hq ha n
  have hshift' :
      term (a * q) b c q n =
        (q ^ n * (1 - a) * term a b c q n) /
          (1 - a * q ^ n) := by
    apply (eq_div_iff hfactorA).mpr
    simpa [mul_comm] using hshift
  have hrec' :
      term a b c q (n + 1) =
        ((1 - (1 / b) * q ^ n) * (1 - (1 / c) * q ^ n) *
          (a * b * c) * term a b c q n) /
          ((1 - a * q ^ n) * (1 - q ^ (n + 1))) := by
    apply (eq_div_iff (mul_ne_zero hfactorA hfactorQ)).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using hrec
  rw [hshift', hrec']
  field_simp [hfactorA, hfactorQ, hb, hc]
  ring

/-- The source domain is preserved by `a ↦ a*q`. -/
theorem sourceDomain_shift (a b c q : ℂ)
    (hsource : sourceDomain a b c q) :
    sourceDomain (a * q) b c q := by
  rcases hsource with ⟨hq, hz, hbc⟩
  refine ⟨hq, ?_, hbc⟩
  rw [show a * q * b * c = q * (a * b * c) by ring, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg q) hq hz.le

/--
The q-Gauss series satisfies the first-order functional equation obtained by
summing the telescoping term identity.
-/
theorem series_functional (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    (1 - a) * (1 - a * b * c) * series a b c q =
      (1 - a * c) * (1 - a * b) * series (a * q) b c q := by
  have hq := hsource.1
  have hsourceShift := sourceDomain_shift a b c q hsource
  have haShift := denominatorAdmissible_shift a q ha
  have hsum := seriesSummable a b c q hsource ha
  have hsumShift :=
    seriesSummable (a * q) b c q hsourceShift haShift
  let difference : ℕ → ℂ := fun n =>
    (1 - a) * (1 - a * b * c) * term a b c q n -
      (1 - a * c) * (1 - a * b) * term (a * q) b c q n
  let telescoper : ℕ → ℂ := fun n =>
    (1 - a) * (1 - q ^ n) * term a b c q n
  have hdifference : Summable difference :=
    (hsum.mul_left ((1 - a) * (1 - a * b * c))).sub
      (hsumShift.mul_left ((1 - a * c) * (1 - a * b)))
  have hqterm : Summable (fun n : ℕ => q ^ n * term a b c q n) := by
    refine hsum.norm.of_norm_bounded ?_
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  have htelescoper : Summable telescoper := by
    have hfirst := hsum.mul_left (1 - a)
    have hsecond := hqterm.mul_left (1 - a)
    apply (hfirst.sub hsecond).congr
    intro n
    simp only [telescoper]
    ring
  have htelescoperShift : Summable (fun n : ℕ => telescoper (n + 1)) := by
    simpa [Function.comp_def] using
      htelescoper.comp_injective Nat.succ_injective
  have hsumDifference : (∑' n : ℕ, difference n) = 0 := by
    calc
      (∑' n : ℕ, difference n) =
          ∑' n : ℕ, (telescoper n - telescoper (n + 1)) :=
        tsum_congr fun n =>
          term_functional_telescope a b c q hsource ha n
      _ = (∑' n : ℕ, telescoper n) -
          ∑' n : ℕ, telescoper (n + 1) :=
        htelescoper.tsum_sub htelescoperShift
      _ = 0 := by
        rw [htelescoper.tsum_eq_zero_add]
        simp [telescoper]
  have hsumDifference' :
      (∑' n : ℕ, difference n) =
        (1 - a) * (1 - a * b * c) * series a b c q -
          (1 - a * c) * (1 - a * b) * series (a * q) b c q := by
    change
      (∑' n : ℕ,
        ((1 - a) * (1 - a * b * c) * term a b c q n -
          (1 - a * c) * (1 - a * b) * term (a * q) b c q n)) =
        _
    rw [(hsum.mul_left ((1 - a) * (1 - a * b * c))).tsum_sub
      (hsumShift.mul_left ((1 - a * c) * (1 - a * b)))]
    rw [hsum.tsum_mul_left, hsumShift.tsum_mul_left]
    rfl
  apply sub_eq_zero.mp
  rw [← hsumDifference']
  exact hsumDifference

/-- Denominator admissibility is preserved by `a ↦ a*q^N`. -/
theorem denominatorAdmissible_shift_pow (a q : ℂ)
    (ha : DenominatorAdmissible a q) (N : ℕ) :
    DenominatorAdmissible (a * q ^ N) q := by
  induction N with
  | zero =>
      simpa using ha
  | succ N ih =>
      have hshift := denominatorAdmissible_shift (a * q ^ N) q ih
      simpa [pow_succ, mul_assoc] using hshift

/-- The source domain is preserved by `a ↦ a*q^N`. -/
theorem sourceDomain_shift_pow (a b c q : ℂ)
    (hsource : sourceDomain a b c q) (N : ℕ) :
    sourceDomain (a * q ^ N) b c q := by
  induction N with
  | zero =>
      simpa using hsource
  | succ N ih =>
      have hshift := sourceDomain_shift (a * q ^ N) b c q ih
      simpa [pow_succ, mul_assoc] using hshift

/--
Finite iteration of the q-Gauss functional equation, with all four finite
q-Pochhammer factors kept explicit.
-/
theorem series_functional_iterate (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q)
    (N : ℕ) :
    RNotes.Upstream.finiteQPoch a q N *
        RNotes.Upstream.finiteQPoch (a * b * c) q N *
        series a b c q =
      RNotes.Upstream.finiteQPoch (a * c) q N *
        RNotes.Upstream.finiteQPoch (a * b) q N *
        series (a * q ^ N) b c q := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hsourceN := sourceDomain_shift_pow a b c q hsource N
      have haN := denominatorAdmissible_shift_pow a q ha N
      have hfunctional :=
        series_functional (a * q ^ N) b c q hsourceN haN
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      calc
        (RNotes.Upstream.finiteQPoch a q N * (1 - a * q ^ N)) *
              (RNotes.Upstream.finiteQPoch (a * b * c) q N *
                (1 - a * b * c * q ^ N)) *
              series a b c q =
            (1 - a * q ^ N) * (1 - a * b * c * q ^ N) *
              (RNotes.Upstream.finiteQPoch a q N *
                RNotes.Upstream.finiteQPoch (a * b * c) q N *
                series a b c q) := by ring
        _ = (1 - a * q ^ N) * (1 - a * b * c * q ^ N) *
              (RNotes.Upstream.finiteQPoch (a * c) q N *
                RNotes.Upstream.finiteQPoch (a * b) q N *
                series (a * q ^ N) b c q) := by rw [ih]
        _ = RNotes.Upstream.finiteQPoch (a * c) q N *
              RNotes.Upstream.finiteQPoch (a * b) q N *
              ((1 - a * q ^ N) * (1 - (a * q ^ N) * b * c) *
                series (a * q ^ N) b c q) := by ring
        _ = RNotes.Upstream.finiteQPoch (a * c) q N *
              RNotes.Upstream.finiteQPoch (a * b) q N *
              ((1 - (a * q ^ N) * c) * (1 - (a * q ^ N) * b) *
                series ((a * q ^ N) * q) b c q) := by rw [hfunctional]
        _ = (RNotes.Upstream.finiteQPoch (a * c) q N *
              (1 - a * c * q ^ N)) *
              (RNotes.Upstream.finiteQPoch (a * b) q N *
                (1 - a * b * q ^ N)) *
              series (a * q ^ (N + 1)) b c q := by
                rw [pow_succ']
                ring_nf

/-! ## Limit of the shifted series -/

/--
The inverses of all shifted finite denominators `(a*q^N;q)_n` have a single
uniform norm bound. The finite splitting identity reduces this two-index
family to a convergent prefix sequence and its inverses.
-/
theorem exists_shiftedDenominator_inv_norm_bound (a q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹‖ ≤ D := by
  have hlimit := tendsto_finiteQPoch_atTop a q hq
  have hlimit_ne := analyticDenominator_ne_zero a q hq ha
  obtain ⟨B, hB_pos, hB⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch a q n)
      hlimit).exists_pos_norm_le
  obtain ⟨E, hE_pos, hE⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => (RNotes.Upstream.finiteQPoch a q n)⁻¹)
      (hlimit.inv₀ hlimit_ne)).exists_pos_norm_le
  refine ⟨B * E, mul_nonneg hB_pos.le hE_pos.le, fun N n => ?_⟩
  have hshift := denominatorAdmissible_shift_pow a q ha N n
  have htotal := ha (N + n)
  have hprefix := ha N
  have hsplit := finiteQPoch_add a q N n
  have hinverse :
      (RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹ =
        RNotes.Upstream.finiteQPoch a q N *
          (RNotes.Upstream.finiteQPoch a q (N + n))⁻¹ := by
    field_simp [hshift, htotal, hprefix]
    rw [hsplit]
    ring
  rw [hinverse, norm_mul]
  exact mul_le_mul (hB _ ⟨N, rfl⟩) (hE _ ⟨N + n, rfl⟩)
    (norm_nonneg _) hB_pos.le

/--
As `N → ∞`, the q-Gauss series with parameter `a*q^N` tends to its constant
term. Uniform control of shifted denominators supplies the dominating
geometric series.
-/
theorem tendsto_series_parameter_qpow (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    Tendsto (fun N : ℕ => series (a * q ^ N) b c q)
      atTop (𝓝 1) := by
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n /
        RNotes.Upstream.finiteQPoch q q n
  have hq := hsource.1
  have hz := hsource.2.1
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity (1 / b) q *
              qPochhammerInfinity (1 / c) q) /
            qPochhammerInfinity q q)) := by
    exact
      ((tendsto_finiteQPoch_atTop (1 / b) q hq).mul
        (tendsto_finiteQPoch_atTop (1 / c) q hq)).div
        (tendsto_finiteQPoch_atTop q q hq)
        (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_pos_norm_le
  obtain ⟨D, hD_nonneg, hD⟩ :=
    exists_shiftedDenominator_inv_norm_bound a q hq ha
  have hbound :
      Summable (fun n : ℕ => (C * D) * ‖a * b * c‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * b * c)) hz).mul_left
      (C * D)
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have htermEq (N n : ℕ) :
      term (a * q ^ N) b c q n =
        coefficient n *
          (RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹ *
          (q ^ N * (a * b * c)) ^ n := by
    simp only [term, coefficient, div_eq_mul_inv, mul_inv_rev]
    rw [show a * q ^ N * b * c = q ^ N * (a * b * c) by ring]
    ring
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => term (a * q ^ N) b c q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simp [term, limitTerm]
    | succ n =>
        have hden :=
          tendsto_finiteQPoch_parameter_qpow a q hq (n + 1)
        have hinv := hden.inv₀ one_ne_zero
        have hqpow : ‖q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
        have hpow :
            Tendsto
              (fun N : ℕ => (q ^ N * (a * b * c)) ^ (n + 1))
              atTop (𝓝 0) := by
          have ht :=
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow).mul_const
              ((a * b * c) ^ (n + 1))
          have hpowEq (N : ℕ) :
              (q ^ N * (a * b * c)) ^ (n + 1) =
                (q ^ (n + 1)) ^ N * (a * b * c) ^ (n + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
          simpa [hpowEq] using ht
        have hconstant :
            Tendsto
              (fun _ : ℕ => coefficient (n + 1))
              atTop (𝓝 (coefficient (n + 1))) :=
          tendsto_const_nhds
        have ht :
            Tendsto
              (fun N : ℕ =>
                coefficient (n + 1) *
                  (RNotes.Upstream.finiteQPoch
                    (a * q ^ N) q (n + 1))⁻¹ *
                  (q ^ N * (a * b * c)) ^ (n + 1))
              atTop (𝓝 0) := by
          simpa using (hconstant.mul hinv).mul hpow
        exact ht.congr' <|
          Eventually.of_forall fun N => (htermEq N (n + 1)).symm
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖term (a * q ^ N) b c q n‖ ≤
          (C * D) * ‖a * b * c‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      rw [htermEq, norm_mul, norm_mul, norm_pow]
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have harg :
          ‖q ^ N * (a * b * c)‖ ≤ ‖a * b * c‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hqN
      have hcoeffInv :
          ‖coefficient n‖ *
              ‖(RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹‖ ≤
            C * D :=
        mul_le_mul (hC _ ⟨n, rfl⟩) (hD N n)
          (norm_nonneg _) hC_pos.le
      exact mul_le_mul hcoeffInv
        (pow_le_pow_left₀ (norm_nonneg _) harg n)
        (pow_nonneg (norm_nonneg _) n)
        (mul_nonneg hC_pos.le hD_nonneg)
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series, limitTerm] using ht

noncomputable def crossMultipliedStatement (a b c q : ℂ) : Prop :=
  qPochhammerInfinity (a * c) q * qPochhammerInfinity (a * b) q =
    qPochhammerInfinity a q * qPochhammerInfinity (a * b * c) q *
      series a b c q

noncomputable def regularLocusStatement (a b c q : ℂ) : Prop :=
  qPochhammerInfinity (a * b * c) q ≠ 0 ∧
    qPochhammerInfinity (a * b) q ≠ 0 ∧
    qPochhammerInfinity (a * c) q / qPochhammerInfinity (a * b * c) q =
      qPochhammerInfinity a q / qPochhammerInfinity (a * b) q *
        series a b c q

/-! ## Source relation and capstone theorems -/

/--
The printed source domain does not exclude finite `(a;q)_n` poles. Thus the
finite denominator admissibility hypothesis on the analytic theorem is a
genuine domain strengthening.
-/
theorem sourceDomain_not_denominatorAdmissible :
    ∃ a b c q : ℂ,
      sourceDomain a b c q ∧ ¬ DenominatorAdmissible a q := by
  refine ⟨1, 1, 1 / 2, 0, ?_, ?_⟩
  · norm_num [sourceDomain, chapterDomain, printedLocalDomain]
  · intro h
    have := h 1
    norm_num [RNotes.Upstream.finiteQPoch] at this

/--
The denominator-cleared q-Gauss identity holds on the printed source domain
once the summand's finite `(a;q)_n` poles are excluded.
-/
theorem crossMultiplied (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    crossMultipliedStatement a b c q := by
  have hq := hsource.1
  have hleft :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch a q N *
            RNotes.Upstream.finiteQPoch (a * b * c) q N *
            series a b c q)
        atTop
        (𝓝
          (qPochhammerInfinity a q *
            qPochhammerInfinity (a * b * c) q *
            series a b c q)) := by
    simpa using
      ((tendsto_finiteQPoch_atTop a q hq).mul
        (tendsto_finiteQPoch_atTop (a * b * c) q hq)).mul_const
        (series a b c q)
  have hright :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (a * c) q N *
            RNotes.Upstream.finiteQPoch (a * b) q N *
            series (a * q ^ N) b c q)
        atTop
        (𝓝
          (qPochhammerInfinity (a * c) q *
            qPochhammerInfinity (a * b) q)) := by
    simpa using
      ((tendsto_finiteQPoch_atTop (a * c) q hq).mul
        (tendsto_finiteQPoch_atTop (a * b) q hq)).mul
        (tendsto_series_parameter_qpow a b c q hsource ha)
  have hleft' :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (a * c) q N *
            RNotes.Upstream.finiteQPoch (a * b) q N *
            series (a * q ^ N) b c q)
        atTop
        (𝓝
          (qPochhammerInfinity a q *
            qPochhammerInfinity (a * b * c) q *
            series a b c q)) :=
    hleft.congr' <|
      Eventually.of_forall fun N =>
        series_functional_iterate a b c q hsource ha N
  have hidentity := tendsto_nhds_unique hleft' hright
  simpa [crossMultipliedStatement] using hidentity.symm

/--
On the explicit product regular locus, cancellation in the cleared identity
recovers the quotient printed in Entry 1.3.1.
-/
theorem regularLocus (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q)
    (habc : qPochhammerInfinity (a * b * c) q ≠ 0)
    (hab : qPochhammerInfinity (a * b) q ≠ 0) :
    regularLocusStatement a b c q := by
  refine ⟨habc, hab, ?_⟩
  have hcross := crossMultiplied a b c q hsource ha
  rw [crossMultipliedStatement] at hcross
  have habc' : qPochhammerInfinity (a * c * b) q ≠ 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using habc
  field_simp [habc, hab, habc']
  rw [show a * c * b = a * b * c by ring]
  linear_combination hcross

end RNotes.PartII.Chapter01.QGauss


