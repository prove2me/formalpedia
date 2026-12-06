-- Prove2me | Definitions.hex_49.hex_09.Def_RNotes_PartII_Chapter03_Entry_3_3_2
-- name    : RNotes_PartII_Chapter03_Entry_3_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:12:38.918975+00:00
-- url     : https://prove2.me/theorems/490976f3-2697-5883-bc9a-3490e5f97205
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_3_2 of the rnote repository at 10f18208.

import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.3.2

Ramanujan's formula equates a four-factor quotient to two unilateral Lambert
series.  Pairing the positive and negative powers shows that its left-hand
series is a bilateral sum.  The formal proof makes this observation precise
by specializing the elementary analytic `1ψ1` theorem at
`(A,B,Q,z)=(-1/n,-ab/n,ab,a)`.

The printed hypothesis `|ab|<1` does not imply convergence of either
unilateral series: their tails are governed separately by `a` and `b`.
Accordingly, the analytic theorem uses the natural bidisk `|a|,|b|<1`,
ordinary-quotient nonvanishing, and explicit finite-denominator regularity.
-/

namespace RNotes.PartII.Chapter03.Entry_3_3_2

open RNotes
open RamanujanOnePsiOne

/-! ## Source formula and its analytic domain -/

/-- The sole size condition printed in Entry 3.3.2 after setting `k=ab`. -/
def printedDomain (a b : ℂ) : Prop := ‖a * b‖ < 1

/-- The natural convergence domain of the two Lambert tails.  Nonzero
parameters make every quotient in the `1ψ1` specialization ordinary. -/
def correctedDomain (a b n : ℂ) : Prop :=
  ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ n ≠ 0

/-- Regularity of the two adjacent q-Pochhammer denominator families.  Their
individual factors are exactly the source denominators `n+(ab)^j` and
`1+n(ab)^j`, up to nonzero scalar factors. -/
def DenominatorAdmissible (a b n : ℂ) : Prop :=
  (∀ r : ℕ, Upstream.finiteQPoch (-(a * b) / n) (a * b) r ≠ 0) ∧
  (∀ r : ℕ, Upstream.finiteQPoch (-(n * (a * b))) (a * b) r ≠ 0)

/-- The positive-index Lambert summand, with source index `j+1`. -/
noncomputable def firstTerm (a b n : ℂ) (j : ℕ) : ℂ :=
  a ^ (j + 1) / (n + (a * b) ^ (j + 1))

/-- The positive-index Lambert tail in Entry 3.3.2. -/
noncomputable def firstSeries (a b n : ℂ) : ℂ :=
  ∑' j : ℕ, firstTerm a b n j

/-- The negative-index Lambert summand after the index `-(j+1)` is rewritten
with a positive power of `b`. -/
noncomputable def secondTerm (a b n : ℂ) (j : ℕ) : ℂ :=
  b ^ (j + 1) / (1 + n * (a * b) ^ (j + 1))

/-- The negative-index Lambert tail in Entry 3.3.2. -/
noncomputable def secondSeries (a b n : ℂ) : ℂ :=
  ∑' j : ℕ, secondTerm a b n j

/-- The product quotient on the right of the specialized `1ψ1` summation,
written in the order printed by Ramanujan. -/
noncomputable def sourceProduct (a b n : ℂ) : ℂ :=
  qPochhammerInfinity (-a / n) (a * b) *
      qPochhammerInfinity (-(b * n)) (a * b) *
      qPochhammerInfinity (a * b) (a * b) ^ 2 /
    (qPochhammerInfinity a (a * b) *
      qPochhammerInfinity b (a * b) *
      qPochhammerInfinity (-(n * (a * b))) (a * b) *
      qPochhammerInfinity (-(a * b) / n) (a * b))

/-- Entry 3.3.2 in its literal two-unilateral-series presentation. -/
noncomputable def statement (a b n : ℂ) : Prop :=
  sourceProduct a b n =
    1 + (n + 1) * (firstSeries a b n + secondSeries a b n)

/-! ## The omitted convergence condition -/

/-- At `a=2`, `b=0`, and `n=1`, the first Lambert tail is the geometric
sequence `2^(j+1)` because the printed base `ab` is zero. -/
theorem divergentExample_firstTerm (j : ℕ) :
    firstTerm 2 0 1 j = (2 : ℂ) ^ (j + 1) := by
  simp [firstTerm]

/-- The printed condition `|ab|<1` permits a divergent first series.  This
term-test certificate separates the source-domain defect from the corrected
identity proved below. -/
theorem printedDomain_allows_divergent_firstSeries :
    printedDomain 2 0 ∧ ¬ Summable (firstTerm 2 0 1) := by
  constructor
  · norm_num [printedDomain]
  · intro hs
    have ht : Filter.Tendsto (fun j : ℕ => ‖firstTerm 2 0 1 j‖)
        Filter.atTop (nhds 0) := by
      simpa using hs.tendsto_atTop_zero.norm
    have hbound : ∀ᶠ j : ℕ in Filter.atTop,
        (1 : ℝ) ≤ ‖firstTerm 2 0 1 j‖ :=
      Filter.Eventually.of_forall fun j => by
        rw [divergentExample_firstTerm, norm_pow]
        norm_num
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hone : Filter.Tendsto (fun _j : ℕ => (1 : ℝ))
        Filter.atTop (nhds 1) := tendsto_const_nhds
    have : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hone ht hbound
    norm_num at this

/-! ## Adjacent finite-product cancellation -/

/-- Adjacent finite q-Pochhammer parameters telescope to their two endpoint
factors.  This elementary quotient is the termwise mechanism behind the
Lambert denominators in Entry 3.3.2. -/
theorem finiteQPoch_adjacent_ratio (x q : ℂ) (j : ℕ)
    (hfinite : ∀ r : ℕ, Upstream.finiteQPoch (x * q) q r ≠ 0) :
    Upstream.finiteQPoch x q (j + 1) /
        Upstream.finiteQPoch (x * q) q (j + 1) =
      (1 - x) / (1 - x * q ^ (j + 1)) := by
  have hnum :
      Upstream.finiteQPoch x q (j + 1) =
        (1 - x) * Upstream.finiteQPoch (x * q) q j := by
    calc
      Upstream.finiteQPoch x q (j + 1) =
          Upstream.finiteQPoch x q (1 + j) := by simp [Nat.add_comm]
      _ = Upstream.finiteQPoch x q 1 *
          Upstream.finiteQPoch (x * q ^ 1) q j :=
        finiteQPoch_add x q 1 j
      _ = (1 - x) * Upstream.finiteQPoch (x * q) q j := by
        simp [Upstream.finiteQPoch]
  have hfactorRaw : 1 - (x * q) * q ^ j ≠ 0 := by
    have hnext := hfinite (j + 1)
    rw [Upstream.finiteQPoch_succ] at hnext
    exact right_ne_zero_of_mul hnext
  have hfactor : 1 - x * q ^ (j + 1) ≠ 0 := by
    simpa [pow_succ', mul_assoc] using hfactorRaw
  rw [hnum, Upstream.finiteQPoch_succ]
  rw [show (x * q) * q ^ j = x * q ^ (j + 1) by
    simp [pow_succ', mul_assoc]]
  field_simp [hfinite j, hfactor]

/-! ## Specialization bridges -/

/-- The bidisk hypotheses imply the annulus hypotheses of `1ψ1` for
`(A,B,Q,z)=(-1/n,-ab/n,ab,a)`. -/
theorem specializedDomain {a b n : ℂ} (h : correctedDomain a b n) :
    RamanujanOnePsiOne.Domain (-1 / n) (-(a * b) / n) (a * b) a := by
  rcases h with ⟨haNorm, hbNorm, ha, hb, hn⟩
  have hQ : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg a) haNorm hbNorm.le
  refine ⟨hQ, haNorm, ?_, ?_, ?_, ?_, ha⟩
  · have hparam : (-(a * b) / n) / ((-1 / n) * a) = b := by
      field_simp [ha, hn]
    rw [hparam]
    exact hbNorm
  · exact div_ne_zero (by norm_num) hn
  · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hb)) hn
  · exact mul_ne_zero ha hb

/-- The two source denominator families are definitionally the two families
required by the specialized `1ψ1` theorem after elementary normalization. -/
theorem specializedDenominators {a b n : ℂ}
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    RamanujanOnePsiOne.DenominatorAdmissible
      (-1 / n) (-(a * b) / n) (a * b) := by
  constructor
  · exact hden.1
  · intro r
    have hn := h.2.2.2.2
    have hparam : (a * b) / (-1 / n) = -(n * (a * b)) := by
      field_simp [hn]
    simpa [hparam] using hden.2 r

/-- Every positive specialized `1ψ1` coefficient after the constant term is
`(n+1)` times the first printed Lambert summand. -/
theorem positiveTerm_succ_specialization {a b n : ℂ}
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n)
    (j : ℕ) :
    positiveTerm (-1 / n) (-(a * b) / n) (a * b) a (j + 1) =
      (n + 1) * firstTerm a b n j := by
  have hn := h.2.2.2.2
  have hparam : (-1 / n) * (a * b) = -(a * b) / n := by
    field_simp [hn]
  have hfamily :
      ∀ r : ℕ, Upstream.finiteQPoch ((-1 / n) * (a * b)) (a * b) r ≠ 0 := by
    intro r
    simpa [hparam] using hden.1 r
  have hratio := finiteQPoch_adjacent_ratio (-1 / n) (a * b) j hfamily
  have hfactor := qPochhammerFactor_ne_zero_of_finiteQPoch
    (-(a * b) / n) (a * b) hden.1 j
  have hfactorEq :
      qPochhammerFactor (-(a * b) / n) (a * b) j =
        (n + (a * b) ^ (j + 1)) / n := by
    rw [qPochhammerFactor]
    field_simp [hn]
    ring
  rw [hfactorEq] at hfactor
  have hscalar : n + (a * b) ^ (j + 1) ≠ 0 := by
    intro hz
    apply hfactor
    rw [hz]
    simp
  unfold positiveTerm firstTerm
  rw [← hparam, hratio]
  field_simp [hn, hscalar]
  ring

/-- The negative specialized coefficient is `(n+1)` times the second
printed Lambert summand; its positive exponent is the paired index `j+1`. -/
theorem negativeTerm_specialization {a b n : ℂ}
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n)
    (j : ℕ) :
    negativeTerm (-1 / n) (-(a * b) / n) (a * b) a j =
      (n + 1) * secondTerm a b n j := by
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  have hn := h.2.2.2.2
  have hQB : (a * b) / (-(a * b) / n) = -n := by
    field_simp [ha, hb, hn]
  have hQA : (a * b) / (-1 / n) = -(n * (a * b)) := by
    field_simp [hn]
  have hratioParam : (-n) * (a * b) = -(n * (a * b)) := by ring
  have hfamily :
      ∀ r : ℕ, Upstream.finiteQPoch ((-n) * (a * b)) (a * b) r ≠ 0 := by
    intro r
    simpa [hratioParam] using hden.2 r
  have hratio := finiteQPoch_adjacent_ratio (-n) (a * b) j hfamily
  have hpower : (-(a * b) / n) / ((-1 / n) * a) = b := by
    field_simp [ha, hn]
  have hfactor := qPochhammerFactor_ne_zero_of_finiteQPoch
    (-(n * (a * b))) (a * b) hden.2 j
  have hfactorEq :
      qPochhammerFactor (-(n * (a * b))) (a * b) j =
        1 + n * (a * b) ^ (j + 1) := by
    rw [qPochhammerFactor]
    ring
  rw [hfactorEq] at hfactor
  unfold negativeTerm secondTerm
  rw [hQB, hQA, ← hratioParam, hratio, hpower]
  field_simp [hfactor]
  ring

/-- The nonnegative half of `1ψ1` is the constant term `1` followed by
`(n+1)` times Ramanujan's first Lambert tail. -/
theorem positiveSeries_specialization {a b n : ℂ}
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    positiveSeries (-1 / n) (-(a * b) / n) (a * b) a =
      1 + (n + 1) * firstSeries a b n := by
  have hs := positiveTerm_summable (specializedDomain h)
    (specializedDenominators h hden)
  have hsTail : Summable (fun j : ℕ =>
      positiveTerm (-1 / n) (-(a * b) / n) (a * b) a (j + 1)) :=
    (summable_nat_add_iff 1).2 hs
  unfold positiveSeries
  rw [tsum_eq_zero_add' hsTail]
  change positiveTerm (-1 / n) (-(a * b) / n) (a * b) a 0 +
      (∑' j : ℕ,
        positiveTerm (-1 / n) (-(a * b) / n) (a * b) a (j + 1)) = _
  rw [show positiveTerm (-1 / n) (-(a * b) / n) (a * b) a 0 = 1 by
    simp [positiveTerm]]
  congr 1
  unfold firstSeries
  rw [← tsum_mul_left]
  exact tsum_congr (positiveTerm_succ_specialization h hden)

/-- The negative half of `1ψ1` is `(n+1)` times Ramanujan's second Lambert
tail, already indexed by `j+1`. -/
theorem negativeSeries_specialization {a b n : ℂ}
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    negativeSeries (-1 / n) (-(a * b) / n) (a * b) a =
      (n + 1) * secondSeries a b n := by
  unfold negativeSeries secondSeries
  rw [← tsum_mul_left]
  exact tsum_congr (negativeTerm_specialization h hden)

/-- The specialized `1ψ1` product is exactly Ramanujan's printed
four-over-four infinite-product quotient. -/
theorem productValue_specialization {a b n : ℂ}
    (h : correctedDomain a b n) :
    productValue (-1 / n) (-(a * b) / n) (a * b) a =
      sourceProduct a b n := by
  have ha := h.2.2.1
  have hb := h.2.2.2.1
  have hn := h.2.2.2.2
  have hBA : (-(a * b) / n) / (-1 / n) = a * b := by
    field_simp [hn]
  have hAz : (-1 / n) * a = -a / n := by
    field_simp [hn]
  have hQAz : (a * b) / (-a / n) = -(b * n) := by
    field_simp [ha, hn]
  have hQA : (a * b) / (-1 / n) = -(n * (a * b)) := by
    field_simp [hn]
  have hBAz : (-(a * b) / n) / (-a / n) = b := by
    field_simp [ha, hn]
  unfold productValue sourceProduct
  rw [hBA, hAz, hQAz, hQA, hBAz]
  ring

/-! ## Corrected identity and source relation -/

/-- The complete bridge certificate exposes the bilateral split and the
exact product normalization used in the formal proof. -/
theorem specializationBridges (a b n : ℂ)
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    positiveSeries (-1 / n) (-(a * b) / n) (a * b) a =
        1 + (n + 1) * firstSeries a b n ∧
      negativeSeries (-1 / n) (-(a * b) / n) (a * b) a =
        (n + 1) * secondSeries a b n ∧
      productValue (-1 / n) (-(a * b) / n) (a * b) a =
        sourceProduct a b n := by
  exact ⟨positiveSeries_specialization h hden,
    negativeSeries_specialization h hden,
    productValue_specialization h⟩

/-- Entry 3.3.2 on its actual analytic regular locus.  The proof is a direct
elementary `1ψ1` specialization and avoids the source book's intervening
theta quotient and Jacobi triple-product calculation. -/
theorem correctedIdentity (a b n : ℂ)
    (h : correctedDomain a b n) (hden : DenominatorAdmissible a b n) :
    statement a b n := by
  have hpsi := onePsiOne (specializedDomain h) (specializedDenominators h hden)
  rw [positiveSeries_specialization h hden,
    negativeSeries_specialization h hden,
    productValue_specialization h] at hpsi
  unfold statement
  calc
    sourceProduct a b n =
        1 + (n + 1) * firstSeries a b n +
          (n + 1) * secondSeries a b n := hpsi.symm
    _ = 1 + (n + 1) * (firstSeries a b n + secondSeries a b n) := by ring

end RNotes.PartII.Chapter03.Entry_3_3_2


