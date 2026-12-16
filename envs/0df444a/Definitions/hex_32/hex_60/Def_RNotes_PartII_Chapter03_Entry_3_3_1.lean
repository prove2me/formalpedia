-- Prove2me | Definitions.hex_32.hex_60.Def_RNotes_PartII_Chapter03_Entry_3_3_1
-- name    : RNotes_PartII_Chapter03_Entry_3_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:37:52.406726+00:00
-- url     : https://prove2.me/theorems/3260f0ae-2e97-5408-b48a-94bacdfc8a79
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_3_1
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_3_1 of the rnote repository at ff7e780a.

import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.3.1

Ramanujan obtains this two-series identity by specializing his bilateral
`1ψ1` summation at base `q²`, splitting the integer index into its
nonnegative and negative parts, and multiplying by `1/(1-aq)`.  The formal
proof follows that architecture, but supplies the preceding file's complete
elementary proof of `1ψ1` from two q-binomial expansions and q-Gauss.

The printed annulus condition does not by itself exclude poles in the two
finite denominator families.  The faithful theorem therefore keeps the
printed inequalities and states finite-prefix admissibility separately.
-/

namespace RNotes.PartII.Chapter03.Entry_3_3_1

open RNotes
open RamanujanOnePsiOne

/-! ## Source statement -/

/-- The inequalities explicitly printed with Entry 3.3.1, before ordinary
quotient and denominator regularity are made explicit. -/
def printedAnnulus (a b c q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * b * q ^ 2 / c‖ < ‖b * q‖ ∧ ‖b * q‖ < 1

/-- The annulus printed with Entry 3.3.1:
`|abq²/c| < |bq| < 1`, together with the chapter convention `|q|<1`.
The ordinary quotient notation also requires `a,b,c,q` to be nonzero. -/
def sourceDomain (a b c q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * b * q ^ 2 / c‖ < ‖b * q‖ ∧ ‖b * q‖ < 1 ∧
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ q ≠ 0

/-- The two finite denominator families occurring in the printed summands.
Using all prefixes rather than only positive lengths is equivalent, since
the zeroth prefix is `1`, and makes shift lemmas reusable. -/
def DenominatorAdmissible (a b c q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (b * q / c) (q ^ 2) n ≠ 0)

/-- The printed annulus alone does not exclude poles.  At
`(a,b,c,q)=(2,1,2,1/2)` the annulus is strict, but the first denominator
starts with `(1-aq)=0`. -/
theorem printedAnnulus_not_denominatorAdmissible :
    ∃ a b c q : ℂ,
      printedAnnulus a b c q ∧ ¬ DenominatorAdmissible a b c q := by
  refine ⟨2, 1, 2, 1 / 2, ?_, ?_⟩
  · norm_num [printedAnnulus, Complex.norm_real]
  · intro h
    have hpole := h.1 1
    norm_num [Upstream.finiteQPoch] at hpole

/-- The first unilateral summand in Entry 3.3.1. -/
noncomputable def firstTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (c * q / b) (q ^ 2) n * (b * q) ^ n /
    Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1)

/-- The first unilateral series in Entry 3.3.1. -/
noncomputable def firstSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a b c q n

/-- The second unilateral summand in Entry 3.3.1.  It comes from the
bilateral index `-(n+1)` after negative q-Pochhammer indices are eliminated. -/
noncomputable def secondTerm (a b c q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (q / a) (q ^ 2) n * (a * q) ^ n /
    (Upstream.finiteQPoch (b * q / c) (q ^ 2) (n + 1) * c ^ (n + 1))

/-- The second unilateral series in Entry 3.3.1. -/
noncomputable def secondSeries (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, secondTerm a b c q n

/-- The four-over-four product after the visible factor `1-c⁻¹` is removed. -/
noncomputable def sourceProduct (a b c q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 2 / c) (q ^ 2) *
      qPochhammerInfinity (a * b * q ^ 2 / c) (q ^ 2) *
      qPochhammerInfinity (q ^ 2) (q ^ 2) *
      qPochhammerInfinity (c * q ^ 2) (q ^ 2) /
    (qPochhammerInfinity (a * q / c) (q ^ 2) *
      qPochhammerInfinity (b * q / c) (q ^ 2) *
      qPochhammerInfinity (a * q) (q ^ 2) *
      qPochhammerInfinity (b * q) (q ^ 2))

/-- Entry 3.3.1 exactly in its two-unilateral-series presentation. -/
noncomputable def statement (a b c q : ℂ) : Prop :=
  firstSeries a b c q - secondSeries a b c q =
    (1 - c⁻¹) * sourceProduct a b c q

/-- The denominator-cleared form produced directly by `1ψ1`, before the
initial factor `1-aq` is canceled. -/
noncomputable def crossMultipliedStatement (a b c q : ℂ) : Prop :=
  (1 - a * q) * (firstSeries a b c q - secondSeries a b c q) =
    (1 - a * q) * ((1 - c⁻¹) * sourceProduct a b c q)

/-! ## Specialization of the reusable `1ψ1` theorem -/

/-- The printed annulus implies `|aq/c|<1` after canceling the nonzero factor
`|bq|`; this is the inner-radius condition for `1ψ1`. -/
theorem norm_aq_div_c_lt_one {a b c q : ℂ} (h : sourceDomain a b c q) :
    ‖a * q / c‖ < 1 := by
  rcases h with ⟨_hqnorm, hinner, _houter, _ha, hb, hc, hq⟩
  have hbq : ‖b * q‖ > 0 := norm_pos_iff.mpr (mul_ne_zero hb hq)
  have hfactor : a * b * q ^ 2 / c = (a * q / c) * (b * q) := by
    field_simp [hc]
  rw [hfactor, norm_mul] at hinner
  nlinarith [norm_nonneg (a * q / c)]

/-- The source parameters satisfy the reusable `1ψ1` domain after the
specialization `(A,B,Q,z)=(cq/b, aq³, q², bq)`. -/
theorem specializedDomain {a b c q : ℂ} (h : sourceDomain a b c q) :
    RamanujanOnePsiOne.Domain (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) := by
  rcases h with ⟨hqnorm, hinner, houter, ha, hb, hc, hq⟩
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqnorm (by norm_num)
  refine ⟨hQ, houter, ?_, ?_, ?_, ?_, ?_⟩
  · have heq :
        a * q ^ 3 / ((c * q / b) * (b * q)) = a * q / c := by
      field_simp [hb, hc, hq]
    rw [heq]
    exact norm_aq_div_c_lt_one ⟨hqnorm, hinner, houter, ha, hb, hc, hq⟩
  · exact div_ne_zero (mul_ne_zero hc hq) hb
  · exact mul_ne_zero ha (pow_ne_zero 3 hq)
  · exact pow_ne_zero 2 hq
  · exact mul_ne_zero hb hq

/-- Source denominator admissibility supplies the two denominator families
needed by the generic `1ψ1` theorem.  The first family is shifted once from
`(aq;q²)_n` to `(aq³;q²)_n`. -/
theorem specializedDenominators {a b c q : ℂ}
    (hsource : sourceDomain a b c q)
    (h : DenominatorAdmissible a b c q) :
    RamanujanOnePsiOne.DenominatorAdmissible
      (c * q / b) (a * q ^ 3) (q ^ 2) := by
  constructor
  · have hshift := finiteQPoch_shift_ne_zero (a * q) (q ^ 2) h.1
    intro n
    convert hshift n using 2 <;> (try rfl) <;> ring
  · intro n
    have hb := hsource.2.2.2.2.1
    have hc := hsource.2.2.2.2.2.1
    have hq := hsource.2.2.2.2.2.2
    convert h.2 n using 2 <;> (try rfl) <;> field_simp [hb, hc, hq]

/-! ## Termwise recovery of Ramanujan's two series -/

/-- The nonnegative bilateral coefficient is `(1-aq)` times the first
printed summand; the factor comes from splitting `(aq;q²)_(n+1)`. -/
theorem positiveTerm_specialization {a b c q : ℂ}
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q)
    (n : ℕ) :
    positiveTerm (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) n =
      (1 - a * q) * firstTerm a b c q n := by
  have hsplit :
      Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) =
        (1 - a * q) * Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n := by
    calc
      Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) =
          Upstream.finiteQPoch (a * q) (q ^ 2) (1 + n) := by congr 1 <;> omega
      _ = Upstream.finiteQPoch (a * q) (q ^ 2) 1 *
          Upstream.finiteQPoch ((a * q) * (q ^ 2) ^ 1) (q ^ 2) n :=
        finiteQPoch_add (a * q) (q ^ 2) 1 n
      _ = (1 - a * q) * Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n := by
        have hparam : (a * q) * (q ^ 2) ^ 1 = a * q ^ 3 := by ring
        rw [hparam]
        simp [Upstream.finiteQPoch]
  have hdenSource := hden.1 (n + 1)
  have hdenShift := (specializedDenominators h hden).1 n
  have hdenShiftComm :
      Upstream.finiteQPoch (q ^ 3 * a) (q ^ 2) n ≠ 0 := by
    simpa [mul_comm] using hdenShift
  have hfactor : 1 - a * q ≠ 0 := by
    rw [hsplit] at hdenSource
    exact left_ne_zero_of_mul hdenSource
  have hfactorComm : 1 - q * a ≠ 0 := by
    simpa [mul_comm] using hfactor
  unfold positiveTerm firstTerm
  rw [hsplit]
  field_simp [hfactor, hfactorComm, hdenSource, hdenShift, hdenShiftComm]

/-- The negative bilateral coefficient is `-(1-aq)` times the second
printed summand.  The sign is the finite identity
`(1-1/(aq)) aq = -(1-aq)`. -/
theorem negativeTerm_specialization {a b c q : ℂ}
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q)
    (n : ℕ) :
    negativeTerm (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) n =
      -(1 - a * q) * secondTerm a b c q n := by
  have ha := h.2.2.2.1
  have hb := h.2.2.2.2.1
  have hc := h.2.2.2.2.2.1
  have hq := h.2.2.2.2.2.2
  have hdenSecond := hden.2 (n + 1)
  have hparam : (1 / (a * q)) * (q ^ 2) = q / a := by
    field_simp [ha, hq]
  have hsplit :
      Upstream.finiteQPoch (1 / (a * q)) (q ^ 2) (n + 1) =
        (1 - 1 / (a * q)) *
          Upstream.finiteQPoch (q / a) (q ^ 2) n := by
    calc
      Upstream.finiteQPoch (1 / (a * q)) (q ^ 2) (n + 1) =
          Upstream.finiteQPoch (1 / (a * q)) (q ^ 2) (1 + n) := by
            congr 1 <;> omega
      _ = Upstream.finiteQPoch (1 / (a * q)) (q ^ 2) 1 *
          Upstream.finiteQPoch ((1 / (a * q)) * (q ^ 2) ^ 1) (q ^ 2) n :=
        finiteQPoch_add (1 / (a * q)) (q ^ 2) 1 n
      _ = (1 - 1 / (a * q)) *
          Upstream.finiteQPoch (q / a) (q ^ 2) n := by
        simp only [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero,
          one_mul, pow_zero, mul_one, pow_one]
        rw [hparam]
  have hQB : q ^ 2 / (a * q ^ 3) = 1 / (a * q) := by
    field_simp [ha, hq]
  have hQA : q ^ 2 / (c * q / b) = b * q / c := by
    field_simp [hb, hc, hq]
  have hX : a * q ^ 3 / ((c * q / b) * (b * q)) = a * q / c := by
    field_simp [hb, hc, hq]
  unfold negativeTerm secondTerm
  rw [hQB, hQA, hX, hsplit]
  simp only [div_pow]
  field_simp [ha, hb, hc, hq, hdenSecond, pow_ne_zero (n + 1) hc]
  ring

/-- Summing the positive term bridge recovers the first printed series. -/
theorem positiveSeries_specialization {a b c q : ℂ}
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    positiveSeries (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
      (1 - a * q) * firstSeries a b c q := by
  unfold positiveSeries firstSeries
  rw [← tsum_mul_left]
  exact tsum_congr (positiveTerm_specialization h hden)

/-- Summing the negative term bridge recovers minus the second printed
series with the same common factor. -/
theorem negativeSeries_specialization {a b c q : ℂ}
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    negativeSeries (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
      -(1 - a * q) * secondSeries a b c q := by
  unfold negativeSeries secondSeries
  rw [← tsum_mul_left]
  exact tsum_congr (negativeTerm_specialization h hden)

/-! ## Infinite-product normalization and capstone -/

set_option maxHeartbeats 1000000 in

/-- One-step product splitting at `1/c` and `aq` converts the generic
`1ψ1` product into `(1-aq)(1-c⁻¹)` times Ramanujan's printed product. -/
theorem productValue_specialization {a b c q : ℂ}
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    productValue (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
      (1 - a * q) * ((1 - c⁻¹) * sourceProduct a b c q) := by
  have hQ : ‖q ^ 2‖ < 1 := (specializedDomain h).1
  have hsplitC := qPochhammerInfinity_one_step (c⁻¹) (q ^ 2) hQ
  have hsplitA := qPochhammerInfinity_one_step (a * q) (q ^ 2) hQ
  have hsplitC' :
      qPochhammerInfinity c⁻¹ (q ^ 2) =
        (1 - c⁻¹) * qPochhammerInfinity (q ^ 2 / c) (q ^ 2) := by
    convert hsplitC using 1 <;> (try rfl) <;> field_simp [h.2.2.2.2.2.1]
  have hsplitA' :
      qPochhammerInfinity (a * q) (q ^ 2) =
        (1 - a * q) * qPochhammerInfinity (a * q ^ 3) (q ^ 2) := by
    convert hsplitA using 1 <;> (try rfl) <;> ring
  have hdenAinf : qPochhammerInfinity (a * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q) (q ^ 2) hQ hden.1
  have hdenBinf : qPochhammerInfinity (b * q / c) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (b * q / c) (q ^ 2) hQ hden.2
  have hBQinf : qPochhammerInfinity (b * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) (q ^ 2) h.2.2.1 hQ
  have hAQcinf : qPochhammerInfinity (a * q / c) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (a * q / c) (q ^ 2) (norm_aq_div_c_lt_one h) hQ
  rw [hsplitA'] at hdenAinf
  have hfactorA : 1 - a * q ≠ 0 := left_ne_zero_of_mul hdenAinf
  have hAshiftInf : qPochhammerInfinity (a * q ^ 3) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul hdenAinf
  have hAshiftInfComm : qPochhammerInfinity (q ^ 3 * a) (q ^ 2) ≠ 0 := by
    simpa [mul_comm] using hAshiftInf
  have hfactorAComm : 1 - q * a ≠ 0 := by
    simpa [mul_comm] using hfactorA
  have hBdenParam : b * q / c = q * b * c⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  have hBQparam : b * q = q * b := by ring
  have hACdenParam : a * q / c = q * a * c⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  have hBdenInfNorm : qPochhammerInfinity (q * b * c⁻¹) (q ^ 2) ≠ 0 := by
    simpa [hBdenParam] using hdenBinf
  have hBQinfNorm : qPochhammerInfinity (q * b) (q ^ 2) ≠ 0 := by
    simpa [hBQparam] using hBQinf
  have hACinfNorm : qPochhammerInfinity (q * a * c⁻¹) (q ^ 2) ≠ 0 := by
    simpa [hACdenParam] using hAQcinf
  have hBAparam :
      a * q ^ 3 / (c * q / b) = a * b * q ^ 2 / c := by
    field_simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  have hAz : (c * q / b) * (b * q) = c * q ^ 2 := by
    field_simp [h.2.2.2.2.1]
  have hQAz : q ^ 2 / ((c * q / b) * (b * q)) = c⁻¹ := by
    field_simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  have hBAz : a * q ^ 3 / ((c * q / b) * (b * q)) = a * q / c := by
    field_simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  have hQA : q ^ 2 / (c * q / b) = b * q / c := by
    field_simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  unfold productValue sourceProduct
  rw [hBAparam, hQAz, hBAz, hAz, hQA]
  rw [hsplitC', hsplitA']
  field_simp [hfactorA, hfactorAComm, hAshiftInf, hAshiftInfComm,
    hdenBinf, hBdenInfNorm, hBQinf, hBQinfNorm, hAQcinf, hACinfNorm]

/-- The direct specialization of `1ψ1` proves the source identity with its
initial `(1-aq)` factor still visible.  This is the algebraic core of the
printed instruction to multiply the bilateral summation by `1/(1-aq)`. -/
theorem crossMultipliedIdentity (a b c q : ℂ)
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    crossMultipliedStatement a b c q := by
  have hgeneric := onePsiOne (specializedDomain h) (specializedDenominators h hden)
  rw [positiveSeries_specialization h hden,
    negativeSeries_specialization h hden,
    productValue_specialization h hden] at hgeneric
  unfold crossMultipliedStatement
  linear_combination hgeneric

/-- This certificate records all three representation bridges used to turn
the generic bilateral summation into the two series and product printed by
Ramanujan. -/
theorem specializationBridges (a b c q : ℂ)
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    positiveSeries (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
        (1 - a * q) * firstSeries a b c q ∧
      negativeSeries (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
        -(1 - a * q) * secondSeries a b c q ∧
      productValue (c * q / b) (a * q ^ 3) (q ^ 2) (b * q) =
        (1 - a * q) * ((1 - c⁻¹) * sourceProduct a b c q) := by
  exact ⟨positiveSeries_specialization h hden,
    negativeSeries_specialization h hden,
    productValue_specialization h hden⟩

/-- Entry 3.3.1 follows by specializing the proved `1ψ1` theorem and
canceling the nonzero initial denominator factor `1-aq`.  This follows the
source's bilateral split while making every convergence and pole condition
explicit. -/
theorem entry_3_3_1 (a b c q : ℂ)
    (h : sourceDomain a b c q) (hden : DenominatorAdmissible a b c q) :
    statement a b c q := by
  have hcross := crossMultipliedIdentity a b c q h hden
  have hfactor : 1 - a * q ≠ 0 := by
    have hprefix := hden.1 1
    simpa [Upstream.finiteQPoch] using hprefix
  unfold statement
  apply (mul_left_cancel₀ hfactor)
  exact hcross

end RNotes.PartII.Chapter03.Entry_3_3_1


