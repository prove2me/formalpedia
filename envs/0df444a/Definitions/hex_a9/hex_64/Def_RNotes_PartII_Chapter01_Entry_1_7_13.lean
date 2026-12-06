-- Prove2me | Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
-- name    : RNotes_PartII_Chapter01_Entry_1_7_13
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:33:31.03842+00:00
-- url     : https://prove2.me/theorems/a9640c8d-2df4-5fe7-a75a-ce132bc79785
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_7_13
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_7_13` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 26 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_7_13 of the rnote repository at 10f18208.

import Definitions.hex_cd.hex_e5.Def_RNotes_PartII_Chapter01_Entry_1_7_12

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.7.13

Entry 1.7.13, notebook page 35 and printed pages 37--38, states

    sum n>=0 (-q^2;q^2)_n q^(n^2) / (q;q)_(2n+1)
      = phi(-q^2) / phi(-q).

The source obtains the identity from (1.2.9), with base `q^2` and parameters
`a=-q/t`, `b=-q^2`, and `c=q^3`, by letting `t` tend to zero.  The resulting
intermediate series has denominator
`(q^2;q^2)_n (q^3;q^2)_n` and product value
`(-q;q^2)_infinity/(q;q^2)_infinity` after the initial factor `1-q` is
absorbed.

We prove the same intermediate evaluation without a parameter limit.  Entry
1.3.2, specialized directly at `a=q^{-1}`, `b=q`, and base `q^2`, has exactly
the required summand: its triangular power cancels the inverse linear power
to leave `q^(n^2)`.  Finite-prefix factorization converts the printed odd
Euler denominator to the specialized denominator, and even--odd product
splitting converts the resulting product quotient to `phi(-q^2)/phi(-q)`.
Thus the formal proof is an elementary alternative to the source's limiting
argument, not merely a transcription of it.
-/

namespace RNotes.PartII.Chapter01.Entry_1_7_13

open RNotes

/-- The chapter-wide analytic hypothesis.  It guarantees convergence of all
q-products and q-series below and rules out every finite Euler zero that
would otherwise make the printed summand ambiguous. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The `n`th summand printed in Entry 1.7.13.  The numerator is a finite
product over even powers with a negative parameter; the denominator is the
first `2n+1` factors of Euler's product. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q q (2 * n + 1)

/-- The analytic left side of the notebook identity.  Its absolute
summability is proved below by comparison with the specialized Entry 1.3.2
series; it is not an implicit assumption in the statement. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The exact source assertion in the repository's notation
`phiNeg q = phi(-q)`. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q = Entry_1_4_9.phiNeg (q ^ 2) / Entry_1_4_9.phiNeg q

/-! ## Direct specialization of Entry 1.3.2 -/

/-- The intermediate q-Gauss summand displayed by the source after its
parameter limit.  We isolate it because the elementary proof identifies it
directly with a specialization of Entry 1.3.2. -/
noncomputable def gaussTerm (q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n)

/-- The intermediate series whose product evaluation replaces the source's
limiting application of (1.2.9). -/
noncomputable def gaussSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, gaussTerm q n

/-- The specialized printed term of Entry 1.3.2 is exactly `gaussTerm`.
The only nontrivial calculation is
`q^{-n} q^{n(n+1)} = q^{n^2}`; this explains structurally why the inverse
parameter `a=q^{-1}` produces Ramanujan's square exponent. -/
theorem specialized_literalTerm_eq_gaussTerm
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    Entry_1_3_2.literalTerm q⁻¹ q (q ^ 2) n = gaussTerm q n := by
  have hparameter : -q / q⁻¹ = -(q ^ 2) := by
    field_simp [hq0]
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
  unfold Entry_1_3_2.literalTerm gaussTerm
  rw [hparameter, show q * q ^ 2 = q ^ 3 by ring]
  calc
    RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n * (q⁻¹) ^ n *
          (q ^ 2) ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) =
        RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n *
            ((q⁻¹) ^ n *
              (q ^ 2) ^ RNotesQseries.triangular n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) := by ring
    _ = RNotes.Upstream.finiteQPoch (-q ^ 2) (q ^ 2) n * q ^ (n ^ 2) /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n) := by
      rw [hpower]

/-- On the nonzero part of the chapter disk, the polynomial continuation
used by Entry 1.3.2 has the same terms as `gaussSeries`.  This transfers both
the elementary product identity and its convergence certificate to the
intermediate series. -/
theorem specialized_series_eq_gaussSeries
    (q : ℂ) (hq0 : q ≠ 0) :
    Entry_1_3_2.series q⁻¹ q (q ^ 2) = gaussSeries q := by
  rw [Entry_1_3_2.series, gaussSeries]
  apply tsum_congr
  intro n
  rw [← Entry_1_3_2.literalTerm_eq_extendedTerm q⁻¹ q (q ^ 2)
    (inv_ne_zero hq0)]
  exact specialized_literalTerm_eq_gaussTerm q hq0 n

/-- Squaring the base preserves the chapter domain.  This small bridge is
used by every invocation of Entry 1.3.2 and every base-`q^2` product below. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/-- The shifted denominator `(q^3;q^2)_n` in the intermediate series never
vanishes on the chapter disk.  Consequently the specialized Entry 1.3.2
series retains the ordinary quotient meaning of every summand. -/
theorem specialized_denominator_admissible
    (q : ℂ) (hq : chapterDomain q) :
    Entry_1_3_2.DenominatorAdmissible q (q ^ 2) := by
  have hq2 := norm_sq_lt_one q hq
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  intro n
  simpa [show q * q ^ 2 = q ^ 3 by ring] using
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 3) (q ^ 2) hq3 hq2 n

/-- For nonzero `q`, the intermediate series is absolutely summable because
it is termwise equal to the convergent specialization of Entry 1.3.2.  This
is the analytic certificate behind all later manipulations of its tsum. -/
theorem gaussTerm_summable_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (gaussTerm q) := by
  have hliteral := Entry_1_3_2.literalTerm_summable q⁻¹ q (q ^ 2)
    (norm_sq_lt_one q hq) (inv_ne_zero hq0)
    (specialized_denominator_admissible q hq)
  exact hliteral.congr fun n => specialized_literalTerm_eq_gaussTerm q hq0 n

/-- The intermediate product evaluation obtained from Entry 1.3.2:
`(-q;q^2)_infinity = (q^3;q^2)_infinity * gaussSeries q`.
This is the elementary substitute for the source's `t -> 0` application of
(1.2.9); no interchange with a parameter limit is needed. -/
theorem gaussProductIdentity_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-q) (q ^ 2) =
      qPochhammerInfinity (q ^ 3) (q ^ 2) * gaussSeries q := by
  have hcross := Entry_1_3_2.crossMultiplied q⁻¹ q (q ^ 2)
    (norm_sq_lt_one q hq) (inv_ne_zero hq0)
    (specialized_denominator_admissible q hq)
  rw [Entry_1_3_2.crossMultipliedStatement] at hcross
  rw [specialized_series_eq_gaussSeries q hq0] at hcross
  convert hcross using 1 <;> (try rfl) <;> field_simp [hq0]

/-! ## Finite and infinite first-factor bridges -/

/-- Splitting the odd finite product after its first factor gives
`(q;q^2)_(n+1) = (1-q)(q^3;q^2)_n`.  This is the finite shift that exposes
the intermediate denominator inside the source's `(q;q)_(2n+1)`. -/
theorem finite_odd_prefix_shift (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q (q ^ 2) (n + 1) =
      (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  have hsplit := finiteQPoch_add q (q ^ 2) 1 n
  rw [show 1 + n = n + 1 by omega, pow_one,
    show q * q ^ 2 = q ^ 3 by ring] at hsplit
  simpa [RNotes.Upstream.finiteQPoch_succ] using hsplit

/-- The source denominator factors into its initial term, even factors, and
remaining odd factors:
`(q;q)_(2n+1)=(1-q)(q^2;q^2)_n(q^3;q^2)_n`.
This identity is the exact finite bridge between `leftTerm` and `gaussTerm`. -/
theorem finite_source_denominator_factorization (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q (2 * n + 1) =
      (1 - q) * RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  rw [Entry_1_7_12.finite_euler_odd_length,
    finite_odd_prefix_shift]
  ring

/-- Each printed summand is `1/(1-q)` times the intermediate q-Gauss
summand.  Nonvanishing of the two finite products is proved from the norm
bounds, so this quotient simplification has no hidden cancellation. -/
theorem leftTerm_eq_inv_mul_gaussTerm
    (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    leftTerm q n = (1 - q)⁻¹ * gaussTerm q n := by
  have hq2 := norm_sq_lt_one q hq
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hone : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    subst q
    norm_num [chapterDomain] at hq
  have heven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hodd :=
    Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 3) (q ^ 2) hq3 hq2 n
  unfold leftTerm gaussTerm
  rw [finite_source_denominator_factorization]
  field_simp [hone, heven, hodd]

/-- Away from the zero base, the printed series is absolutely summable.
This follows by scaling the absolutely summable intermediate series by the
single harmless factor `(1-q)^{-1}`. -/
theorem leftTerm_summable_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Summable (leftTerm q) := by
  apply ((gaussTerm_summable_of_ne_zero q hq hq0).mul_left (1 - q)⁻¹).congr
  intro n
  exact (leftTerm_eq_inv_mul_gaussTerm q n hq).symm

/-- Summing the termwise finite-factor identity gives the source's
intermediate relation
`leftSeries q = (1-q)^{-1} * gaussSeries q`. -/
theorem leftSeries_eq_inv_mul_gaussSeries
    (q : ℂ) (hq : chapterDomain q) :
    leftSeries q = (1 - q)⁻¹ * gaussSeries q := by
  rw [leftSeries, gaussSeries, ← tsum_mul_left]
  exact tsum_congr fun n => leftTerm_eq_inv_mul_gaussTerm q n hq

/-- The base-`q^2` odd product splits off its first factor:
`(q;q^2)_infinity=(1-q)(q^3;q^2)_infinity`.  This is the infinite analogue
of `finite_odd_prefix_shift` and absorbs the same factor in the series. -/
theorem oddProduct_split_initial (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) =
      (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) (norm_sq_lt_one q hq) 1
  simpa [RNotes.Upstream.finiteQPoch_succ,
    show q * q ^ 2 = q ^ 3 by ring] using hsplit

/-! ## Boundary value and source-series evaluation -/

/-- At the zero base every positive-index source summand vanishes.  Recording
this boundary behavior explicitly lets the final theorem cover the entire
open disk even though the elementary Entry 1.3.2 specialization uses
`q^{-1}` away from zero. -/
@[simp] theorem leftTerm_zero_succ (n : ℕ) :
    leftTerm 0 (n + 1) = 0 := by
  unfold leftTerm
  have hexponent : 0 < (n + 1) ^ 2 := by positivity
  rw [zero_pow hexponent.ne']
  ring

/-- The zero-base source series consists only of its constant term. -/
@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_zero_succ n

/-- The printed source series is absolutely summable on the full chapter
domain.  The nonzero case inherits summability from Entry 1.3.2; the zero
case is the one-term series isolated by `leftTerm_zero_succ`. -/
theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_zero_succ n
  · exact leftTerm_summable_of_ne_zero q hq hq0

/-- The source series equals the odd-product quotient that appears at the
end of the book's limiting calculation.  Our proof reaches it through the
elementary Entry 1.3.2 specialization and the matching finite/infinite
first-factor splittings. -/
theorem sourceTransformation (q : ℂ) (hq : chapterDomain q) :
    leftSeries q =
      qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    simp [qPochhammerInfinity, qPochhammerFactor]
  · have hq2 := norm_sq_lt_one q hq
    have hone : 1 - q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      subst q
      norm_num [chapterDomain] at hq
    have hodd0 : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
    apply (eq_div_iff hodd0).2
    rw [leftSeries_eq_inv_mul_gaussSeries q hq,
      oddProduct_split_initial q hq]
    calc
      ((1 - q)⁻¹ * gaussSeries q) *
            ((1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2)) =
          qPochhammerInfinity (q ^ 3) (q ^ 2) * gaussSeries q := by
        field_simp [hone]
      _ = qPochhammerInfinity (-q) (q ^ 2) :=
        (gaussProductIdentity_of_ne_zero q hq hq0).symm

/-! ## Theta quotient and source theorem -/

/-- The odd-product quotient is the theta quotient
`phi(-q^2)/phi(-q)`.  The proof uses only Entry 1.4.9 and even--odd splitting
of Euler products, making the final product algebra independent of the
series evaluation above. -/
theorem productRatio_eq_phiRatio (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2) =
      Entry_1_4_9.phiNeg (q ^ 2) / Entry_1_4_9.phiNeg q := by
  have hq2 := norm_sq_lt_one q hq
  have hpositive := qPochhammerInfinity_even_odd q q hq
  have hnegative := qPochhammerInfinity_even_odd (-q) q hq
  have hpositive' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    simpa [pow_two] using hpositive
  have hnegative' :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    simpa [show (-q) * q = -(q ^ 2) by ring] using hnegative
  have hqOdd0 : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hnegOdd0 : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  have hqEven0 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  have hnegEven0 : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q ^ 2) (q ^ 2)
      (by simpa using hq2) hq2
  rw [Entry_1_4_9.phiNeg_eq_product_quotient q hq,
    Entry_1_4_9.phiNeg_eq_product_quotient (q ^ 2) hq2,
    hpositive', hnegative']
  field_simp [hqOdd0, hnegOdd0, hqEven0, hnegEven0]

/-- The denominator `phi(-q)` in the printed quotient is nonzero throughout
the chapter disk.  This follows from its Euler-product quotient, whose two
products are both nonzero there. -/
theorem phiNeg_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Entry_1_4_9.phiNeg q ≠ 0 := by
  rw [Entry_1_4_9.phiNeg_eq_product_quotient q hq]
  exact div_ne_zero
    (eulerPochhammerInfinity_ne_zero q hq)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q
      (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq)

/-- The source-fidelity certificate records the two displayed stages of the
book's proof and the elementary replacement used here.  The first conjunct
is the specialized Entry 1.3.2 product identity replacing the source's
parameter limit; the second is the exact product/theta simplification in the
printed argument. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (q ^ 3) (q ^ 2) * gaussSeries q ∧
      qPochhammerInfinity (-q) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2) =
        Entry_1_4_9.phiNeg (q ^ 2) / Entry_1_4_9.phiNeg q :=
  ⟨gaussProductIdentity_of_ne_zero q hq hq0,
    productRatio_eq_phiRatio q hq⟩

/-- Entry 1.7.13 on the full chapter domain.  The proof composes the
elementary series-to-product transformation with the theta product ratio;
`phiNeg_ne_zero` separately certifies that the printed quotient has its
ordinary analytic meaning. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [statement, sourceTransformation q hq,
    productRatio_eq_phiRatio q hq]

end RNotes.PartII.Chapter01.Entry_1_7_13


