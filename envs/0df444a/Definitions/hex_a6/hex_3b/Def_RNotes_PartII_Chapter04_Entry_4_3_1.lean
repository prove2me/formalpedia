-- Prove2me | Definitions.hex_a6.hex_3b.Def_RNotes_PartII_Chapter04_Entry_4_3_1
-- name    : RNotes_PartII_Chapter04_Entry_4_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:13:22.974882+00:00
-- url     : https://prove2.me/theorems/a63b02c0-2798-5a16-bf3b-e78862e78dfa
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_1
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 54 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_1 of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_9e.hex_e0.Def_RNotes_Foundation_VWPContinuation
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.3.1

Entry 4.3.1, notebook page 26 and printed page 89, is a limiting Bailey
identity.  The printed quantifier over arbitrary complex `a` and `b` omits
genuine even finite-product poles.  It also presents removable singularities
at `b = 0`, at odd zeros of `(a*q;q)_infinity`, and in the quotient form of
the very-well-poised factor.  The definitions below separate the literal
display from the polynomial numerator and shifted infinite tail used by the
corrected statement.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes

noncomputable section

theorem norm_sq_lt_one (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- The disk stated at the start of Chapter 4. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The source imposes no restrictions on `a` or `b`. -/
def printedDomain (_a _b q : ℂ) : Prop :=
  chapterDomain q

/-- The ordinary convergence disk together with every genuine left
denominator exclusion. -/
def correctedDomain (a _b q : ℂ) : Prop :=
  chapterDomain q ∧
    ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0

/-! ## Specialized Bailey coefficient -/

/-- The full Bailey alpha coefficient relative to `A = a*q`. Only even
indices occur; the odd vanishing is part of the coefficient itself. -/
noncomputable def entry431Alpha (a q : ℂ) (n : ℕ) : ℂ :=
  if n % 2 = 0 then
    entry431EvenAlphaNumerator a q (n / 2) /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n / 2)
  else
    0

@[simp] theorem entry431Alpha_even (a q : ℂ) (j : ℕ) :
    entry431Alpha a q (2 * j) =
      entry431EvenAlphaNumerator a q j /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) j := by
  have hmod : (2 * j) % 2 = 0 := by omega
  have hdiv : (2 * j) / 2 = j := by omega
  unfold entry431Alpha
  rw [if_pos hmod, hdiv]

@[simp] theorem entry431Alpha_odd (a q : ℂ) (j : ℕ) :
    entry431Alpha a q (2 * j + 1) = 0 := by
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  unfold entry431Alpha
  rw [if_neg hmod]

/-- The smaller locus on which every quotient in the printed display has
ordinary meaning. -/
def literalDomain (a b q : ℂ) : Prop :=
  chapterDomain q ∧ b ≠ 0 ∧
    qPochhammerInfinity (a * q) q ≠ 0 ∧
    ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q (2 * n) ≠ 0

/-- Homogeneous form of `(-a*q/b;q)_n*b^n`, continued polynomially to
`b = 0`. -/
noncomputable def H (a b q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch b (a * q) q n

/-- Ramanujan's exponent `5*n^2+n` on the right. -/
def sourceExponent (n : ℕ) : ℕ :=
  5 * n ^ 2 + n

/-- The infinite product remaining after the first `2*n` factors of
`(-b*q;q)_infinity` have been absorbed into the homogeneous numerator. -/
noncomputable def rightTail (b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q ^ (2 * n + 1)) q

/-- The odd part of the global denominator-clearing product. -/
noncomputable def oddAQInfinity (a q : ℂ) : ℂ :=
  qPochhammerInfinity (a * q ^ 3) (q ^ 2)

/-- The even tail left after canceling the first `n` genuine factors. -/
noncomputable def evenAQTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q ^ (2 * n + 2)) (q ^ 2)

/-- Polynomially continued left summand. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  H a b q n * q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)

/-- Corrected left series. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- Entire-in-`a,b` left summand obtained after canceling only the genuine
finite even prefix. -/
noncomputable def clearedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  H a b q n * q ^ RNotesQseries.triangular n *
      evenAQTail a q n * oddAQInfinity a q /
    Upstream.finiteQPoch q q n

/-- The globally regular left series used for parameter continuation. -/
noncomputable def clearedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a b q n

/-- Right summand after polynomial continuation of every removable source
quotient. -/
noncomputable def correctedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Chapter03.Entry_3_6_6.Watson.vwpContinuation
        (a * q) (q ^ 2) n *
      H a b q (2 * n) * a ^ n * q ^ sourceExponent n *
      rightTail b q n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- Corrected right series. -/
noncomputable def correctedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, correctedRightTerm a b q n

/-- The denominator-cleared normalization of Entry 4.3.1. -/
def correctedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q ^ 2) q * leftSeries a b q =
    correctedRightSeries a b q

/-- The left summand exactly as printed. -/
noncomputable def literalLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (Upstream.finiteQPoch (-a * q / b) q n * b ^ n) *
      q ^ RNotesQseries.triangular n /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)

/-- The printed left series. -/
noncomputable def literalLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalLeftTerm a b q n

/-- The inner right summand exactly as printed. -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      (Upstream.finiteQPoch (a * q) (q ^ 2) n *
        (1 - a * q ^ (4 * n + 1))) *
      (Upstream.finiteQPoch (-a * q / b) q (2 * n) * b ^ (2 * n)) *
      a ^ n * q ^ sourceExponent n /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-b * q) q (2 * n))

/-- The inner right series in the source display. -/
noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- The infinite-product quotient multiplying the printed right series. -/
noncomputable def literalPrefactor (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (-b * q) q /
    qPochhammerInfinity (a * q) q

/-- The source identity under ordinary quotient semantics. -/
def literalStatement (a b q : ℂ) : Prop :=
  literalLeftSeries a b q =
    literalPrefactor a b q * literalRightSeries a b q

/-- One printed right contribution after applying the corrected outer
normalization. -/
noncomputable def normalizedLiteralRightTerm
    (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q ^ 2) q *
    (literalPrefactor a b q * literalRightTerm a b q n)

@[simp] theorem finiteQPoch_one (x q : ℂ) :
    Upstream.finiteQPoch x q 1 = 1 - x := by
  simpa [Upstream.finiteQPoch_zero] using
    (Upstream.finiteQPoch_succ x q 0)

@[simp] theorem H_zero (a b q : ℂ) :
    H a b q 0 = 1 := by
  simp [H]

theorem H_succ (a b q : ℂ) (n : ℕ) :
    H a b q (n + 1) =
      H a b q n * (b + a * q ^ (n + 1)) := by
  unfold H
  rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ, pow_succ]
  ring

@[simp] theorem H_one (a b q : ℂ) :
    H a b q 1 = b + a * q := by
  rw [show 1 = 0 + 1 by omega, H_succ, H_zero]
  ring

theorem literalPoch_mul_pow_eq_H
    (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-a * q / b) q n * b ^ n =
      H a b q n := by
  unfold H
  convert
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (a * q) q hb n using 1 <;> (try rfl) <;> ring

/-- At `b=0`, the homogeneous numerator retains the finite limiting value
instead of using totalized division. -/
theorem H_zero_b (a q : ℂ) (n : ℕ) :
    H a 0 q n =
      a ^ n * q ^ RNotesQseries.triangular n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [H_succ, ih, RNotesQseries.triangular_succ,
        pow_succ, pow_add, Nat.succ_eq_add_one, pow_succ]
      ring

theorem literalLeftTerm_eq_leftTerm
    (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    literalLeftTerm a b q n = leftTerm a b q n := by
  unfold literalLeftTerm leftTerm
  rw [literalPoch_mul_pow_eq_H a b q hb n]

theorem literalLeftSeries_eq_leftSeries
    (a b q : ℂ) (hb : b ≠ 0) :
    literalLeftSeries a b q = leftSeries a b q := by
  exact tsum_congr (literalLeftTerm_eq_leftTerm a b q hb)

/-- A nonzero source infinite denominator forces every genuine even left
prefix to be nonzero. -/
theorem evenLeftDenominators_of_aqInfinity
    (a q : ℂ) (hq : chapterDomain q)
    (hinf : qPochhammerInfinity (a * q) q ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0 := by
  have hfinite :
      ∀ m : ℕ, Upstream.finiteQPoch (a * q) q m ≠ 0 := by
    intro m hm
    apply hinf
    rw [qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq m, hm]
    simp
  have hfactors :
      ∀ k : ℕ, qPochhammerFactor (a * q) q k ≠ 0 :=
    (finiteQPoch_ne_zero_iff_factors (a * q) q).mp hfinite
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  have harg :
      (a * q ^ 2) * (q ^ 2) ^ k =
        (a * q) * q ^ (2 * k + 1) := by
    calc
      (a * q ^ 2) * (q ^ 2) ^ k =
          (a * q ^ 2) * q ^ (2 * k) := by
            rw [(pow_mul q 2 k).symm]
      _ = (a * q) * q ^ (2 * k + 1) := by
            rw [pow_succ]
            ring
  simpa [qPochhammerFactor, harg] using hfactors (2 * k + 1)

theorem literalDomain_subset_correctedDomain
    (a b q : ℂ) (h : literalDomain a b q) :
    correctedDomain a b q := by
  exact ⟨h.1,
    evenLeftDenominators_of_aqInfinity a q h.1 h.2.2.1⟩

theorem correctedDomain_subset_printedDomain
    (a b q : ℂ) (h : correctedDomain a b q) :
    printedDomain a b q :=
  h.1

theorem correctedDomain_not_literalDomain :
    ∃ a b q : ℂ,
      correctedDomain a b q ∧ ¬literalDomain a b q := by
  refine ⟨0, 0, 0, ?_, ?_⟩
  · constructor
    · norm_num [chapterDomain]
    · intro n
      norm_num only [zero_mul, zero_pow, OfNat.ofNat_ne_zero]
      rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
      norm_num
  · intro h
    exact h.2.1 rfl

/-- The printed domain admits `a=4`, `q=1/2`, where the first genuine even
left denominator vanishes while its numerator remains nonzero. -/
theorem printedDomain_allows_genuine_left_pole :
    printedDomain 4 1 (1 / 2 : ℂ) ∧
      H 4 1 (1 / 2 : ℂ) 1 *
          (1 / 2 : ℂ) ^ RNotesQseries.triangular 1 ≠ 0 ∧
      Upstream.finiteQPoch
          (4 * (1 / 2 : ℂ) ^ 2)
          ((1 / 2 : ℂ) ^ 2) 1 = 0 := by
  constructor
  · norm_num [printedDomain, chapterDomain, Complex.norm_real]
  constructor
  · rw [H_one]
    norm_num [RNotesQseries.triangular]
  · rw [finiteQPoch_one]
    norm_num

theorem printedDomain_not_subset_correctedDomain :
    ∃ a b q : ℂ,
      printedDomain a b q ∧ ¬correctedDomain a b q := by
  refine ⟨4, 1, (1 / 2 : ℂ),
    printedDomain_allows_genuine_left_pole.1, ?_⟩
  intro h
  exact (h.2 1) printedDomain_allows_genuine_left_pole.2.2

/-- The source denominator `(a*q;q)_infinity` splits off the removable odd
factor `1-a*q`. -/
theorem aqInfinity_split
    (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (a * q) q =
      (1 - a * q) * qPochhammerInfinity (a * q ^ 2) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hq 1
  rw [finiteQPoch_one] at h
  convert h using 1 <;> (try rfl) <;> ring

/-- The numerator infinite product splits after the finite factor that
appears in the printed `n`th right summand. -/
theorem negBQInfinity_split
    (b q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity (-b * q) q =
      Upstream.finiteQPoch (-b * q) q (2 * n) *
        rightTail b q n := by
  unfold rightTail
  convert qPochhammerInfinity_eq_finite_mul_shift
    (-b * q) q hq (2 * n) using 1 <;> (try rfl)
  rw [pow_succ]
  ring

theorem negBQInfinity_div_eq_rightTail
    (b q : ℂ) (hq : chapterDomain q) (n : ℕ)
    (hden : Upstream.finiteQPoch (-b * q) q (2 * n) ≠ 0) :
    qPochhammerInfinity (-b * q) q /
        Upstream.finiteQPoch (-b * q) q (2 * n) =
      rightTail b q n := by
  rw [negBQInfinity_split b q hq n]
  exact mul_div_cancel_left₀ _ hden

/-- The global clearing product factors into the genuine even prefix and two
analytic tails. -/
theorem aq2Infinity_split_at
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity (a * q ^ 2) q =
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
        evenAQTail a q n * oddAQInfinity a q := by
  have hevenOdd := qPochhammerInfinity_even_odd (a * q ^ 2) q hq
  have heven := qPochhammerInfinity_eq_finite_mul_shift
    (a * q ^ 2) (q ^ 2) (norm_sq_lt_one q hq) n
  have hevenOdd' :
      qPochhammerInfinity (a * q ^ 2) q =
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
          oddAQInfinity a q := by
    unfold oddAQInfinity
    convert hevenOdd using 1 <;> (try rfl) <;> ring
  have heven' :
      qPochhammerInfinity (a * q ^ 2) (q ^ 2) =
        Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
          evenAQTail a q n := by
    unfold evenAQTail
    have htail :
        (a * q ^ 2) * (q ^ 2) ^ n =
          a * q ^ (2 * n + 2) := by
      rw [(pow_mul q 2 n).symm]
      calc
        (a * q ^ 2) * q ^ (2 * n) =
            a * (q ^ 2 * q ^ (2 * n)) := by ring
        _ = a * q ^ (2 + 2 * n) := by rw [pow_add]
        _ = a * q ^ (2 * n + 2) := by
          congr 2
          omega
    simpa only [htail] using heven
  rw [hevenOdd', heven']

/-- On the corrected domain, the source normalization cancels exactly the
genuine finite even prefix and no removable source factor is inverted. -/
theorem normalizedLeftTerm_eq_clearedLeftTerm
    (a b q : ℂ) (h : correctedDomain a b q) (n : ℕ) :
    qPochhammerInfinity (a * q ^ 2) q * leftTerm a b q n =
      clearedLeftTerm a b q n := by
  have haPoch := h.2 n
  unfold leftTerm clearedLeftTerm
  rw [aq2Infinity_split_at a q h.1 n]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hcancel :
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ haPoch
  calc
    _ = H a b q n * q ^ RNotesQseries.triangular n *
          evenAQTail a q n * oddAQInfinity a q *
          (Upstream.finiteQPoch q q n)⁻¹ *
          (Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
            (Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n)⁻¹) := by
      ring
    _ = _ := by
      rw [hcancel]
      ring

theorem normalizedLeftSeries_eq_clearedLeftSeries
    (a b q : ℂ) (h : correctedDomain a b q) :
    qPochhammerInfinity (a * q ^ 2) q * leftSeries a b q =
      clearedLeftSeries a b q := by
  unfold leftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (normalizedLeftTerm_eq_clearedLeftTerm a b q h)

/-- Division-free form of the printed very-well-poised factor, valid also
at its removable zero `a*q=1`. -/
theorem vwpPrintedFactor_bridge
    (a q : ℂ) (n : ℕ) :
    (1 - a * q) *
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) (q ^ 2) n =
      Upstream.finiteQPoch (a * q) (q ^ 2) n *
        (1 - a * q ^ (4 * n + 1)) := by
  cases n with
  | zero =>
      simp [Chapter03.Entry_3_6_6.Watson.vwpContinuation]
  | succ n =>
      have hshift := finiteQPoch_parameter_shift
        (a * q) (q ^ 2) n
      have hbase :
          (q ^ 2) ^ (2 * (n + 1)) = q ^ (4 * (n + 1)) := by
        calc
          (q ^ 2) ^ (2 * (n + 1)) =
              q ^ (2 * (2 * (n + 1))) := by
                rw [(pow_mul q 2 (2 * (n + 1))).symm]
          _ = q ^ (4 * (n + 1)) := by
                congr 1
                omega
      have hhigh :
          (a * q) * (q ^ 2) ^ (2 * (n + 1)) =
            a * q ^ (4 * (n + 1) + 1) := by
        rw [hbase, pow_succ]
        ring
      simp only [Chapter03.Entry_3_6_6.Watson.vwpContinuation]
      rw [Upstream.finiteQPoch_succ, hhigh]
      calc
        (1 - a * q) *
              ((1 - a * q ^ (4 * (n + 1) + 1)) *
                Upstream.finiteQPoch
                  ((a * q) * (q ^ 2)) (q ^ 2) n) =
            (1 - a * q ^ (4 * (n + 1) + 1)) *
              ((1 - a * q) *
                Upstream.finiteQPoch
                  ((a * q) * (q ^ 2)) (q ^ 2) n) := by
          ring
        _ = (1 - a * q ^ (4 * (n + 1) + 1)) *
              ((1 - (a * q) * (q ^ 2) ^ n) *
                Upstream.finiteQPoch (a * q) (q ^ 2) n) := by
          rw [hshift]
        _ = Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
              (1 - a * q ^ (4 * (n + 1) + 1)) := by
          rw [Upstream.finiteQPoch_succ]
          ring

@[simp] theorem leftTerm_zero (a b q : ℂ) :
    leftTerm a b q 0 = 1 := by
  simp [leftTerm]

theorem leftTerm_one (a b q : ℂ) :
    leftTerm a b q 1 =
      (b + a * q) * q /
        ((1 - q) * (1 - a * q ^ 2)) := by
  unfold leftTerm
  rw [H_one, finiteQPoch_one, finiteQPoch_one]
  norm_num [RNotesQseries.triangular]

@[simp] theorem literalRightTerm_zero (a b q : ℂ) :
    literalRightTerm a b q 0 = 1 - a * q := by
  simp [literalRightTerm, sourceExponent]

@[simp] theorem correctedRightTerm_zero (a b q : ℂ) :
    correctedRightTerm a b q 0 =
      qPochhammerInfinity (-b * q) q := by
  simp [correctedRightTerm, sourceExponent, rightTail,
    Chapter03.Entry_3_6_6.Watson.vwpContinuation]

/-- After applying the corrected outer normalization, each ordinary source
contribution equals the polynomial numerator with its shifted infinite tail.
The source infinite denominator is kept intact until genuine source
denominators have been cleared, so no removable factor is assumed nonzero. -/
theorem normalizedLiteralRightTerm_eq_correctedRightTerm
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    normalizedLiteralRightTerm a b q n =
      correctedRightTerm a b q n := by
  have hH := literalPoch_mul_pow_eq_H a b q h.2.1 (2 * n)
  have hA := aqInfinity_split a q h.1
  have hB := negBQInfinity_split b q h.1 n
  have hV := vwpPrintedFactor_bridge a q n
  have hAinf : qPochhammerInfinity (a * q) q ≠ 0 :=
    h.2.2.1
  have hD : Upstream.finiteQPoch (-b * q) q (2 * n) ≠ 0 :=
    h.2.2.2 n
  have hD' : Upstream.finiteQPoch (-(q * b)) q (n * 2) ≠ 0 := by
    convert hD using 1 <;> (try rfl) <;> ring
  have hE : Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (norm_sq_lt_one q h.1) n
  unfold normalizedLiteralRightTerm literalPrefactor literalRightTerm
    correctedRightTerm
  rw [hH, ← hV, hB]
  field_simp [hAinf, hD, hD', hE]
  rw [hA]
  let D : ℂ := Upstream.finiteQPoch (-(q * b)) q (n * 2)
  let X : ℂ :=
    a * a ^ n * q * q ^ sourceExponent n *
      qPochhammerInfinity (a * q ^ 2) q * rightTail b q n *
      Chapter03.Entry_3_6_6.Watson.vwpContinuation (a * q) (q ^ 2) n *
      H a b q (n * 2)
  let Y : ℂ :=
    a ^ n * q ^ sourceExponent n *
      qPochhammerInfinity (a * q ^ 2) q * rightTail b q n *
      Chapter03.Entry_3_6_6.Watson.vwpContinuation (a * q) (q ^ 2) n *
      H a b q (n * 2)
  have hcancel : D * D⁻¹ = 1 := by
    exact mul_inv_cancel₀ hD'
  have hc : -(X * D * D⁻¹) + Y * D * D⁻¹ = -X + Y := by
    rw [mul_assoc X, mul_assoc Y, hcancel]
    ring
  dsimp [D, X, Y] at hc
  ring_nf at hc ⊢
  exact hc

theorem normalizedLiteralRightTerm_zero
    (a b q : ℂ) (h : literalDomain a b q) :
    normalizedLiteralRightTerm a b q 0 =
      qPochhammerInfinity (-b * q) q := by
  rw [normalizedLiteralRightTerm_eq_correctedRightTerm a b q h 0,
    correctedRightTerm_zero]

end

end RNotes.PartII.Chapter04.Entry_4_3_1


