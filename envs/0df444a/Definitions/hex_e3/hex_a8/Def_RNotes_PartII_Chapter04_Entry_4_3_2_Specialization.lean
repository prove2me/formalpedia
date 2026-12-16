-- Prove2me | Definitions.hex_e3.hex_a8.Def_RNotes_PartII_Chapter04_Entry_4_3_2_Specialization
-- name    : RNotes_PartII_Chapter04_Entry_4_3_2_Specialization
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:11:47.957258+00:00
-- url     : https://prove2.me/theorems/e3a83b1b-7149-556d-8db4-5413b97fbd5a
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_2_Specialization
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_2_Specialization` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 55 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_2_Specialization of the rnote repository at ff7e780a.

import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Source-neutral `(-a,a)` specialization of Entry 4.3.1

This file records consequences of Entry 4.3.1 under the algebraic
specialization `(A,B)=(-a,a)`.  It deliberately does not transcribe,
identify, or register any subsequent source entry.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_2_Specialization

open RNotes
open RNotes.PartII.Chapter04.Entry_4_3_1
open Filter Topology
open scoped BigOperators

noncomputable section

/-! ## Specialized objects -/

/-- The genuine finite-denominator locus inherited from corrected
Entry 4.3.1 after `(A,B)=(-a,a)`. -/
def negSelfCorrectedDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧
    ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0

/-- The directly simplified specialized left summand. -/
noncomputable def negSelfLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n

noncomputable def negSelfLeftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, negSelfLeftTerm a q n

/-- The even base-`q^2` analytic clearing product. -/
noncomputable def negSelfEvenProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q ^ 2) (q ^ 2)

/-- The even base-`q^2` tail after the first `n` genuine factors. -/
noncomputable def negSelfEvenTail (a q : ℂ) (n : ℕ) : ℂ :=
  evenAQTail (-a) q n

/-- The common odd product left by the `(-a,a)` specialization.  This is the
only removable global factor that still has to be continued through its
zeros. -/
noncomputable def negSelfOddProduct (a q : ℂ) : ℂ :=
  oddAQInfinity (-a) q

/-- The odd base-`q^2` tail beginning at exponent `2*n+1`. -/
noncomputable def negSelfOddTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 1)) (q ^ 2)

/-- Denominator-free left core obtained after multiplication by the genuine
even product. -/
noncomputable def negSelfLeftCoreTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n *
    negSelfEvenTail a q n

noncomputable def negSelfLeftCoreSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, negSelfLeftCoreTerm a q n

/-- Direct simplification of the Entry-4.3.1 corrected right term before the
remaining odd product is factored out. -/
noncomputable def negSelfExpandedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
      (-a * q) (q ^ 2) n *
    a ^ (3 * n) *
    Upstream.finiteQPoch q (q ^ 2) n *
    q ^ sourceExponent n *
    rightTail a q n

noncomputable def negSelfExpandedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, negSelfExpandedRightTerm a q n

/-- Final denominator-free right core after the odd product is extracted. -/
noncomputable def negSelfRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (3 * n) *
    Upstream.finiteQPoch q (q ^ 2) n *
    (1 + a * q ^ (4 * n + 1)) *
    q ^ sourceExponent n *
    negSelfEvenTail a q n

noncomputable def negSelfRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, negSelfRightTerm a q n

/-- Corrected specialized statement after the removable odd product has been
continued away. -/
def negSelfCorrectedStatement (a q : ℂ) : Prop :=
  negSelfEvenProduct a q * negSelfLeftSeries a q =
    negSelfRightSeries a q

/-! ## Elementary `(-a,a)` algebra -/

/-- The homogeneous numerator collapses without any hypothesis on `a`. -/
theorem entry431_H_neg_self
    (a q : ℂ) (n : ℕ) :
    H (-a) a q n =
      a ^ n * Upstream.finiteQPoch q q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [H_succ, ih, pow_succ,
        Upstream.finiteQPoch_succ, pow_succ]
      ring

/-- The even Euler prefix splits into the two base-`q^2` parities. -/
theorem entry431_euler_even_split
    (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n) =
      Upstream.finiteQPoch q (q ^ 2) n *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  simpa [pow_two] using finiteQPoch_even_odd q q n

/-- The specialized corrected domain is exactly the genuine denominator
family displayed above. -/
theorem entry431_correctedDomain_neg_self_iff
    (a q : ℂ) :
    correctedDomain (-a) a q ↔ negSelfCorrectedDomain a q := by
  rfl

/-- Each factor in the genuine specialized finite denominator has the
explicit linear form `1 + a*q^(2*k+2)`. -/
theorem negSelfDenominator_factor
    (a q : ℂ) (k : ℕ) :
    qPochhammerFactor (-a * q ^ 2) (q ^ 2) k =
      1 + a * q ^ (2 * k + 2) := by
  have hpow :
      q ^ 2 * (q ^ 2) ^ k = q ^ (2 * k + 2) := by
    rw [(pow_mul q 2 k).symm, ← pow_add]
    congr 1
    omega
  unfold qPochhammerFactor
  calc
    1 - (-a * q ^ 2) * (q ^ 2) ^ k =
        1 - (-a) * (q ^ 2 * (q ^ 2) ^ k) := by ring
    _ = 1 + a * q ^ (2 * k + 2) := by rw [hpow]; ring

/-- Factorwise description of the exact finite-denominator domain. -/
theorem negSelfCorrectedDomain_iff_factors
    (a q : ℂ) :
    negSelfCorrectedDomain a q ↔
      chapterDomain q ∧
        ∀ k : ℕ, 1 + a * q ^ (2 * k + 2) ≠ 0 := by
  constructor
  · rintro ⟨hq, hfinite⟩
    refine ⟨hq, ?_⟩
    have hfactors :
        ∀ k : ℕ,
          qPochhammerFactor (-a * q ^ 2) (q ^ 2) k ≠ 0 :=
      (finiteQPoch_ne_zero_iff_factors
        (-a * q ^ 2) (q ^ 2)).mp hfinite
    intro k
    simpa only [negSelfDenominator_factor a q k] using hfactors k
  · rintro ⟨hq, hfactors⟩
    refine ⟨hq, ?_⟩
    apply (finiteQPoch_ne_zero_iff_factors
      (-a * q ^ 2) (q ^ 2)).mpr
    intro k
    simpa only [negSelfDenominator_factor a q k] using hfactors k

/-- Exact simplification of one corrected left summand. -/
theorem entry431_leftTerm_neg_self
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    leftTerm (-a) a q n = negSelfLeftTerm a q n := by
  have hEuler : Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq n
  unfold leftTerm negSelfLeftTerm
  rw [entry431_H_neg_self]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hcancel :
      Upstream.finiteQPoch q q n *
          (Upstream.finiteQPoch q q n)⁻¹ = 1 :=
    mul_inv_cancel₀ hEuler
  calc
    a ^ n * Upstream.finiteQPoch q q n *
          q ^ RNotesQseries.triangular n *
          ((Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ *
            (Upstream.finiteQPoch q q n)⁻¹) =
        a ^ n * q ^ RNotesQseries.triangular n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ *
          (Upstream.finiteQPoch q q n *
            (Upstream.finiteQPoch q q n)⁻¹) := by
      ring
    _ = a ^ n * q ^ RNotesQseries.triangular n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ := by
      rw [hcancel]
      ring

/-- Exact simplification of the whole corrected left series. -/
theorem entry431_leftSeries_neg_self
    (a q : ℂ) (hq : chapterDomain q) :
    leftSeries (-a) a q = negSelfLeftSeries a q := by
  unfold leftSeries negSelfLeftSeries
  exact tsum_congr (entry431_leftTerm_neg_self a q hq)

private theorem negSelf_sign_cancel (a : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * (-a) ^ n = a ^ n := by
  rw [← mul_pow]
  congr 1
  ring

private theorem negSelf_power_combine (a : ℂ) (n : ℕ) :
    a ^ n * a ^ (2 * n) = a ^ (3 * n) := by
  rw [← pow_add]
  congr 1
  omega

/-- Exact direct simplification of one corrected right summand.  The
`(q^2;q^2)_n` denominator has cancelled, but the full base-`q` right tail is
still present. -/
theorem entry431_correctedRightTerm_neg_self_expanded
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    correctedRightTerm (-a) a q n =
      negSelfExpandedRightTerm a q n := by
  have hEuler2 :
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 :=
    finiteEulerPochhammer_ne_zero
      (q ^ 2) (norm_sq_lt_one q hq) n
  have hcancel :
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ hEuler2
  have hsign := negSelf_sign_cancel a n
  have hapow := negSelf_power_combine a n
  unfold correctedRightTerm negSelfExpandedRightTerm
  rw [entry431_H_neg_self a q (2 * n),
    entry431_euler_even_split q n]
  simp only [div_eq_mul_inv]
  calc
    (-1 : ℂ) ^ n *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          (a ^ (2 * n) *
            (Upstream.finiteQPoch q (q ^ 2) n *
              Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)) *
          (-a) ^ n * q ^ sourceExponent n * rightTail a q n *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ =
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          (((-1 : ℂ) ^ n * (-a) ^ n) * a ^ (2 * n)) *
          Upstream.finiteQPoch q (q ^ 2) n *
          q ^ sourceExponent n * rightTail a q n *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹) := by
      ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          (a ^ n * a ^ (2 * n)) *
          Upstream.finiteQPoch q (q ^ 2) n *
          q ^ sourceExponent n * rightTail a q n := by
      rw [hsign, hcancel]
      ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n *
          a ^ (3 * n) *
          Upstream.finiteQPoch q (q ^ 2) n *
          q ^ sourceExponent n * rightTail a q n := by
      rw [hapow]

/-- Exact direct simplification of the whole corrected right series. -/
theorem entry431_correctedRightSeries_neg_self_expanded
    (a q : ℂ) (hq : chapterDomain q) :
    correctedRightSeries (-a) a q =
      negSelfExpandedRightSeries a q := by
  unfold correctedRightSeries negSelfExpandedRightSeries
  exact tsum_congr
    (entry431_correctedRightTerm_neg_self_expanded a q hq)

/-! ## Exact extraction of the common odd product -/

/-- The full outer product splits into its genuine even part and the single
odd continuation factor. -/
theorem entry431_outerProduct_neg_self_split
    (a q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity ((-a) * q ^ 2) q =
      negSelfEvenProduct a q * negSelfOddProduct a q := by
  have h := qPochhammerInfinity_even_odd ((-a) * q ^ 2) q hq
  unfold negSelfEvenProduct negSelfOddProduct oddAQInfinity
  convert h using 1 <;> (try rfl)
  ring_nf

/-- Split the full base-`q` right tail into its odd and even base-`q^2`
pieces. -/
theorem negSelf_rightTail_split
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    rightTail a q n =
      negSelfOddTail a q n * negSelfEvenTail a q n := by
  have h :=
    qPochhammerInfinity_even_odd
      (-a * q ^ (2 * n + 1)) q hq
  have hshift :
      (-a * q ^ (2 * n + 1)) * q =
        -a * q ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega,
      pow_succ]
    ring
  unfold rightTail negSelfOddTail negSelfEvenTail evenAQTail
  simpa only [hshift] using h

/-- The very-well-poised continuation times the odd tail is a linear factor
times the *fixed* odd product.  No product is divided out. -/
theorem negSelf_vwp_mul_oddTail
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
        (-a * q) (q ^ 2) n *
        negSelfOddTail a q n =
      (1 + a * q ^ (4 * n + 1)) *
        negSelfOddProduct a q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  cases n with
  | zero =>
      have hsplit :=
        qPochhammerInfinity_eq_finite_mul_shift
          (-a * q) (q ^ 2) hq2 1
      have hshift :
          (-a * q) * (q ^ 2) ^ 1 = -a * q ^ 3 := by
        norm_num
        ring
      rw [finiteQPoch_one, hshift] at hsplit
      simpa [negSelfOddTail, negSelfOddProduct, oddAQInfinity,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
        using hsplit
  | succ n =>
      have hsplit :=
        qPochhammerInfinity_eq_finite_mul_shift
          (-a * q ^ 3) (q ^ 2) hq2 n
      have htail :
          (-a * q ^ 3) * (q ^ 2) ^ n =
            -a * q ^ (2 * (n + 1) + 1) := by
        calc
          (-a * q ^ 3) * (q ^ 2) ^ n =
              (-a * q ^ 3) * q ^ (2 * n) := by
            rw [(pow_mul q 2 n).symm]
          _ = -a * q ^ (3 + 2 * n) := by
            rw [pow_add]
            ring
          _ = -a * q ^ (2 * (n + 1) + 1) := by
            congr 2
            omega
      rw [htail] at hsplit
      have hvbase :
          (-a * q) * (q ^ 2) = -a * q ^ 3 := by
        ring
      have hQpow :
          (q ^ 2) ^ (2 * (n + 1)) = q ^ (4 * (n + 1)) := by
        calc
          (q ^ 2) ^ (2 * (n + 1)) =
              q ^ (2 * (2 * (n + 1))) := by
            rw [(pow_mul q 2 (2 * (n + 1))).symm]
          _ = q ^ (4 * (n + 1)) := by
            congr 1
            omega
      have hfactor :
          1 - (-a * q) * (q ^ 2) ^ (2 * (n + 1)) =
            1 + a * q ^ (4 * (n + 1) + 1) := by
        rw [hQpow, pow_succ]
        ring
      simp only [negSelfOddTail, negSelfOddProduct, oddAQInfinity,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
      rw [hvbase, hfactor]
      calc
        (1 + a * q ^ (4 * (n + 1) + 1)) *
              Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n *
              qPochhammerInfinity
                (-a * q ^ (2 * (n + 1) + 1)) (q ^ 2) =
            (1 + a * q ^ (4 * (n + 1) + 1)) *
              (Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n *
                qPochhammerInfinity
                  (-a * q ^ (2 * (n + 1) + 1)) (q ^ 2)) := by
          ring
        _ = (1 + a * q ^ (4 * (n + 1) + 1)) *
              qPochhammerInfinity (-a * q ^ 3) (q ^ 2) := by
          rw [← hsplit]

/-- The directly simplified right term factors by the single fixed odd
product. -/
theorem negSelfExpandedRightTerm_eq_odd_mul_rightTerm
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    negSelfExpandedRightTerm a q n =
      negSelfOddProduct a q * negSelfRightTerm a q n := by
  unfold negSelfExpandedRightTerm negSelfRightTerm
  rw [negSelf_rightTail_split a q hq n]
  calc
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (-a * q) (q ^ 2) n *
          a ^ (3 * n) * Upstream.finiteQPoch q (q ^ 2) n *
          q ^ sourceExponent n *
          (negSelfOddTail a q n * negSelfEvenTail a q n) =
        (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (-a * q) (q ^ 2) n * negSelfOddTail a q n) *
          (a ^ (3 * n) * Upstream.finiteQPoch q (q ^ 2) n *
            q ^ sourceExponent n * negSelfEvenTail a q n) := by
      ring
    _ = ((1 + a * q ^ (4 * n + 1)) * negSelfOddProduct a q) *
          (a ^ (3 * n) * Upstream.finiteQPoch q (q ^ 2) n *
            q ^ sourceExponent n * negSelfEvenTail a q n) := by
      rw [negSelf_vwp_mul_oddTail a q hq n]
    _ = negSelfOddProduct a q *
          (a ^ (3 * n) * Upstream.finiteQPoch q (q ^ 2) n *
            (1 + a * q ^ (4 * n + 1)) *
            q ^ sourceExponent n * negSelfEvenTail a q n) := by
      ring

/-- Hence the whole corrected right series has precisely one common odd
product. -/
theorem entry431_correctedRightSeries_neg_self_factor
    (a q : ℂ) (hq : chapterDomain q) :
    correctedRightSeries (-a) a q =
      negSelfOddProduct a q * negSelfRightSeries a q := by
  unfold correctedRightSeries negSelfRightSeries
  calc
    (∑' n : ℕ, correctedRightTerm (-a) a q n) =
        ∑' n : ℕ,
          negSelfOddProduct a q * negSelfRightTerm a q n := by
      exact tsum_congr fun n =>
        (entry431_correctedRightTerm_neg_self_expanded a q hq n).trans
          (negSelfExpandedRightTerm_eq_odd_mul_rightTerm a q hq n)
    _ = negSelfOddProduct a q *
          (∑' n : ℕ, negSelfRightTerm a q n) := by
      rw [tsum_mul_left]

/-- The globally cleared left term has the same fixed odd product. -/
theorem entry431_clearedLeftTerm_neg_self
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    clearedLeftTerm (-a) a q n =
      negSelfOddProduct a q * negSelfLeftCoreTerm a q n := by
  have hEuler : Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq n
  have hcancel :
      Upstream.finiteQPoch q q n *
          (Upstream.finiteQPoch q q n)⁻¹ = 1 :=
    mul_inv_cancel₀ hEuler
  unfold clearedLeftTerm negSelfOddProduct negSelfLeftCoreTerm
    negSelfEvenTail
  rw [entry431_H_neg_self]
  simp only [div_eq_mul_inv]
  calc
    a ^ n * Upstream.finiteQPoch q q n *
          q ^ RNotesQseries.triangular n *
          evenAQTail (-a) q n * oddAQInfinity (-a) q *
          (Upstream.finiteQPoch q q n)⁻¹ =
        oddAQInfinity (-a) q *
          (a ^ n * q ^ RNotesQseries.triangular n *
            evenAQTail (-a) q n) *
          (Upstream.finiteQPoch q q n *
            (Upstream.finiteQPoch q q n)⁻¹) := by
      ring
    _ = oddAQInfinity (-a) q *
          (a ^ n * q ^ RNotesQseries.triangular n *
            evenAQTail (-a) q n) := by
      rw [hcancel]
      ring

/-- The globally cleared left series therefore contains exactly the same odd
product as the right series. -/
theorem entry431_clearedLeftSeries_neg_self
    (a q : ℂ) (hq : chapterDomain q) :
    clearedLeftSeries (-a) a q =
      negSelfOddProduct a q * negSelfLeftCoreSeries a q := by
  unfold clearedLeftSeries negSelfLeftCoreSeries
  calc
    (∑' n : ℕ, clearedLeftTerm (-a) a q n) =
        ∑' n : ℕ,
          negSelfOddProduct a q * negSelfLeftCoreTerm a q n := by
      exact tsum_congr
        (entry431_clearedLeftTerm_neg_self a q hq)
    _ = negSelfOddProduct a q *
          (∑' n : ℕ, negSelfLeftCoreTerm a q n) := by
      rw [tsum_mul_left]

/-! ## The inherited identity before odd-product continuation -/

/-- Entry-4.3.1 identity specialized to `(-a,a)`, rewritten so that the sole
remaining removable factor is explicit on both sides. -/
theorem negSelfOddProduct_mul_core_identity
    (a q : ℂ) (hdom : negSelfCorrectedDomain a q) :
    negSelfOddProduct a q * negSelfLeftCoreSeries a q =
      negSelfOddProduct a q * negSelfRightSeries a q := by
  have h431dom : correctedDomain (-a) a q :=
    (entry431_correctedDomain_neg_self_iff a q).2 hdom
  have h431 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.identity
      (-a) a q h431dom
  have hclear : clearedStatement (-a) a q :=
    (correctedStatement_iff_clearedStatement
      (-a) a q h431dom).mp h431
  unfold clearedStatement at hclear
  rw [entry431_clearedLeftSeries_neg_self a q hdom.1,
    entry431_correctedRightSeries_neg_self_factor a q hdom.1]
    at hclear
  exact hclear

/-! ## Continuity of the quotient-free core series -/

/-- The specialized even tail is continuous in `a`. -/
theorem continuous_negSelfEvenTail_parameter
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Continuous (fun a : ℂ => negSelfEvenTail a q n) := by
  simpa [negSelfEvenTail, Function.comp_def] using
    (continuous_evenAQTail_parameter q hq n).comp
      continuous_id.neg

/-- Uniform bound for the specialized even tails on parameter disks. -/
theorem exists_negSelfEvenTail_norm_bound
    (q : ℂ) (hq : chapterDomain q) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℂ, ‖a‖ ≤ R →
        ∀ n : ℕ, ‖negSelfEvenTail a q n‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_evenAQTail_norm_bound q hq R hR
  refine ⟨C, hC0, ?_⟩
  intro a ha n
  unfold negSelfEvenTail
  exact hC (-a) (by simpa using ha) n

/-- The denominator-free left core series is entire in `a`. -/
theorem continuous_negSelfLeftCoreSeries_parameter
    (q : ℂ) (hq : chapterDomain q) :
    Continuous (fun a : ℂ => negSelfLeftCoreSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  obtain ⟨C, hC0, hC⟩ :=
    exists_negSelfEvenTail_norm_bound q hq R hR0
  have hmajor :
      Summable (fun n : ℕ =>
        C * (R ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (entry431_summable_pow_mul_triangular R q hR0 hq).mul_left C
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, negSelfLeftCoreTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have ht := continuous_negSelfEvenTail_parameter q hq n
      unfold negSelfLeftCoreTerm
      exact (((continuous_id.pow n).mul continuous_const).mul ht).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have htail := hC x hxR n
      unfold negSelfLeftCoreTerm
      simp only [norm_mul, norm_pow]
      have hfirst :
          ‖x‖ ^ n *
              ‖q‖ ^ RNotesQseries.triangular n ≤
            R ^ n *
              ‖q‖ ^ RNotesQseries.triangular n :=
        mul_le_mul_of_nonneg_right hxpow
          (pow_nonneg (norm_nonneg q) _)
      calc
        ‖x‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
              ‖negSelfEvenTail x q n‖ ≤
            (R ^ n * ‖q‖ ^ RNotesQseries.triangular n) * C :=
          mul_le_mul hfirst htail (norm_nonneg _) (by positivity)
        _ = C *
            (R ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [negSelfLeftCoreSeries] using
    hcont.continuousAt
      (Metric.closedBall_mem_nhds_of_mem haOpen)

/-- The denominator-free right core series is entire in `a`. -/
theorem continuous_negSelfRightSeries_parameter
    (q : ℂ) (hq : chapterDomain q) :
    Continuous (fun a : ℂ => negSelfRightSeries a q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := R ^ 3
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    exists_negSelfEvenTail_norm_bound q hq R hR0
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) (norm_sq_lt_one q hq)
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans
      (hCq 0)
  let D : ℝ := Cq * (1 + R) * Ct
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q‖ ^ sourceExponent n)) := by
    simpa only [norm_pow] using
      (summable_pow_mul_sourceExponent K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, negSelfRightTerm x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hlin : Continuous
          (fun x : ℂ => 1 + x * q ^ (4 * n + 1)) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have ht := continuous_negSelfEvenTail_parameter q hq n
      unfold negSelfRightTerm
      exact (((((continuous_id.pow (3 * n)).mul continuous_const).mul
        hlin).mul continuous_const).mul ht).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxpow0 : ‖x‖ ^ (3 * n) ≤ R ^ (3 * n) :=
        pow_le_pow_left₀ (norm_nonneg x) hxR (3 * n)
      have hxpow : ‖x‖ ^ (3 * n) ≤ K ^ n := by
        calc
          ‖x‖ ^ (3 * n) ≤ R ^ (3 * n) := hxpow0
          _ = (R ^ 3) ^ n := by rw [pow_mul]
          _ = K ^ n := by rfl
      have hqpow : ‖q ^ (4 * n + 1)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hlin :
          ‖1 + x * q ^ (4 * n + 1)‖ ≤ 1 + R := by
        calc
          ‖1 + x * q ^ (4 * n + 1)‖ ≤
              ‖(1 : ℂ)‖ + ‖x * q ^ (4 * n + 1)‖ :=
            norm_add_le _ _
          _ = 1 + ‖x‖ * ‖q ^ (4 * n + 1)‖ := by
            rw [norm_mul]
            norm_num
          _ ≤ 1 + ‖x‖ := by
            gcongr
            simpa using
              (mul_le_mul_of_nonneg_left hqpow (norm_nonneg x))
          _ ≤ 1 + R := by
            gcongr
      have htail := hCt x hxR n
      have h1 :
          ‖x‖ ^ (3 * n) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖ ≤
            K ^ n * Cq :=
        mul_le_mul hxpow (hCq n) (norm_nonneg _)
          (pow_nonneg hK0 n)
      have h2 :
          (‖x‖ ^ (3 * n) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖ ≤
            (K ^ n * Cq) * (1 + R) :=
        mul_le_mul h1 hlin (norm_nonneg _)
          (mul_nonneg (pow_nonneg hK0 n) hCq0)
      have h3 :
          ((‖x‖ ^ (3 * n) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖) *
              ‖q‖ ^ sourceExponent n ≤
            ((K ^ n * Cq) * (1 + R)) *
              ‖q‖ ^ sourceExponent n :=
        mul_le_mul_of_nonneg_right h2
          (pow_nonneg (norm_nonneg q) _)
      have h4 :
          (((‖x‖ ^ (3 * n) *
              ‖Upstream.finiteQPoch q (q ^ 2) n‖) *
              ‖1 + x * q ^ (4 * n + 1)‖) *
              ‖q‖ ^ sourceExponent n) *
              ‖negSelfEvenTail x q n‖ ≤
            (((K ^ n * Cq) * (1 + R)) *
              ‖q‖ ^ sourceExponent n) * Ct :=
        mul_le_mul h3 htail (norm_nonneg _) (by positivity)
      unfold negSelfRightTerm
      simp only [norm_mul, norm_pow]
      calc
        _ ≤ (((K ^ n * Cq) * (1 + R)) *
              ‖q‖ ^ sourceExponent n) * Ct := h4
        _ = D * (K ^ n * ‖q‖ ^ sourceExponent n) := by
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [negSelfRightSeries] using
    hcont.continuousAt
      (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Dense removal of the odd product -/

/-- For `q ≠ 0`, this is the union of the even genuine denominator zeros and
the odd removable zeros of `(-a*q^3;q^2)_∞`, written as one countable
geometric orbit. At `q = 0`, totalized inversion makes the range `{0}`;
the zero-base theorem is handled separately and never uses this proof set. -/
def negSelfExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => -((q ^ (m + 2))⁻¹))

theorem negSelfExceptional_countable (q : ℂ) :
    (negSelfExceptional q).Countable :=
  Set.countable_range _

theorem negSelfRegular_dense (q : ℂ) :
    Dense (negSelfExceptional q)ᶜ :=
  (negSelfExceptional_countable q).dense_compl ℂ

/-- Off the geometric exceptional set, `-a` is on Entry-4.3.1's all-step
Bailey locus. -/
theorem negSelfAllStep_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0)
    (ha : a ∉ negSelfExceptional q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch ((-a) * q ^ 2) q n ≠ 0 := by
  apply aAllStepRegular_of_not_mem (-a) q hq0
  intro hneg
  unfold aAllStepExceptional at hneg
  rcases hneg with ⟨m, hm⟩
  apply ha
  unfold negSelfExceptional
  refine ⟨m, ?_⟩
  have hm' := congrArg Neg.neg hm
  simpa only [neg_neg] using hm'

/-- All-step regularity supplies the odd base-`q^2` finite prefixes as well. -/
theorem negSelfOddFinite_of_allStep
    (a q : ℂ)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch ((-a) * q ^ 2) q n ≠ 0) :
    ∀ n : ℕ,
      Upstream.finiteQPoch (-a * q ^ 3) (q ^ 2) n ≠ 0 := by
  have hfactors :
      ∀ k : ℕ,
        qPochhammerFactor ((-a) * q ^ 2) q k ≠ 0 :=
    (finiteQPoch_ne_zero_iff_factors ((-a) * q ^ 2) q).mp haAll
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  have hk := hfactors (2 * k + 1)
  simp only [qPochhammerFactor] at hk ⊢
  have harg :
      (-a * q ^ 3) * (q ^ 2) ^ k =
        ((-a) * q ^ 2) * q ^ (2 * k + 1) := by
    rw [(pow_mul q 2 k).symm, pow_succ]
    ring
  simpa only [harg] using hk

/-- Therefore the common odd product is nonzero on the all-step locus. -/
theorem negSelfOddProduct_ne_zero_of_allStep
    (a q : ℂ) (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch ((-a) * q ^ 2) q n ≠ 0) :
    negSelfOddProduct a q ≠ 0 := by
  unfold negSelfOddProduct oddAQInfinity
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 3) (q ^ 2) (norm_sq_lt_one q hq)
    (negSelfOddFinite_of_allStep a q haAll)

/-- Away from `q=0`, cancel the odd product on a dense all-step locus and
extend the quotient-free core identity by continuity. -/
theorem negSelfCoreIdentity_of_q_ne_zero
    (a q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    negSelfLeftCoreSeries a q = negSelfRightSeries a q := by
  let f : ℂ → ℂ := fun x => negSelfLeftCoreSeries x q
  let g : ℂ → ℂ := fun x => negSelfRightSeries x q
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_negSelfLeftCoreSeries_parameter q hq
  have hg : Continuous g := by
    dsimp [g]
    exact continuous_negSelfRightSeries_parameter q hq
  have hd := (negSelfRegular_dense q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext x
    change negSelfLeftCoreSeries (x : ℂ) q =
      negSelfRightSeries (x : ℂ) q
    have haAll :=
      negSelfAllStep_of_not_mem (x : ℂ) q hq0 x.property
    have h431dom : correctedDomain (-(x : ℂ)) (x : ℂ) q :=
      correctedDomain_of_allStep
        (-(x : ℂ)) (x : ℂ) q hq haAll
    have hdom : negSelfCorrectedDomain (x : ℂ) q :=
      (entry431_correctedDomain_neg_self_iff (x : ℂ) q).1 h431dom
    have hcommon :=
      negSelfOddProduct_mul_core_identity (x : ℂ) q hdom
    have hodd : negSelfOddProduct (x : ℂ) q ≠ 0 :=
      negSelfOddProduct_ne_zero_of_allStep
        (x : ℂ) q hq haAll
    apply mul_left_cancel₀ hodd
    exact hcommon
  exact congrFun heq a

/-! ## The zero-base endpoint -/

@[simp] theorem negSelfLeftCoreTerm_q_zero_zero (a : ℂ) :
    negSelfLeftCoreTerm a 0 0 = 1 := by
  simp [negSelfLeftCoreTerm, negSelfEvenTail, evenAQTail]

theorem negSelfLeftCoreTerm_q_zero_succ
    (a : ℂ) (n : ℕ) :
    negSelfLeftCoreTerm a 0 (n + 1) = 0 := by
  unfold negSelfLeftCoreTerm
  rw [RNotesQseries.triangular_succ, pow_add]
  simp

@[simp] theorem negSelfLeftCoreSeries_q_zero (a : ℂ) :
    negSelfLeftCoreSeries a 0 = 1 := by
  rw [negSelfLeftCoreSeries, tsum_eq_single 0]
  · exact negSelfLeftCoreTerm_q_zero_zero a
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact negSelfLeftCoreTerm_q_zero_succ a n

@[simp] theorem negSelfRightTerm_q_zero_zero (a : ℂ) :
    negSelfRightTerm a 0 0 = 1 := by
  simp [negSelfRightTerm, negSelfEvenTail, evenAQTail,
    sourceExponent]

theorem negSelfRightTerm_q_zero_succ
    (a : ℂ) (n : ℕ) :
    negSelfRightTerm a 0 (n + 1) = 0 := by
  have hpow : (0 : ℂ) ^ sourceExponent (n + 1) = 0 := by
    unfold sourceExponent
    rw [pow_add]
    simp
  unfold negSelfRightTerm
  rw [hpow]
  simp

@[simp] theorem negSelfRightSeries_q_zero (a : ℂ) :
    negSelfRightSeries a 0 = 1 := by
  rw [negSelfRightSeries, tsum_eq_single 0]
  · exact negSelfRightTerm_q_zero_zero a
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact negSelfRightTerm_q_zero_succ a n

/-- The quotient-free core identity holds on the entire chapter disk, with no
parameter exclusion at all. -/
theorem negSelfCoreIdentity
    (a q : ℂ) (hq : chapterDomain q) :
    negSelfLeftCoreSeries a q = negSelfRightSeries a q := by
  by_cases hq0 : q = 0
  · subst q
    simp
  · exact negSelfCoreIdentity_of_q_ne_zero a q hq hq0

/-! ## Return to the genuine finite-denominator specialization -/

/-- Multiplying one raw specialized left term by the even analytic product
cancels exactly the genuine finite prefix. -/
theorem negSelfEvenProduct_mul_leftTerm_eq_core
    (a q : ℂ) (hq : chapterDomain q) (n : ℕ)
    (hden :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n ≠ 0) :
    negSelfEvenProduct a q * negSelfLeftTerm a q n =
      negSelfLeftCoreTerm a q n := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-a * q ^ 2) (q ^ 2) hq2 n
  have hshift :
      (-a * q ^ 2) * (q ^ 2) ^ n =
        -a * q ^ (2 * n + 2) := by
    calc
      (-a * q ^ 2) * (q ^ 2) ^ n =
          (-a * q ^ 2) * q ^ (2 * n) := by
        rw [(pow_mul q 2 n).symm]
      _ = -a * q ^ (2 + 2 * n) := by
        rw [pow_add]
        ring
      _ = -a * q ^ (2 * n + 2) := by
        congr 2
        omega
  rw [hshift] at hsplit
  have hcancel :
      Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹ = 1 :=
    mul_inv_cancel₀ hden
  unfold negSelfEvenProduct negSelfLeftTerm negSelfLeftCoreTerm
    negSelfEvenTail evenAQTail
  rw [hsplit]
  simp only [div_eq_mul_inv]
  calc
    (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2)) *
        (a ^ n * q ^ RNotesQseries.triangular n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) =
      a ^ n * q ^ RNotesQseries.triangular n *
        qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) *
        (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n *
          (Upstream.finiteQPoch (-a * q ^ 2) (q ^ 2) n)⁻¹) := by
      ring
    _ = a ^ n * q ^ RNotesQseries.triangular n *
        qPochhammerInfinity (-a * q ^ (2 * n + 2)) (q ^ 2) := by
      rw [hcancel]
      ring

/-- Series-level genuine-prefix cancellation. -/
theorem negSelfEvenProduct_mul_leftSeries_eq_core
    (a q : ℂ) (hdom : negSelfCorrectedDomain a q) :
    negSelfEvenProduct a q * negSelfLeftSeries a q =
      negSelfLeftCoreSeries a q := by
  unfold negSelfLeftSeries negSelfLeftCoreSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n =>
    negSelfEvenProduct_mul_leftTerm_eq_core
      a q hdom.1 n (hdom.2 n)

/-- The even clearing product itself is nonzero on the genuine corrected
specialization domain. -/
theorem negSelfEvenProduct_ne_zero
    (a q : ℂ) (hdom : negSelfCorrectedDomain a q) :
    negSelfEvenProduct a q ≠ 0 := by
  unfold negSelfEvenProduct
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-a * q ^ 2) (q ^ 2) (norm_sq_lt_one q hdom.1) hdom.2

/-- Strongest ordinary corrected `(-a,a)` specialization obtainable from
Entry 4.3.1 without making any source-identification claim.  Only the genuine
finite base-`q^2` denominator family remains in its domain. -/
theorem negSelfCorrectedTheorem
    (a q : ℂ) (hdom : negSelfCorrectedDomain a q) :
    negSelfCorrectedStatement a q := by
  unfold negSelfCorrectedStatement
  rw [negSelfEvenProduct_mul_leftSeries_eq_core a q hdom]
  exact negSelfCoreIdentity a q hdom.1

end

end RNotes.PartII.Chapter04.Entry_4_3_2_Specialization


