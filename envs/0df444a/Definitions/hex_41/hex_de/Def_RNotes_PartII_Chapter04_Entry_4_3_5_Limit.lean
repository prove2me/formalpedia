-- Prove2me | Definitions.hex_41.hex_de.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:20:26.514277+00:00
-- url     : https://prove2.me/theorems/41de979e-a98f-5558-87b1-5c12ef4cdc3e
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Limit of the rnote repository at ff7e780a.

import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
import Definitions.hex_2c.hex_ed.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Prefix
import Definitions.hex_0f.hex_5c.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Summability

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: homogeneous limiting-Bailey specialization

This file applies the source-neutral limiting-Bailey theorem in base `q^2`
at homogeneous parameters `(a^2,-b)`.  The right row remains in shifted-tail
form throughout, so no finite `b` prefix is divided out.  The ordinary
Bailey kernel temporarily requires the all-step `a`-prefix condition; the
final cleared theorem removes that condition by continuity.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes
open scoped BigOperators

noncomputable section

/-! ## Exact homogeneous specialization -/

/-- The generic homogeneous numerator at `(aH,bH,Q)=(a^2,-b,q^2)` is the
Entry 4.3.5 polynomial block, with the expected parity sign. -/
theorem homogeneousH_eq_H435
    (a b q : ℂ) (n : ℕ) :
    Entry_4_3_1.H (a ^ 2) (-b) (q ^ 2) n =
      (-1 : ℂ) ^ n * H435 a b q n := by
  have h := Entry_4_3_1.scaledFinitePoch_scale
    (-1) b (-(a ^ 2 * q ^ 2)) (q ^ 2) n
  unfold Entry_4_3_1.H H435
  convert h using 1 <;> (try rfl) <;> ring

/-- One row on the right of the homogeneous limiting-Bailey identity. -/
noncomputable def entry435HomogeneousRowTerm
    (a b q : ℂ) (n : ℕ) : ℂ :=
  entry435AlphaCore (a * q) q n *
    Entry_4_3_1.H (a ^ 2) (-b) (q ^ 2) n *
    (q ^ 2) ^ RNotesQseries.triangular n *
    bTail b q n

/-- The shifted-tail homogeneous right series. -/
noncomputable def entry435HomogeneousRowSeries
    (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, entry435HomogeneousRowTerm a b q n

/-- The generic homogeneous left row is exactly the pre-final left summand. -/
theorem homogeneousLeftTerm_eq_preFinalLeftTerm
    (a b q : ℂ) (n : ℕ) :
    Entry_4_3_1.H (a ^ 2) (-b) (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n *
        entry435BetaCore (a * q) q n =
      preFinalLeftTerm a b q n := by
  rw [homogeneousH_eq_H435]
  unfold entry435BetaCore preFinalLeftTerm
  have htri := RNotesQseries.two_mul_triangular n
  have hpow :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (n * (n + 1)) := by
    rw [← pow_mul, htri]
  rw [hpow]
  congr 1 <;> ring

/-- The homogeneous left series is the pre-final source series. -/
theorem homogeneousLeftSeries_eq_preFinalLeftSeries
    (a b q : ℂ) :
    (∑' n : ℕ,
      Entry_4_3_1.H (a ^ 2) (-b) (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n *
        entry435BetaCore (a * q) q n) =
      preFinalLeftSeries a b q := by
  unfold preFinalLeftSeries
  exact tsum_congr (homogeneousLeftTerm_eq_preFinalLeftTerm a b q)

/-- The three powers contributed by alpha, the substitution `x=a*q`, and
the base-`q^2` triangular weight give the printed right exponent. -/
theorem entry435_homogeneous_exponent (n : ℕ) :
    pairExponent n + n +
        2 * RNotesQseries.triangular n =
      n * (5 * n + 3) / 2 := by
  rw [sourceExponent435_eq]
  unfold pairExponent
  have hchoose := RNotes.forward_triangular_eq_choose_add n
  have htri := RNotesQseries.two_mul_triangular n
  have hchoose' :
      Nat.choose n 2 + n = RNotesQseries.triangular n := by
    first | exact hchoose.symm | (have hsimpa_aux := hchoose.symm; simp only [add_comm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hchoose.symm; simp only [add_comm] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta add_comm; simpa only [add_comm] using hchoose.symm) | simpa only [add_comm] using hchoose.symm
  have hsq :
      Nat.choose n 2 + RNotesQseries.triangular n = n ^ 2 := by
    nlinarith [hchoose', htri]
  omega

/-- Expanded shifted-tail form of one homogeneous right row. -/
theorem homogeneousRowTerm_eq_expanded
    (a b q : ℂ) (n : ℕ) :
    entry435HomogeneousRowTerm a b q n =
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) q n *
        H435 a b q n * a ^ n *
        q ^ (n * (5 * n + 3) / 2) * bTail b q n /
        Upstream.finiteQPoch q q n := by
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular n =
        q ^ (2 * RNotesQseries.triangular n) := by
    rw [← pow_mul]
  have hqpow :
      q ^ n * q ^ pairExponent n *
          q ^ (2 * RNotesQseries.triangular n) =
        q ^ (n * (5 * n + 3) / 2) := by
    rw [← pow_add, ← pow_add]
    congr 1
    simpa only [add_comm n (pairExponent n)] using
      entry435_homogeneous_exponent n
  unfold entry435HomogeneousRowTerm entry435AlphaCore
  rw [homogeneousH_eq_H435, mul_pow, htri]
  simp only [div_eq_mul_inv]
  calc
    (-1 : ℂ) ^ n *
            RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) q n *
            (a ^ n * q ^ n) * q ^ pairExponent n *
            (Upstream.finiteQPoch q q n)⁻¹ *
          ((-1 : ℂ) ^ n * H435 a b q n) *
          q ^ (2 * RNotesQseries.triangular n) *
          bTail b q n =
        ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) q n * H435 a b q n * a ^ n *
          (q ^ n * q ^ pairExponent n *
            q ^ (2 * RNotesQseries.triangular n)) *
          bTail b q n * (Upstream.finiteQPoch q q n)⁻¹ := by ring
    _ = _ := by rw [hsign, hqpow]; ring

/-- Multiplication by the final source factor turns every homogeneous row
into the denominator-cleared right summand.  The proof separates the source
index zero from positive indices, exactly as the polynomial continuation
does. -/
theorem one_sub_aq_mul_homogeneousRowTerm
    (a b q : ℂ) (n : ℕ) :
    (1 - a * q) * entry435HomogeneousRowTerm a b q n =
      clearedRightTerm a b q n := by
  rw [homogeneousRowTerm_eq_expanded]
  cases n with
  | zero =>
      simp [RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
        clearedRightTerm, H435, bTail]
  | succ m =>
      let n := m + 1
      have hprefix := positive_right_prefix a q m
      have hvwp :
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) q (m + 1) =
            (1 - a * q ^ (2 * (m + 1) + 1)) *
              Upstream.finiteQPoch (a * q ^ 2) q m := by
        simp only [RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation]
        congr 1 <;> ring
      rw [hvwp]
      unfold clearedRightTerm
      rw [← hprefix]
      ring

/-- The same normalization at series level. -/
theorem one_sub_aq_mul_homogeneousRowSeries
    (a b q : ℂ) :
    (1 - a * q) * entry435HomogeneousRowSeries a b q =
      clearedRightSeries a b q := by
  unfold entry435HomogeneousRowSeries clearedRightSeries
  rw [← tsum_mul_left]
  exact tsum_congr (one_sub_aq_mul_homogeneousRowTerm a b q)

/-- The generic shifted tail in base `q^2` is the Entry 4.3.5 `b` tail. -/
theorem homogeneousTail_eq_bTail
    (b q : ℂ) (n : ℕ) :
    qPochhammerInfinity (b * (q ^ 2) ^ (n + 1)) (q ^ 2) =
      bTail b q n := by
  unfold bTail
  congr 2
  rw [← pow_mul]
  congr 2

/-! ## Final product normalization on the temporary all-step locus -/

/-- The sign-paired product beginning at `a*q^2`. -/
theorem preFinal_a4_sign_pair
    (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) =
      qPochhammerInfinity (a * q ^ 2) q *
        qPochhammerInfinity (-a * q ^ 2) q := by
  have h := qPochhammerInfinity_mul_neg (a * q ^ 2) q hq
  simpa only [show (a * q ^ 2) ^ 2 = a ^ 2 * q ^ 4 by ring,
    show -(a * q ^ 2) = -a * q ^ 2 by ring]
    using h.symm

/-- Removing the first positive factor exposes the product beginning at
`a*q^2`. -/
theorem aPositiveInfinity_preFinal_shift
    (a q : ℂ) (hq : ‖q‖ < 1) :
    aPositiveInfinity a q =
      (1 - a * q) * qPochhammerInfinity (a * q ^ 2) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) q hq 1
  have hfinite :
      Upstream.finiteQPoch (a * q) q 1 = 1 - a * q := by
    rw [show 1 = 0 + 1 by omega, Upstream.finiteQPoch_succ]
    simp
  have hshift : (a * q) * q ^ 1 = a * q ^ 2 := by ring
  unfold aPositiveInfinity
  simpa only [hfinite, hshift] using h

/-- The negative product beginning at `-a*q^2` splits after `2*n` factors. -/
theorem preFinalNegativeProduct_split
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (-a * q ^ 2) q =
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) *
        aNegativeTail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ 2) q hq (2 * n)
  have hshift :
      (-a * q ^ 2) * q ^ (2 * n) =
        -a * q ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
    ring
  simpa only [aNegativeTail, hshift] using h

/-- Product identity used for the final left normalization.  It is proved
without canceling `1+a*q`, hence remains valid at `a*q=-1`. -/
theorem preFinal_left_product
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - a * q) *
        qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) =
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) *
        (aPositiveInfinity a q * aNegativeTail a q n) := by
  rw [preFinal_a4_sign_pair a q hq,
    aPositiveInfinity_preFinal_shift a q hq,
    preFinalNegativeProduct_split a q hq n]
  ring

/-- The all-step Bailey condition implies nonvanishing of every negative
pre-final prefix. -/
theorem preFinalNegativePrefix_ne_zero
    (a q : ℂ)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) ≠ 0 := by
  have hpair := finiteQPoch_plus_minus (a * q ^ 2) q (2 * n)
  have hprod :
      Upstream.finiteQPoch (a * q ^ 2) q (2 * n) *
          Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) ≠ 0 := by
    rw [show -a * q ^ 2 = -(a * q ^ 2) by ring, hpair]
    convert haAll (2 * n) using 1 <;> (try rfl) <;> ring
  exact (mul_ne_zero_iff.mp hprod).2

/-- Final left normalization, term by term. -/
theorem one_sub_aq_mul_preFinalLeftTerm
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0)
    (n : ℕ) :
    (1 - a * q) *
        qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
        preFinalLeftTerm a b q n =
      clearedLeftTerm a b q n := by
  have hneg := preFinalNegativePrefix_ne_zero a q haAll n
  have hneg' :
      Upstream.finiteQPoch (-(a * q ^ 2)) q (n * 2) ≠ 0 := by
    convert hneg using 1 <;> (try rfl) <;> ring
  have heuler := finiteEulerPochhammer_ne_zero (q ^ 2)
    (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) n
  unfold preFinalLeftTerm clearedLeftTerm
  rw [preFinal_left_product a q hq n]
  field_simp [hneg, hneg', heuler]
  have hP :
      Upstream.finiteQPoch (-(a * q ^ 2)) q (2 * n) ≠ 0 := by
    convert hneg using 1 <;> (try rfl) <;> ring
  convert mul_div_cancel_left₀
    (aPositiveInfinity a q * aNegativeTail a q n *
      H435 a b q n * q ^ (n * (n + 1))) hP using 1 <;> (try rfl) <;> ring

/-- Final left normalization at series level. -/
theorem one_sub_aq_mul_preFinalLeftSeries
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0) :
    (1 - a * q) *
        qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
        preFinalLeftSeries a b q =
      clearedLeftSeries a b q := by
  unfold preFinalLeftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (one_sub_aq_mul_preFinalLeftTerm a b q hq haAll)

/-! ## Analytic input for the generic limit theorem -/

/-- Absolute summability of the specialized generic double kernel on the
temporary all-step locus. -/
theorem entry435DoubleTerm_summable_allStep
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0) :
    Summable
      (Function.uncurry
        (Entry_4_3_1.entry431DoubleTerm
          (a ^ 2) (-b) (q ^ 2) (entry435AlphaCore (a * q) q))) := by
  have hq2 : Entry_4_3_1.chapterDomain (q ^ 2) := by
    simp only [Entry_4_3_1.chapterDomain, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haAll431 : ∀ n : ℕ,
      Upstream.finiteQPoch ((a ^ 2) * (q ^ 2) ^ 2) (q ^ 2) n ≠ 0 := by
    intro n
    convert haAll n using 1 <;> (try rfl) <;> ring
  apply Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight
    (a ^ 2) (-b) (q ^ 2) (entry435AlphaCore (a * q) q)
    hq2 haAll431
  simpa only [norm_neg, show (a ^ 2) * (q ^ 2) = a ^ 2 * q ^ 2 by ring]
    using entry435Alpha_rowWeight_summable a b q hq

/-- The source-neutral limiting-Bailey theorem specialized to Entry 4.3.5. -/
theorem homogeneousLimitingBailey_entry435
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0) :
    qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
        preFinalLeftSeries a b q =
      entry435HomogeneousRowSeries a b q := by
  have hq2 : Entry_4_3_1.chapterDomain (q ^ 2) := by
    simp only [Entry_4_3_1.chapterDomain, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have haAll431 : ∀ n : ℕ,
      Upstream.finiteQPoch ((a ^ 2) * (q ^ 2) ^ 2) (q ^ 2) n ≠ 0 := by
    intro n
    convert haAll n using 1 <;> (try rfl) <;> ring
  have hbailey : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1),
        entry435AlphaCore (a * q) q k /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
            Upstream.finiteQPoch
              ((a ^ 2) * (q ^ 2) ^ 2) (q ^ 2) (N + k))) =
        entry435BetaCore (a * q) q N := by
    intro N
    have hA : ∀ n : ℕ,
        Upstream.finiteQPoch ((a * q) ^ 2 * q ^ 2) (q ^ 2) n ≠ 0 := by
      intro n
      convert haAll n using 1 <;> (try rfl) <;> ring
    convert entry435BaileyRelation (a * q) q hq hA N using 1 <;> (try rfl) <;> ring
  have hhom := Entry_4_3_1.homogeneousLimitingBailey
    (a ^ 2) (-b) (q ^ 2)
    (entry435AlphaCore (a * q) q) (entry435BetaCore (a * q) q)
    hq2 haAll431 hbailey
    (entry435DoubleTerm_summable_allStep a b q hq haAll)
  rw [show (a ^ 2) * (q ^ 2) ^ 2 = a ^ 2 * q ^ 4 by ring] at hhom
  simp_rw [homogeneousTail_eq_bTail] at hhom
  change
    qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
        preFinalLeftSeries a b q =
      entry435HomogeneousRowSeries a b q
  rw [← homogeneousLeftSeries_eq_preFinalLeftSeries a b q]
  simpa [entry435HomogeneousRowSeries, entry435HomogeneousRowTerm]
    using hhom

/-- The denominator-cleared identity on the temporary all-step `a` locus. -/
theorem entry435_cleared_identity_allStep
    (a b q : ℂ) (hq : ‖q‖ < 1)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0) :
    clearedStatement a b q := by
  unfold clearedStatement
  calc
    clearedLeftSeries a b q =
        (1 - a * q) *
          qPochhammerInfinity (a ^ 2 * q ^ 4) (q ^ 2) *
          preFinalLeftSeries a b q :=
      (one_sub_aq_mul_preFinalLeftSeries a b q hq haAll).symm
    _ = (1 - a * q) * entry435HomogeneousRowSeries a b q := by
      rw [mul_assoc,
        homogeneousLimitingBailey_entry435 a b q hq haAll]
    _ = clearedRightSeries a b q :=
      one_sub_aq_mul_homogeneousRowSeries a b q

end

end RNotes.PartII.Chapter04.Entry_4_3_5


