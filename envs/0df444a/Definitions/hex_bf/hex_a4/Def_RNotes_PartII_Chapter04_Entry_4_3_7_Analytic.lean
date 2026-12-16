-- Prove2me | Definitions.hex_bf.hex_a4.Def_RNotes_PartII_Chapter04_Entry_4_3_7_Analytic
-- name    : RNotes_PartII_Chapter04_Entry_4_3_7_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:22:30.016835+00:00
-- url     : https://prove2.me/theorems/bfa4e6c9-dff9-5a68-a537-9feb6c1e46b1
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_7_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_7_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 43 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_7_Analytic of the rnote repository at ff7e780a.

import Definitions.hex_c8.hex_59.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.7: source syntax and cleared analytic form

The editors warn that the entry as listed by Ramanujan does not determine both
sides uniquely; equation (4.3.1) is their stated consistent interpretation.
Its ordinary quotients are not defined for every pair of complex parameters.
This file records the printed interpretation exactly and, separately, the
homogeneous identity obtained by clearing its global `a` product.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_7

open RNotes
open scoped BigOperators

noncomputable section

open RNotes.PartII.Chapter04.Entry_4_3_5

/-! ## Printed interpretation -/

/-- The Chapter 4 disk inherited by the editors' interpretation. -/
def sourceDomain (_a _b q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand of the editors' equation (4.3.1), printed on page 91. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n * b ^ n *
      q ^ (n * (n + 1)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-a * q) q (2 * n))

/-- The inner right summand of the editors' equation (4.3.1). -/
noncomputable def rightInnerTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n *
      Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n *
      (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n * b ^ n *
      q ^ (n * (5 * n + 1) / 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n)

/-- The two ordinary series in the displayed interpretation. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
    ∑' n : ℕ, rightInnerTerm a b q n

/-- The literal ordinary-quotient reading of equation (4.3.1). -/
noncomputable def statement (a b q : ℂ) : Prop :=
  leftSeries a b q = rightSeries a b q

/-- Nonvanishing of every even negative prefix printed on the left. -/
def leftDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, Upstream.finiteQPoch (-a * q) q (2 * n) ≠ 0

/-- A sufficient ordinary locus for all quotients in equation (4.3.1). -/
def literalDomain (a b q : ℂ) : Prop :=
  sourceDomain a b q ∧ b ≠ 0 ∧ leftDenominatorAdmissible a q ∧
    bPrefixAdmissible b q ∧ aInfinity a q ≠ 0

/-! ## Homogeneous denominator-cleared interpretation -/

/-- The negative infinite tail following the even prefix
`(-a*q;q)_(2*n)`. -/
noncomputable def aNegativeEvenTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 1)) q

/-- The cleared left summand. The homogeneous polynomial `H435` retains the
removable value at `b=0`, and the negative prefix is replaced by its tail. -/
noncomputable def clearedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * H435 a b q n * q ^ (n * (n + 1)) *
      aPositiveInfinity a q * aNegativeEvenTail a q n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The cleared right summand. The finite `b` quotient is represented by its
shifted infinite tail. -/
noncomputable def clearedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n * H435 a b q n *
      (1 - a ^ 2 * q ^ (4 * n + 2)) * a ^ n *
      q ^ (n * (5 * n + 1) / 2) * bTail b q n /
    Upstream.finiteQPoch q q n

noncomputable def clearedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a b q n

noncomputable def clearedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedRightTerm a b q n

/-- The all-parameter mathematical interpretation of Entry 4.3.7. -/
noncomputable def clearedStatement (a b q : ℂ) : Prop :=
  clearedLeftSeries a b q = clearedRightSeries a b q

/-! ## Source-domain failures -/

/-- The printed arbitrary-parameter sentence permits a left summand with a
zero denominator and nonzero numerator. -/
theorem source_left_pole :
    sourceDomain (-2) (1 / 4) (1 / 2) ∧
      Upstream.finiteQPoch (-(-2 : ℂ) * (1 / 2 : ℂ))
          (1 / 2 : ℂ) 2 = 0 ∧
      (-1 : ℂ) ^ 1 *
          Upstream.finiteQPoch
            ((-2 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ 2 / (1 / 4 : ℂ))
            ((1 / 2 : ℂ) ^ 2) 1 * (1 / 4 : ℂ) ^ 1 *
          (1 / 2 : ℂ) ^ (1 * (1 + 1)) ≠ 0 := by
  constructor
  · norm_num [sourceDomain, Complex.norm_real]
  · constructor <;> norm_num [Upstream.finiteQPoch]

/-- The finite right `b` denominator also vanishes on the printed disk. -/
theorem source_b_prefix_zero :
    sourceDomain 1 4 (1 / 2) ∧
      Upstream.finiteQPoch ((4 : ℂ) * (1 / 2 : ℂ) ^ 2)
        ((1 / 2 : ℂ) ^ 2) 1 = 0 := by
  exact ⟨by norm_num [sourceDomain, Complex.norm_real],
    Entry_4_3_5.source_b_prefix_zero⟩

/-- At `b=0` the printed reciprocal block is merely a removable
presentation; `H435` supplies its polynomial value. -/
theorem source_b_zero_is_removable :
    Upstream.finiteQPoch ((1 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ 2 / 0)
        ((1 / 2 : ℂ) ^ 2) 1 * (0 : ℂ) ^ 1 = 0 ∧
      H435 1 0 (1 / 2 : ℂ) 1 = -(1 / 4 : ℂ) :=
  Entry_4_3_5.source_b_zero_is_removable

/-! ## Bridges from the ordinary display to the cleared series -/

/-- Split the negative product immediately after the even printed prefix. -/
theorem negativeProduct_even_split
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (-a * q) q =
      Upstream.finiteQPoch (-a * q) q (2 * n) *
        aNegativeEvenTail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq (2 * n)
  have hshift : (-a * q) * q ^ (2 * n) = -a * q ^ (2 * n + 1) := by
    rw [pow_succ']
    ring
  simpa only [aNegativeEvenTail, hshift] using h

/-- The global clearing product factors into the printed even prefix and the
two infinite tails used by `clearedLeftTerm`. -/
theorem aInfinity_even_split
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    aInfinity a q =
      Upstream.finiteQPoch (-a * q) q (2 * n) *
        (aPositiveInfinity a q * aNegativeEvenTail a q n) := by
  rw [aInfinity_sign_pair a q hq,
    negativeProduct_even_split a q hq n]
  ring

/-- Clearing the global product converts each ordinary left summand to its
homogeneous tail form. -/
theorem leftTerm_bridge
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    aInfinity a q * leftTerm a b q n = clearedLeftTerm a b q n := by
  unfold leftTerm clearedLeftTerm
  rw [aInfinity_even_split a q h.1 n]
  have hhom := literalPoch_mul_pow_eq_H435 a b q h.2.1 n
  have hden := h.2.2.1 n
  have hden' :
      Upstream.finiteQPoch (-(a * q)) q (n * 2) ≠ 0 := by
    convert hden using 1 <;> (try rfl) <;> congr 1 <;> ring
  field_simp [Entry_4_3_5.euler_sq_prefix_ne_zero q h.1 n, hden, hden']
  rw [← hhom]
  have hcancel :
      Upstream.finiteQPoch (-(a * q)) q (n * 2) *
          (Upstream.finiteQPoch (-(a * q)) q (n * 2))⁻¹ = 1 :=
    mul_inv_cancel₀ hden'
  simp only [mul_assoc]
  let C : ℂ :=
    Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n * b ^ n *
      q ^ (n * (n + 1)) * aPositiveInfinity a q *
      aNegativeEvenTail a q n *
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹
  calc
    _ = (Upstream.finiteQPoch (-(a * q)) q (n * 2) *
          (Upstream.finiteQPoch (-(a * q)) q (n * 2))⁻¹) * C := by
      dsimp [C]
      ring
    _ = C := by rw [hcancel]; simp
    _ = _ := by
      dsimp [C]
      ring

/-- Clearing the global product and splitting the finite `b` prefix converts
each ordinary right summand to its homogeneous tail form. -/
theorem rightTerm_bridge
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    aInfinity a q *
        (qPochhammerInfinity (b * q ^ 2) (q ^ 2) / aInfinity a q *
          rightInnerTerm a b q n) =
      clearedRightTerm a b q n := by
  unfold rightInnerTerm clearedRightTerm
  rw [bProduct_split b q h.1 n]
  have hhom := literalPoch_mul_pow_eq_H435 a b q h.2.1 n
  field_simp [h.2.2.2.2, Entry_4_3_5.euler_prefix_ne_zero q h.1 n,
    h.2.2.2.1 n]
  rw [← hhom]
  ring

/-- The two literal series become the cleared series after multiplication by
the same global product. -/
theorem leftSeries_bridge
    (a b q : ℂ) (h : literalDomain a b q) :
    aInfinity a q * leftSeries a b q = clearedLeftSeries a b q := by
  unfold leftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (leftTerm_bridge a b q h)

theorem rightSeries_bridge
    (a b q : ℂ) (h : literalDomain a b q) :
    aInfinity a q * rightSeries a b q = clearedRightSeries a b q := by
  unfold rightSeries clearedRightSeries
  calc
    aInfinity a q *
        (qPochhammerInfinity (b * q ^ 2) (q ^ 2) / aInfinity a q *
          ∑' n : ℕ, rightInnerTerm a b q n) =
      ∑' n : ℕ, aInfinity a q *
        (qPochhammerInfinity (b * q ^ 2) (q ^ 2) / aInfinity a q *
          rightInnerTerm a b q n) := by
        rw [tsum_mul_left, ← tsum_mul_left]
    _ = ∑' n : ℕ, clearedRightTerm a b q n :=
      tsum_congr (rightTerm_bridge a b q h)

/-! ## Shift algebra for the editors' q-difference proof -/

/-- Shifting `(a,b)` to `(a*q,b*q^2)` extracts exactly `q^(2*n)`
from the homogeneous reciprocal block. -/
theorem H435_parameter_shift (a b q : ℂ) (n : ℕ) :
    H435 (a * q) (b * q ^ 2) q n = q ^ (2 * n) * H435 a b q n := by
  rw [H435_eq_prod, H435_eq_prod]
  calc
    ∏ k ∈ Finset.range n,
        (b * q ^ 2 - (a * q) ^ 2 * q ^ (2 * k + 2)) =
      ∏ k ∈ Finset.range n,
        (q ^ 2 * (b - a ^ 2 * q ^ (2 * k + 2))) := by
        apply Finset.prod_congr rfl
        intro k _hk
        ring
    _ = (∏ _k ∈ Finset.range n, q ^ 2) *
        ∏ k ∈ Finset.range n, (b - a ^ 2 * q ^ (2 * k + 2)) := by
      rw [Finset.prod_mul_distrib]
    _ = q ^ (2 * n) *
        ∏ k ∈ Finset.range n, (b - a ^ 2 * q ^ (2 * k + 2)) := by
      simp only [Finset.prod_const, Finset.card_range]
      rw [← pow_mul]

/-- The positive clearing product exposes its first factor under `a -> a*q`. -/
theorem aPositiveInfinity_parameter_shift
    (a q : ℂ) (hq : ‖q‖ < 1) :
    aPositiveInfinity a q =
      (1 - a * q) * aPositiveInfinity (a * q) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift (a * q) q hq 1
  simpa [aPositiveInfinity, Upstream.finiteQPoch] using h

/-- The negative even tail exposes its first factor under `a -> a*q`. -/
theorem aNegativeEvenTail_parameter_shift
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    aNegativeEvenTail a q n =
      (1 + a * q ^ (2 * n + 1)) *
        aNegativeEvenTail (a * q) q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q ^ (2 * n + 1)) q hq 1
  have hshift :
      (-a * q ^ (2 * n + 1)) * q =
        -(a * q) * q ^ (2 * n + 1) := by ring
  simp only [pow_one] at h
  rw [hshift] at h
  simpa [aNegativeEvenTail, Upstream.finiteQPoch] using h

/-- One factor separates consecutive `b` tails. -/
theorem bTail_succ_split
    (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    bTail b q n =
      (1 - b * q ^ (2 * n + 2)) * bTail b q (n + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (b * q ^ (2 * n + 2)) (q ^ 2) hq2 1
  have hshift :
      (b * q ^ (2 * n + 2)) * q ^ 2 =
        b * q ^ (2 * (n + 1) + 2) := by
    rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add]
    ring
  simpa [bTail, Upstream.finiteQPoch, hshift] using h

theorem shifted_negative_even_tail_eq_435
    (a q : ℂ) (n : ℕ) :
    aNegativeEvenTail (a * q) q n = aNegativeTail a q n := by
  unfold aNegativeEvenTail aNegativeTail
  congr 1
  rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, pow_add]
  ring

theorem aNegativeEvenTail_eq_denominatorTail (a q : ℂ) (n : ℕ) :
    aNegativeEvenTail a q n =
      Entry_4_2_16.denominatorTail a q (2 * n) := by
  unfold aNegativeEvenTail Entry_4_2_16.denominatorTail
  congr 1
  rw [show 2 * n + 1 = 1 + 2 * n by omega, pow_add]
  ring

/-- The left summands already satisfy the cleared q-difference equation
term by term. -/
theorem clearedLeftTerm_qdifference
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    clearedLeftTerm a b q n =
      Entry_4_3_5.clearedLeftTerm a b q n +
        a * q * (1 - a * q) *
          clearedLeftTerm (a * q) (b * q ^ 2) q n := by
  unfold clearedLeftTerm Entry_4_3_5.clearedLeftTerm
  rw [H435_parameter_shift,
    aPositiveInfinity_parameter_shift a q hq,
    aNegativeEvenTail_parameter_shift a q hq n,
    shifted_negative_even_tail_eq_435]
  ring

/-- Integer normalization of the exponent printed in Entry 4.3.7. -/
theorem sourceExponent437_eq (n : ℕ) :
    n * (5 * n + 1) / 2 =
      2 * n ^ 2 + RNotesQseries.triangular n := by
  have heven : 2 ∣ n * (5 * n + 1) := by
    rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
    · subst n
      refine ⟨k * (5 * (2 * k) + 1), ?_⟩
      ring
    · subst n
      refine ⟨(2 * k + 1) * (5 * k + 3), ?_⟩
      ring
  have hprinted :
      2 * (n * (5 * n + 1) / 2) = n * (5 * n + 1) :=
    Nat.mul_div_cancel' heven
  have htri := RNotesQseries.two_mul_triangular n
  nlinarith

theorem sourceExponent435_sub_437 (n : ℕ) :
    n * (5 * n + 3) / 2 = n * (5 * n + 1) / 2 + n := by
  rw [sourceExponent437_eq, Entry_4_3_5.sourceExponent435_eq]

/-- The part of the right summand difference carrying `1-q^n`; its zero
initial term is the branch that is reindexed by one. -/
noncomputable def rightFirstPiece (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
      q ^ (n * (5 * n + 1) / 2) * bTail b q n * (1 - q ^ n) /
    Upstream.finiteQPoch q q n

/-- The complementary part of the right summand difference. -/
noncomputable def rightSecondPiece (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
      q ^ (n * (5 * n + 1) / 2) * bTail b q n *
      (a * q ^ (3 * n + 1) * (1 - a * q ^ (n + 1))) /
    Upstream.finiteQPoch q q n

/-- The difference between Entry 4.3.7 and Entry 4.3.5 splits into the two
branches used in the editors' reindexing. -/
theorem clearedRightTerm_sub_435
    (a b q : ℂ) (n : ℕ) :
    clearedRightTerm a b q n -
        Entry_4_3_5.clearedRightTerm a b q n =
      rightFirstPiece a b q n + rightSecondPiece a b q n := by
  unfold clearedRightTerm Entry_4_3_5.clearedRightTerm
    rightFirstPiece rightSecondPiece
  have hsplit :
      (1 - a ^ 2 * q ^ (4 * n + 2)) -
          q ^ n * (1 - a * q ^ (2 * n + 1)) =
        (1 - q ^ n) +
          a * q ^ (3 * n + 1) * (1 - a * q ^ (n + 1)) := by
    ring
  have hpow :
      q ^ (n * (5 * n + 3) / 2) =
        q ^ (n * (5 * n + 1) / 2) * q ^ n := by
    rw [← pow_add, sourceExponent435_sub_437]
  rw [hpow]
  simp only [div_eq_mul_inv]
  calc
    _ = (Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
          q ^ (n * (5 * n + 1) / 2) * bTail b q n *
          (Upstream.finiteQPoch q q n)⁻¹) *
        ((1 - a ^ 2 * q ^ (4 * n + 2)) -
          q ^ n * (1 - a * q ^ (2 * n + 1))) := by ring
    _ = (Upstream.finiteQPoch (a * q) q n * H435 a b q n * a ^ n *
          q ^ (n * (5 * n + 1) / 2) * bTail b q n *
          (Upstream.finiteQPoch q q n)⁻¹) *
        ((1 - q ^ n) +
          a * q ^ (3 * n + 1) * (1 - a * q ^ (n + 1))) := by rw [hsplit]
    _ = _ := by ring

theorem rightFirstPiece_zero (a b q : ℂ) :
    rightFirstPiece a b q 0 = 0 := by
  simp [rightFirstPiece]

theorem bTail_parameter_shift (b q : ℂ) (n : ℕ) :
    bTail (b * q ^ 2) q n = bTail b q (n + 1) := by
  unfold bTail
  congr 1
  rw [show 2 * (n + 1) + 2 = 2 + (2 * n + 2) by omega, pow_add]
  ring

theorem sourceExponent437_succ (n : ℕ) :
    (n + 1) * (5 * (n + 1) + 1) / 2 =
      n * (5 * n + 1) / 2 + (3 * n + 1) + (2 * n + 2) := by
  rw [sourceExponent437_eq, sourceExponent437_eq]
  rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring,
    RNotesQseries.triangular_succ]
  simp only [Nat.succ_eq_add_one]
  omega

/-- The common monomial left after the right-hand reindexing. -/
noncomputable def rightCombinedCore (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q (n + 1) * H435 a b q n *
      a ^ (n + 1) * q ^ (n * (5 * n + 1) / 2 + (3 * n + 1)) *
      bTail b q (n + 1) / Upstream.finiteQPoch q q n

theorem rightFirstPiece_succ_eq_core
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    rightFirstPiece a b q (n + 1) =
      rightCombinedCore a b q n *
        (q ^ (2 * n + 2) * (b - a ^ 2 * q ^ (2 * n + 2))) := by
  have hfac : 1 - q ^ (n + 1) ≠ 0 := by
    have h := qPochhammerFactor_ne_zero_of_finiteQPoch q q
      (fun m => finiteEulerPochhammer_ne_zero q hq m) n
    simpa [qPochhammerFactor, pow_succ'] using h
  unfold rightFirstPiece rightCombinedCore
  rw [H435_succ, sourceExponent437_succ, pow_add]
  rw [show Upstream.finiteQPoch q q (n + 1) =
      Upstream.finiteQPoch q q n * (1 - q ^ (n + 1)) by
        rw [Upstream.finiteQPoch_succ, pow_succ']]
  field_simp [hfac, finiteEulerPochhammer_ne_zero q hq n]
  ring

theorem rightSecondPiece_eq_core
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    rightSecondPiece a b q n =
      rightCombinedCore a b q n * (1 - b * q ^ (2 * n + 2)) := by
  unfold rightSecondPiece rightCombinedCore
  rw [Upstream.finiteQPoch_succ]
  rw [show a * q * q ^ n = a * q ^ (n + 1) by rw [pow_succ']; ring]
  rw [bTail_succ_split b q hq n]
  rw [pow_succ]
  ring

theorem shifted_clearedRightTerm_eq_core
    (a b q : ℂ) (n : ℕ) :
    a * q * (1 - a * q) *
        clearedRightTerm (a * q) (b * q ^ 2) q n =
      rightCombinedCore a b q n * (1 - a ^ 2 * q ^ (4 * n + 4)) := by
  unfold clearedRightTerm rightCombinedCore
  rw [H435_parameter_shift, bTail_parameter_shift,
    ← positive_right_prefix a q n]
  have hfactor :
      (a * q) ^ 2 * q ^ (4 * n + 2) =
        a ^ 2 * q ^ (4 * n + 4) := by
    rw [show 4 * n + 4 = 2 + (4 * n + 2) by omega, pow_add]
    ring
  rw [hfactor]
  rw [mul_pow]
  rw [show q ^ (2 * n) = (q ^ n) ^ 2 by
    rw [show 2 * n = n * 2 by omega, pow_mul]]
  rw [show q ^ (n * (5 * n + 1) / 2 + (3 * n + 1)) =
      q ^ (n * (5 * n + 1) / 2) * q ^ (3 * n + 1) by rw [pow_add]]
  rw [show q ^ (3 * n + 1) = (q ^ n) ^ 3 * q by
    rw [pow_add, pow_one, show 3 * n = n * 3 by omega, pow_mul]]
  ring

/-- After the first branch is reindexed, the two adjacent pieces combine
without division by any parameter-dependent factor. -/
theorem rightFirstPiece_succ_add_second
    (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    rightFirstPiece a b q (n + 1) + rightSecondPiece a b q n =
      a * q * (1 - a * q) *
        clearedRightTerm (a * q) (b * q ^ 2) q n := by
  rw [rightFirstPiece_succ_eq_core a b q hq n,
    rightSecondPiece_eq_core a b q hq n,
    shifted_clearedRightTerm_eq_core]
  ring

end

end RNotes.PartII.Chapter04.Entry_4_3_7


