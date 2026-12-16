-- Prove2me | Definitions.hex_2d.hex_aa.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Analytic
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Analytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:16:31.178478+00:00
-- url     : https://prove2.me/theorems/2daa1ff4-aa53-588b-af00-c94774e919fd
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Analytic
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Analytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Analytic of the rnote repository at ff7e780a.

import Definitions.hex_f9.hex_3c.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Finite
import Definitions.hex_37.hex_0f.Def_RNotes_PartII_Chapter01_Entry_1_6_4
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: source syntax and cleared analytic layer

The printed sentence says that `a` and `b` are arbitrary complex numbers;
the ambient Chapter 4 convention supplies `‖q‖ < 1`.  Ordinary Lean
quotients do not interpret that sentence on all of this disk: the left odd
denominator has genuine poles, while the reciprocal `b` block and some right
products have removable presentations.  The definitions below keep the
literal display separate from a denominator-cleared homogeneous form.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes
open Filter
open scoped BigOperators Topology

noncomputable section

/-- The ambient Chapter 4 disk. -/
def sourceDomain (_a _b q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The left summand exactly as printed in Entry 4.3.5. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n *
      b ^ n * q ^ (n * (n + 1)) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-a * q) q (2 * n + 1))

/-- The left series exactly as printed in Entry 4.3.5. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The inner right summand exactly as printed in Entry 4.3.5. -/
noncomputable def rightInnerTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n *
      Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n *
      (1 - a * q ^ (2 * n + 1)) * a ^ n * b ^ n *
      q ^ (n * (5 * n + 3) / 2) /
    (Upstream.finiteQPoch q q n *
      Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n)

/-- The right series exactly as printed in Entry 4.3.5. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
      qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
    ∑' n : ℕ, rightInnerTerm a b q n

/-- Entry 4.3.5 in its literal ordinary-quotient presentation. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  leftSeries a b q = rightSeries a b q

/-- The global product cleared on the right-hand side. -/
noncomputable def aInfinity (a q : ℂ) : ℂ :=
  qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2)

/-- The positive sign-paired product occurring after clearing the left side. -/
noncomputable def aPositiveInfinity (a q : ℂ) : ℂ :=
  qPochhammerInfinity (a * q) q

/-- The shifted negative tail after the printed odd denominator. -/
noncomputable def aNegativeTail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-a * q ^ (2 * n + 2)) q

/-- The shifted `b` tail after the finite right prefix. -/
noncomputable def bTail (b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (b * q ^ (2 * n + 2)) (q ^ 2)

/-- The ordinary source denominator condition for the odd left factors. -/
def leftDenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (-a * q) q (2 * n + 1) ≠ 0

/-- The ordinary source denominator condition for the finite right `b` prefixes. -/
def bPrefixAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ,
    Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n ≠ 0

/-- A sufficient ordinary-quotient locus for the complete printed display. -/
def literalDomain (a b q : ℂ) : Prop :=
  sourceDomain a b q ∧ b ≠ 0 ∧ leftDenominatorAdmissible a q ∧
    bPrefixAdmissible b q ∧ aInfinity a q ≠ 0

/-- Cleared left summand; no reciprocal `b` or printed odd denominator remains. -/
noncomputable def clearedLeftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * H435 a b q n * q ^ (n * (n + 1)) *
      aPositiveInfinity a q * aNegativeTail a q n /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- Cleared right summand; only Euler denominators remain. -/
noncomputable def clearedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) q n * H435 a b q n *
      (1 - a * q ^ (2 * n + 1)) * a ^ n *
      q ^ (n * (5 * n + 3) / 2) * bTail b q n /
    Upstream.finiteQPoch q q n

/-- Denominator-cleared Entry 4.3.5. -/
noncomputable def clearedLeftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedLeftTerm a b q n

noncomputable def clearedRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, clearedRightTerm a b q n

/-- Denominator-cleared Entry 4.3.5. -/
noncomputable def clearedStatement (a b q : ℂ) : Prop :=
  clearedLeftSeries a b q = clearedRightSeries a b q

/-- Squaring preserves the ambient Chapter 4 disk. -/
theorem norm_q_sq_lt_one (a b q : ℂ) (hq : sourceDomain a b q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- Euler prefixes are nonzero on the source disk. -/
theorem euler_prefix_ne_zero (q : ℂ) (hq : sourceDomain a b q) (n : ℕ) :
    Upstream.finiteQPoch q q n ≠ 0 := by
  exact finiteEulerPochhammer_ne_zero q hq n

theorem euler_sq_prefix_ne_zero (q : ℂ) (hq : sourceDomain a b q)
    (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
  exact finiteEulerPochhammer_ne_zero (q ^ 2)
    (norm_q_sq_lt_one _ _ q hq) n

/-- The source odd denominator is nonzero on the explicit literal locus. -/
theorem left_denominator_ne_zero_of_literalDomain
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    Upstream.finiteQPoch (-a * q) q (2 * n + 1) ≠ 0 :=
  h.2.2.1 n

/-- The source right `b` prefix is nonzero on the explicit literal locus. -/
theorem b_prefix_ne_zero_of_literalDomain
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n ≠ 0 :=
  h.2.2.2.1 n

/-- The global clearing product is nonzero on the explicit literal locus. -/
theorem a_infinity_ne_zero_of_literalDomain
    (a b q : ℂ) (h : literalDomain a b q) :
    aInfinity a q ≠ 0 :=
  h.2.2.2.2

/-- Concrete genuine pole permitted by the source's phrase “arbitrary”. -/
theorem source_left_pole :
    Upstream.finiteQPoch (-(-2 : ℂ) * (1 / 2 : ℂ)) (1 / 2 : ℂ) 1 = 0 := by
  norm_num [Upstream.finiteQPoch]

/-- Lean's totalized reciprocal presentation at `b=0` is not homogeneous. -/
theorem source_b_zero_is_removable :
    Upstream.finiteQPoch ((1 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ 2 / 0)
        ((1 / 2 : ℂ) ^ 2) 1 * (0 : ℂ) ^ 1 = 0 ∧
      H435 1 0 (1 / 2 : ℂ) 1 = -(1 / 4 : ℂ) := by
  constructor
  · norm_num [Upstream.finiteQPoch]
  · rw [H435_zero_b]
    norm_num

/-- A finite `b` prefix can vanish even though `‖q‖<1`. -/
theorem source_b_prefix_zero :
    Upstream.finiteQPoch ((4 : ℂ) * (1 / 2 : ℂ) ^ 2)
        ((1 / 2 : ℂ) ^ 2) 1 = 0 := by
  norm_num [Upstream.finiteQPoch]

/-- Sign pairing identifies the clearing product with the two base-`q`
products used by the left bridge. -/
theorem aInfinity_sign_pair (a q : ℂ) (hq : ‖q‖ < 1) :
    aInfinity a q =
      aPositiveInfinity a q * qPochhammerInfinity (-a * q) q := by
  have hpair := qPochhammerInfinity_mul_neg (a * q) q hq
  simpa only [aInfinity, aPositiveInfinity, mul_pow, mul_neg, neg_mul,
    mul_assoc] using hpair.symm

/-- Split the negative product after the printed odd denominator. -/
theorem negativeProduct_split (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (-a * q) q =
      Upstream.finiteQPoch (-a * q) q (2 * n + 1) *
        aNegativeTail a q n := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (-a * q) q hq (2 * n + 1)
  have hshift :
      (-a * q) * q ^ (2 * n + 1) = -a * q ^ (2 * n + 2) := by
    rw [pow_succ']
    ring
  simpa only [aNegativeTail, hshift] using h

/-- Split the right `b` product after its finite prefix. -/
theorem bProduct_split (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity (b * q ^ 2) (q ^ 2) =
      Upstream.finiteQPoch (b * q ^ 2) (q ^ 2) n * bTail b q n := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (b * q ^ 2) (q ^ 2) hq2 n
  have hshift :
      (b * q ^ 2) * (q ^ 2) ^ n = b * q ^ (2 * n + 2) := by
    rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
    rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
    simp only [pow_two]
    ring
  simpa only [bTail, hshift] using h

/-- The global clearing product splits exactly into the left odd prefix and
its positive/negative infinite tails. -/
theorem aInfinity_split (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    aInfinity a q =
      Upstream.finiteQPoch (-a * q) q (2 * n + 1) *
        (aPositiveInfinity a q * aNegativeTail a q n) := by
  rw [aInfinity_sign_pair a q hq, negativeProduct_split a q hq n]
  ring

/-- On the literal locus, clearing the global product converts one left
summand to its homogeneous form. -/
theorem leftTerm_bridge
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    aInfinity a q * leftTerm a b q n = clearedLeftTerm a b q n := by
  unfold leftTerm clearedLeftTerm
  rw [aInfinity_split a q h.1 n]
  have hhom := literalPoch_mul_pow_eq_H435 a b q h.2.1 n
  have hden :
      Upstream.finiteQPoch (-(a * q)) q (1 + n * 2) ≠ 0 := by
    convert left_denominator_ne_zero_of_literalDomain a b q h n using 1 <;> (try rfl)
    congr 1 <;> ring
  have hP :
      Upstream.finiteQPoch (-(a * q)) q (2 * n + 1) ≠ 0 := by
    convert left_denominator_ne_zero_of_literalDomain a b q h n using 1 <;> (try rfl)
    congr 1 <;> ring
  field_simp [euler_sq_prefix_ne_zero q h.1 n,
    hden]
  rw [← hhom]
  have hcancel :
      Upstream.finiteQPoch (-(a * q)) q (2 * n + 1) *
          (Upstream.finiteQPoch (-(a * q)) q (2 * n + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hP
  simp only [mul_assoc]
  ring

/-- On the literal locus, clearing the global product and the right finite
prefix converts one right summand to its tail form. -/
theorem rightTerm_bridge
    (a b q : ℂ) (h : literalDomain a b q) (n : ℕ) :
    aInfinity a q *
        (qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
          aInfinity a q * rightInnerTerm a b q n) =
      clearedRightTerm a b q n := by
  unfold rightInnerTerm clearedRightTerm
  rw [bProduct_split b q h.1 n]
  have hhom := literalPoch_mul_pow_eq_H435 a b q h.2.1 n
  field_simp [a_infinity_ne_zero_of_literalDomain a b q h,
    euler_prefix_ne_zero q h.1 n,
    b_prefix_ne_zero_of_literalDomain a b q h n]
  rw [← hhom]
  ring

/-- The left literal series becomes the cleared left series after global
product multiplication. -/
theorem leftSeries_bridge
    (a b q : ℂ) (h : literalDomain a b q) :
    aInfinity a q * leftSeries a b q = clearedLeftSeries a b q := by
  unfold leftSeries clearedLeftSeries
  rw [← tsum_mul_left]
  exact tsum_congr (leftTerm_bridge a b q h)

/-- The right literal series becomes the cleared right series after global
product multiplication. -/
theorem rightSeries_bridge
    (a b q : ℂ) (h : literalDomain a b q) :
    aInfinity a q * rightSeries a b q = clearedRightSeries a b q := by
  unfold aInfinity rightSeries clearedRightSeries
  calc
    qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
        (qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
          qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            ∑' n : ℕ, rightInnerTerm a b q n) =
        qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
          (∑' n : ℕ,
            qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
              qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
                rightInnerTerm a b q n) := by
      rw [tsum_mul_left]
    _ = ∑' n : ℕ,
          qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
            (qPochhammerInfinity (b * q ^ 2) (q ^ 2) /
              qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
                rightInnerTerm a b q n) := by
      rw [← tsum_mul_left]
    _ = ∑' n : ℕ, clearedRightTerm a b q n :=
      tsum_congr (rightTerm_bridge a b q h)

end

end RNotes.PartII.Chapter04.Entry_4_3_5


