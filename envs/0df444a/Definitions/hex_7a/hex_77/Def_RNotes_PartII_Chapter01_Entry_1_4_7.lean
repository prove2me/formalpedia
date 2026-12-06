-- Prove2me | Definitions.hex_7a.hex_77.Def_RNotes_PartII_Chapter01_Entry_1_4_7
-- name    : RNotes_PartII_Chapter01_Entry_1_4_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T23:32:59.839564+00:00
-- url     : https://prove2.me/theorems/7a777e1b-8e7f-5f96-98ef-8ed5ced50158
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.Entry_1_4_7
-- statement:
--   Support module `RNotes.PartII.Chapter01.Entry_1_4_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 44 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.Entry_1_4_7 of the rnote repository at 163a232e.

import Definitions.hex_a0.hex_ca.Def_RNotes_PartII_Chapter01_Entry_1_4_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.7

The displayed identity is contiguous to Entry 1.4.6.  Shifting the free
parameter from `a` to `a*q` and using the first-factor recurrence for finite
and infinite q-Pochhammer products gives the new left side.  On the right,
the even branch reduces termwise, while the odd branch reduces by a
telescoping contiguous relation.  This avoids repeating the three singular
limits used in the book's proof.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_7

open RNotes
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.7. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * q ^ (n * (n + 1)) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series on the left side. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The first summand on the right side. -/
noncomputable def firstRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) n *
      (-q) ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (-q) (-q) n

/-- The first series on the right side. -/
noncomputable def firstRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, firstRightTerm a q n

/-- The second summand on the right side. -/
noncomputable def secondRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) *
      q ^ (2 * n ^ 2 + 4 * n + 1) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- The second series on the right side. -/
noncomputable def secondRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, secondRightTerm a q n

/-- Entry 1.4.7 exactly as printed. -/
noncomputable def statement (a q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q) q /
        qPochhammerInfinity (-q) q * leftSeries a q =
    firstRightSeries a q + a * secondRightSeries a q

/-! ## Absolute convergence -/

/-- The left series from Entry 1.4.6 is absolutely summable. -/
theorem previousLeftSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (Entry_1_4_6.leftTerm a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a‖
  let K : ℝ := 1 + R * ‖q‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      q q a R hq hR0 (by rfl) n
  have htail := Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [Entry_1_4_6.leftTerm, div_eq_mul_inv, norm_mul, norm_mul]
  calc
    ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖q ^ n ^ 2‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (K ^ n *
        ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The left series of Entry 1.4.7 is absolutely summable. -/
theorem leftSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (leftTerm a q) := by
  apply (previousLeftSeries_summable a q hq).norm.of_norm_bounded
  intro n
  have hpow : n * (n + 1) = n ^ 2 + n := by ring
  have hqpow : ‖q ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hterm :
      leftTerm a q n = Entry_1_4_6.leftTerm a q n * q ^ n := by
    unfold leftTerm Entry_1_4_6.leftTerm
    rw [hpow, pow_add]
    ring
  rw [hterm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hqpow

/-- The first right-side series is absolutely summable. -/
theorem firstRightSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (firstRightTerm a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hq )
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (-q) (-q) (by first | exact hq | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [sourceDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta sourceDomain; simpa [sourceDomain] using hq) | simpa [sourceDomain] using hq ) (by first | exact hq | (have hsimpa_aux := hq; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hq ))
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (-q) (-q) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a ^ 2‖
  let K : ℝ := 1 + R * ‖q ^ 2‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      (q ^ 2) (q ^ 2) (a ^ 2) R hq2 hR0 (by rfl) n
  have hsign :
      ‖(-q) ^ RNotesQseries.triangular n‖ =
        ‖q ^ RNotesQseries.triangular n‖ := by
    simp only [norm_pow, norm_neg]
  rw [firstRightTerm, div_eq_mul_inv, norm_mul, norm_mul, hsign]
  calc
    ‖RNotes.Upstream.finiteQPoch
          (a ^ 2 * q ^ 2) (q ^ 2) n‖ *
          ‖q ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹‖ ≤
        K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (K ^ n *
        ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The first right-side series from Entry 1.4.6 is absolutely summable. -/
theorem previousFirstRightSeries_summable (a q : ℂ)
    (hq : sourceDomain q) :
    Summable (Entry_1_4_6.firstRightTerm a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hq4 := Entry_1_4_6.norm_q_four_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) hq4
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 4) (q ^ 4) hq4 hq4)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a ^ 2‖
  let K : ℝ := 1 + R * ‖q ^ 2‖
  let L : ℝ := K ^ 2
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      L (q ^ 2) hL0 hq2).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      (q ^ 2) (q ^ 2) (a ^ 2) R hq2 hR0 (by rfl) (2 * n)
  have htail := Entry_1_4_6.norm_twoSqPower_le_sqBaseTriangular q hq n
  have hsign : ‖(-1 : ℂ) ^ n‖ = 1 := by simp
  have hKL : K ^ (2 * n) = L ^ n := by
    dsimp [L]
    rw [← pow_mul]
  rw [hKL] at hfinite
  rw [Entry_1_4_6.firstRightTerm, div_eq_mul_inv,
    norm_mul, norm_mul, norm_mul, hsign, one_mul]
  calc
    ‖RNotes.Upstream.finiteQPoch
          (a ^ 2 * q ^ 2) (q ^ 2) (2 * n)‖ *
          ‖q ^ (2 * n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ ≤
        L ^ n *
          ‖(q ^ 2) ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (L ^ n *
        ‖(q ^ 2) ^ RNotesQseries.triangular n‖) := by ring

/-- The second right-side series is absolutely summable. -/
theorem secondRightSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (secondRightTerm a q) := by
  apply (previousFirstRightSeries_summable a q hq).norm.of_norm_bounded
  intro n
  have hqpow : ‖q ^ (4 * n + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hterm :
      secondRightTerm a q n =
        Entry_1_4_6.firstRightTerm a q n * q ^ (4 * n + 1) := by
    unfold secondRightTerm Entry_1_4_6.firstRightTerm
    rw [pow_add]
    ring
  rw [hterm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hqpow

/-- The second right-side series from Entry 1.4.6 is absolutely summable. -/
theorem previousSecondRightSeries_summable (a q : ℂ)
    (hq : sourceDomain q) :
    Summable (Entry_1_4_6.secondRightTerm a q) := by
  apply (firstRightSeries_summable a q hq).norm.of_norm_bounded
  intro n
  have hqpow : ‖(-q) ^ (n + 1)‖ ≤ 1 := by
    rw [norm_pow, norm_neg]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hterm :
      Entry_1_4_6.secondRightTerm a q n =
        firstRightTerm a q n * (-q) ^ (n + 1) := by
    unfold Entry_1_4_6.secondRightTerm firstRightTerm
    rw [RNotesQseries.triangular_succ, pow_add]
    simp only [div_eq_mul_inv, Nat.succ_eq_add_one]
    ac_rfl
  rw [hterm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hqpow

/-! ## Contiguous reduction to Entry 1.4.6 -/

/-- The finite-parameter recurrence produces the additional factor `q^n`
on the new left side. -/
theorem leftTerm_contiguous (a q : ℂ) (n : ℕ) :
    a * q * leftTerm a q n =
      Entry_1_4_6.leftTerm a q n -
        (1 - a * q) * Entry_1_4_6.leftTerm (a * q) q n := by
  have hshift := finiteQPoch_parameter_shift (a * q) q n
  have hpow : n * (n + 1) = n ^ 2 + n := by ring
  unfold leftTerm Entry_1_4_6.leftTerm
  rw [hpow, pow_add]
  simp only [div_eq_mul_inv]
  linear_combination
    q ^ (n ^ 2) *
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ * hshift

/-- Whole-series form of the left contiguous relation. -/
theorem leftSeries_contiguous (a q : ℂ) (hq : sourceDomain q) :
    a * q * leftSeries a q =
      Entry_1_4_6.leftSeries a q -
        (1 - a * q) * Entry_1_4_6.leftSeries (a * q) q := by
  have hleft := leftSeries_summable a q hq
  have hold := previousLeftSeries_summable a q hq
  have hshift := previousLeftSeries_summable (a * q) q hq
  rw [leftSeries, Entry_1_4_6.leftSeries, Entry_1_4_6.leftSeries]
  calc
    a * q * ∑' n : ℕ, leftTerm a q n =
        ∑' n : ℕ, a * q * leftTerm a q n := by
      rw [hleft.tsum_mul_left]
    _ = ∑' n : ℕ,
        (Entry_1_4_6.leftTerm a q n -
          (1 - a * q) * Entry_1_4_6.leftTerm (a * q) q n) :=
      tsum_congr (leftTerm_contiguous a q)
    _ = (∑' n : ℕ, Entry_1_4_6.leftTerm a q n) -
        ∑' n : ℕ,
          (1 - a * q) * Entry_1_4_6.leftTerm (a * q) q n :=
      hold.tsum_sub (hshift.mul_left (1 - a * q))
    _ = (∑' n : ℕ, Entry_1_4_6.leftTerm a q n) -
        (1 - a * q) *
          ∑' n : ℕ, Entry_1_4_6.leftTerm (a * q) q n := by
      rw [hshift.tsum_mul_left]

/-- The product-multiplied left side is the corresponding contiguous
combination of the two sides from Entry 1.4.6. -/
theorem printedLeft_contiguous (a q : ℂ) (hq : sourceDomain q) :
    a * q *
        (qPochhammerInfinity (-a * q) q /
          qPochhammerInfinity (-q) q * leftSeries a q) =
      qPochhammerInfinity (-a * q) q /
          qPochhammerInfinity (-q) q *
            Entry_1_4_6.leftSeries a q -
        (1 - a ^ 2 * q ^ 2) *
          (qPochhammerInfinity (-(a * q) * q) q /
            qPochhammerInfinity (-q) q *
              Entry_1_4_6.leftSeries (a * q) q) := by
  have hprod :=
    Entry_1_4_1.qPochhammerInfinity_neg_bq_one_step a q hq
  have hseries := leftSeries_contiguous a q hq
  have hscaled := congrArg
    (fun z : ℂ =>
      qPochhammerInfinity (-a * q) q /
        qPochhammerInfinity (-q) q * z)
    hseries
  rw [hprod] at hscaled ⊢
  have hparameter : -(a * q) * q = -a * q ^ 2 := by ring
  rw [hparameter]
  linear_combination hscaled

/-! ## The even branch -/

/-- Shifting the quadratic parameter by one base step gives the displayed
finite-product difference. -/
theorem finiteSquarePoch_difference (a q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch
          (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) -
        (1 - a ^ 2 * q ^ 2) *
          RNotes.Upstream.finiteQPoch
            ((a * q) ^ 2 * q ^ 2) (q ^ 2) (2 * n) =
      a ^ 2 * q ^ 2 * q ^ (4 * n) *
        RNotes.Upstream.finiteQPoch
          (a ^ 2 * q ^ 2) (q ^ 2) (2 * n) := by
  have hshift :=
    finiteQPoch_parameter_shift (a ^ 2 * q ^ 2) (q ^ 2) (2 * n)
  have hparameter :
      (a ^ 2 * q ^ 2) * q ^ 2 = (a * q) ^ 2 * q ^ 2 := by ring
  have hpower : (q ^ 2) ^ (2 * n) = q ^ (4 * n) := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hparameter, hpower] at hshift
  linear_combination -hshift

/-- The new second-right summand is the old even summand times its
additional power of `q`. -/
theorem secondRightTerm_eq_previous_mul (a q : ℂ) (n : ℕ) :
    secondRightTerm a q n =
      Entry_1_4_6.firstRightTerm a q n * q ^ (4 * n + 1) := by
  unfold secondRightTerm Entry_1_4_6.firstRightTerm
  rw [pow_add]
  ring

/-- Termwise contiguous relation for the even branch. -/
theorem previousFirstRightTerm_contiguous (a q : ℂ) (n : ℕ) :
    Entry_1_4_6.firstRightTerm a q n -
        (1 - a ^ 2 * q ^ 2) *
          Entry_1_4_6.firstRightTerm (a * q) q n =
      a ^ 2 * q * secondRightTerm a q n := by
  have hfinite := finiteSquarePoch_difference a q n
  rw [secondRightTerm_eq_previous_mul]
  unfold Entry_1_4_6.firstRightTerm
  have hsucc : q ^ (4 * n + 1) = q ^ (4 * n) * q := by
    rw [pow_succ]
  rw [hsucc]
  simp only [div_eq_mul_inv]
  linear_combination
    (-1 : ℂ) ^ n * q ^ (2 * n ^ 2) *
      (RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹ * hfinite

/-- Whole-series contiguous relation for the even branch. -/
theorem previousFirstRightSeries_contiguous (a q : ℂ)
    (hq : sourceDomain q) :
    Entry_1_4_6.firstRightSeries a q -
        (1 - a ^ 2 * q ^ 2) *
          Entry_1_4_6.firstRightSeries (a * q) q =
      a ^ 2 * q * secondRightSeries a q := by
  have hold := previousFirstRightSeries_summable a q hq
  have hshift := previousFirstRightSeries_summable (a * q) q hq
  have hnew := secondRightSeries_summable a q hq
  rw [Entry_1_4_6.firstRightSeries,
    Entry_1_4_6.firstRightSeries, secondRightSeries]
  calc
    (∑' n : ℕ, Entry_1_4_6.firstRightTerm a q n) -
          (1 - a ^ 2 * q ^ 2) *
            ∑' n : ℕ, Entry_1_4_6.firstRightTerm (a * q) q n =
        (∑' n : ℕ, Entry_1_4_6.firstRightTerm a q n) -
          ∑' n : ℕ, (1 - a ^ 2 * q ^ 2) *
            Entry_1_4_6.firstRightTerm (a * q) q n := by
      rw [hshift.tsum_mul_left]
    _ = ∑' n : ℕ,
        (Entry_1_4_6.firstRightTerm a q n -
          (1 - a ^ 2 * q ^ 2) *
            Entry_1_4_6.firstRightTerm (a * q) q n) :=
      (hold.tsum_sub (hshift.mul_left (1 - a ^ 2 * q ^ 2))).symm
    _ = ∑' n : ℕ, a ^ 2 * q * secondRightTerm a q n :=
      tsum_congr (previousFirstRightTerm_contiguous a q)
    _ = a ^ 2 * q * ∑' n : ℕ, secondRightTerm a q n := by
      rw [hnew.tsum_mul_left]

/-! ## The odd branch -/

/-- The old odd summand is the new first-right summand times the next
power in its triangular exponent. -/
theorem previousSecondRightTerm_eq_first_mul (a q : ℂ) (n : ℕ) :
    Entry_1_4_6.secondRightTerm a q n =
      firstRightTerm a q n * (-q) ^ (n + 1) := by
  unfold Entry_1_4_6.secondRightTerm firstRightTerm
  rw [RNotesQseries.triangular_succ, pow_add]
  simp only [div_eq_mul_inv, Nat.succ_eq_add_one]
  ac_rfl

/-- Parameter shift for the new first-right summand. -/
theorem firstRightTerm_parameter_shift (a q : ℂ) (n : ℕ) :
    (1 - a ^ 2 * q ^ 2) * firstRightTerm (a * q) q n =
      (1 - a ^ 2 * q ^ 2 * q ^ (2 * n)) *
        firstRightTerm a q n := by
  have hshift :=
    finiteQPoch_parameter_shift (a ^ 2 * q ^ 2) (q ^ 2) n
  have hparameter :
      (a ^ 2 * q ^ 2) * q ^ 2 = (a * q) ^ 2 * q ^ 2 := by ring
  have hpower : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [← pow_mul]
  rw [hparameter, hpower] at hshift
  unfold firstRightTerm
  simp only [div_eq_mul_inv]
  linear_combination
    (-q) ^ RNotesQseries.triangular n *
      (RNotes.Upstream.finiteQPoch (-q) (-q) n)⁻¹ * hshift

/-- The factor killed by the next denominator prefix is nonzero. -/
theorem one_sub_negPower_ne_zero (q : ℂ) (hq : sourceDomain q)
    (n : ℕ) :
    1 - (-q) ^ (n + 1) ≠ 0 := by
  have hden := (Entry_1_4_6.sourceDenominators q hq).2.2 (n + 1)
  have hpower : -q * (-q) ^ n = (-q) ^ (n + 1) := by
    rw [pow_succ']
  rw [RNotes.Upstream.finiteQPoch_succ, hpower] at hden
  exact (mul_ne_zero_iff.mp hden).2

/-- Recurrence for the first-right summand with its next denominator
factor cancelled. -/
theorem firstRightTerm_succ_cancel (a q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    firstRightTerm a q (n + 1) * (1 - (-q) ^ (n + 1)) =
      firstRightTerm a q n *
        (1 - a ^ 2 * q ^ 2 * q ^ (2 * n)) *
          (-q) ^ (n + 1) := by
  have hden := (Entry_1_4_6.sourceDenominators q hq).2.2 n
  have hfactor := one_sub_negPower_ne_zero q hq n
  have hqpower : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [← pow_mul]
  have hnegpower : -q * (-q) ^ n = (-q) ^ (n + 1) := by
    rw [pow_succ']
  unfold firstRightTerm
  rw [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ,
    RNotesQseries.triangular_succ,
    hqpower, hnegpower, pow_add]
  field_simp [hden, hfactor]

/-- The quotient of the next negative power by `q`. -/
theorem negPower_succ_div (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-q) ^ (n + 1) / q = -((-q) ^ n) := by
  rw [pow_succ]
  field_simp [hq0]

/-- Telescoper for the odd contiguous relation. -/
noncomputable def oddTelescoper (a q : ℂ) (n : ℕ) : ℂ :=
  firstRightTerm a q n * (1 - (-q) ^ n)

/-- The odd contiguous difference is a forward telescoping difference. -/
theorem oddDifference_eq_telescoper (a q : ℂ)
    (hq : sourceDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    ((1 - a ^ 2 * q ^ 2) *
          Entry_1_4_6.secondRightTerm (a * q) q n -
        Entry_1_4_6.secondRightTerm a q n / q) -
        firstRightTerm a q n =
      oddTelescoper a q (n + 1) - oddTelescoper a q n := by
  rw [previousSecondRightTerm_eq_first_mul,
    previousSecondRightTerm_eq_first_mul]
  rw [← mul_assoc,
    firstRightTerm_parameter_shift a q n]
  unfold oddTelescoper
  rw [firstRightTerm_succ_cancel a q hq n,
    mul_div_assoc,
    negPower_succ_div q hq0 n]
  ring

/-- The odd telescoper is absolutely summable. -/
theorem oddTelescoper_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (oddTelescoper a q) := by
  have hfirst := firstRightSeries_summable a q hq
  have hweighted :
      Summable (fun n : ℕ => firstRightTerm a q n * (-q) ^ n) := by
    apply hfirst.norm.of_norm_bounded
    intro n
    have hpow : ‖(-q) ^ n‖ ≤ 1 := by
      rw [norm_pow, norm_neg]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hpow
  apply (hfirst.sub hweighted).congr
  intro n
  unfold oddTelescoper
  ring

/-- Whole-series contiguous relation for the odd branch. -/
theorem previousSecondRightSeries_contiguous (a q : ℂ)
    (hq : sourceDomain q) (hq0 : q ≠ 0) :
    (1 - a ^ 2 * q ^ 2) *
          Entry_1_4_6.secondRightSeries (a * q) q -
        Entry_1_4_6.secondRightSeries a q / q =
      firstRightSeries a q := by
  have hfirst := firstRightSeries_summable a q hq
  have hold := previousSecondRightSeries_summable a q hq
  have hshift := previousSecondRightSeries_summable (a * q) q hq
  have htel := oddTelescoper_summable a q hq
  have htelShift : Summable (fun n : ℕ => oddTelescoper a q (n + 1)) := by
    simpa [Function.comp_def] using
      htel.comp_injective Nat.succ_injective
  have hzero :
      (∑' n : ℕ,
        (((1 - a ^ 2 * q ^ 2) *
              Entry_1_4_6.secondRightTerm (a * q) q n -
            Entry_1_4_6.secondRightTerm a q n / q) -
          firstRightTerm a q n)) = 0 := by
    calc
      (∑' n : ℕ,
          (((1 - a ^ 2 * q ^ 2) *
                Entry_1_4_6.secondRightTerm (a * q) q n -
              Entry_1_4_6.secondRightTerm a q n / q) -
            firstRightTerm a q n)) =
          ∑' n : ℕ,
            (oddTelescoper a q (n + 1) - oddTelescoper a q n) :=
        tsum_congr (oddDifference_eq_telescoper a q hq hq0)
      _ = (∑' n : ℕ, oddTelescoper a q (n + 1)) -
          ∑' n : ℕ, oddTelescoper a q n :=
        htelShift.tsum_sub htel
      _ = 0 := by
        rw [htel.tsum_eq_zero_add]
        simp [oddTelescoper]
  have hscaledShift := hshift.mul_left (1 - a ^ 2 * q ^ 2)
  have hscaledOld := hold.div_const q
  have hsum :
      (∑' n : ℕ,
        (((1 - a ^ 2 * q ^ 2) *
              Entry_1_4_6.secondRightTerm (a * q) q n -
            Entry_1_4_6.secondRightTerm a q n / q) -
          firstRightTerm a q n)) =
        ((1 - a ^ 2 * q ^ 2) *
              Entry_1_4_6.secondRightSeries (a * q) q -
            Entry_1_4_6.secondRightSeries a q / q) -
          firstRightSeries a q := by
    rw [Entry_1_4_6.secondRightSeries,
      Entry_1_4_6.secondRightSeries, firstRightSeries]
    rw [(hscaledShift.sub hscaledOld).tsum_sub hfirst]
    rw [hscaledShift.tsum_sub hscaledOld]
    rw [hshift.tsum_mul_left, tsum_div_const]
  rw [hsum] at hzero
  exact sub_eq_zero.mp hzero

/-! ## Assembly on the nonzero locus -/

/-- Entry 1.4.7 follows from the contiguous pair of Entry 1.4.6 identities
away from the removable parameter endpoints. -/
theorem identity_of_ne_zero (a q : ℂ) (hq : sourceDomain q)
    (ha0 : a ≠ 0) (hq0 : q ≠ 0) :
    statement a q := by
  have hcont := printedLeft_contiguous a q hq
  have hprevious := Entry_1_4_6.identity a q hq
  have hpreviousShift := Entry_1_4_6.identity (a * q) q hq
  rw [Entry_1_4_6.statement] at hprevious hpreviousShift
  rw [hprevious, hpreviousShift] at hcont
  have heven := previousFirstRightSeries_contiguous a q hq
  have hodd := previousSecondRightSeries_contiguous a q hq hq0
  rw [statement]
  apply mul_left_cancel₀ (mul_ne_zero ha0 hq0)
  calc
    a * q *
          (qPochhammerInfinity (-a * q) q /
            qPochhammerInfinity (-q) q * leftSeries a q) =
        (Entry_1_4_6.firstRightSeries a q -
            a * Entry_1_4_6.secondRightSeries a q) -
          (1 - a ^ 2 * q ^ 2) *
            (Entry_1_4_6.firstRightSeries (a * q) q -
              a * q * Entry_1_4_6.secondRightSeries (a * q) q) :=
      hcont
    _ = (Entry_1_4_6.firstRightSeries a q -
            (1 - a ^ 2 * q ^ 2) *
              Entry_1_4_6.firstRightSeries (a * q) q) +
          a * q *
            ((1 - a ^ 2 * q ^ 2) *
                Entry_1_4_6.secondRightSeries (a * q) q -
              Entry_1_4_6.secondRightSeries a q / q) := by
      field_simp [hq0]
      ring
    _ = a ^ 2 * q * secondRightSeries a q +
          a * q * firstRightSeries a q := by
      rw [heven, hodd]
    _ = a * q *
          (firstRightSeries a q + a * secondRightSeries a q) := by
      ring

/-! ## Removable endpoints -/

/-- At `a=0`, the new left summand is Euler's parameter summand with base
`q²`. -/
theorem leftTerm_zero_parameter (q : ℂ) (n : ℕ) :
    leftTerm 0 q n = Entry_1_4_6.eulerParameterTerm (q ^ 2) 1 n := by
  have htri := RNotesQseries.two_mul_triangular n
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  rw [show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (n * (n + 1)) by
    rw [← pow_mul, htri]]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- Euler product evaluation of the left series at `a=0`. -/
theorem leftSeries_zero_parameter (q : ℂ) (hq : sourceDomain q) :
    leftSeries 0 q = qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  calc
    leftSeries 0 q = Entry_1_4_6.eulerParameterSeries (q ^ 2) 1 := by
      apply tsum_congr
      exact leftTerm_zero_parameter q
    _ = qPochhammerInfinity (-(1 : ℂ) * q ^ 2) (q ^ 2) :=
      Entry_1_4_6.eulerParameterSeries_eq_product (q ^ 2) 1 hq2
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) := by ring_nf

/-- At `a=0`, the first right summand is Euler's parameter summand with
base `-q`. -/
theorem firstRightTerm_zero_parameter (q : ℂ) (n : ℕ) :
    firstRightTerm 0 q n =
      Entry_1_4_6.eulerParameterTerm (-q) 1 n := by
  unfold firstRightTerm Entry_1_4_6.eulerParameterTerm
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- Euler product evaluation of the first right series at `a=0`. -/
theorem firstRightSeries_zero_parameter (q : ℂ) (hq : sourceDomain q) :
    firstRightSeries 0 q = qPochhammerInfinity q (-q) := by
  have hneg : Entry_1_4_6.sourceDomain (-q) := by
    simpa [sourceDomain, Entry_1_4_6.sourceDomain] using hq
  calc
    firstRightSeries 0 q =
        Entry_1_4_6.eulerParameterSeries (-q) 1 := by
      apply tsum_congr
      exact firstRightTerm_zero_parameter q
    _ = qPochhammerInfinity (-(1 : ℂ) * (-q)) (-q) :=
      Entry_1_4_6.eulerParameterSeries_eq_product (-q) 1 hneg
    _ = qPochhammerInfinity q (-q) := by ring_nf

/-- Product identity matching the two Euler evaluations at `a=0`. -/
theorem zeroParameter_product_identity (q : ℂ) (hq : sourceDomain q) :
    qPochhammerInfinity q (-q) * qPochhammerInfinity (-q) q =
      qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  have hsplitPos :=
    qPochhammerInfinity_even_odd q (-q) (by first | exact hq | (have hsimpa_aux := hq; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hq )
  have hsplitPos' :
      qPochhammerInfinity q (-q) =
        qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    simpa [show (-q) ^ 2 = q ^ 2 by ring,
      show q * (-q) = -q ^ 2 by ring] using hsplitPos
  have hsplitNeg := qPochhammerInfinity_even_odd (-q) q hq
  have hsplitNeg' :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    simpa [show (-q) * q = -q ^ 2 by ring] using hsplitNeg
  have hmul := qPochhammerInfinity_mul_neg q (q ^ 2) hq2
  have hmul' :
      qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, mul_comm] using hmul
  have hreciprocal := Entry_1_4_6.t1_reciprocal_product q hq
  calc
    qPochhammerInfinity q (-q) * qPochhammerInfinity (-q) q =
        (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) *
          (qPochhammerInfinity (-q) (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
      rw [hsplitPos', hsplitNeg']
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            (qPochhammerInfinity q (q ^ 2) *
              qPochhammerInfinity (-q) (q ^ 2))) := by ring
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (-q ^ 2) (q ^ 2) *
            qPochhammerInfinity (q ^ 2) (q ^ 4)) := by rw [hmul']
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) * 1 := by
      rw [hreciprocal]
    _ = qPochhammerInfinity (-q ^ 2) (q ^ 2) := by ring

/-- Entry 1.4.7 at the removable endpoint `a=0`. -/
theorem identity_zero_parameter (q : ℂ) (hq : sourceDomain q) :
    statement 0 q := by
  have hden : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hq ) hq
  rw [statement, leftSeries_zero_parameter q hq,
    firstRightSeries_zero_parameter q hq]
  simp only [zero_mul, neg_zero, add_zero]
  have hzeroProduct : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzeroProduct, one_div]
  apply (inv_mul_eq_iff_eq_mul₀ hden).mpr
  simpa [mul_comm] using (zeroParameter_product_identity q hq).symm

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index first-right summand vanishes at `q=0`. -/
theorem firstRightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    firstRightTerm a 0 (n + 1) = 0 := by
  have htri : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [firstRightTerm, htri]

/-- Every second-right summand vanishes at `q=0`. -/
theorem secondRightTerm_q_zero (a : ℂ) (n : ℕ) :
    secondRightTerm a 0 n = 0 := by
  simp [secondRightTerm]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) : leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The first right series has value one at zero base. -/
@[simp] theorem firstRightSeries_q_zero (a : ℂ) :
    firstRightSeries a 0 = 1 := by
  rw [firstRightSeries, tsum_eq_single 0]
  · simp [firstRightTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact firstRightTerm_q_zero_succ a n

/-- The second right series vanishes at zero base. -/
@[simp] theorem secondRightSeries_q_zero (a : ℂ) :
    secondRightSeries a 0 = 0 := by
  rw [secondRightSeries]
  simp_rw [secondRightTerm_q_zero]
  exact tsum_zero

/-- Entry 1.4.7 on the full chapter domain. -/
theorem identity (a q : ℂ) (hq : sourceDomain q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [statement, qPochhammerInfinity, qPochhammerFactor]
  · by_cases ha0 : a = 0
    · subst a
      exact identity_zero_parameter q hq
    · exact identity_of_ne_zero a q hq ha0 hq0

end RNotes.PartII.Chapter01.Entry_1_4_7


