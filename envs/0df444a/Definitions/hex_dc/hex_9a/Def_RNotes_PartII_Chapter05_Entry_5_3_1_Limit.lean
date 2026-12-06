-- Prove2me | Definitions.hex_dc.hex_9a.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Limit
-- name    : RNotes_PartII_Chapter05_Entry_5_3_1_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T01:20:59.851481+00:00
-- url     : https://prove2.me/theorems/dc9aefa6-22d2-5562-be28-2b97d05292d9
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_1_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_1_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_1_Limit of the rnote repository at 10f18208.

import Definitions.hex_a6.hex_a5.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Summability

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.1: limiting Bailey specialization

The generic homogeneous limiting Bailey theorem from Entry 4.3.1 is
specialized at base `Q=q^2`, Bailey parameter `Q⁻¹`, and homogeneous
parameter zero.  Its alpha side is then identified directly with
Ramanujan's bilateral theta function.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_1

open RNotes

noncomputable section

noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  sourceBeta a q n * (q ^ 2) ^ (n ^ 2)

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

noncomputable def alphaWeightedSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceAlpha a q n * (q ^ 2) ^ (n ^ 2)

/-- The homogeneous Bailey weight collapses to the square power required by
the source after `A=(q²)⁻¹`, `b=0`, `Q=q²`. -/
theorem specialized_H_weight (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ 0 (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n =
      (q ^ 2) ^ (n ^ 2) := by
  rw [RNotes.PartII.Chapter04.Entry_4_3_1.H_zero_b]
  have htri := RNotesQseries.two_mul_triangular n
  have hexp :
      RNotesQseries.triangular n + RNotesQseries.triangular n =
        n ^ 2 + n := by nlinarith [htri]
  rw [show
    ((q ^ 2)⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n *
        (q ^ 2) ^ RNotesQseries.triangular n =
      ((q ^ 2)⁻¹) ^ n *
        ((q ^ 2) ^ RNotesQseries.triangular n *
          (q ^ 2) ^ RNotesQseries.triangular n) by ring,
    ← pow_add, hexp, pow_add, inv_pow]
  field_simp [hq0]

/-- The generic limiting Bailey theorem yields exactly the source beta and
alpha series after the elementary weight normalization. -/
theorem limitingBailey_crossMultiplied
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * leftSeries a q =
      alphaWeightedSeries a q := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hparam : (q ^ 2)⁻¹ * (q ^ 2) ^ 2 = q ^ 2 := by
    field_simp [hq0]
  have hbailey (N : ℕ) :
      (∑ k ∈ Finset.range (N + 1),
          sourceAlpha a q k /
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
              Upstream.finiteQPoch ((q ^ 2)⁻¹ * (q ^ 2) ^ 2) (q ^ 2) (N + k))) =
        sourceBeta a q N := by
    rw [hparam]
    exact (sourceBeta_eq_baileySum a q ha hq N).symm
  have hlimit :=
    RNotes.PartII.Chapter04.Entry_4_3_1.homogeneousLimitingBailey
      (q ^ 2)⁻¹ 0 (q ^ 2) (sourceAlpha a q) (sourceBeta a q)
      hq2 (fun n => by
        rw [hparam]
        exact finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n)
      hbailey (sourceAlpha_doubleTerm_summable a q hq hq0)
  have hzeroProduct : qPochhammerInfinity (0 : ℂ) (q ^ 2) = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hparam] at hlimit
  rw [leftSeries, alphaWeightedSeries]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (∑' n : ℕ, leftTerm a q n) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (∑' n : ℕ,
            RNotes.PartII.Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ 0 (q ^ 2) n *
              (q ^ 2) ^ RNotesQseries.triangular n * sourceBeta a q n) := by
      congr 1
      apply tsum_congr
      intro n
      unfold leftTerm
      rw [specialized_H_weight q hq0]
      ring
    _ = ∑' n : ℕ,
          sourceAlpha a q n *
            RNotes.PartII.Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ 0 (q ^ 2) n *
              (q ^ 2) ^ RNotesQseries.triangular n := by
      simpa only [zero_mul, neg_zero, hzeroProduct, mul_one] using hlimit
    _ = ∑' n : ℕ, sourceAlpha a q n * (q ^ 2) ^ (n ^ 2) := by
      apply tsum_congr
      intro n
      rw [show
        sourceAlpha a q n *
              RNotes.PartII.Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ 0 (q ^ 2) n *
                (q ^ 2) ^ RNotesQseries.triangular n =
            sourceAlpha a q n *
              (RNotes.PartII.Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ 0 (q ^ 2) n *
                (q ^ 2) ^ RNotesQseries.triangular n) by ring,
        specialized_H_weight q hq0]

/-- Positive-index theta terms have the source's cubic square weight. -/
theorem theta_positive_term (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (a * q ^ 3) (q ^ 3 / a) (n : ℤ) =
      a ^ n * q ^ (3 * n ^ 2) := by
  have hprod : (a * q ^ 3) * (q ^ 3 / a) = q ^ 6 := by
    field_simp [ha]
  rw [ramanujanThetaTerm_natCast, thetaNatTerm, hprod, mul_pow]
  have hchoose := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  have hqpow : q ^ (3 * n) * (q ^ 6) ^ Nat.choose n 2 =
      q ^ (3 * n ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [show (q ^ 3) ^ n = q ^ (3 * n) by rw [← pow_mul]]
  rw [show a ^ n * q ^ (3 * n) * (q ^ 6) ^ Nat.choose n 2 =
      a ^ n * (q ^ (3 * n) * (q ^ 6) ^ Nat.choose n 2) by ring,
    hqpow]

/-- Negative-index theta terms give the reciprocal Laurent half. -/
theorem theta_negative_term (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (a * q ^ 3) (q ^ 3 / a) (-(n : ℤ)) =
      a⁻¹ ^ n * q ^ (3 * n ^ 2) := by
  have hprod : (a * q ^ 3) * (q ^ 3 / a) = q ^ 6 := by
    field_simp [ha]
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm, hprod, div_pow,
    div_eq_mul_inv]
  have hchoose := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  have hqpow : q ^ (3 * n) * (q ^ 6) ^ Nat.choose n 2 =
      q ^ (3 * n ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [show (q ^ 3) ^ n = q ^ (3 * n) by rw [← pow_mul]]
  rw [show q ^ (3 * n) * (a ^ n)⁻¹ * (q ^ 6) ^ Nat.choose n 2 =
      (a ^ n)⁻¹ * (q ^ (3 * n) * (q ^ 6) ^ Nat.choose n 2) by ring,
    hqpow, ← inv_pow]

/-- The alpha side of the specialized Bailey transform is exactly the
Ramanujan theta function printed in Entry 5.3.1. -/
theorem alphaWeightedSeries_eq_ramanujanTheta
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    alphaWeightedSeries a q =
      ramanujanTheta (a * q ^ 3) (q ^ 3 / a) := by
  let A : ℂ := a * q ^ 3
  let B : ℂ := q ^ 3 / a
  have hprod : A * B = q ^ 6 := by
    dsimp [A, B]
    field_simp [ha]
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs : ThetaSummable A B := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [hprod]
    exact hq6
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg] at hs
  have hneg : Summable
      (fun n : ℕ => ramanujanThetaTerm A B (-((n : ℤ) + 1))) := by
    simpa using (summable_nat_add_iff 1).2 hs.2
  have hposShift : Summable
      (fun n : ℕ => ramanujanThetaTerm A B ((n + 1 : ℕ) : ℤ)) := by
    simpa using (summable_nat_add_iff 1).2 hs.1
  have hsplit := tsum_of_nat_of_neg_add_one hs.1 hneg
  have halpha := sourceAlpha_weighted_summable a q hq
  rw [alphaWeightedSeries, halpha.tsum_eq_zero_add, ramanujanTheta, hsplit]
  rw [sourceAlpha_zero]
  have hpair :
      (∑' n : ℕ, sourceAlpha a q (n + 1) * (q ^ 2) ^ ((n + 1) ^ 2)) =
        (∑' n : ℕ, ramanujanThetaTerm A B (n : ℤ)) - 1 +
          ∑' n : ℕ, ramanujanThetaTerm A B (-((n : ℤ) + 1)) := by
    rw [show (∑' n : ℕ, ramanujanThetaTerm A B (n : ℤ)) - 1 =
        ∑' n : ℕ, ramanujanThetaTerm A B ((n + 1 : ℕ) : ℤ) by
      rw [hs.1.tsum_eq_zero_add]
      have hzero : ramanujanThetaTerm A B (0 : ℤ) = 1 := by
        norm_num [ramanujanThetaTerm, thetaForwardExponent,
          thetaBackwardExponent]
      norm_num only [Nat.cast_zero]
      rw [hzero]
      ring]
    rw [← hposShift.tsum_add hneg]
    apply tsum_congr
    intro n
    dsimp [A, B]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      theta_positive_term a q ha (n + 1)]
    rw [theta_negative_term a q ha (n + 1)]
    rw [show (q ^ 2) ^ ((n + 1) ^ 2) = q ^ (2 * (n + 1) ^ 2) by
      rw [← pow_mul]]
    have hqcombine :
        q ^ ((n + 1) ^ 2) * q ^ (2 * (n + 1) ^ 2) =
          q ^ (3 * (n + 1) ^ 2) := by
      rw [← pow_add]
      congr 1
      ring
    rw [show
      (a ^ (n + 1) + a⁻¹ ^ (n + 1)) * q ^ ((n + 1) ^ 2) *
          q ^ (2 * (n + 1) ^ 2) =
        (a ^ (n + 1) + a⁻¹ ^ (n + 1)) *
          (q ^ ((n + 1) ^ 2) * q ^ (2 * (n + 1) ^ 2)) by ring,
      hqcombine]
    ring
  rw [hpair]
  ring

end

end RNotes.PartII.Chapter05.Entry_5_3_1


