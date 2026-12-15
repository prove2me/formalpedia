-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:33.475889+00:00
-- url     : https://prove2.me/submissions/9c2c4057-9619-47db-bade-999aac5af403

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2c.hex_dd.Def_RNotes_PartII_Chapter02_Entry_2_3_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_3_4`

Title: A theta dissection of a quadratic-exponent sum.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.4, p. 48, eq. (2.3.4).
Follows from: `RNotes.PartII.Chapter02.Entry_2_3_4.identity`. rnote proves the identity on norm q < 1; the theta numerator is ramanujanTheta(-q^6,-q^10) + q*ramanujanTheta(-q^2,-q^14) as in the node.
Difference: leftTerm_summable is exported; theta summability conjuncts come from Foundation lemmas.
Difference: Denominator nonvanishing is recorded in sourceDenominators.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => (-(q ^ 6)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 10)) ^ (k * (k - 1) / 2).toNat) ∧
    Summable (fun k : ℤ => (-(q ^ 2)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 14)) ^ (k * (k - 1) / 2).toNat) ∧
    Summable (fun k : ℤ => (-(q ^ 2)) ^ (k.natAbs ^ 2)) ∧
    thetaPhi (-(q ^ 2)) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 4) n * q ^ (n ^ 2 + n) /
      (qPoch (q ^ 2) (q ^ 2) n * qPoch (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * n + 1))))
      ((ramanujanTheta (-(q ^ 6)) (-(q ^ 10)) +
        q * ramanujanTheta (-(q ^ 2)) (-(q ^ 14))) / thetaPhi (-(q ^ 2))) := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_3_4.chapterDomain q := hq
  have hqPoch : ∀ (x y : ℂ) (n : ℕ), qPoch x y n = RNotes.Upstream.finiteQPoch x y n := by
    intro x y n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  -- The theta exponent identity: forward + backward = |n|^2.
  have hFB : ∀ n : ℤ,
      RNotes.thetaForwardExponent n + RNotes.thetaBackwardExponent n = n.natAbs ^ 2 := by
    intro n
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, RNotes.thetaForwardExponent_cast, RNotes.thetaBackwardExponent_cast]
    have hF : 2 * RNotes.thetaForwardInteger n = n * (n + 1) := by
      unfold RNotes.thetaForwardInteger
      rw [mul_comm]
      exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
    have hB : 2 * RNotes.thetaBackwardInteger n = n * (n - 1) := by
      unfold RNotes.thetaBackwardInteger
      rw [mul_comm]
      have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
        convert Int.two_dvd_mul_add_one (n - 1) using 1
        ring
      exact Int.ediv_mul_cancel hdiv
    have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      rw [Nat.cast_pow, pow_two, ← Nat.cast_mul, Int.natAbs_mul_self, pow_two]
    rw [hn]
    nlinarith [hF, hB]
  -- Summability of the first theta series.
  have hsum1 : Summable (fun k : ℤ => (-(q ^ 6)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 10)) ^ (k * (k - 1) / 2).toNat) := by
    have hq16 : ‖(-(q ^ 6)) * (-(q ^ 10))‖ < 1 := by
      rw [show (-(q ^ 6)) * (-(q ^ 10)) = q ^ 16 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have h := RNotes.thetaSummable_of_norm_mul_lt_one (-(q ^ 6)) (-(q ^ 10)) hq16
    exact h.congr fun k => by
      rw [RNotes.ramanujanThetaTerm, RNotes.thetaForwardExponent,
        RNotes.thetaBackwardExponent]
  -- Summability of the second theta series.
  have hsum2 : Summable (fun k : ℤ => (-(q ^ 2)) ^ (k * (k + 1) / 2).toNat *
      (-(q ^ 14)) ^ (k * (k - 1) / 2).toNat) := by
    have hq16 : ‖(-(q ^ 2)) * (-(q ^ 14))‖ < 1 := by
      rw [show (-(q ^ 2)) * (-(q ^ 14)) = q ^ 16 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have h := RNotes.thetaSummable_of_norm_mul_lt_one (-(q ^ 2)) (-(q ^ 14)) hq16
    exact h.congr fun k => by
      rw [RNotes.ramanujanThetaTerm, RNotes.thetaForwardExponent,
        RNotes.thetaBackwardExponent]
  -- Summability of the third theta series.
  have hterm3 : ∀ k : ℤ,
      RNotes.ramanujanThetaTerm (-(q ^ 2)) (-(q ^ 2)) k = (-(q ^ 2)) ^ (k.natAbs ^ 2) := by
    intro k
    rw [RNotes.ramanujanThetaTerm, ← pow_add, hFB k]
  have hsum3 : Summable (fun k : ℤ => (-(q ^ 2)) ^ (k.natAbs ^ 2)) := by
    have hq4 : ‖(-(q ^ 2)) * (-(q ^ 2))‖ < 1 := by
      rw [show (-(q ^ 2)) * (-(q ^ 2)) = q ^ 4 by ring, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    exact (RNotes.thetaSummable_of_norm_mul_lt_one (-(q ^ 2)) (-(q ^ 2)) hq4).congr hterm3
  -- Identification of thetaPhi(-q^2) with rnote's phiNeg.
  have htheta_phi : thetaPhi (-(q ^ 2)) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg (q ^ 2) := by
    rw [thetaPhi, RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg, RNotes.ramanujanTheta]
    exact tsum_congr fun n => (hterm3 n).symm
  have hphi_ne : thetaPhi (-(q ^ 2)) ≠ 0 := by
    rw [htheta_phi]
    exact (RNotes.PartII.Chapter02.Entry_2_3_4.sourceDenominators q hq').2.2.2
  -- The main series, transported from rnote's leftSeries.
  have hleft : HasSum
      (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 4) n * q ^ (n ^ 2 + n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * n + 1))))
      ((ramanujanTheta (-(q ^ 6)) (-(q ^ 10)) +
        q * ramanujanTheta (-(q ^ 2)) (-(q ^ 14))) / thetaPhi (-(q ^ 2))) := by
    have h := (RNotes.PartII.Chapter02.Entry_2_3_4.leftTerm_summable q hq').hasSum
    have hid := RNotes.PartII.Chapter02.Entry_2_3_4.identity q hq'
    rw [RNotes.PartII.Chapter02.Entry_2_3_4.statement] at hid
    rw [RNotes.PartII.Chapter02.Entry_2_3_4.rightNumerator] at hid
    rw [← htheta_phi] at hid
    have h' : HasSum
        (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 4) n * q ^ (n ^ 2 + n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (q ^ 2) (q ^ 4) n * (1 - q ^ (2 * n + 1))))
        (RNotes.PartII.Chapter02.Entry_2_3_4.leftSeries q) := by
      apply HasSum.congr_fun h
      intro n
      simp only [RNotes.PartII.Chapter02.Entry_2_3_4.leftTerm, hqPoch]
    rw [hid] at h'
    exact h'
  exact ⟨hsum1, hsum2, hsum3, hphi_ne, hleft⟩
