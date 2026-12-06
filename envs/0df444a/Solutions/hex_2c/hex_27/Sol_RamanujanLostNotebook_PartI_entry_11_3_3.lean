-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_3_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:52:31.570774+00:00
-- url     : https://prove2.me/submissions/c4b3475e-9583-42b5-be9e-dc34623a2d8e

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_e0.hex_06.Def_RNotes_PartI_Chapter11_Entry_11_3_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_3_3`

Title: Rogers–Ramanujan–Slater series identity (11.3.6).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.3, p. 254, eq. (11.3.6).
Follows from: `RNotes.PartI.Chapter11.Entry_11_3_3.entry_11_3_3`, which proves the statement def `RNotes.PartI.Chapter11.Entry_11_3.entry03` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.3.6).
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n + 1) ≠ 0` and `thetaPhi (-q) ≠ 0`.
Difference: the numerator differs in form: rnote has `H6 (q ^ 2) = (q^2; q^12)_∞ (q^10; q^12)_∞ (q^12; q^12)_∞`; the node has `ramanujanTheta (-(q ^ 2)) (-(q ^ 10))`; equal by the Jacobi triple product (`RNotes.Upstream.jacobiTripleProduct`; its fit here is unchecked).
Difference: rnote `phi` sums `q ^ (n ^ 2)` with an integer exponent (zpow, `n : ℤ`); platform `thetaPhi` uses the natural exponent `n.natAbs ^ 2`; the terms agree pointwise.
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n + 1) ≠ 0) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ n / qPoch q q (2 * n + 1))
      (ramanujanTheta (-(q ^ 2)) (-(q ^ 10)) / thetaPhi (-q)) := by
  have hpoch (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.PartI.Chapter11.poch a b n := by
    rfl
  have hfinite (a b : ℂ) (n : ℕ) :
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
    exact (RNotes.finiteQPoch_eq_prod_range a b n).symm
  have htheta (a b : ℂ) :
      ramanujanTheta a b = RNotes.ramanujanTheta a b := by
    rfl
  have hphi (x : ℂ) : thetaPhi x = RNotes.PartI.Chapter11.phi x := by
    unfold thetaPhi RNotes.PartI.Chapter11.phi
    apply tsum_congr
    intro n
    have he : n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    rw [he, zpow_natCast]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq12 : ‖q ^ 12‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnum : ramanujanTheta (-(q ^ 2)) (-(q ^ 10)) =
      RNotes.PartI.Chapter11.H6 (q ^ 2) := by
    rw [htheta]
    by_cases hq0 : q = 0
    · subst q
      norm_num [RNotes.ramanujanTheta_right_zero, RNotes.PartI.Chapter11.H6,
        RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
    · have hab : ‖(-(q ^ 2)) * (-(q ^ 10))‖ < 1 := by
        rw [show (-(q ^ 2)) * (-(q ^ 10)) = q ^ 12 by ring]
        exact hq12
      rw [RNotes.ramanujanTheta_eq_thetaProduct (-(q ^ 2)) (-(q ^ 10))
        (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
        (neg_ne_zero.mpr (pow_ne_zero 10 hq0)) hab]
      simp only [RNotes.ramanujanThetaProduct, RNotes.PartI.Chapter11.H6,
        neg_neg, show (-(q ^ 2)) * (-(q ^ 10)) = q ^ 12 by ring,
        show (q ^ 2) ^ 5 = q ^ 10 by ring,
        show (q ^ 2) ^ 6 = q ^ 12 by ring] <;> ring
  have hphine : thetaPhi (-q) ≠ 0 := by
    by_cases hq0 : q = 0
    · subst q
      have hz : thetaPhi (0 : ℂ) = 1 := by
        unfold thetaPhi
        rw [tsum_eq_single (0 : ℤ)]
        · simp
        · intro n hn
          have hn' : n.natAbs ≠ 0 := by simpa using hn
          exact zero_pow (pow_ne_zero 2 hn')
      simpa only [neg_zero, hz] using (one_ne_zero : (1 : ℂ) ≠ 0)
    · have hn : -q ≠ 0 := neg_ne_zero.mpr hq0
      have hp : RNotes.PartI.Chapter11.phi (-q) =
          RNotes.ramanujanTheta (-q) (-q) := by
        unfold RNotes.PartI.Chapter11.phi RNotes.ramanujanTheta
        apply tsum_congr
        intro n
        rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq (-q) (-q) (-q)
          hn hn (by ring) n, div_self hn, one_zpow, one_mul]
      have hab : ‖(-q) * (-q)‖ < 1 := by
        rw [show (-q) * (-q) = q ^ 2 by ring]
        exact hq2
      have hO := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
      have hE := RNotes.eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
      rw [hphi, hp, RNotes.ramanujanTheta_eq_thetaProduct (-q) (-q) hn hn hab]
      simp only [RNotes.ramanujanThetaProduct, neg_neg,
        show (-q) * (-q) = q ^ 2 by ring]
      exact mul_ne_zero (mul_ne_zero hO hO) hE
  have hs : Summable (fun n : ℕ =>
      qPoch (-(q ^ 2)) (q ^ 2) n * q ^ n / qPoch q q (2 * n + 1)) := by
    obtain ⟨M, hM⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
        (-(q ^ 2)) (q ^ 2) hq2
    obtain ⟨N, hN⟩ :=
      RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        q q hq (RNotes.eulerPochhammerInfinity_ne_zero q hq)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hmajor : Summable (fun n : ℕ => (M * N) * ‖q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (M * N)
    refine hmajor.of_norm_bounded ?_
    intro n
    simp only [hfinite, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ (M * ‖q‖ ^ n) * N := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (hM n) (pow_nonneg (norm_nonneg q) n))
          (hN (2 * n + 1)) (norm_nonneg _)
          (mul_nonneg hM0 (pow_nonneg (norm_nonneg q) n))
      _ = _ := by ring
  refine ⟨?_, hphine, ?_⟩
  · intro n
    rw [hfinite]
    exact RNotes.finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  · have ht : (∑' n : ℕ,
        qPoch (-(q ^ 2)) (q ^ 2) n * q ^ n / qPoch q q (2 * n + 1)) =
        RNotes.PartI.Chapter11.H6 (q ^ 2) / RNotes.PartI.Chapter11.phi (-q) := by
      simp only [hpoch]
      exact RNotes.PartI.Chapter11.Entry_11_3_3.entry_11_3_3 q hq
    rw [hnum, hphi, ← ht]
    exact hs.hasSum
