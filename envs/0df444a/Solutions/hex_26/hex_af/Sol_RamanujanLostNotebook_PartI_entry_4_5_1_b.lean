-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_5_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:46:28.440119+00:00
-- url     : https://prove2.me/submissions/ed943239-e828-4d56-8849-0c0c849bc6c5

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_59.hex_b0.Def_RNotes_P2M_PartI_entry_4_5_1_aux
import Theorems.hex_92.hex_99.Thm_RamanujanLostNotebook_PartI_entry_4_2_1
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_5_1_b`

Title: Unilateral representation, component 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.5.1, p. 121, eq. (4.5.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

set_option maxHeartbeats 1000000

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
set_option maxHeartbeats 1000000
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧
    (∀ n : ℕ, qPoch (q ^ 1) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 1 (-1) 0 q) ∧
    (∀ n : ℕ, qPoch (q ^ 4) (q ^ 5) (n + 1) ≠ 0) ∧
    Summable (ch04FiniteDenTerm 4 (11) 6 q) ∧
    eulerF (q ^ 5) * ch04C q = (∑' n : ℕ, ch04FiniteDenTerm 1 (-1) 0 q n) - (∑' n : ℕ, ch04FiniteDenTerm 4 (11) 6 q n) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hqPoch : ∀ a : ℂ, qPochInf a 0 = 1 - a := by
      intro a
      rw [qPochInf, tprod_eq_mulSingle (f := fun k : ℕ => (1 - a * 0^k)) 0]
      · simp
      · intro k hk
        simp
        exact Or.inr hk
    have heuler0 : eulerF 0 = 1 := by
      rw [eulerF, hqPoch]
      norm_num
    have hC0 : ch04C 0 = 1 := by
      rw [ch04C]
      simp [hqPoch]
    have hPoch1 : ∀ n : ℕ, qPoch ((0:ℂ) ^ 1) ((0:ℂ) ^ 5) (n + 1) ≠ 0 := by
      intro n
      simp [qPoch]
    have hPoch4 : ∀ n : ℕ, qPoch ((0:ℂ) ^ 4) ((0:ℂ) ^ 5) (n + 1) ≠ 0 := by
      intro n
      simp [qPoch]
    have hterm1 : ∀ n : ℕ, n ≠ 0 → ch04FiniteDenTerm 1 (-1) 0 (0:ℂ) n = 0 := by
      intro n hn
      rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch, ch04AlternatingTerm]
      have hpos : (0:ℤ) < (5*(n:ℤ)^2 + (-1)*(n:ℤ) + 0)/2 := by
        have hn1 : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hnum : (0:ℤ) < 5*(n:ℤ)^2 + (-1)*(n:ℤ) + 0 := by nlinarith [sq_nonneg (n:ℤ), hn1]
        have h1 : (1:ℤ) ≤ (5*(n:ℤ)^2 + (-1)*(n:ℤ) + 0)/2 := by
          rw [Int.le_ediv_iff_mul_le (by norm_num : (0:ℤ) < 2)]
          nlinarith [sq_nonneg (n:ℤ), hn1]
        omega
      have htoNat : ((5*(n:ℤ)^2 + (-1)*(n:ℤ) + 0)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr hpos)
      rw [zero_pow htoNat, mul_zero, zero_div]
    have hterm2 : ∀ n : ℕ, n ≠ 0 → ch04FiniteDenTerm 4 (11) 6 (0:ℂ) n = 0 := by
      intro n hn
      rw [ch04FiniteDenTerm, e451_qPoch_eq_finiteQPoch, ch04AlternatingTerm]
      have hpos : (0:ℤ) < (5*(n:ℤ)^2 + 11*(n:ℤ) + 6)/2 := by
        have hn1 : (1:ℤ) ≤ (n:ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hnum : (0:ℤ) < 5*(n:ℤ)^2 + 11*(n:ℤ) + 6 := by nlinarith [sq_nonneg (n:ℤ), hn1]
        have h1 : (1:ℤ) ≤ (5*(n:ℤ)^2 + 11*(n:ℤ) + 6)/2 := by
          rw [Int.le_ediv_iff_mul_le (by norm_num : (0:ℤ) < 2)]
          nlinarith [sq_nonneg (n:ℤ), hn1]
        omega
      have htoNat : ((5*(n:ℤ)^2 + 11*(n:ℤ) + 6)/2).toNat ≠ 0 :=
        fun h => absurd (Int.toNat_eq_zero.mp h) (not_le.mpr hpos)
      rw [zero_pow htoNat, mul_zero, zero_div]
    have hS1 : Summable (ch04FiniteDenTerm 1 (-1) 0 (0:ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm1 n (by simpa using hn))
    have hS2 : Summable (ch04FiniteDenTerm 4 (11) 6 (0:ℂ)) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; exact hterm2 n (by simpa using hn))
    have hsum1 : (∑' n : ℕ, ch04FiniteDenTerm 1 (-1) 0 (0:ℂ) n) = 1 := by
      rw [tsum_eq_single 0]
      · norm_num [ch04FiniteDenTerm, ch04AlternatingTerm, qPoch]
      · exact hterm1
    have hsum2 : (∑' n : ℕ, ch04FiniteDenTerm 4 (11) 6 (0:ℂ) n) = 0 := by
      rw [tsum_eq_single 0]
      · norm_num [ch04FiniteDenTerm, ch04AlternatingTerm, qPoch]
      · exact hterm2
    refine ⟨?_, hPoch1, hS1, hPoch4, hS2, ?_⟩
    · rw [hC0]; norm_num
    · rw [hsum1, hsum2, show (0:ℂ)^5 = 0 by norm_num, heuler0, hC0]; norm_num
  · obtain ⟨hf, hC, hE1sum, hE2sum, h421⟩ := entry_4_2_1 q hq
    have hq5 : ‖q^5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hq1 : ‖q^1‖ < 1 := by simpa using hq
    have hq4 : ‖q^4‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    have hPoch1 : ∀ n : ℕ, qPoch (q^1) (q^5) (n+1) ≠ 0 := by
      intro n
      rw [e451_qPoch_eq_finiteQPoch]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^1) (q^5) hq1 hq5 (n+1)
    have hPoch4 : ∀ n : ℕ, qPoch (q^4) (q^5) (n+1) ≠ 0 := by
      intro n
      rw [e451_qPoch_eq_finiteQPoch]
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^4) (q^5) hq4 hq5 (n+1)
    have hS1 : Summable (ch04FiniteDenTerm 1 (-1) 0 q) :=
      (e451_G_summable q (q^5) hq hq5).congr (fun n => (e451_C2c q n).symm)
    have hS2 : Summable (ch04FiniteDenTerm 4 (11) 6 q) :=
      ((e451_G_summable (q^4) (q^5) hq4 hq5).mul_left (q^3)).congr (fun n => (e451_C2d q n).symm)
    have hfC : eulerF (q^5) * ch04C q =
        (∑' n : ℤ, ch04AlternatingTerm 15 1 0 q n) +
          q * (∑' n : ℤ, ch04AlternatingTerm 15 11 0 q n) := by
      rw [h421]
      field_simp [hf]
    have hE1_1 : Summable (fun n : ℕ => ch04AlternatingTerm 15 1 0 q (n:ℤ)) :=
      e451_C5a' q hq
    have hE1_2 : Summable (fun n : ℕ => ch04AlternatingTerm 15 1 0 q (-((n:ℤ)+1))) :=
      (e451_C5d' q hq).neg.congr (fun n => (e451_E1_negSucc q n).symm)
    have hE1split : (∑' n : ℤ, ch04AlternatingTerm 15 1 0 q n) =
        (∑' n : ℕ, ch04AlternatingTerm 15 1 0 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 29 14 q (n:ℤ)) := by
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => ch04AlternatingTerm 15 1 0 q n) hE1_1 hE1_2]
      have hsum2 : (∑' n : ℕ, ch04AlternatingTerm 15 1 0 q (-((n:ℤ)+1))) =
          (∑' n : ℕ, -ch04AlternatingTerm 15 29 14 q (n:ℤ)) :=
        tsum_congr (fun n => e451_E1_negSucc q n)
      rw [hsum2, tsum_neg]
      ring
    have hE2_1 : Summable (fun n : ℕ => q * ch04AlternatingTerm 15 11 0 q (n:ℤ)) :=
      (e451_C5c' q hq).congr (fun n => (e451_E2_nat q n).symm)
    have hE2_2 : Summable (fun n : ℕ => q * ch04AlternatingTerm 15 11 0 q (-((n:ℤ)+1))) :=
      (e451_C5b' q hq).neg.congr (fun n => (e451_E2_negSucc q n).symm)
    have hE2split : q * (∑' n : ℤ, ch04AlternatingTerm 15 11 0 q n) =
        (∑' n : ℕ, ch04AlternatingTerm 15 11 2 q (n:ℤ)) -
          (∑' n : ℕ, ch04AlternatingTerm 15 19 6 q (n:ℤ)) := by
      rw [← tsum_mul_left]
      rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => q * ch04AlternatingTerm 15 11 0 q n) hE2_1 hE2_2]
      have hsum1 : (∑' n : ℕ, q * ch04AlternatingTerm 15 11 0 q (n:ℤ)) =
          (∑' n : ℕ, ch04AlternatingTerm 15 11 2 q (n:ℤ)) :=
        tsum_congr (fun n => e451_E2_nat q n)
      have hsum2 : (∑' n : ℕ, q * ch04AlternatingTerm 15 11 0 q (-((n:ℤ)+1))) =
          (∑' n : ℕ, -ch04AlternatingTerm 15 19 6 q (n:ℤ)) :=
        tsum_congr (fun n => e451_E2_negSucc q n)
      rw [hsum1, hsum2, tsum_neg]
      ring
    have hBdiff : (∑' n : ℕ, ch04FiniteDenTerm 1 (-1) 0 q n) -
        (∑' n : ℕ, ch04FiniteDenTerm 4 (11) 6 q n) =
        ((∑' n : ℕ, ch04AlternatingTerm 15 1 0 q (n:ℤ)) +
          (∑' n : ℕ, ch04AlternatingTerm 15 11 2 q (n:ℤ))) -
        ((∑' n : ℕ, ch04AlternatingTerm 15 19 6 q (n:ℤ)) +
          (∑' n : ℕ, ch04AlternatingTerm 15 29 14 q (n:ℤ))) := by
      rw [e451_C4c q hq hq0, e451_C4d q hq hq0]
      rw [(e451_C5a' q hq).tsum_add (e451_C5c' q hq),
        (e451_C5b' q hq).tsum_add (e451_C5d' q hq)]
    refine ⟨hC, hPoch1, hS1, hPoch4, hS2, ?_⟩
    rw [hfC, hE1split, hE2split]
    rw [hBdiff]
    ring
