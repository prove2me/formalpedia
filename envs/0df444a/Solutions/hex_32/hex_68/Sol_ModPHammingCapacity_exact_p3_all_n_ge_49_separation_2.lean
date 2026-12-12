-- Prove2me | solution 2 for ModPHammingCapacity.exact_p3_all_n_ge_49_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:59:27.690986+00:00
-- url     : https://prove2.me/submissions/1694db89-5f86-4120-af38-bafb083a5ab5

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_ff.hex_bf.Thm_ModPHammingCapacity_barLambdaMinAux_mem
import Theorems.hex_32.hex_94.Thm_ModPHammingCapacity_barLambdaMinP3_le_neg_one
import Theorems.hex_9b.hex_61.Thm_ModPHammingCapacity_bar_deg_p3_lower_bound
import Theorems.hex_17.hex_00.Thm_ModPHammingCapacity_bar_lambda_p3_sq_bound
import Theorems.hex_bb.hex_cc.Thm_ModPHammingCapacity_exact_p3_n32_n33_n49_separation
import Theorems.hex_5f.hex_4a.Thm_ModPHammingCapacity_exact_p3_permanent_separation_inequality
import Theorems.hex_97.hex_db.Thm_ModPHammingCapacity_int_sq_nonneg

open ModPHammingCapacity

theorem solution :
    ∀ n : Nat, 49 ≤ n →
      barLambdaMinP3 n < 0 ∧
      barDegP3 n + (-barLambdaMinP3 n) > ((1 + n + n * (n - 1) / 2 : Nat) : Int) * (-barLambdaMinP3 n) := by
  intro n hn
  by_cases h49 : n = 49
  · subst h49
    exact exact_p3_n32_n33_n49_separation.2.2
  · have hn50 : 50 ≤ n := by omega
    have hlmin_le : barLambdaMinP3 n ≤ -1 := barLambdaMinP3_le_neg_one n (by omega)
    have hlmin_neg : barLambdaMinP3 n < 0 := by omega
    refine ⟨hlmin_neg, ?_⟩
    let L : Int := -barLambdaMinP3 n
    have hL_pos : 1 ≤ L := by omega
    let q : Nat := 1 + n + n * (n - 1) / 2
    have hdeg := bar_deg_p3_lower_bound n
    have hnum_gt : 2 * ((2 ^ n : Nat) : Int) < 3 * (barDegP3 n + L) := by omega
    obtain ⟨kstar, hk1, hkn, hkeq⟩ := barLambdaMinAux_mem n n (by omega)
    have hL_sq : 9 * (L * L) ≤ 4 * ((3 ^ n : Nat) : Int) := by
      have hsq := bar_lambda_p3_sq_bound n kstar hk1 hkn
      have hLeq : L * L = barLambdaP3 n kstar * barLambdaP3 n kstar := by
        show (-barLambdaMinP3 n) * (-barLambdaMinP3 n) = _
        rw [Int.neg_mul_neg]; exact congrArg (fun x => x * x) hkeq
      rw [hLeq]; exact hsq
    have hineq_nat : 3 ^ n * q ^ 2 < 4 ^ n := exact_p3_permanent_separation_inequality n hn50
    have h4pow : ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      have hnat : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
      exact_mod_cast hnat
    have hineq_int : ((3 ^ n : Nat) : Int) * ((q : Int) * (q : Int)) <
                     ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
      rw [← h4pow]
      have hq2 : q ^ 2 = q * q := Nat.pow_two q
      rw [hq2] at hineq_nat
      exact_mod_cast hineq_nat
    have hLHS_sq : (3 * ((q : Int) * L)) * (3 * ((q : Int) * L)) ≤
                   4 * ((3 ^ n : Nat) : Int) * ((q : Int) * (q : Int)) := by
      have hrw : (3 * ((q : Int) * L)) * (3 * ((q : Int) * L)) =
                 (9 * (L * L)) * ((q : Int) * (q : Int)) := by
        have h1 : (3 * ((q : Int) * L)) * (3 * ((q : Int) * L)) =
                  (3 * 3) * (((q : Int) * L) * ((q : Int) * L)) := by
          rw [Int.mul_assoc, Int.mul_left_comm ((q : Int) * L) 3, ← Int.mul_assoc]
        have h2 : ((q : Int) * L) * ((q : Int) * L) = (L * L) * ((q : Int) * (q : Int)) := by
          rw [Int.mul_comm (q : Int) L, Int.mul_assoc, Int.mul_left_comm (q : Int) L, ← Int.mul_assoc]
        rw [h1, h2, ← Int.mul_assoc]; rfl
      rw [hrw]
      exact Int.mul_le_mul_of_nonneg_right hL_sq (int_sq_nonneg (q : Int))
    have hmid_lt : 4 * ((3 ^ n : Nat) : Int) * ((q : Int) * (q : Int)) <
                   (2 * ((2 ^ n : Nat) : Int)) * (2 * ((2 ^ n : Nat) : Int)) := by
      have hrw1 : 4 * ((3 ^ n : Nat) : Int) * ((q : Int) * (q : Int)) =
                  4 * (((3 ^ n : Nat) : Int) * ((q : Int) * (q : Int))) := Int.mul_assoc ..
      have hrw2 : (2 * ((2 ^ n : Nat) : Int)) * (2 * ((2 ^ n : Nat) : Int)) =
                  4 * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm ((2 ^ n : Nat) : Int) 2, ← Int.mul_assoc]; rfl
      rw [hrw1, hrw2]
      omega
    have hRHS_lt : (2 * ((2 ^ n : Nat) : Int)) * (2 * ((2 ^ n : Nat) : Int)) <
                   (3 * (barDegP3 n + L)) * (3 * (barDegP3 n + L)) := by
      have hpos2 : 0 < 2 * ((2 ^ n : Nat) : Int) := by
        have : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega
      have h1 : (2 * ((2 ^ n : Nat) : Int)) * (2 * ((2 ^ n : Nat) : Int)) <
                (2 * ((2 ^ n : Nat) : Int)) * (3 * (barDegP3 n + L)) :=
        Int.mul_lt_mul_of_pos_left hnum_gt hpos2
      have h2 : (2 * ((2 ^ n : Nat) : Int)) * (3 * (barDegP3 n + L)) <
                (3 * (barDegP3 n + L)) * (3 * (barDegP3 n + L)) :=
        Int.mul_lt_mul_of_pos_right hnum_gt (by omega)
      exact Int.lt_trans h1 h2
    have hsq_lt : (3 * ((q : Int) * L)) * (3 * ((q : Int) * L)) <
                  (3 * (barDegP3 n + L)) * (3 * (barDegP3 n + L)) :=
      Int.lt_of_le_of_lt hLHS_sq (Int.lt_trans hmid_lt hRHS_lt)
    have h3_lt : 3 * ((q : Int) * L) < 3 * (barDegP3 n + L) := by
      by_cases hge : 3 * (barDegP3 n + L) ≤ 3 * ((q : Int) * L)
      · have hnonneg : 0 ≤ 3 * (barDegP3 n + L) := by
          have : 0 < 2 ^ n := Nat.pow_pos (by decide)
          omega
        have hsq_ge : (3 * (barDegP3 n + L)) * (3 * (barDegP3 n + L)) ≤
                      (3 * ((q : Int) * L)) * (3 * ((q : Int) * L)) :=
          Int.le_trans (Int.mul_le_mul_of_nonneg_left hge hnonneg)
                       (Int.mul_le_mul_of_nonneg_right hge (by omega))
        omega
      · omega
    change barDegP3 n + L > (q : Int) * L
    omega
