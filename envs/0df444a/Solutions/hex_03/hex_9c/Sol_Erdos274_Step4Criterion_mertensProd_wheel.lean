-- Prove2me | solution 1 for Erdos274.Step4Criterion.mertensProd_wheel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:49.628271+00:00
-- url     : https://prove2.me/submissions/6222cff6-2e51-4e10-88af-cd2b21d7d30d

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_42.hex_49.Thm_Erdos274_Step4Criterion_primesBelow_step
public import Theorems.hex_ab.hex_40.Thm_Erdos274_Step4Criterion_pair_cube
public import Theorems.hex_05.hex_26.Thm_Erdos274_PrimeOrder_piBelow_def
public import Theorems.hex_89.hex_9b.Thm_Erdos274_PrimeOrder_piBelow_nonneg
public import Theorems.hex_ae.hex_93.Thm_Erdos274_mertensProd_factor_nonneg
public import Theorems.hex_95.hex_b4.Thm_Erdos274_mertensProd_le_of_subset_two_le


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution (M : ℕ) (hM : 1 ≤ M) :
    mertensProd (6 * M + 2).primesBelow ^ 3 ≤ piBelow 8 ^ 3 * (12 * M + 5) / 17 := by
  have hc0 : 0 ≤ piBelow 8 ^ 3 := pow_nonneg (piBelow_nonneg 8) 3
  induction M, hM using Nat.le_induction with
  | base =>
    rw [piBelow_def]
    norm_num
  | succ M hM ih =>
    have hsub := primesBelow_step M hM
    have htwo : ∀ q ∈ (6 * M + 2).primesBelow ∪ {6 * M + 5, 6 * M + 7}, 2 ≤ q := by
      intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact (Nat.prime_of_mem_primesBelow h).two_le
      · rcases Finset.mem_insert.mp h with rfl | h
        · omega
        · rw [Finset.mem_singleton] at h
          omega
    have hdisj : Disjoint (6 * M + 2).primesBelow {6 * M + 5, 6 * M + 7} := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      have := Nat.lt_of_mem_primesBelow hq
      rcases Finset.mem_insert.mp hq' with rfl | h
      · omega
      · rw [Finset.mem_singleton] at h
        omega
    have hab : 6 * M + 5 ≠ 6 * M + 7 := by omega
    have hU : mertensProd ((6 * M + 2).primesBelow ∪ {6 * M + 5, 6 * M + 7}) =
        mertensProd (6 * M + 2).primesBelow *
          (((6 * M + 5 : ℕ) : ℚ) / ((6 * M + 5 : ℕ) - 1) *
            (((6 * M + 7 : ℕ) : ℚ) / ((6 * M + 7 : ℕ) - 1))) := by
      unfold mertensProd
      rw [Finset.prod_union hdisj, Finset.prod_pair hab]
    have hle := (Erdos274.mertensProd_le_of_subset_two_le htwo hsub).trans_eq hU
    set X := mertensProd (6 * M + 2).primesBelow with hX
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact Finset.prod_nonneg fun q hq ↦ mertensProd_factor_nonneg
        (Nat.prime_of_mem_primesBelow hq)
    have hpair := pair_cube M
    have hA : ((6 * M + 5 : ℕ) : ℚ) = 6 * ((M : ℚ) + 1) - 1 := by push_cast; ring
    have hB : ((6 * M + 7 : ℕ) : ℚ) = 6 * ((M : ℚ) + 1) + 1 := by push_cast; ring
    have hA1 : ((6 * M + 5 : ℕ) : ℚ) - 1 = 6 * ((M : ℚ) + 1) - 2 := by rw [hA]; ring
    have hB1 : ((6 * M + 7 : ℕ) : ℚ) - 1 = 6 * ((M : ℚ) + 1) := by rw [hB]; ring
    rw [hA1, hB1, hA, hB] at hle
    set f := (6 * ((M : ℚ) + 1) - 1) / (6 * ((M : ℚ) + 1) - 2) *
      ((6 * ((M : ℚ) + 1) + 1) / (6 * ((M : ℚ) + 1))) with hf
    have hf0 : 0 ≤ f := by
      rw [hf]
      have : (0 : ℚ) ≤ M := Nat.cast_nonneg M
      apply mul_nonneg <;> apply div_nonneg <;> linarith
    have hle' : mertensProd (6 * (M + 1) + 2).primesBelow ≤ X * f := by
      rw [hf]
      exact hle
    have h0 : 0 ≤ mertensProd (6 * (M + 1) + 2).primesBelow :=
      Finset.prod_nonneg fun q hq ↦ mertensProd_factor_nonneg (Nat.prime_of_mem_primesBelow hq)
    have hden : (0 : ℚ) < 12 * ((M : ℚ) + 1) - 7 := by linarith
    have hf3 : f ^ 3 ≤ (12 * ((M : ℚ) + 1) + 5) / (12 * ((M : ℚ) + 1) - 7) := by
      rw [le_div_iff₀ hden]
      exact hpair
    calc mertensProd (6 * (M + 1) + 2).primesBelow ^ 3
        ≤ (X * f) ^ 3 := pow_le_pow_left₀ h0 hle' 3
      _ = X ^ 3 * f ^ 3 := by ring
      _ ≤ (piBelow 8 ^ 3 * (12 * M + 5) / 17) *
            ((12 * ((M : ℚ) + 1) + 5) / (12 * ((M : ℚ) + 1) - 7)) :=
          mul_le_mul ih hf3 (pow_nonneg hf0 3) (div_nonneg (mul_nonneg hc0 (by positivity))
            (by norm_num))
      _ = piBelow 8 ^ 3 * (12 * ((M + 1 : ℕ) : ℚ) + 5) / 17 := by
          have hne : (12 : ℚ) * M + 5 ≠ 0 := by positivity
          rw [show (12 : ℚ) * ((M : ℚ) + 1) - 7 = 12 * M + 5 by ring]
          push_cast
          field_simp
end Erdos274.Step4Criterion
