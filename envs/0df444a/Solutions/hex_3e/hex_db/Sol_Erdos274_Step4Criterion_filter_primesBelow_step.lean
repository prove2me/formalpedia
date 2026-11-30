-- Prove2me | solution 1 for Erdos274.Step4Criterion.filter_primesBelow_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:24.964041+00:00
-- url     : https://prove2.me/submissions/596afbf4-59cd-48e5-a7d7-748a58b19683

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution (M c : ℕ) (hc : 5 ≤ c) :
    ((6 * (M + 1) + 2).primesBelow.filter (c ≤ ·)) ⊆
      ((6 * M + 2).primesBelow.filter (c ≤ ·)) ∪ {6 * M + 5, 6 * M + 7} := by
  intro q hq
  obtain ⟨hq1, hcq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlt, hqp⟩ := Nat.mem_primesBelow.mp hq1
  by_cases hq2 : q < 6 * M + 2
  · exact Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hq2, hqp⟩, hcq⟩)
  refine Finset.mem_union_right _ ?_
  have hcases : q = 6 * M + 2 ∨ q = 6 * M + 3 ∨ q = 6 * M + 4 ∨ q = 6 * M + 5 ∨
      q = 6 * M + 6 ∨ q = 6 * M + 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hqp (Nat.not_prime_of_dvd_of_lt (m := 2) ⟨3 * M + 1, by ring⟩ le_rfl (by omega))
  · exact absurd hqp
      (Nat.not_prime_of_dvd_of_lt (m := 3) ⟨2 * M + 1, by ring⟩ (by norm_num) (by omega))
  · exact absurd hqp (Nat.not_prime_of_dvd_of_lt (m := 2) ⟨3 * M + 2, by ring⟩ le_rfl (by omega))
  · simp
  · exact absurd hqp (Nat.not_prime_of_dvd_of_lt (m := 2) ⟨3 * M + 3, by ring⟩ le_rfl (by omega))
  · simp
end Erdos274.Step4Criterion
