-- Prove2me | solution 1 for Erdos274.Step4Criterion.exists_cube_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:59.766033+00:00
-- url     : https://prove2.me/submissions/c4255cd1-081f-481c-9433-1f634073b29a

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
theorem _root_.solution (p : ℕ) : ∃ t, t ^ 3 ≤ p ∧ p < (t + 1) ^ 3 := by
  have h : ∃ t, p < (t + 1) ^ 3 :=
    ⟨p, lt_of_lt_of_le (Nat.lt_succ_self p) (Nat.le_self_pow (by norm_num) _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · rw [h0]
    simp
  · obtain ⟨s, hs⟩ : ∃ s, Nat.find h = s + 1 := ⟨Nat.find h - 1, by omega⟩
    have hmin := Nat.find_min h (show s < Nat.find h by omega)
    rw [hs]
    exact not_lt.mp hmin
end Erdos274.Step4Criterion
