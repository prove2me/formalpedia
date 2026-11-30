-- Prove2me | solution 1 for Erdos274.Step4Criterion.sum_Ico_inv_cube_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:43.481422+00:00
-- url     : https://prove2.me/submissions/b14abaac-0184-4711-90fa-03dadf7473fe

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_d1.hex_95.Thm_Erdos274_Step4Criterion_inv_cube_le_tele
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
theorem _root_.solution (t : ℕ) (ht : 1 ≤ t) (K : ℕ) :
    ∑ n ∈ Finset.Ico (t + 1) (t + 1 + K), ((n : ℚ) ^ 3)⁻¹ ≤
      1 / (2 * (t : ℚ) ^ 2) - 1 / (2 * ((t + K : ℕ) : ℚ) ^ 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show t + 1 + (K + 1) = (t + 1 + K) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have h1 : (1 : ℚ) ≤ ((t + K : ℕ) : ℚ) := by
      have : 1 ≤ t + K := by omega
      exact_mod_cast this
    have h := inv_cube_le_tele ((t + K : ℕ) : ℚ) h1
    have e1 : ((t + 1 + K : ℕ) : ℚ) = ((t + K : ℕ) : ℚ) + 1 := by push_cast; ring
    have e2 : ((t + (K + 1) : ℕ) : ℚ) = ((t + K : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [e1, e2]
    linarith
end Erdos274.Step4Criterion
