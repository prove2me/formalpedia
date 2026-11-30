-- Prove2me | solution 1 for Erdos274.ApexCharging.apex_notMem_shift_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:59.086026+00:00
-- url     : https://prove2.me/submissions/c536a0b0-9e70-4e76-8772-5ca91a26cfc3

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) (ht : 1 ≤ t) {h : ι → ℕ} (hh : h ∈ H₀) :
    h + Pi.single j 1 ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) ∧
      h + Pi.single i t ∉ shift (Pi.single i t + Pi.single j 1) (up H₀) := by
  constructor <;>
  · intro hz
    obtain ⟨k, hk, hle⟩ := mem_shift_up.1 hz
    have hkh : k ≤ h := fun m ↦ by
      change k m ≤ h m
      have := hle m
      simp only [Pi.add_apply, Pi.single_apply] at this
      split_ifs at this <;> omega
    have hne : k ≠ h := by
      rintro rfl
      have hi := hle i
      have hj := hle j
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
        Pi.single_eq_of_ne hij.symm] at hi hj
      omega
    exact hH₀ hk hh hne hkh
end Erdos274.ApexCharging
