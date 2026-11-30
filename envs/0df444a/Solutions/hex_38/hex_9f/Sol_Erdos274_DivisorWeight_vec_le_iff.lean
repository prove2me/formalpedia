-- Prove2me | solution 1 for Erdos274.DivisorWeight.vec_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:12:50.415863+00:00
-- url     : https://prove2.me/submissions/5f80cfe2-b359-4221-90e0-f4baf2d2edf2

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
namespace Erdos274.DivisorWeight
theorem _root_.solution {a b : ℕ} (ha : Smooth q a) (hb : b ≠ 0) : vec q a ≤ vec q b ↔ a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha.1 hb]
  constructor
  · intro h
    refine Finsupp.le_def.mpr fun p ↦ ?_
    by_cases hp : p ∈ a.primeFactors
    · obtain ⟨i, rfl⟩ := ha.2 p hp
      exact h i
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      rw [hp]
      exact Nat.zero_le _
  · intro h i
    exact Finsupp.le_def.mp h (q i)
end Erdos274.DivisorWeight
