-- Prove2me | solution 1 for Erdos274.ExpWeight.mem_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:25:30.753075+00:00
-- url     : https://prove2.me/submissions/5db67261-f182-47c5-b753-10d359d04a5e

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
omit [Fintype ι]
namespace Erdos274.ExpWeight
theorem _root_.solution {e : ι → ℕ} {S : Set (ι → ℕ)} {z : ι → ℕ} :
    z ∈ shift e S ↔ e ≤ z ∧ z - e ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun i ↦ Nat.le_add_left _ _, ?_⟩
    have : y + e - e = y := funext fun i ↦ Nat.add_sub_cancel (y i) (e i)
    rwa [this]
  · rintro ⟨hez, hz⟩
    exact ⟨z - e, hz, funext fun i ↦ Nat.sub_add_cancel (hez i)⟩
end Erdos274.ExpWeight
