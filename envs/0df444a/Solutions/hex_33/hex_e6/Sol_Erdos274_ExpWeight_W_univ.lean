-- Prove2me | solution 1 for Erdos274.ExpWeight.W_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:30.498742+00:00
-- url     : https://prove2.me/submissions/5313fdf9-98ca-47e4-aa4c-2c1e651d11df

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Group.Indicator
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_72.hex_7a.Thm_Erdos274_ExpWeight_W_pi
attribute [local simp] Erdos274.ExpWeight.W_empty

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExpWeight
open scoped ENNReal
open Set
variable {ι : Type*} [Fintype ι]
variable {r : ι → ℝ≥0∞}
namespace Erdos274.ExpWeight
theorem _root_.solution (r : ι → ℝ≥0∞) : W r univ = ∏ i, (1 - r i)⁻¹ := by
  rw [← Set.pi_univ, W_pi]
  simp [ENNReal.tsum_geometric]
end Erdos274.ExpWeight
