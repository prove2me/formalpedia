-- Prove2me | solution 1 for Besicovitch.Example.jumpHeight_le_cellLength
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:54.227216+00:00
-- url     : https://prove2.me/submissions/bc0c7f53-e6f0-4753-9352-371668a72e90

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : jumpHeight n ≤ cellLength n := by
  unfold jumpHeight
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(cellLength_pos 0).le]
  · exact div_le_self (cellLength_pos n).le (by exact_mod_cast hn)
end Besicovitch.Example
