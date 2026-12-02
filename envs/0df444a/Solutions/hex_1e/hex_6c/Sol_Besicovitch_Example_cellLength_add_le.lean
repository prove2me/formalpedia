-- Prove2me | solution 1 for Besicovitch.Example.cellLength_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:50.148774+00:00
-- url     : https://prove2.me/submissions/68769b29-baaf-4af2-b2fb-18011ed95d14

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Theorems.hex_18.hex_15.Thm_Besicovitch_Example_cellLength_succ_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n m : ℕ) : cellLength (n + m) ≤ cellLength n * (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc cellLength (n + (m + 1)) ≤ cellLength (n + m) / 2 := cellLength_succ_le _
      _ ≤ cellLength n * (1 / 2) ^ m / 2 := by gcongr
      _ = cellLength n * (1 / 2) ^ (m + 1) := by rw [pow_succ]; ring
end Besicovitch.Example
