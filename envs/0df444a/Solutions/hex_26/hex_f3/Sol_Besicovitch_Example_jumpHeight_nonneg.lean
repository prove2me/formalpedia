-- Prove2me | solution 1 for Besicovitch.Example.jumpHeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:50.577914+00:00
-- url     : https://prove2.me/submissions/5700899a-4423-4bb7-935e-4c3d78aa245a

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
theorem _root_.solution (n : ℕ) : 0 ≤ jumpHeight n :=
  div_nonneg (cellLength_pos n).le (Nat.cast_nonneg n)
end Besicovitch.Example
