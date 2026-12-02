-- Prove2me | solution 1 for Besicovitch.Example.cellLength_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:24.033488+00:00
-- url     : https://prove2.me/submissions/e6106619-fd0f-48f8-88f8-4d77c3bc300b

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Finset
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : cellLength (n + 1) ≤ cellLength n / 2 := by
  unfold cellLength
  have h : n ^ 2 + 1 ≤ (n + 1) ^ 2 := by ring_nf; omega
  calc ((1 : ℝ) / 2) ^ ((n + 1) ^ 2) ≤ (1 / 2) ^ (n ^ 2 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = (1 / 2) ^ (n ^ 2) / 2 := by rw [pow_succ]; ring
end Besicovitch.Example
