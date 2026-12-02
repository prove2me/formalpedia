-- Prove2me | solution 1 for Besicovitch.Example.squareWave_eq_of_cellIndex_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:38.970841+00:00
-- url     : https://prove2.me/submissions/5d609b6a-8af3-4054-9a6f-730c6e8d6e4e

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
theorem _root_.solution {n : ℕ} {x y : ℝ} (h : cellIndex n x = cellIndex n y) :
    squareWave n x = squareWave n y := by
  simp [squareWave, h]
end Besicovitch.Example
