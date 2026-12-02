-- Prove2me | Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
-- name    : Besicovitch_Example_Graph
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:55:57.00884+00:00
-- url     : https://prove2.me/theorems/eed3f08e-58cc-5dcb-8ec1-9435c7b84d50
-- title:
--   Graph
-- statement:
--   Definitions and structural lemmas for Graph, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Graph.lean

module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Finset
namespace Besicovitch.Example
def cellLength (n : ℕ) : ℝ := (1 / 2) ^ (n ^ 2)
def jumpHeight (n : ℕ) : ℝ := cellLength n / n
def cellIndex (n : ℕ) (x : ℝ) : ℤ := ⌊x / cellLength n⌋
def squareWave (n : ℕ) (x : ℝ) : ℝ :=
  if Even (cellIndex n x) then -jumpHeight n else jumpHeight n
def besicovitchFun (x : ℝ) : ℝ := ∑' n : ℕ, squareWave (n + 1) x
end Besicovitch.Example


