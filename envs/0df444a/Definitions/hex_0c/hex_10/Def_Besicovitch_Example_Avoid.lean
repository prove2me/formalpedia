-- Prove2me | Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
-- name    : Besicovitch_Example_Avoid
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:01:42.177164+00:00
-- url     : https://prove2.me/theorems/0c1011a5-1286-5766-9d02-be5ec6d29d35
-- title:
--   Avoid
-- statement:
--   Definitions and structural lemmas for Avoid, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Avoid.lean

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Set
open scoped NNReal
namespace Besicovitch.Example
def margin (L : ℝ) (n : ℕ) : ℝ := cellLength n / (2 * n * (L + 1))
def gridPoint (n : ℕ) (i : ℤ) : ℝ := i * cellLength n
def avoid (L : ℝ) (n : ℕ) : Set ℝ := {x | ∀ i : ℤ, margin L n ≤ |x - gridPoint n i|}
end Besicovitch.Example


