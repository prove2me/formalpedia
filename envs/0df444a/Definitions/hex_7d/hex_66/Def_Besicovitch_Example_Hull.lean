-- Prove2me | Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
-- name    : Besicovitch_Example_Hull
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:59:07.748654+00:00
-- url     : https://prove2.me/theorems/7d66d473-c96b-5ecf-a31b-162e1eb7de04
-- title:
--   Hull
-- statement:
--   Definitions and structural lemmas for Hull, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Hull.lean

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Besicovitch.Example
def cellHull (n : ℕ) (U : Set ℝ) : Set ℝ := ⋃ i ∈ {i : ℤ | cell n i ⊆ U}, cell n i
end Besicovitch.Example


