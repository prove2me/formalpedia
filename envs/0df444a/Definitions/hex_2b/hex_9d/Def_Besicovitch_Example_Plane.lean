-- Prove2me | Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
-- name    : Besicovitch_Example_Plane
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:56:58.711715+00:00
-- url     : https://prove2.me/theorems/2b9d959f-0468-5f04-821d-7197b4d4baee
-- title:
--   Plane
-- statement:
--   Definitions and structural lemmas for Plane, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Plane.lean

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Besicovitch.Example
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def graphMap (x : ℝ) : Plane := !₂[x, besicovitchFun x]
def besicovitchSet : Set Plane := graphMap '' Icc 0 1
def cell (n : ℕ) (i : ℤ) : Set ℝ := Ico (i * cellLength n) ((i + 1) * cellLength n)
end Besicovitch.Example


