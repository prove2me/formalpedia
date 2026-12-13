-- Prove2me | solution 2 for Besicovitch.Example.measurableSet_avoid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.972525+00:00
-- url     : https://prove2.me/submissions/b551e9fa-670c-49fd-97ec-2ac2f4edd5bd

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
theorem solution (L : ℝ) (n : ℕ) : MeasurableSet (avoid L n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold avoid; first | fun_prop | continuity | measurability | simp_all | aesop)
