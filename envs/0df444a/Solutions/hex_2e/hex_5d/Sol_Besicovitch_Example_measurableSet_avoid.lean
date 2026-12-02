-- Prove2me | solution 1 for Besicovitch.Example.measurableSet_avoid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:07.098601+00:00
-- url     : https://prove2.me/submissions/f078e213-cc46-4573-b3a5-23054d0e0db1

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Theorems.hex_35.hex_8e.Thm_Besicovitch_Example_isClosed_avoid

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Set
open scoped NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (n : ℕ) : MeasurableSet (avoid L n) :=
  (isClosed_avoid L n).measurableSet
end Besicovitch.Example
