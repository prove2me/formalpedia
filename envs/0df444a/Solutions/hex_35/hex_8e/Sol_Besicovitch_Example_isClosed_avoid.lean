-- Prove2me | solution 1 for Besicovitch.Example.isClosed_avoid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:38.161177+00:00
-- url     : https://prove2.me/submissions/18d0a47c-c469-4589-b165-8fab707c475c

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
namespace Besicovitch.Example
theorem _root_.solution (L : ℝ) (n : ℕ) : IsClosed (avoid L n) := by
  unfold avoid
  rw [setOf_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
end Besicovitch.Example
