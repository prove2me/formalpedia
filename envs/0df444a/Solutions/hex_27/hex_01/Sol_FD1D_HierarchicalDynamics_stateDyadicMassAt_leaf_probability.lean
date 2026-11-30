-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.stateDyadicMassAt_leaf_probability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:00:01.923364+00:00
-- url     : https://prove2.me/submissions/ffd181cf-0dfd-46ac-ab54-0952cfb22b27

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob



set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open Set MeasureTheory
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    stateDyadicMassAt a x L 0 w =
      .leaf ((deletionRule a ha hm).prob x w) := by
  rw [stateDyadicMassAt_zero, deletionRule_prob]
  rfl
end FD1D.HierarchicalDynamics
