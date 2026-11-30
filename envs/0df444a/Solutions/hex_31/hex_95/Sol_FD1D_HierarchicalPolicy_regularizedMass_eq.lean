-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.regularizedMass_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:36.57164+00:00
-- url     : https://prove2.me/submissions/5462cd9d-756b-4f66-865a-b173992e22c8

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy

set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m) (a : ℝ)
    (d : ℕ) (v : DyadicNode d) :
    regularizedMass I a d v =
      nodeMass d v / (inventory I d v + a) :=
  rfl
end FD1D.HierarchicalPolicy
