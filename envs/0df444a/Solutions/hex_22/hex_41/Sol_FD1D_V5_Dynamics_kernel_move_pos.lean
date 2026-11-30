-- Prove2me | solution 1 for FD1D.V5.Dynamics.kernel_move_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:29:50.590892+00:00
-- url     : https://prove2.me/submissions/d5df32dc-b3a3-40b8-b8b2-cc33c01f3edf

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_ca.hex_93.Thm_FD1D_DeletionRule_kernel_move_pos
import Theorems.hex_ee.hex_39.Thm_FD1D_HierarchicalDynamics_kernel_move_pos


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}
namespace FD1D.V5.Dynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {deleted arrived : DyadicNode L} (hdeleted : 0 < x.1 deleted) :
    0 < kernel a ha hm x
      (InventoryState.move x deleted arrived) :=
  (deletionRule a ha hm).kernel_move_pos x hdeleted
end FD1D.V5.Dynamics
