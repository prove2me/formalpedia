-- Prove2me | solution 1 for FD1D.HierarchicalPolicy.split_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:30.497796+00:00
-- url     : https://prove2.me/submissions/426f8376-3b0d-4b7a-b7fa-1e582ab86c67

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Theorems.hex_07.hex_5f.Thm_FD1D_LocalHazard_dL_add_dR


set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}
namespace FD1D.HierarchicalPolicy
theorem _root_.solution (I : AggregatedInventory L m) {a : ℝ} (ha : 0 < a)
    (d : ℕ) (v : DyadicNode d) :
    splitLeft I a d v + splitRight I a d v = 1 := by
  exact dL_add_dR ha
end FD1D.HierarchicalPolicy
