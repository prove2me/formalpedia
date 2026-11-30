-- Prove2me | solution 1 for TreeStack.taskGainSum_rootTasks
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:54:53.28646+00:00
-- url     : https://prove2.me/submissions/1f2f855f-48db-40f4-852d-068cdb54769d

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Theorems.hex_22.hex_6c.Thm_TreeStack_incidentBranch_root
import Theorems.hex_1b.hex_c0.Thm_TreeStack_incidentBranch_parent
import Theorems.hex_e3.hex_98.Thm_TreeStack_RootTask_branch_root
import Theorems.hex_af.hex_1e.Thm_TreeStack_RootTask_branch_parent
import Theorems.hex_1b.hex_02.Thm_TreeStack_rootMessageTerm_eq_zero_of_not_occupied
import Theorems.hex_44.hex_ed.Thm_TreeStack_RootTask_gain_eq_term
import Theorems.hex_e9.hex_ad.Thm_TreeStack_mem_rootTasks
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
import Theorems.hex_71.hex_e4.Thm_TreeStack_OrientedBranch_OccupiedChild_child_vertex
import Theorems.hex_fc.hex_90.Thm_TreeStack_OrientedBranch_OccupiedChild_gain_eq_term
import Theorems.hex_bc.hex_04.Thm_TreeStack_OrientedBranch_boundaryParityWeight_parent
import Theorems.hex_aa.hex_2d.Thm_TreeStack_OrientedBranch_carrier_erase_parent
import Theorems.hex_e8.hex_5d.Thm_TreeStack_OrientedBranch_childBranch_parent
import Theorems.hex_80.hex_d8.Thm_TreeStack_OrientedBranch_childBranch_root
import Theorems.hex_8c.hex_ac.Thm_TreeStack_OrientedBranch_mem_occupiedChildTasks
import Theorems.hex_92.hex_e1.Thm_TreeStack_OrientedBranch_messageContribution_empty
import Theorems.hex_df.hex_9c.Thm_TreeStack_OrientedBranch_messageContribution_some
import Theorems.hex_b1.hex_2a.Thm_TreeStack_OrientedBranch_parent_mem_carrier
import Theorems.hex_d5.hex_2f.Thm_TreeStack_OrientedBranch_root_mem_carrier
import Theorems.hex_91.hex_f5.Thm_TreeStack_OrientedBranch_root_mem_vertices
import Theorems.hex_f4.hex_b9.Thm_TreeStack_OrientedBranch_root_ne_parent
import Theorems.hex_ef.hex_a8.Thm_TreeStack_OrientedBranch_withBoundary_of_mem_vertices
import Theorems.hex_69.hex_ec.Thm_TreeStack_OrientedBranch_withBoundary_parent
import Theorems.hex_63.hex_cf.Thm_TreeStack_OrientedBranch_withBoundary_self
import Theorems.hex_74.hex_94.Thm_TreeStack_empty_ne_integer_zero
import Theorems.hex_6b.hex_dd.Thm_TreeStack_mass_oneOn
import Theorems.hex_7d.hex_6e.Thm_TreeStack_mem_support_iff
import Theorems.hex_ec.hex_eb.Thm_TreeStack_oneOn_apply
import Theorems.hex_70.hex_e4.Thm_TreeStack_taskGainSum_toList
attribute [local simp] TreeStack.F_three
attribute [local simp] TreeStack.F_two
attribute [local simp] TreeStack.MoveSignature.extend_count_same
attribute [local simp] TreeStack.MoveSignature.incoming_zero
attribute [local simp] TreeStack.MoveSignature.outgoing_zero
attribute [local simp] TreeStack.MoveSignature.zero_count
attribute [local simp] TreeStack.OrientedBranch.OccupiedChild.child_vertex
attribute [local simp] TreeStack.OrientedBranch.boundaryParityWeight_parent
attribute [local simp] TreeStack.OrientedBranch.carrier_erase_parent
attribute [local simp] TreeStack.OrientedBranch.childBranch_parent
attribute [local simp] TreeStack.OrientedBranch.childBranch_root
attribute [local simp] TreeStack.OrientedBranch.mem_occupiedChildTasks
attribute [local simp] TreeStack.OrientedBranch.messageContribution_empty
attribute [local simp] TreeStack.OrientedBranch.messageContribution_some
attribute [local simp] TreeStack.OrientedBranch.parent_mem_carrier
attribute [local simp] TreeStack.OrientedBranch.root_mem_carrier
attribute [local simp] TreeStack.OrientedBranch.root_mem_vertices
attribute [local simp] TreeStack.OrientedBranch.root_ne_parent
attribute [local simp] TreeStack.OrientedBranch.withBoundary_of_mem_vertices
attribute [local simp] TreeStack.OrientedBranch.withBoundary_parent
attribute [local simp] TreeStack.OrientedBranch.withBoundary_self
attribute [local simp] TreeStack.empty_ne_integer_zero
attribute [local simp] TreeStack.mass_oneOn
attribute [local simp] TreeStack.mem_support_iff
attribute [local simp] TreeStack.oneOn_apply


attribute [local simp] TreeStack.incidentBranch_root
attribute [local simp] TreeStack.incidentBranch_parent
attribute [local simp] TreeStack.RootTask.branch_root
attribute [local simp] TreeStack.RootTask.branch_parent
attribute [local simp] TreeStack.mem_rootTasks

set_option autoImplicit false
open TreeStack
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] {T : FiniteTree V}
namespace TreeStack
theorem _root_.solution
    (T : FiniteTree V) (C : Configuration V) (r : V) :
    taskGainSum
        (fun t : RootTask T C r => t.gain)
        (rootTasks T C r) =
      rootMessageSum T C r := by
  classical
  calc
    taskGainSum
        (fun t : RootTask T C r => t.gain)
        (rootTasks T C r) =
        ∑ t : RootTask T C r, t.gain := by
          rw [rootTasks, taskGainSum_toList]
    _ = ∑ t : RootTask T C r,
          rootMessageTerm T C r t.1 := by
          apply Finset.sum_congr rfl
          intro t _
          exact t.gain_eq_term
    _ = ∑ u ∈
          (Finset.univ.filter fun u : V =>
            IsOccupiedRootNeighbor T C r u),
          rootMessageTerm T C r u := by
          symm
          simpa [RootTask] using
            (Finset.sum_subtype
              (Finset.univ.filter fun u : V =>
                IsOccupiedRootNeighbor T C r u)
              (fun u => by simp)
              (fun u => rootMessageTerm T C r u))
    _ = ∑ u : V, rootMessageTerm T C r u := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro u huUniv huNot
          have huNotOcc : ¬ IsOccupiedRootNeighbor T C r u := by
            intro huOcc
            exact huNot (Finset.mem_filter.mpr ⟨huUniv, huOcc⟩)
          exact rootMessageTerm_eq_zero_of_not_occupied T C r huNotOcc
    _ = rootMessageSum T C r := rfl
end TreeStack
