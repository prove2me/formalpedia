-- Prove2me | solution 1 for TreeStack.Reach.exists_moveSignature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T22:54:26.064778+00:00
-- url     : https://prove2.me/submissions/c587618b-896a-4b8a-8b8d-6bf340a7d76f

import Mathlib
import Definitions.hex_08.hex_57.Def_TreeStack_Boundary
import Definitions.hex_4e.hex_a5.Def_TreeStack_RootScore
import Theorems.hex_22.hex_6c.Thm_TreeStack_incidentBranch_root
import Theorems.hex_1b.hex_c0.Thm_TreeStack_incidentBranch_parent
import Theorems.hex_e3.hex_98.Thm_TreeStack_RootTask_branch_root
import Theorems.hex_af.hex_1e.Thm_TreeStack_RootTask_branch_parent
import Theorems.hex_e9.hex_ad.Thm_TreeStack_mem_rootTasks
import Theorems.hex_ff.hex_b1.Thm_TreeStack_F_three
import Theorems.hex_2b.hex_e7.Thm_TreeStack_F_two
import Theorems.hex_5e.hex_b1.Thm_TreeStack_MoveSignature_extend_count_same
import Theorems.hex_a5.hex_11.Thm_TreeStack_MoveSignature_incoming_extend
import Theorems.hex_8a.hex_77.Thm_TreeStack_MoveSignature_incoming_zero
import Theorems.hex_88.hex_c0.Thm_TreeStack_MoveSignature_outgoing_extend
import Theorems.hex_5f.hex_46.Thm_TreeStack_MoveSignature_outgoing_zero
import Theorems.hex_bc.hex_70.Thm_TreeStack_MoveSignature_zero_count
import Theorems.hex_71.hex_e4.Thm_TreeStack_OrientedBranch_OccupiedChild_child_vertex
import Theorems.hex_bc.hex_04.Thm_TreeStack_OrientedBranch_boundaryParityWeight_parent
import Theorems.hex_aa.hex_2d.Thm_TreeStack_OrientedBranch_carrier_erase_parent
import Theorems.hex_e8.hex_5d.Thm_TreeStack_OrientedBranch_childBranch_parent
import Theorems.hex_80.hex_d8.Thm_TreeStack_OrientedBranch_childBranch_root
import Theorems.hex_6e.hex_b8.Thm_TreeStack_OrientedBranch_edge_leaving_vertices_eq_boundary
import Theorems.hex_8c.hex_ac.Thm_TreeStack_OrientedBranch_mem_occupiedChildTasks
import Theorems.hex_92.hex_e1.Thm_TreeStack_OrientedBranch_messageContribution_empty
import Theorems.hex_df.hex_9c.Thm_TreeStack_OrientedBranch_messageContribution_some
import Theorems.hex_e6.hex_06.Thm_TreeStack_OrientedBranch_move_balance_int
import Theorems.hex_b1.hex_2a.Thm_TreeStack_OrientedBranch_parent_mem_carrier
import Theorems.hex_a0.hex_53.Thm_TreeStack_OrientedBranch_parent_not_mem_vertices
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
namespace Reach
theorem _root_.solution
    [DecidableEq V] {C D : Configuration V}
    (hreach : Reach T.graph C D) :
    ∃ m : MoveSignature T,
      (∀ w : V,
        (D w : ℤ) =
          (C w : ℤ) + (m.incoming w : ℤ) -
            2 * (m.outgoing w : ℤ)) ∧
      (∀ A : OrientedBranch T,
        A.Occupied C →
        m.count A.root A.parent = 0 →
        A.Occupied D) := by
  induction hreach with
  | refl =>
      refine ⟨MoveSignature.zero T, ?_, ?_⟩
      · intro w
        simp
      · intro A hOcc hzero
        exact hOcc
  | tail hCE hED ih =>
      rcases hED with ⟨u, v, huv, hlegal, rfl⟩
      rcases ih with ⟨m, hmBal, hmPersist⟩
      let m' : MoveSignature T := m.extend u v huv
      refine ⟨m', ?_, ?_⟩
      · intro w
        rw [OrientedBranch.move_balance_int _ huv.ne hlegal w, hmBal w]
        simp [m', MoveSignature.incoming_extend, MoveSignature.outgoing_extend]
        by_cases hwu : w = u <;> simp [hwu] <;> ring
      · intro A hOcc hzero
        have hmzero : m.count A.root A.parent = 0 := by
          have hle :
              m.count A.root A.parent ≤ m'.count A.root A.parent := by
            dsimp [m', MoveSignature.extend]
            omega
          omega
        rcases hmPersist A hOcc hmzero with ⟨w, hwA, hwpos⟩
        by_cases hvA : v ∈ A.vertices
        · refine ⟨v, hvA, ?_⟩
          simp [move]
        · have huA : u ∉ A.vertices := by
            intro huA
            have hEdge :=
              A.edge_leaving_vertices_eq_boundary huA hvA huv
            rw [Sym2.eq_iff] at hEdge
            rcases hEdge with h | h
            · rcases h with ⟨huRoot, hvParent⟩
              subst u
              subst v
              dsimp [m', MoveSignature.extend] at hzero
              simp at hzero
            · rcases h with ⟨huParent, hvRoot⟩
              subst u
              exact A.parent_not_mem_vertices huA
          have hwu : w ≠ u := by
            intro h
            subst w
            exact huA hwA
          have hwv : w ≠ v := by
            intro h
            subst w
            exact hvA hwA
          refine ⟨w, hwA, ?_⟩
          simpa [move, hwu, hwv] using hwpos
end Reach
end TreeStack
