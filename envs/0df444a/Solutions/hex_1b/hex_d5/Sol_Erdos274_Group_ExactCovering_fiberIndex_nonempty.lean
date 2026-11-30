-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.fiberIndex_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:05.331795+00:00
-- url     : https://prove2.me/submissions/1ac73be0-5798-4ad0-b03a-a454bb5e91a8

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution (N : Subgroup G) (x : G) :
    Nonempty (P.FiberIndex N x) := by
  have hx : x ∈ ⋃ i, P.reps i • (P.parts i : Set G) := by
    rw [P.covers]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨⟨i, ⟨x, hi, ?_⟩⟩⟩
  apply (mem_leftCoset_iff x).mpr
  simp
end Erdos274.Group.ExactCovering
