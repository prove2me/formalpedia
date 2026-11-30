-- Prove2me | solution 1 for Erdos274.NormaliserSlice.mem_piece
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:31.483357+00:00
-- url     : https://prove2.me/submissions/28c88c4e-40ac-4f64-9be8-25a286c5bf7c

module
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Finite
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (N : Subgroup G)
namespace Erdos274.NormaliserSlice
theorem _root_.solution {i : ι} {δ : G ⧸ N} {x : G} :
    x ∈ piece C N i δ ↔ x ∈ C.reps i • (C.parts i : Set G) ∧ (x : G ⧸ N) = δ := by
  classical
  simp [piece]
end Erdos274.NormaliserSlice
