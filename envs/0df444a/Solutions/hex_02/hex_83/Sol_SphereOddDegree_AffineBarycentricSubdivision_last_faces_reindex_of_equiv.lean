-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.last_faces_reindex_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:19.273586+00:00
-- url     : https://prove2.me/submissions/c228af87-6e24-4471-bac0-4a9eb54a264c

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : α ≃ β) (L : α → M) (Rhs : β → M)
    (h : ∀ a, L a = Rhs (e a)) :
    (∑ a : α, L a) = ∑ b : β, Rhs b := by
  classical
  calc
    (∑ a : α, L a) = ∑ a : α, Rhs (e a) := by
      apply Finset.sum_congr rfl
      intro a _
      exact h a
    _ = ∑ b : β, Rhs b := by
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
end SphereOddDegree.AffineBarycentricSubdivision
