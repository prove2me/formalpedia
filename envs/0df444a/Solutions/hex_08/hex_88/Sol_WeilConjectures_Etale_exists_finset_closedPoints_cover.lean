-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finset_closedPoints_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:13.308424+00:00
-- url     : https://prove2.me/submissions/deb13748-77a6-43f5-95a8-6409247c16f2

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finset_closedPoints_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open AlgebraicGeometry Topology

namespace WeilConjectures.Etale

/-- Finitely many neighbourhoods of closed points cover a quasi-compact scheme of finite type over a field -/
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [CompactSpace X] (O : X → Set X)
    (hO : ∀ x, IsClosed ({x} : Set X) → IsOpen (O x) ∧ x ∈ O x) :
    ∃ s : Finset X, (∀ x ∈ s, IsClosed ({x} : Set X)) ∧ ∀ y : X, ∃ x ∈ s, y ∈ O x := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let U : closedPoints X → Set X := fun x => O x.1
  have hU : ∀ x, IsOpen (U x) := fun x => (hO x.1 x.2).1
  have hcov : (Set.univ : Set X) ⊆ ⋃ x, U x := by
    intro y _
    by_contra hy
    have hZ : IsClosed (⋃ x, U x)ᶜ := (isOpen_iUnion hU).isClosed_compl
    obtain ⟨z, hzZ, hz⟩ := nonempty_inter_closedPoints ⟨y, hy⟩ hZ.isLocallyClosed
    exact hzZ (Set.mem_iUnion.2 ⟨⟨z, hz⟩, (hO z hz).2⟩)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hx
    exact x'.2
  · intro y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact ⟨x.1, Finset.mem_map_of_mem _ hx, hy⟩

end WeilConjectures.Etale

end
