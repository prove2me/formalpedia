-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.exists_eventually_isEmpty_of_isLimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:22.113601+00:00
-- url     : https://prove2.me/submissions/d652a65a-a694-451d-8a69-12a5259987f8

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.exists_eventually_isEmpty_of_isLimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- An empty limit of quasi-compact schemes has an empty stage -/
theorem _root_.solution
    {I : Type u} [Category.{u} I] [IsCofilteredOrEmpty I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [IsEmpty c.pt] :
    ∃ i : I, IsEmpty (D.obj i) ∧ ∀ (j : I) (_ : j ⟶ i), IsEmpty (D.obj j) := by
  classical
  have hexists : ∃ i : I, IsEmpty (D.obj i) := by
    by_contra h
    letI allNonempty (i : I) : Nonempty (D.obj i) :=
      (isEmpty_or_nonempty (D.obj i)).elim (fun hi => (h ⟨i, hi⟩).elim) id
    obtain ⟨s⟩ := Scheme.nonempty_of_isLimit D c hc
    exact isEmptyElim s
  obtain ⟨i, hi⟩ := hexists
  letI emptyStage : IsEmpty (D.obj i) := hi
  exact ⟨i, hi, fun j f => Function.isEmpty (D.map f)⟩

end
