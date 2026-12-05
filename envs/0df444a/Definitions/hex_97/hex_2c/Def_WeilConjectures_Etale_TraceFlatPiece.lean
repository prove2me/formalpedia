-- Prove2me | Definitions.hex_97.hex_2c.Def_WeilConjectures_Etale_TraceFlatPiece
-- name    : WeilConjectures_Etale_TraceFlatPiece
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:09.053844+00:00
-- url     : https://prove2.me/theorems/972c8920-b8b0-58ce-bb39-f6caeae33159
-- title:
--   Fibre points of the pieces of a disjoint open cover
-- statement:
--   For $i:P\to X$, `piecePoint f s i t` sends a fibre point of $f\circ i$ to a fibre point of $f$; for a disjoint open cover of $X$ these maps together are bijective (`piecePoint_bijective`).
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibre points of the pieces of a disjoint open cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {P X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y) (i : P ⟶ X)

/-- A fibre point of `i ≫ f` seen as a fibre point of `f`. -/
def piecePoint (t : FibPt (i ≫ f) s) : FibPt f s :=
  ⟨t.val ≫ i, (Category.assoc _ _ _).trans t.property⟩

variable [IsFinite f] [IsFinite (i ≫ f)] [IsAlgClosed K] [IsOpenImmersion i]

omit [IsFinite f] [IsFinite (i ≫ f)] [IsAlgClosed K] [IsOpenImmersion i] in

theorem piecePoint_bijective {I : Type*} {U : I → Scheme.{0}} (e : ∀ j, U j ⟶ X)
    (he : ∀ j, IsOpenImmersion (e j)) (hcover : ⋃ j, Set.range (e j) = Set.univ)
    (hdisj : ∀ j k, j ≠ k → Disjoint (Set.range (e j)) (Set.range (e k))) :
    Function.Bijective (fun u : Σ j, FibPt (e j ≫ f) s ↦ piecePoint f s (e u.1) u.2) := by
  constructor
  · rintro ⟨j, t⟩ ⟨k, u⟩ h
    have hv : t.val ≫ e j = u.val ≫ e k := congrArg Subtype.val h
    have hpoint : e j (t.val default) = e k (u.val default) :=
      congrArg (fun m : Spec (.of K) ⟶ X ↦ m default) hv
    have hjk : j = k := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisj j k hn) ⟨_, rfl⟩ ⟨_, hpoint.symm⟩
    subst k
    let : IsOpenImmersion (e j) := he j
    have htu : t = u := Subtype.ext ((cancel_mono (e j)).mp hv)
    subst u
    rfl
  · intro t
    have ht : t.val default ∈ ⋃ j, Set.range (e j) :=
      hcover ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    let : IsOpenImmersion (e j) := he j
    have hsub : Set.range t.val ⊆ Set.range (e j) := by
      rintro _ ⟨a, rfl⟩
      exact (congrArg (fun z ↦ t.val z) (Subsingleton.elim default a)) ▸ hj
    let l := IsOpenImmersion.lift (e j) t.val hsub
    have hl : l ≫ e j = t.val := IsOpenImmersion.lift_fac _ _ _
    let u : FibPt (e j ≫ f) s :=
      ⟨l, (Category.assoc _ _ _).symm.trans
        ((congrArg (fun m ↦ m ≫ f) hl).trans t.property)⟩
    exact ⟨⟨j, u⟩, Subtype.ext hl⟩

end WeilConjectures.Etale.TraceFlat


