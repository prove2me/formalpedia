-- Prove2me | Definitions.hex_b6.hex_40.Def_WeilConjectures_CurveTrace_PerfectFrameTorsorFibres
-- name    : WeilConjectures_CurveTrace_PerfectFrameTorsorFibres
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:49:56.717806+00:00
-- url     : https://prove2.me/theorems/b640748a-4a3d-51e0-ae56-c6a293369db3
-- title:
--   Fibres of a frame cover over its own points
-- statement:
--   For a frame cover and a point $x$ of $P$: `fibreMap R x e` $=x\circ\mathrm{deck}(e)$; `fibreEquiv R x`: $\operatorname{Aut}M\cong$ fibre points of $\pi$ over $\pi\circ x$; $P\times_UP$ is the scheme fibre product.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV): finite locally constant sheaves are represented by finite étale morphisms, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_25.Def_WeilConjectures_CurveTrace_PerfectFrameTorsorSplit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Fibres of a frame cover over its own points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.TraceFormula.Finiteness
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FrameCover.Split

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {L : SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M] [Finite M] {U : X.Etale}
  (R : RelRepr L M U)

omit [Finite M] in
theorem schemeSquare : IsPullback (first R).left (second R).left R.π.left R.π.left :=
  (etaleToScheme X).map_isPullback (IsPullback.of_hasPullback R.π R.π)

variable {Ω : Type} [Field Ω] (x : Spec (.of Ω) ⟶ R.P.left)

/-- The fibre point obtained by applying a deck transformation. -/
def fibreMap (e : AddAut M) : FibPt R.π.left (x ≫ R.π.left) :=
  ⟨x ≫ (deck R e).left, by
    rw [Category.assoc]
    exact congrArg (fun f : R.P ⟶ U => x ≫ f.left) (deck_over R e)⟩

theorem fibreMap_injective : Function.Injective (fibreMap R x) := by
  intro e f hef
  by_contra hne
  have hgraph : x ≫ (graph R e).left = x ≫ (graph R f).left := by
    apply (schemeSquare R).hom_ext
    · exact (congrArg (fun a : R.P ⟶ R.P => x ≫ a.left) (graph_first R e)).trans
        (congrArg (fun a : R.P ⟶ R.P => x ≫ a.left) (graph_first R f)).symm
    · exact (congrArg (fun a : R.P ⟶ R.P => x ≫ a.left) (graph_second R e)).trans
        ((congrArg Subtype.val hef).trans
          (congrArg (fun a : R.P ⟶ R.P => x ≫ a.left) (graph_second R f)).symm)
  have hd : Disjoint (Set.range (graph R e).left) (Set.range (graph R f).left) := by
    rw [graph_range, graph_range]
    exact pieces_disjoint R e f hne
  apply Set.disjoint_left.1 hd ⟨x default, rfl⟩
  refine ⟨x default, ?_⟩
  exact (congrArg (fun a : Spec (.of Ω) ⟶ (square R).left => a default) hgraph).symm

theorem fibreMap_surjective : Function.Surjective (fibreMap R x) := by
  intro t
  let z := (schemeSquare R).lift x t.val t.property.symm
  obtain ⟨e, he⟩ := pieces_cover R (z default)
  rw [← graph_range] at he
  have hrange : Set.range z ⊆ Set.range (graph R e).left := by
    rintro _ ⟨a, rfl⟩
    simpa only [Subsingleton.elim a default] using he
  let m := IsOpenImmersion.lift (graph R e).left z hrange
  have hm : m ≫ (graph R e).left = z := IsOpenImmersion.lift_fac _ _ _
  have hmx : m = x := by
    have h := congrArg (fun a : Spec (.of Ω) ⟶ (square R).left => a ≫ (first R).left) hm
    have hfst := congrArg (fun a : R.P ⟶ R.P => a.left) (graph_first R e)
    change (graph R e).left ≫ (first R).left = 𝟙 R.P.left at hfst
    rw [Category.assoc, hfst, Category.comp_id] at h
    exact h.trans ((schemeSquare R).lift_fst _ _ _)
  refine ⟨e, Subtype.ext ?_⟩
  change x ≫ (deck R e).left = t.val
  have hsnd := congrArg (fun a : R.P ⟶ R.P => a.left) (graph_second R e)
  calc
    x ≫ (deck R e).left = x ≫ (graph R e).left ≫ (second R).left :=
      (congrArg (fun a => x ≫ a) hsnd).symm
    _ = z ≫ (second R).left := by rw [← hmx, ← Category.assoc, hm]
    _ = t.val := (schemeSquare R).lift_snd _ _ _

/-- The automorphism group identified with the fibre of the projection. -/
def fibreEquiv : AddAut M ≃ FibPt R.π.left (x ≫ R.π.left) :=
  Equiv.ofBijective (fibreMap R x) ⟨fibreMap_injective R x, fibreMap_surjective R x⟩

omit [Finite M] in
theorem fibreMap_add (e f : AddAut M) :
    (fibreMap R x (e + f)).val = (fibreMap R x e).val ≫ (deck R f).left := by
  change x ≫ (deck R (f.trans e)).left = (x ≫ (deck R e).left) ≫ (deck R f).left
  rw [deck_trans]
  rfl

end WeilConjectures.CurveTrace.FrameCover.Split


