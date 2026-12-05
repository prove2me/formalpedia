-- Prove2me | Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
-- name    : WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:56.524543+00:00
-- url     : https://prove2.me/theorems/5dd7e102-26d2-5bb7-8871-d9f5c23cbedd
-- title:
--   Complexes concentrated in one degree
-- statement:
--   A complex concentrated in degree $e$ is its $e$-th cohomology in degree $e$, naturally in diagrams.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Definitions.hex_eb.hex_99.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Complexes concentrated in one degree -/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- `H^e` of a single object in degree `e` is that object. -/
private def singleHomology (e : ℤ) :
    DerivedCategory.Plus.singleFunctor A e ⋙ DerivedCategory.Plus.homologyFunctor A e ≅ 𝟭 A :=
  Functor.isoWhiskerRight (DerivedCategory.Plus.singleFunctorιIso A e)
    (DerivedCategory.homologyFunctor A e) ≪≫
      DerivedCategory.singleFunctorCompHomologyFunctorIso A e

private lemma exists_concentratedIso (K : DerivedCategory.Plus A) (e : ℤ) [K.IsLE e] [K.IsGE e] :
    ∃ G, Nonempty (K ≅ (DerivedCategory.Plus.singleFunctor A e).obj G) := by
  obtain ⟨G, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Plus.ι.obj K) e
  exact ⟨G, ⟨DerivedCategory.Plus.ι.preimageIso
    (a ≪≫ ((DerivedCategory.Plus.singleFunctorιIso A e).app G).symm)⟩⟩

private lemma homology_injective_concentrated (e : ℤ) {K L : DerivedCategory.Plus A}
    [K.IsLE e] [K.IsGE e] [L.IsLE e] [L.IsGE e] {f g : K ⟶ L}
    (h : (DerivedCategory.Plus.homologyFunctor A e).map f =
         (DerivedCategory.Plus.homologyFunctor A e).map g) : f = g := by
  obtain ⟨X, ⟨a⟩⟩ := exists_concentratedIso K e
  obtain ⟨Y, ⟨b⟩⟩ := exists_concentratedIso L e
  let S := DerivedCategory.Plus.singleFunctor A e
  let H := DerivedCategory.Plus.homologyFunctor A e
  let : S.Full := Functor.Full.of_comp_faithful_iso (DerivedCategory.Plus.singleFunctorιIso A e)
  obtain ⟨u, hu⟩ := S.map_surjective (a.inv ≫ f ≫ b.hom)
  obtain ⟨v, hv⟩ := S.map_surjective (a.inv ≫ g ≫ b.hom)
  have eq : (S ⋙ H).map u = (S ⋙ H).map v := by
    change H.map (S.map u) = H.map (S.map v)
    have h' : H.map f = H.map g := h
    simp only [hu, hv, Functor.map_comp, h']
  let : (S ⋙ H).Faithful := Functor.Faithful.of_iso (singleHomology (A := A) e).symm
  have huv := (S ⋙ H).map_injective eq
  have hab : a.inv ≫ f ≫ b.hom = a.inv ≫ g ≫ b.hom := hu.symm.trans (huv ▸ hv)
  exact (cancel_mono b.hom).mp ((cancel_epi a.inv).mp (by simpa only [Category.assoc] using hab))

/-- A complex concentrated in degree `e` is its `e`-th cohomology placed in degree `e`. -/
private def concentratedIso (K : DerivedCategory.Plus A) (e : ℤ) [K.IsLE e] [K.IsGE e] :
    K ≅ (DerivedCategory.Plus.singleFunctor A e).obj
      ((DerivedCategory.Plus.homologyFunctor A e).obj K) :=
  let h := exists_concentratedIso K e
  let a := h.choose_spec.some
  let H := DerivedCategory.Plus.homologyFunctor A e
  a ≪≫ (DerivedCategory.Plus.singleFunctor A e).mapIso
    (H.mapIso a ≪≫ (singleHomology e).app h.choose).symm

private lemma concentratedIso_homology (K : DerivedCategory.Plus A) (e : ℤ)
    [K.IsLE e] [K.IsGE e] :
    (DerivedCategory.Plus.homologyFunctor A e).map (concentratedIso K e).hom ≫
      (singleHomology (A := A) e).hom.app ((DerivedCategory.Plus.homologyFunctor A e).obj K) =
        𝟙 _ := by
  let h := exists_concentratedIso K e
  let a := h.choose_spec.some
  let H := DerivedCategory.Plus.homologyFunctor A e
  let S := DerivedCategory.Plus.singleFunctor A e
  let b := (H.mapIso a ≪≫ (singleHomology e).app h.choose).symm
  have hn := (singleHomology (A := A) e).hom.naturality b.hom
  change H.map (S.map b.hom) ≫ (singleHomology e).hom.app (H.obj K) =
    (singleHomology e).hom.app h.choose ≫ b.hom at hn
  change H.map (a.hom ≫ S.map b.hom) ≫ _ = _
  rw [Functor.map_comp, Category.assoc, hn, ← Category.assoc]
  exact (H.mapIso a ≪≫ (singleHomology e).app h.choose).hom_inv_id

/-- The same identification, naturally in a diagram. -/
def concentratedDiagramIso {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    (e : ℤ) [∀ i, (E.obj i).IsLE e] [∀ i, (E.obj i).IsGE e] :
    E ≅ E ⋙ DerivedCategory.Plus.homologyFunctor A e ⋙ DerivedCategory.Plus.singleFunctor A e := by
  let H := DerivedCategory.Plus.homologyFunctor A e
  let S := DerivedCategory.Plus.singleFunctor A e
  let c := singleHomology (A := A) e
  refine NatIso.ofComponents (fun i ↦ concentratedIso (E.obj i) e) ?_
  intro i j f
  change E.map f ≫ (concentratedIso (E.obj j) e).hom =
    (concentratedIso (E.obj i) e).hom ≫ S.map (H.map (E.map f))
  let : (S.obj (H.obj (E.obj j))).IsLE e := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor A e).obj (H.obj (E.obj j))).IsLE e)
  let : (S.obj (H.obj (E.obj j))).IsGE e := inferInstanceAs
    (((DerivedCategory.Plus.singleFunctor A e).obj (H.obj (E.obj j))).IsGE e)
  apply homology_injective_concentrated e
  change H.map (E.map f ≫ (concentratedIso (E.obj j) e).hom) =
    H.map ((concentratedIso (E.obj i) e).hom ≫ S.map (H.map (E.map f)))
  apply (cancel_mono (c.hom.app (H.obj (E.obj j)))).mp
  have hn := c.hom.naturality (H.map (E.map f))
  change H.map (S.map (H.map (E.map f))) ≫ c.hom.app (H.obj (E.obj j)) =
    c.hom.app (H.obj (E.obj i)) ≫ H.map (E.map f) at hn
  have hi (x : D) : H.map (concentratedIso (E.obj x) e).hom ≫ c.hom.app (H.obj (E.obj x)) = 𝟙 _ :=
    concentratedIso_homology (E.obj x) e
  simp only [Functor.map_comp, Category.assoc, hn, ← Category.assoc _ (c.hom.app (H.obj (E.obj i))),
    hi, Category.id_comp, Category.comp_id]

end WeilConjectures.PoincareDuality.TraceFK


