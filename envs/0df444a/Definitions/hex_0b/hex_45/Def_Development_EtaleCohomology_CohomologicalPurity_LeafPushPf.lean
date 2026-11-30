-- Prove2me | Definitions.hex_0b.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPushPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafPushPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:44.371505+00:00
-- url     : https://prove2.me/theorems/0b45cc1f-acbd-5f02-be01-41cc90ab86a9
-- title:
--   Leaf Push Pf
-- statement:
--   Definitions and structural lemmas for Leaf Push Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPushPf.lean

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.TubeCut
namespace PushPf
variable {J' J : Type} [SmallCategory J'] [SmallCategory J] {D' : J' ⥤ PSh} {D : J ⥤ PSh} {G : J' ⥤ J}
def phi (α : D' ⟶ G ⋙ D) (U : Scheme.{0}ᵒᵖ) : (D'.flip.obj U).Elements ⥤ (D.flip.obj U).Elements where
  obj e := ⟨G.obj e.1, (α.app e.1).app U e.2⟩
  map {e e'} g := ⟨G.map g.1, by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g.1) U) e.2
    have h2 : (D'.map g.1).app U e.2 = e'.2 := g.2
    exact h.symm.trans (congrArg (fun y => (α.app e'.1).app U y) h2)⟩
  map_id e := Subtype.ext (G.map_id e.1)
  map_comp g g' := Subtype.ext (G.map_comp g.1 g'.1)
theorem elem_ext {X : Type} [Category X] {F : J ⥤ Type} (A B : X ⥤ F.Elements) (ho : ∀ x, A.obj x = B.obj x)
    (hm : A ⋙ CategoryOfElements.π F = B ⋙ CategoryOfElements.π F) : A = B := by
  refine CategoryTheory.Functor.ext ho (fun x y g => ?_)
  apply (CategoryOfElements.π F).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom hm g
theorem phi_nat (α : D' ⟶ G ⋙ D) {U U' : Scheme.{0}ᵒᵖ} (f : U ⟶ U') :
    phi α U ⋙ CategoryOfElements.map (D.flip.map f) = CategoryOfElements.map (D'.flip.map f) ⋙ phi α U' :=
  elem_ext _ _ (fun e => by
    have h := ConcreteCategory.congr_hom ((α.app e.1).naturality f) e.2
    exact Sigma.ext rfl (heq_of_eq h.symm)) rfl
def bmap (α : D' ⟶ G ⋙ D) : hoc D' ⟶ hoc D where
  app n :=
    { app := fun U => TypeCat.ofHom fun x => (chn x ⋙ phi α U : Fin (n.unop.len + 1) ⥤ _)
      naturality := fun U U' f => by
        ext x
        change (chn x ⋙ CategoryOfElements.map (D'.flip.map f)) ⋙ phi α U' = (chn x ⋙ phi α U) ⋙ CategoryOfElements.map (D.flip.map f)
        rw [Functor.assoc, Functor.assoc, phi_nat] }
  naturality n m θ := by
    ext U x
    rfl
end PushPf
end LateralTheory.CohomologicalPurity.TubeCut


