-- Prove2me | Definitions.hex_55.hex_42.Def_WeilConjectures_CurveTrace_TraceCurveIdentityMates
-- name    : WeilConjectures_CurveTrace_TraceCurveIdentityMates
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:55:42.886647+00:00
-- url     : https://prove2.me/theorems/5542499a-7d0f-5e92-a1ce-d28ef48570de
-- title:
--   Mates of natural transformations for a pair of adjoint functors isomorphic to identity functors
-- statement:
--   Let $L\dashv R$ be an adjunction with isomorphisms $\alpha\colon L\cong\mathrm{Id}$ and $r\colon R\cong\mathrm{Id}$ such that the conjugate (mate) of $\alpha$, with respect to the identity adjunction and $L\dashv R$, is $r^{-1}$. Let $Q\dashv P$ be a second adjunction.
--
--   - `mate_whisker_identity_left`: when $L,R$ are endofunctors of the target of $Q$, the conjugate of the whiskering of $\alpha$ by $Q$, with respect to $Q\dashv P$ and the composite adjunction, is the whiskering of $r^{-1}$ by $P$.
--   - `mate_whisker_identity_right`: the same statement when $L,R$ are endofunctors of the source of $Q$.
--   - `identity_baseChange_of_right_square`: let all four functors be endofunctors of one category, $\beta\colon L\,;Q\cong Q\,;L$ and $\delta\colon P\,;R\cong R\,;P$ isomorphisms such that the conjugate of $\beta$ is $\delta^{-1}$ and $\delta^{-1}$ followed by the whiskering of $r$ equals the other whiskering of $r$. Then the whiskering of $\alpha$ on the right by $Q$ equals $\beta$ followed by the whiskering of $\alpha$ on the left by $Q$.
--
--   **Formalization Note.** Conjugates are Mathlib's `conjugateEquiv`; categories are in arbitrary universes. Here $F\,;G$ is $F$ followed by $G$.
-- source:
--   Auxiliary statement of this formalization (standard category theory, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.Trace.Curve

set_option maxHeartbeats 400000

set_option Elab.async false


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.mate_whisker_identity_left
    {C D : Type*} [Category* C] [Category* D]
    {L R : D ⥤ D} {Q : C ⥤ D} {P : D ⥤ C}
    (adjL : L ⊣ R) (adjQ : Q ⊣ P) (α : L ≅ 𝟭 D) (r : R ≅ 𝟭 D)
    (hα : conjugateEquiv Adjunction.id adjL α.hom = r.inv) :
    conjugateEquiv adjQ (adjQ.comp adjL) (Functor.whiskerLeft Q α.hom) =
      Functor.whiskerRight r.inv P := by
  have hu : Functor.whiskerLeft Q α.hom ≫ (Functor.rightUnitor Q).hom =
      Functor.whiskerLeft Q α.hom := by ext X; simp
  rw [← hu, ← conjugateEquiv_comp adjQ (adjQ.comp Adjunction.id) (adjQ.comp adjL),
    conjugateEquiv_rightUnitor_hom,
    conjugateEquiv_whiskerLeft Adjunction.id adjL adjQ, hα]
  ext X
  simp


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.mate_whisker_identity_right
    {C D : Type*} [Category* C] [Category* D]
    {L R : C ⥤ C} {Q : C ⥤ D} {P : D ⥤ C}
    (adjL : L ⊣ R) (adjQ : Q ⊣ P) (α : L ≅ 𝟭 C) (r : R ≅ 𝟭 C)
    (hα : conjugateEquiv Adjunction.id adjL α.hom = r.inv) :
    conjugateEquiv adjQ (adjL.comp adjQ) (Functor.whiskerRight α.hom Q) =
      Functor.whiskerLeft P r.inv := by
  have hu : Functor.whiskerRight α.hom Q ≫ (Functor.leftUnitor Q).hom =
      Functor.whiskerRight α.hom Q := by ext X; simp
  rw [← hu, ← conjugateEquiv_comp adjQ (Adjunction.id.comp adjQ) (adjL.comp adjQ),
    conjugateEquiv_leftUnitor_hom,
    conjugateEquiv_whiskerRight Adjunction.id adjL adjQ, hα]
  ext X
  simp


theorem _root_.WeilConjectures.CurveTrace.Trace.Curve.identity_baseChange_of_right_square
    {C : Type*} [Category* C] {L R Q P : C ⥤ C}
    (adjL : L ⊣ R) (adjQ : Q ⊣ P) (α : L ≅ 𝟭 C) (r : R ≅ 𝟭 C)
    (β : L ⋙ Q ≅ Q ⋙ L) (δ : P ⋙ R ≅ R ⋙ P)
    (hα : conjugateEquiv Adjunction.id adjL α.hom = r.inv)
    (hβ : conjugateEquiv (adjQ.comp adjL) (adjL.comp adjQ) β.hom = δ.inv)
    (hδ : δ.inv ≫ Functor.whiskerLeft P r.hom = Functor.whiskerRight r.hom P) :
    Functor.whiskerRight α.hom Q = β.hom ≫ Functor.whiskerLeft Q α.hom := by
  apply (conjugateEquiv adjQ (adjL.comp adjQ)).injective
  rw [← conjugateEquiv_comp adjQ (adjQ.comp adjL) (adjL.comp adjQ),
    WeilConjectures.CurveTrace.Trace.Curve.mate_whisker_identity_right adjL adjQ α r hα,
    WeilConjectures.CurveTrace.Trace.Curve.mate_whisker_identity_left adjL adjQ α r hα, hβ]
  change (Functor.isoWhiskerLeft P r).inv = (Functor.isoWhiskerRight r P).inv ≫ δ.inv
  apply (cancel_mono (Functor.isoWhiskerLeft P r).hom).1
  rw [Iso.inv_hom_id, Category.assoc]
  simp only [Functor.isoWhiskerLeft_hom]
  rw [hδ]
  exact (Functor.isoWhiskerRight r P).inv_hom_id.symm

end WeilConjectures.CurveTrace.Trace.Curve

end


