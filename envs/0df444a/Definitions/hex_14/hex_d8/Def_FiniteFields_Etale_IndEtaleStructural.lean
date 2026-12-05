-- Prove2me | Definitions.hex_14.hex_d8.Def_FiniteFields_Etale_IndEtaleStructural
-- name    : FiniteFields_Etale_IndEtaleStructural
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:06.046549+00:00
-- url     : https://prove2.me/theorems/14d825a9-ad7c-5659-a7c1-812c0f42dac9
-- title:
--   Ind-étale presentations: the target as a filtered colimit
-- statement:
--   Let $f\colon A\to B$ be a ring map with an ind-étale presentation $P$: a filtered diagram of étale $A$-algebras with colimit identified with $B$.
--
--   - The identification makes $B$ itself, with the structure given by $f$, the apex of a colimit cocone of the diagram in $A$-algebras; this cocone is also a colimit after forgetting to sets.
--   - Consequently finitely many elements of $B$ come from one stage of the diagram.
--   - The class of étale maps of commutative rings is given as a morphism property, stable under cobase change.
--
--   Flatness and cancellation properties of ind-étale maps are not part of this bundle.
-- source:
--   Ind-closure of a morphism property: Mathlib, `CategoryTheory.MorphismProperty.ind`. No published text was used for this bundle. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ind-étale presentations: the target as a filtered colimit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale

universe u

variable {A B C E : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing E]

private def commAlgForgetIso (A : Type u) [CommRing A] :
    (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
        Under.forget (CommRingCat.of A) ⋙ forget CommRingCat.{u} ≅
      forget (CommAlgCat.{u} A) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The cocone over the diagram of an ind-étale presentation whose apex is the target ring itself. -/
private noncomputable def targetCocone {f : A →+* B} (P : IndEtalePresentation f) :
    letI : Algebra A B := f.toAlgebra
    Cocone P.diagram := by
  letI : Algebra A B := f.toAlgebra
  exact P.cocone.extend P.targetIso.hom

/-- The cocone with apex the target ring is a colimit cocone in algebras over the source. -/
private noncomputable def targetIsColimit {f : A →+* B} (P : IndEtalePresentation f) :
    letI : Algebra A B := f.toAlgebra
    IsColimit (targetCocone P) := by
  letI : Algebra A B := f.toAlgebra
  exact IsColimit.extendIso P.targetIso.hom P.isColimit

/-- The cocone with apex the target ring is a colimit cocone after forgetting to sets. -/
private noncomputable def targetUnderlyingIsColimit {f : A →+* B}
    (P : IndEtalePresentation f) :
    letI : Algebra A B := f.toAlgebra
    IsColimit ((forget (CommAlgCat A)).mapCocone (targetCocone P)) := by
  letI : Algebra A B := f.toAlgebra
  let G := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙
    Under.forget (CommRingCat.of A) ⋙ forget CommRingCat.{u}
  letI : PreservesColimit P.diagram G := inferInstance
  letI : PreservesColimit P.diagram (forget (CommAlgCat A)) :=
    preservesColimit_of_natIso P.diagram (commAlgForgetIso A)
  exact isColimitOfPreserves (forget (CommAlgCat A)) (targetIsColimit P)

private theorem map_smul {X Y : CommAlgCat.{u} A} (q : X ⟶ Y) (a : A) (x : X) :
    q (a • x) = a • q x := by
  simp only [Algebra.smul_def, map_mul, q.hom.commutes]

private theorem jointly_surjective_fin {f : A →+* B} (P : IndEtalePresentation f)
    {n : ℕ} (x : Fin n → B) :
    letI : Algebra A B := f.toAlgebra
    ∃ (j : P.Index) (xj : Fin n → P.diagram.obj j),
      ∀ i, (targetCocone P).ι.app j (xj i) = x i := by
  letI : Algebra A B := f.toAlgebra
  classical
  choose j xj hxj using fun i ↦
    Types.jointly_surjective_of_isColimit (targetUnderlyingIsColimit P) (x i)
  let s : Finset P.Index := Finset.univ.image j
  let q : P.Index := IsFiltered.sup s ∅
  let m (i : Fin n) : j i ⟶ q := IsFiltered.toSup s ∅ (by simp [s])
  refine ⟨q, fun i ↦ P.diagram.map (m i) (xj i), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((targetCocone P).w (m i)) (xj i)).trans (hxj i)

private def etaleMorphismProperty : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty RingHom.Etale

private instance etaleMorphismProperty_isStableUnderCobaseChange : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

end WeilConjectures.Etale


