-- Prove2me | Definitions.hex_53.hex_d8.Def_Algebra_RegularSmoothFilteredPresentation
-- name    : Algebra_RegularSmoothFilteredPresentation
-- status  : Definition
-- author  : @tomasz
-- created : 2026-11-28T11:31:26.911054+00:00
-- url     : https://prove2.me/theorems/53d8fbb6-d620-5c17-979e-f5e5f1862a2f
-- title:
--   Geometrically regular fibers and filtered smooth presentations
-- statement:
--   Geometric regularity tests each residue fiber after a finite extension of its residue field. A filtered smooth presentation is a filtered ring colimit of smooth algebras over the given base.
-- source:
--   Stacks Project, Lemma 15.42.2 and Theorem 16.12.1, https://stacks.math.columbia.edu/tag/07GC.

import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RingHom.Smooth

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace PhilipponSmoothFilteredPresentation

universe u

/-- The fibers of an algebra remain regular after every finite extension of
their residue fields. -/
def HasGeometricallyRegularFibers (R C : Type u) [CommRing R] [CommRing C] [Algebra R C] :
    Prop :=
  ∀ (p : Ideal R) [p.IsPrime] (L : Type u) [Field L] [Algebra p.ResidueField L]
    [Module.Finite p.ResidueField L], IsRegularRing (L ⊗[p.ResidueField] p.Fiber C)

/-- An algebra is the colimit of a small filtered diagram of smooth
algebras over the same base. -/
def HasSmoothFilteredPresentation (R C : Type u) [CommRing R] [CommRing C] [Algebra R C] :
    Prop :=
  ∃ (J : Type u) (_ : Category.{u} J) (_ : IsFiltered J) (F : J ⥤ CommRingCat.{u})
    (α : (Functor.const J).obj (CommRingCat.of R) ⟶ F)
    (ι : F ⟶ (Functor.const J).obj (CommRingCat.of C)),
    Nonempty (IsColimit (Cocone.mk _ ι)) ∧
    (∀ i, α.app i ≫ ι.app i = CommRingCat.ofHom (algebraMap R C)) ∧
    ∀ i, (α.app i).hom.Smooth

end PhilipponSmoothFilteredPresentation


