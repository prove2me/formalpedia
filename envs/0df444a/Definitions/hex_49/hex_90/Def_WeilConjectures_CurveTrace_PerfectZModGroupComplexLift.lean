-- Prove2me | Definitions.hex_49.hex_90.Def_WeilConjectures_CurveTrace_PerfectZModGroupComplexLift
-- name    : WeilConjectures_CurveTrace_PerfectZModGroupComplexLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:31:14.469309+00:00
-- url     : https://prove2.me/theorems/4990dfa1-1a19-5808-8327-09f1e8f6be1f
-- title:
--   A morphism between the underlying complexes of abelian groups that commutes with multiplication by every element of $G$ gives a morphism of complexes of $(\mathbb Z/m)[G]$-modules
-- statement:
--   Let $m$ be a natural number, $G$ a monoid, and $K$, $H$ two complexes of $(\mathbb Z/m)[G]$-modules, of an arbitrary shape. For $g\in G$, `GroupScalarChange.complexGroupAction` is multiplication by $g$ on the underlying complex of abelian groups.
--
--   - `zmodGroupComplexMapLift`: for a morphism $f$ between the underlying complexes of abelian groups of $K$ and $H$ such that $f$ commutes with multiplication by every $g\in G$, the morphism of complexes $K\to H$ whose components are the lifts `zmodGroupMapLift` of the components of $f$.
--   - `zmodGroupComplexIsoLift`: for an isomorphism $e$ between the underlying complexes whose direct morphism commutes with multiplication by every $g\in G$, the isomorphism $K\cong H$ whose two morphisms are the lifts of the two morphisms of $e$.
--
--   **Formalization Note.** $G$ is in `Type`, modules in universe $1$; the index type and shape of the complexes are arbitrary. The file does not state that the underlying morphism of the lift is $f$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.QuotSMulTop
import Definitions.hex_a4.hex_67.Def_WeilConjectures_CurveTrace_PerfectEpiEndTransport
import Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
import Definitions.hex_c7.hex_28.Def_WeilConjectures_CurveTrace_PerfectZModGroupMapLift
set_option autoImplicit false

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (m : ℕ) (G : Type) [Monoid G] {I : Type*} {c : ComplexShape I}
  {K H : HomologicalComplex (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) c}

def _root_.WeilConjectures.CurveTrace.zmodGroupComplexMapLift
    (f : ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj K ⟶
      ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj H)
    (hf : ∀ g, WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod m) G K g ≫ f =
      f ≫ WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod m) G H g) : K ⟶ H where
  f i := WeilConjectures.CurveTrace.zmodGroupMapLift m G (f.f i).hom (fun g x =>
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (hf g) i) x)
  comm' i j _ := by
    ext x
    exact ConcreteCategory.congr_hom (f.comm i j) x

def _root_.WeilConjectures.CurveTrace.zmodGroupComplexIsoLift
    (e : ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj K ≅
      ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod m) G)) Ab.{1}).mapHomologicalComplex c).obj H)
    (he : ∀ g, WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod m) G K g ≫ e.hom =
      e.hom ≫ WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod m) G H g) : K ≅ H where
  hom := WeilConjectures.CurveTrace.zmodGroupComplexMapLift m G e.hom he
  inv := WeilConjectures.CurveTrace.zmodGroupComplexMapLift m G e.inv (fun g =>
    (WeilConjectures.CurveTrace.iso_inverse_end_square e _ _ (he g)).symm)
  hom_inv_id := by
    ext i x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.hom_inv_id i) x
  inv_hom_id := by
    ext i x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.inv_hom_id i) x

end WeilConjectures.CurveTrace

end


