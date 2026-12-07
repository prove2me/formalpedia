-- Prove2me | Definitions.hex_56.hex_19.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolutionPullback
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomResolutionPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:24.515456+00:00
-- url     : https://prove2.me/theorems/56196cb5-69ec-54df-9274-75d21f4fc50f
-- title:
--   Pullback along an isomorphism of the equivariant Godement resolution and of its complex of equivariant homomorphisms
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $A$ an abelian sheaf on the small étale site of $Y$ with $G$-action. Write $f^*A$ for the pulled-back sheaf with its action.
--
--   - `actionResolutionPullback`: the morphism of complexes of sheaves with $G$-action from $f^*$ of the normalized Godement resolution of $A$ to the normalized Godement resolution of $f^*A$, given in degree $q$ by the comparison of Godement terms along $f$ (`Godement.termBaseChange`).
--   - `resolutionPullback`: the induced morphism from $f^*$ of the complex $\mathcal Hom_G(M,\text{resolution of }A)$ to the complex $\mathcal Hom_G(M,\text{resolution of }f^*A)$, using the comparison between $f^*\mathcal Hom_G(M,-)$ and $\mathcal Hom_G(M,f^*-)$.
--   - `resolutionPullback_f`: its component in degree $q$ is that comparison isomorphism followed by $\mathcal Hom_G(M,-)$ of the degree-$q$ component of `actionResolutionPullback`.
--
--   **Formalization Note.** Complexes are indexed by $\mathbb N$; schemes, $G$, $M$ are in universe $0$. The hypothesis that $f$ is an isomorphism is an instance argument. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite G]` is not a hypothesis of `actionResolutionPullback`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
import Definitions.hex_12.hex_df.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeIterated
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)

def _root_.WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback :
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (WeilConjectures.CurveTrace.FiniteHom.actionResolution A) ⟶
      WeilConjectures.CurveTrace.FiniteHom.actionResolution (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) :=
  CochainComplex.ofHom (fun q =>
    { hom := (WeilConjectures.CurveTrace.Godement.termBaseChange f q).app A.V
      comm g := (WeilConjectures.CurveTrace.Godement.termBaseChange f q).naturality (A.ρ g) }) (by
    intro q
    apply Action.hom_ext
    change (WeilConjectures.CurveTrace.Godement.termBaseChange f q).app A.V ≫
        (WeilConjectures.CurveTrace.Godement.Normalized.complex X ((FiniteFields.Etale.smallEtalePullback f).obj A.V)).d q (q + 1) =
      (FiniteFields.Etale.smallEtalePullback f).map ((WeilConjectures.CurveTrace.Godement.Normalized.complex Y A.V).d q (q + 1)) ≫
        (WeilConjectures.CurveTrace.Godement.termBaseChange f (q + 1)).app A.V
    simpa only [WeilConjectures.CurveTrace.Godement.Normalized.complex, CochainComplex.of_d] using
      (WeilConjectures.CurveTrace.Godement.termBaseChange_boundary f q A.V).symm)

def _root_.WeilConjectures.CurveTrace.FiniteHom.resolutionPullback :
    ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj (WeilConjectures.CurveTrace.FiniteHom.resolution σ A) ⟶
      WeilConjectures.CurveTrace.FiniteHom.resolution σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) :=
  ((Functor.mapHomologicalComplexCompIso (WeilConjectures.CurveTrace.FiniteHom.comparisonNatIso σ (FiniteFields.Etale.smallEtalePullback f))
      (ComplexShape.up ℕ)).app (WeilConjectures.CurveTrace.FiniteHom.actionResolution A)).hom ≫
    ((WeilConjectures.CurveTrace.FiniteHom.functor σ).mapHomologicalComplex (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback f A)

@[simp] theorem _root_.WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_f (q : ℕ) :
    (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A).f q =
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) ((WeilConjectures.CurveTrace.FiniteHom.actionResolution A).X q)).hom ≫
        (WeilConjectures.CurveTrace.FiniteHom.functor σ).map ((WeilConjectures.CurveTrace.FiniteHom.actionResolutionPullback f A).f q) := by
  simp only [WeilConjectures.CurveTrace.FiniteHom.resolutionPullback, comp_f, Functor.mapHomologicalComplex_map_f]
  rfl

end WeilConjectures.CurveTrace.FiniteHom

end


