-- Prove2me | Definitions.hex_c3.hex_60.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolutionCoefficient
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomResolutionCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:58.34195+00:00
-- url     : https://prove2.me/theorems/c36066dd-83c0-5bb6-a477-ec5674542c3b
-- title:
--   Functoriality in the coefficients of the equivariant Godement resolution and of its complex of equivariant homomorphisms
-- statement:
--   Let $X$ be a scheme, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $a\colon A\to B$ a morphism of abelian sheaves on the small étale site of $X$ with $G$-action. For such a sheaf $A$, the normalized Godement resolution carries the induced $G$-action (`actionResolution A`), and applying the functor $\mathcal Hom_G(M,-)$ of additive equivariant maps degreewise gives the complex `resolution σ A`.
--
--   - `actionResolutionMap`: the morphism of complexes of sheaves with $G$-action from the Godement resolution of $A$ to that of $B$ induced by $a$.
--   - `resolutionCoefficientMap`: the induced morphism of complexes $\mathcal Hom_G(M,-)$ of the first resolution to that of the second.
--
--   **Formalization Note.** Complexes are indexed by $\mathbb N$. Schemes, $G$ and $M$ are in universe $0$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite G]` is not a hypothesis of `actionResolutionMap`.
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_PerfectLiftGroupActionMap
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  {A B : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) G} (a : A ⟶ B)

def _root_.WeilConjectures.CurveTrace.FiniteHom.actionResolutionMap : WeilConjectures.CurveTrace.FiniteHom.actionResolution A ⟶ WeilConjectures.CurveTrace.FiniteHom.actionResolution B :=
  WeilConjectures.CurveTrace.liftGroupActionMap (((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).mapEnd A.V).comp A.ρ)
    (((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).mapEnd B.V).comp B.ρ)
    ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map a.hom) (fun g => by
      change (WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map a.hom ≫
        (WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map (B.ρ g) =
        (WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map (A.ρ g) ≫
          (WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map a.hom
      rw [← Functor.map_comp, ← Functor.map_comp, a.comm])

def _root_.WeilConjectures.CurveTrace.FiniteHom.resolutionCoefficientMap : WeilConjectures.CurveTrace.FiniteHom.resolution σ A ⟶ WeilConjectures.CurveTrace.FiniteHom.resolution σ B :=
  ((WeilConjectures.CurveTrace.FiniteHom.functor σ).mapHomologicalComplex (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FiniteHom.actionResolutionMap a)

end WeilConjectures.CurveTrace.FiniteHom

end


