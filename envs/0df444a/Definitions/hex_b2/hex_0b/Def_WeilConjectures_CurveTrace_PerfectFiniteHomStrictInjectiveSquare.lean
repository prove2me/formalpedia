-- Prove2me | Definitions.hex_b2.hex_0b.Def_WeilConjectures_CurveTrace_PerfectFiniteHomStrictInjectiveSquare
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomStrictInjectiveSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:50:28.249307+00:00
-- url     : https://prove2.me/theorems/b20b06dd-35c5-583d-8f96-934df9990886
-- title:
--   A homotopy between two maps on global sections from the resolution of a sheaf of equivariant homomorphisms to the injective resolution of the same sheaf for the pullback along an isomorphism
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $A$ an abelian sheaf with $G$-action on the small étale site of $Y$. Let $\mathcal H=\mathcal Hom_G(M,A)$ be the sheaf of additive equivariant maps (`FiniteHom.functor σ`), $\mathcal H'=\mathcal Hom_G(M,f^*A)$, and $I(-)$ the chosen injective resolutions (`CompactSupportModel.resolution`); $\Gamma$ is global sections, applied degreewise.
--
--   - `FiniteHom.injectivePullbackComparisonMap`: the morphism of complexes $f^*I(\mathcal H)\to I(\mathcal H')$, composed of the map from the pulled-back injective resolution to $I(f^*\mathcal H)$ and of the map of injective resolutions induced by the isomorphism $f^*\mathcal H\cong\mathcal H'$ (`FiniteHom.comparisonIso`).
--   - `FiniteHom.injectiveSectionsPullbackComparison`: the morphism $\Gamma(Y,I(\mathcal H))\to\Gamma(X,I(\mathcal H'))$ given by pullback of sections along $f$ followed by $\Gamma$ of the previous morphism.
--   - `FiniteHom.injectiveComparison_sections_pullback_homotopy`: suppose $n\cdot\mathrm{id}_A=0$, the ring $(\mathbb Z/n)[G]$ is finite, and for every point of $Y$ and every point of $X$ the stalk of $A$, respectively of $f^*A$, at the corresponding geometric point is an injective $(\mathbb Z/n)[G]$-module. This is a homotopy between two morphisms from the global sections of the resolution complex of $\mathcal H$ to $\Gamma(X,I(\mathcal H'))$: `strictSectionsPullback f σ A` followed by $\Gamma$ of the comparison `injectiveComparison` for $f^*A$, and $\Gamma$ of `injectiveComparison` for $A$ followed by `injectiveSectionsPullbackComparison`.
--
--   **Formalization Note.** Schemes are in universe $0$, $G$ and $M$ in `Type`. The third declaration is a definition (a homotopy is data), obtained from `injectiveComparison_pullback_homotopy`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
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
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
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
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_99.hex_a2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomInjectiveComparison
import Definitions.hex_f9.hex_63.Def_WeilConjectures_CurveTrace_PerfectFiniteHomInjectivePullback
import Definitions.hex_a4.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFiniteHomPulledResolution
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_09.hex_01.Def_WeilConjectures_CurveTrace_PerfectFiniteHomStrictPullback
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_55.hex_80.Def_WeilConjectures_CurveTrace_PullbackHomotopyNaturality
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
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

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectivePullbackComparisonMap :
    ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex ⟶
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution
        ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))).cochainComplex :=
  WeilConjectures.CurveTrace.Godement.injectivePullbackCoefficientMap f ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
    WeilConjectures.CurveTrace.injectiveCoefficientMap
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)))
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A)))
      (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveSectionsPullbackComparison :
    ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex ⟶
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))).cochainComplex :=
  (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback f) (ComplexShape.up ℤ)).app
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex ≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (FiniteFields.Etale.smallEtalePullback f ⋙ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor)) (ComplexShape.up ℤ)).app
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex).inv ≫
    ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.FiniteHom.injectivePullbackComparisonMap f σ A)

variable (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : Y, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point Y x)) n A.V hA A.ρ))
  (hiT : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).V
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA)
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).ρ))

set_option maxHeartbeats 800000 in
def _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_sections_pullback_homotopy :
    Homotopy
      (WeilConjectures.CurveTrace.FiniteHom.strictSectionsPullback f σ A ≫
        ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
            (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT))
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi) ≫ WeilConjectures.CurveTrace.FiniteHom.injectiveSectionsPullbackComparison f σ A) := by
  have hh := WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_pullback_homotopy f σ A n hA hi hiT
  simp only [WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution, Category.assoc] at hh
  exact WeilConjectures.CurveTrace.pullbackHomotopy_sections_square_native
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)) (FiniteFields.Etale.smallEtalePullback f)
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X))
    (K := WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A)
    (P := (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex)
    (L := (WeilConjectures.CurveTrace.FiniteHom.pulledResolutionPlus f σ A).obj)
    (H := WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))
    (Q := (WeilConjectures.CurveTrace.CompactSupportModel.resolution
      ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))).cochainComplex)
    (WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback f) (WeilConjectures.CurveTrace.FiniteHom.resolution σ A)) (WeilConjectures.CurveTrace.FiniteHom.pulledComparisonPlus f σ A).hom
    (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi)
    (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT)
    (WeilConjectures.CurveTrace.FiniteHom.injectivePullbackComparisonMap f σ A) hh (WeilConjectures.CurveTrace.Godement.sectionsPullback f)

end WeilConjectures.CurveTrace.FiniteHom

end


