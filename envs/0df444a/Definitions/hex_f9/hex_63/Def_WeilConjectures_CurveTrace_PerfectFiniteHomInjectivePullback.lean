-- Prove2me | Definitions.hex_f9.hex_63.Def_WeilConjectures_CurveTrace_PerfectFiniteHomInjectivePullback
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomInjectivePullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:24:19.871063+00:00
-- url     : https://prove2.me/theorems/f9632972-caa7-5166-879d-ccf31a2d546b
-- title:
--   The comparisons to injective resolutions of the resolution of a sheaf of equivariant homomorphisms are compatible with pullback along an isomorphism, up to homotopy
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes, $G$ a finite monoid acting additively on a finite abelian group $M$ through $\sigma$, and $A$ an abelian sheaf on the small étale site of $Y$ with $G$-action, killed by $n$, with $(\mathbb Z/n)[G]$ finite and injective stalks at the canonical geometric points. Write $\mathcal H=\mathcal Hom_G(M,A)$, $\mathcal H^\bullet$ for its resolution, and $I^\bullet(-)$ for chosen injective resolutions.
--
--   - `FiniteHom.injectivePullbackOnPulledResolution`: the morphism of complexes $f^*\mathcal H^\bullet\to I^\bullet(f^*\mathcal H)$ obtained from $f^*$ of the comparison $\mathcal H^\bullet\to I^\bullet(\mathcal H)$ and the comparison $f^*I^\bullet(\mathcal H)\to I^\bullet(f^*\mathcal H)$.
--   - `FiniteHom.injectivePullbackOnPulledResolution_augmentation`: it is compatible with the augmentations from $(f^*\mathcal H)[0]$.
--   - `FiniteHom.injectiveComparison_pullback_homotopy`: assuming the stalks of $f^*A$ are also injective, a homotopy between the two morphisms $f^*\mathcal H^\bullet\to I^\bullet(\mathcal Hom_G(M,f^*A))$: the comparison of resolutions followed by the comparison to the injective resolution, and the morphism above followed by the map of injective resolutions induced by $f^*\mathcal H\cong\mathcal Hom_G(M,f^*A)$.
--
--   **Formalization Note.** Schemes, $G$, $M$ are in universe $0$. The homotopy is data.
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_99.hex_a2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomInjectiveComparison
import Definitions.hex_a4.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFiniteHomPulledResolution
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_84.hex_20.Def_WeilConjectures_CurveTrace_PerfectInjectivePullbackAugmentation
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_cc.hex_26.Def_WeilConjectures_CurveTrace_ResolutionMapsHomotopy
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.CurveTrace.pullbackCocyclePreservesInjectives

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  {G M : Type} [Monoid G] [Finite G] [AddCommGroup M] [Finite M]
  (σ : G →* AddMonoid.End M) (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf Y) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : Y, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point Y x)) n A.V hA A.ρ))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution : (WeilConjectures.CurveTrace.FiniteHom.pulledResolutionPlus f σ A).obj ⟶
    (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A))).cochainComplex :=
  (WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback f) (WeilConjectures.CurveTrace.FiniteHom.resolution σ A)).inv ≫
    ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi) ≫
    WeilConjectures.CurveTrace.Godement.injectivePullbackCoefficientMap f ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution_augmentation :
    (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom ≫ WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution f σ A n hA hi =
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A))).ι' := by
  let := WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso σ A n hA hi
  have hs : (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom ≫ WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi =
      (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).ι' :=
    WeilConjectures.CurveTrace.resolutionToInjective_augmentation _ _ _
  have hm :
      (((FiniteFields.Etale.smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom) ≫
      ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi) =
      ((FiniteFields.Etale.smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).ι' := by
    rw [Category.assoc, ← Functor.map_comp, hs]
  simp only [WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution, ← Category.assoc]
  rw [WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_extended_square, hm]
  exact WeilConjectures.CurveTrace.Godement.injectivePullbackCoefficientMap_augmentation f ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)

variable
  (hiT : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).V
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA)
    (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A).ρ))

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_pullback_homotopy :
    Homotopy
      ((WeilConjectures.CurveTrace.FiniteHom.pulledComparisonPlus f σ A).hom ≫
        WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
          (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT)
      (WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution f σ A n hA hi ≫
        WeilConjectures.CurveTrace.injectiveCoefficientMap
          (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)))
          (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A)))
          (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom) := by
  letI := WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_quasiIso f σ A n hA hi
  letI := WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT
  apply WeilConjectures.CurveTrace.resolutionMaps_homotopy (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom
  have hp := congrArg (fun z => z.hom) (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_compare f σ A)
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom] at hp
  let j := WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) n
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback f) n A.V hA) hiT
  let R' := WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))
  let a := (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom
  let b := WeilConjectures.CurveTrace.injectiveCoefficientMap
    (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A))) R' a
  have ht : (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A)).hom ≫ j = R'.ι' :=
    WeilConjectures.CurveTrace.resolutionToInjective_augmentation _ _ _
  have hl : ((WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom ≫ (WeilConjectures.CurveTrace.FiniteHom.pulledComparisonPlus f σ A).hom) ≫ j =
      (CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) 0).map a ≫ R'.ι' :=
    (congrArg (· ≫ j) hp).trans ((Category.assoc _ _ _).trans
      (congrArg ((CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) 0).map a ≫ ·) ht))
  have hr : ((WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom ≫
      WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution f σ A n hA hi) ≫ b =
      (CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) 0).map a ≫ R'.ι' :=
    (congrArg (· ≫ b) (WeilConjectures.CurveTrace.FiniteHom.injectivePullbackOnPulledResolution_augmentation f σ A n hA hi)).trans
      (WeilConjectures.CurveTrace.injectiveCoefficientMap_augmentation _ R' a)
  exact (Category.assoc _ _ _).symm.trans (hl.trans (hr.symm.trans (Category.assoc _ _ _)))

end WeilConjectures.CurveTrace.FiniteHom

end


