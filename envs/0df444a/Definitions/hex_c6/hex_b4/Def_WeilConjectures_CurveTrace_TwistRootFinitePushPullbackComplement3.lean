-- Prove2me | Definitions.hex_c6.hex_b4.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement3
-- name    : WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:33:44.224015+00:00
-- url     : https://prove2.me/theorems/c6b490d5-3f62-595a-96f1-28a3aae28671
-- title:
--   Pullback along an isomorphism followed by a coefficient map on derived global sections, computed through injective resolutions and through arbitrary acyclic resolutions of the two sheaves
-- statement:
--   Sheaves are abelian sheaves on small étale sites, $\Gamma$ is global sections applied termwise, $I(-)$ is the chosen injective resolution (`CompactSupportModel.resolution`). For a sheaf $B$ on a scheme $Z$, `Normalized.derivedGlobalSectionsIso Z B` is the isomorphism, in the derived category of abelian groups, between $R\Gamma(Z,B)$ and the class of $\Gamma$ of its Godement resolution, `Normalized.injectiveComparison Z B` the chosen map from the Godement resolution to $I(B)$, and for a bounded-below complex $K$ with a quasi-isomorphism $s\colon B[0]\to K$, `viaQ K s` is the comparison between $R\Gamma(Z,B)$ and the class of $\Gamma(K)$.
--
--   - `Godement.derivedGlobalSectionsIso_injective`: `derivedGlobalSectionsIso Z B` followed by the class of $\Gamma$ of `injectiveComparison` equals `viaQ` for the injective resolution of $B$ with its augmentation.
--
--   Let $u\colon X\to Y$ be an isomorphism of schemes, $A$ a sheaf on $Y$, $H$ a sheaf on $X$ and $\theta\colon u^*A\to H$ a morphism. Let $\Phi$ be the class of the composite $\Gamma(Y,G^\bullet(A))\to\Gamma(Y,I(A))\to\Gamma(X,I(u^*A))\to\Gamma(X,I(H))$ formed by `injectiveComparison`, `injectiveSectionsPullback u A` and the map of injective resolutions induced by $\theta$.
--
--   - `Godement.pullbackCoefficient_injective_left`: `pullbackCoefficientOnDerived u A θ` followed by `viaQ` for the injective resolution of $H$ equals `derivedGlobalSectionsIso Y A` followed by $\Phi$.
--   - `Godement.pullbackCoefficient_injective_right`: let $K$, $K'$ be bounded-below complexes on $Y$, $X$ with quasi-isomorphisms $s\colon A[0]\to K$, $s'\colon H[0]\to K'$, such that the units of the right derived functor of $\Gamma$ at $K$ and at $K'$ are isomorphisms, and $\rho\colon u^*K\to K'$ a morphism compatible with $s$, $s'$ and $\theta$. Then `viaQ K s`, followed by the class of pullback of sections $\Gamma(Y,K)\to\Gamma(X,u^*K)$ composed with $\Gamma(X,\rho)$, and by the class of $\Gamma$ of the chosen map $K'\to I(H)$, equals `derivedGlobalSectionsIso Y A` followed by $\Phi$.
--
--   **Formalization Note.** Schemes are in universe $0$. The first statement omits explicitly the hypothesis that $u$ is an isomorphism, which it does not involve. The suffix `Complement3` records that this bundle is one part of a file cut into several bundles; the name is broader than the content.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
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
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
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
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
import Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_0b.hex_ed.Def_WeilConjectures_CurveTrace_PerfectGodementNativeGroupSquare
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_68.hex_3d.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement
import Definitions.hex_9d.hex_e5.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackComplement2
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_5d.hex_c0.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_injective
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Godement.injectivePlusSectionsUnit
attribute [local instance] WeilConjectures.CurveTrace.Godement.normalizedPlusSectionsUnit
attribute [local instance] WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

set_option Elab.async false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.Godement

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (u : X ⟶ Y) [IsIso u]

omit [IsIso u] in

theorem _root_.WeilConjectures.CurveTrace.Godement.derivedGlobalSectionsIso_injective {Z : Scheme.{0}} (B : FiniteFields.Etale.SmallEtaleAbelianSheaf Z) :
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Z B).hom ≫ DerivedCategory.Q.map
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison Z B)) =
    (WeilConjectures.CurveTrace.Godement.viaQ (WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution B))
      (WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution B))).hom :=
  WeilConjectures.CurveTrace.Godement.viaQ_strict (WeilConjectures.CurveTrace.Godement.Normalized.plus Z B) (WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution B))
    (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus Z B)
    (WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution B))
    (WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison Z B) (WeilConjectures.CurveTrace.resolutionToInjective_augmentation _ _ _)


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficient_injective_left {A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    (θ : (FiniteFields.Etale.smallEtalePullback u).obj A ⟶ H) :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived u A θ) ≫
      (WeilConjectures.CurveTrace.Godement.viaQ (WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution H))
        (WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution H))).hom =
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y A).hom ≫ DerivedCategory.Q.map
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison Y A) ≫ (WeilConjectures.CurveTrace.Godement.injectiveSectionsPullback u A ≫
          ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (WeilConjectures.CurveTrace.injectiveCoefficientMap (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback u).obj A))
              (WeilConjectures.CurveTrace.CompactSupportModel.resolution H) θ))) := by
  rw [← WeilConjectures.CurveTrace.Godement.derivedGlobalSectionsIso_injective, ← WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_injective,
    CategoryTheory.Functor.map_comp]
  exact (reassoc_of% (WeilConjectures.CurveTrace.Godement.pullbackCoefficient_sections_derived_square u A θ)) _


theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficient_injective_right {A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    (θ : (FiniteFields.Etale.smallEtalePullback u).obj A ⟶ H)
    (K : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)) (s : WeilConjectures.CurveTrace.DerivedResolution.singlePlus A ⟶ K)
    [QuasiIso s.hom]
    [IsIso ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj K))]
    (K' : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf X)) (s' : WeilConjectures.CurveTrace.DerivedResolution.singlePlus H ⟶ K')
    [QuasiIso s'.hom]
    [IsIso ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).obj K'))]
    (ρ : ((FiniteFields.Etale.smallEtalePullback u).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj ⟶ K'.obj)
    (hρ : (singleMapHomologicalComplex (FiniteFields.Etale.smallEtalePullback u) (ComplexShape.up ℤ) 0).inv.app A ≫
        ((FiniteFields.Etale.smallEtalePullback u).mapHomologicalComplex (ComplexShape.up ℤ)).map s.hom ≫ ρ =
      (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap X θ).hom ≫ s'.hom) :
    (WeilConjectures.CurveTrace.Godement.viaQ K s).hom ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback u) (ComplexShape.up ℤ)).app K.obj ≫
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (WeilConjectures.CurveTrace.Godement.pulledSectionsFunctor u))
            (ComplexShape.up ℤ)).app K.obj).inv ≫
          ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ) ≫
      DerivedCategory.Q.map (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (WeilConjectures.CurveTrace.resolutionToInjective K'.obj s'.hom (WeilConjectures.CurveTrace.CompactSupportModel.resolution H))) =
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso Y A).hom ≫ DerivedCategory.Q.map
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison Y A) ≫ (WeilConjectures.CurveTrace.Godement.injectiveSectionsPullback u A ≫
          ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
            (WeilConjectures.CurveTrace.injectiveCoefficientMap (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback u).obj A))
              (WeilConjectures.CurveTrace.CompactSupportModel.resolution H) θ))) := by
  have gK := WeilConjectures.CurveTrace.Godement.viaQ_strict K (WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution A)) s
    (WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution A))
    (WeilConjectures.CurveTrace.resolutionToInjective K.obj s.hom (WeilConjectures.CurveTrace.CompactSupportModel.resolution A))
    (WeilConjectures.CurveTrace.resolutionToInjective_augmentation K.obj s.hom (WeilConjectures.CurveTrace.CompactSupportModel.resolution A))
  rw [← WeilConjectures.CurveTrace.Godement.derivedGlobalSectionsIso_injective] at gK
  rw [← CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [WeilConjectures.CurveTrace.Godement.resolution_injective_homotopy_Q u θ K s K' s' ρ hρ, CategoryTheory.Functor.map_comp,
    reassoc_of% gK]
  simp only [CategoryTheory.Functor.map_comp]

end WeilConjectures.CurveTrace.Godement

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

end WeilConjectures.CurveTrace.ParallelComponents.Comparison

end


