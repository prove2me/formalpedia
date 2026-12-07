-- Prove2me | Definitions.hex_1a.hex_b1.Def_WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
-- name    : WeilConjectures_CurveTrace_PerfectNativePullbackCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:52:41.607478+00:00
-- url     : https://prove2.me/theorems/1ab1ae9b-ae1d-551c-8781-aa52b3fe3b4a
-- title:
--   The map on derived global sections given by pullback along an isomorphism of schemes followed by a map of coefficients corresponds to the same map on global sections of Godement resolutions
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes, $F$ an abelian sheaf on the small étale site of $Y$, $H$ one on that of $X$, and $a\colon f^*F\to H$ a morphism. Let $G^\bullet(-)$ be the normalized Godement resolution as a bounded-below complex, $\Gamma$ global sections, and `nativeDerivedComparison` the isomorphism, in the bounded-below derived category of abelian groups, between $R\Gamma$ of a sheaf and the class of $\Gamma$ of its Godement resolution.
--
--   - `Godement.pullbackCoefficientOnResolution`: the morphism, in the bounded-below homotopy category of abelian groups, from $\Gamma(Y,G^\bullet(F))$ to $\Gamma(X,G^\bullet(H))$, composed of `nativePullbackOnResolution f F` and of $\Gamma$ of the map of Godement resolutions induced by $a$.
--   - `Godement.pullbackCoefficientOnDerived`: the morphism $R\Gamma(Y,F)\to R\Gamma(X,H)$ in the bounded-below derived category of abelian groups, composed of the map of derived functors induced by pullback of sections, the isomorphism `nativePullbackComparison f F` and $R\Gamma(X,a)$.
--   - `Godement.pullbackCoefficient_square`: `pullbackCoefficientOnDerived` followed by `nativeDerivedComparison` for $H$ equals `nativeDerivedComparison` for $F$ followed by the image of `pullbackCoefficientOnResolution` in the derived category.
--
--   **Formalization Note.** Schemes are in universe $0$ and abelian groups in universe $1$; the statement fixes the universe parameters of the localization functors explicitly.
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
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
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
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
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
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_b3.hex_c0.Def_WeilConjectures_CurveTrace_PerfectDerivedMapComposition
import Definitions.hex_44.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementNativeComparison
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_06.hex_c8.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullbackSquare
import Definitions.hex_5a.hex_29.Def_WeilConjectures_CurveTrace_PerfectGodementNativeResolutionMap
import Definitions.hex_02.hex_bd.Def_WeilConjectures_CurveTrace_PerfectGodementPulledDerived
import Definitions.hex_c4.hex_a8.Def_WeilConjectures_CurveTrace_PerfectNativeComparisonIdentities
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality
import Definitions.hex_b7.hex_af.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturalityComplement
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Godement.nativeComparisonNormalizedPulledUnit
attribute [local instance] WeilConjectures.CurveTrace.Godement.nativeComparisonNormalizedSourceUnit

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.Godement.nativeComparisonNormalizedSourceUnit WeilConjectures.CurveTrace.Godement.nativeComparisonNormalizedPulledUnit

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  (a : (FiniteFields.Etale.smallEtalePullback f).obj F ⟶ H)

def _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnResolution :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F)) ⟶
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus X H)) :=
  WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution f F ≫ WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.map
    ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X a))

def _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived :
    WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
        (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus F)) ⟶
      WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
        (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus H)) :=
  (WeilConjectures.CurveTrace.Godement.derivedSectionsPullback f).app (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus F)) ≫
    (WeilConjectures.CurveTrace.Godement.nativePullbackComparison f F).hom ≫ WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      ((DerivedCategory.Plus.Q.{1, 2, 2} (C := FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap X a))

set_option maxHeartbeats 600000 in
theorem _root_.WeilConjectures.CurveTrace.Godement.pullbackCoefficient_square :
    WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived f F a ≫ (WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison X H).hom =
      (WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison Y F).hom ≫
        (DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map
          (WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnResolution f F a) := by
  have hp := WeilConjectures.CurveTrace.Godement.nativePullbackComparison_square f F
  rw [WeilConjectures.CurveTrace.Godement.targetNativeComparison_eq, WeilConjectures.CurveTrace.Godement.sourceNativeComparison_eq] at hp
  have hc := WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison_coefficient X a
  have h := WeilConjectures.CurveTrace.comparison_maps_comp
    (WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison Y F).hom
    (WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison X ((FiniteFields.Etale.smallEtalePullback f).obj F)).hom
    (WeilConjectures.CurveTrace.Godement.Normalized.nativeDerivedComparison X H).hom
    ((WeilConjectures.CurveTrace.Godement.derivedSectionsPullback f).app (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus F)) ≫
      (WeilConjectures.CurveTrace.Godement.nativePullbackComparison f F).hom)
    (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      ((DerivedCategory.Plus.Q.{1, 2, 2} (C := FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap X a)))
    ((DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map (WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution f F))
    ((DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map
      (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.map
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
          (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X a))))
    (by simpa only [Category.assoc] using hp) hc
  simpa only [WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnDerived, WeilConjectures.CurveTrace.Godement.pullbackCoefficientOnResolution,
    Functor.map_comp, Category.assoc] using h

end WeilConjectures.CurveTrace.Godement

end


