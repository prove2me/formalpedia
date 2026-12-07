-- Prove2me | Definitions.hex_5a.hex_29.Def_WeilConjectures_CurveTrace_PerfectGodementNativeResolutionMap
-- name    : WeilConjectures_CurveTrace_PerfectGodementNativeResolutionMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:19:46.612795+00:00
-- url     : https://prove2.me/theorems/5a29ebd9-d833-5a03-b8e7-61a9650211fa
-- title:
--   The pullback map along an isomorphism on sections of Godement resolutions, in the homotopy category
-- statement:
--   Let $f\colon X\to Y$ be an isomorphism of schemes and $F$ an abelian sheaf on the small étale site of $Y$, with normalized Godement resolution $G^\bullet(F)$; $\Gamma$ is global sections.
--
--   - `Godement.nativePullbackOnResolution`: the morphism, in the bounded-below homotopy category of abelian groups, from $\Gamma(Y,G^\bullet(F))$ to $\Gamma(X,G^\bullet(f^*F))$, defined as the composite of pullback of sections applied to $G^\bullet(F)$, the identification of $\Gamma(X,f^*-)$ of the resolution with $\Gamma$ of the pulled-back resolution, and $\Gamma$ of the comparison $f^*G^\bullet(F)\to G^\bullet(f^*F)$.
--   - `Godement.nativePullbackOnResolution_map`: its image in the derived category is the composite of the images of these three maps.
--
--   **Formalization Note.** Schemes are in universe $0$. The definition is marked irreducible; the theorem is its unfolding after applying the localization functor. Universe levels of the categories are fixed explicitly in the statements.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_c2.hex_f8.Def_WeilConjectures_CurveTrace_DerivedNaturalTransformation
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_44.hex_62.Def_WeilConjectures_CurveTrace_PerfectGodementNativeComparison
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_a1.hex_c1.Def_WeilConjectures_CurveTrace_PerfectGodementPulledResolution
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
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

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y)

@[irreducible] def _root_.WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution :
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F)) ⟶
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.obj
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).obj
          (WeilConjectures.CurveTrace.Godement.Normalized.plus X ((FiniteFields.Etale.smallEtalePullback f).obj F))) :=
  (WeilConjectures.CurveTrace.DerivedResolution.mapHomotopyPlus (WeilConjectures.CurveTrace.Godement.sectionsPullback f)).app
      ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F)) ≫
    (WeilConjectures.CurveTrace.Godement.pulledSectionsHomotopyIso f F).hom ≫
      WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.map
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
          (WeilConjectures.CurveTrace.Godement.pulledNormalizedComparisonPlus f F))

theorem _root_.WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution_map :
    (DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map (WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution f F) =
      (DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map ((WeilConjectures.CurveTrace.DerivedResolution.mapHomotopyPlus (WeilConjectures.CurveTrace.Godement.sectionsPullback f)).app
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)).obj (WeilConjectures.CurveTrace.Godement.Normalized.plus Y F))) ≫
      (DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map (WeilConjectures.CurveTrace.Godement.pulledSectionsHomotopyIso f F).hom ≫
      (DerivedCategory.Plus.Qh.{1, 2, 2} (C := Ab.{1})).map (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomotopyCategoryPlus.map
        ((HomotopyCategory.Plus.quotient.{1, 2} (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).map
          (WeilConjectures.CurveTrace.Godement.pulledNormalizedComparisonPlus f F))) := by
  unfold WeilConjectures.CurveTrace.Godement.nativePullbackOnResolution
  simp only [Functor.map_comp]

end WeilConjectures.CurveTrace.Godement

end


