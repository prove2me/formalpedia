-- Prove2me | Definitions.hex_f8.hex_59.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackResolutionSections
-- name    : WeilConjectures_CurveTrace_TwistRootFinitePushPullbackResolutionSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:21:00.300658+00:00
-- url     : https://prove2.me/theorems/f859d858-be47-577e-af85-7e00b574e42d
-- title:
--   On sections, pullback of a resolution followed by its comparison to injective resolutions equals the comparison followed by pullback of injective sections
-- statement:
--   Let $u\colon X\to Y$ be an isomorphism of schemes, $A$ an abelian sheaf on the small étale site of $Y$, $H$ one on $X$, $\theta\colon u^*A\to H$, and $s\colon A[0]\to K$ a quasi-isomorphism to a bounded-below complex. Let $\varphi_K\colon K\to I^\bullet(A)$ be the chosen comparison to the chosen injective resolution, and $\psi\colon u^*K\to I^\bullet(H)$ the composite of $u^*\varphi_K$, the comparison $u^*I^\bullet(A)\to I^\bullet(u^*A)$ and the map $I^\bullet(u^*A)\to I^\bullet(H)$ induced by $\theta$.
--
--   The file proves one statement.
--
--   - `Godement.resolution_injective_homotopy_Q_sections`: as morphisms of complexes of abelian groups $\Gamma(Y,K)\to\Gamma(X,I^\bullet(H))$, pullback of sections of $K$ along $u$ followed by $\Gamma(\psi)$ equals $\Gamma(\varphi_K)$ followed by pullback of sections of the injective resolution (`injectiveSectionsPullback u A`) and by $\Gamma$ of the map induced by $\theta$.
--
--   **Formalization Note.** Schemes are in universe $0$. This lemma is a step extracted from the proof of a theorem of the bundle on finite pushforward and pullback; in the project's source it is an intermediate step of that proof.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_84.hex_20.Def_WeilConjectures_CurveTrace_PerfectInjectivePullbackAugmentation
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_cc.hex_26.Def_WeilConjectures_CurveTrace_ResolutionMapsHomotopy
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback
import Definitions.hex_c2.hex_b6.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullbackResolutionHomotopy
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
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


theorem _root_.WeilConjectures.CurveTrace.Godement.resolution_injective_homotopy_Q_sections {A : FiniteFields.Etale.SmallEtaleAbelianSheaf Y} {H : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
    (θ : (FiniteFields.Etale.smallEtalePullback u).obj A ⟶ H)
    (K : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf Y)) (s : WeilConjectures.CurveTrace.DerivedResolution.singlePlus A ⟶ K)
    [QuasiIso s.hom] :
    let P := (FiniteFields.Etale.smallEtalePullback u).mapHomologicalComplex (ComplexShape.up ℤ)
    let φK := WeilConjectures.CurveTrace.resolutionToInjective K.obj s.hom (WeilConjectures.CurveTrace.CompactSupportModel.resolution A)
    let ψ := P.map φK ≫ WeilConjectures.CurveTrace.Godement.injectivePullbackCoefficientMap u A ≫
      WeilConjectures.CurveTrace.injectiveCoefficientMap (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback u).obj A))
        (WeilConjectures.CurveTrace.CompactSupportModel.resolution H) θ
    (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback u) (ComplexShape.up ℤ)).app K.obj ≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (WeilConjectures.CurveTrace.Godement.pulledSectionsFunctor u))
      (ComplexShape.up ℤ)).app K.obj).inv ≫
    ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ =
    ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map φK ≫
      WeilConjectures.CurveTrace.Godement.injectiveSectionsPullback u A ≫
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.injectiveCoefficientMap (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((FiniteFields.Etale.smallEtalePullback u).obj A))
          (WeilConjectures.CurveTrace.CompactSupportModel.resolution H) θ) := by
  intro P φK ψ
  have hn : (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback u) (ComplexShape.up ℤ)).app K.obj ≫
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map (P.map φK) =
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map φK ≫
        (NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Godement.sectionsPullback u) (ComplexShape.up ℤ)).app
          (WeilConjectures.CurveTrace.CompactSupportModel.resolution A).cochainComplex := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    exact ((WeilConjectures.CurveTrace.Godement.sectionsPullback u).naturality (φK.f n)).symm
  simp only [ψ, WeilConjectures.CurveTrace.Godement.injectiveSectionsPullback, CategoryTheory.Functor.map_comp]
  erw [WeilConjectures.CurveTrace.mapComplexComp_refl_inv, WeilConjectures.CurveTrace.mapComplexComp_refl_inv, Category.id_comp, Category.id_comp]
  rw [reassoc_of% hn, Category.assoc]

end WeilConjectures.CurveTrace.Godement

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb WeilConjectures.CurveTrace.ParallelComponents.Comparison.pushedResolutionUnit

end WeilConjectures.CurveTrace.ParallelComponents.Comparison

end


