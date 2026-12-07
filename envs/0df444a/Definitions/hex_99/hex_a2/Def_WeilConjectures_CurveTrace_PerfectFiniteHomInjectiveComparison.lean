-- Prove2me | Definitions.hex_99.hex_a2.Def_WeilConjectures_CurveTrace_PerfectFiniteHomInjectiveComparison
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomInjectiveComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:06:44.236696+00:00
-- url     : https://prove2.me/theorems/99a2d684-bdaf-5ece-b252-d689551b1438
-- title:
--   Comparison of the Godement-type resolution of a sheaf of equivariant homomorphisms with an injective resolution
-- statement:
--   Let $X$ be a scheme, $G$ a finite monoid and $A$ an abelian sheaf on the small étale site of $X$ with an action of $G$ (an object of `Action (SmallEtaleAbelianSheaf X) G`). Let $G$ act additively on a finite abelian group $M$ through $\sigma$, and write $\mathcal H=\mathcal Hom_G(M,A)$ for the sheaf of additive equivariant maps. Applying $\mathcal Hom_G(M,-)$ to the normalized Godement resolution of $A$ gives a complex $\mathcal H^\bullet$ with an augmentation $\mathcal H\to\mathcal H^\bullet$. Assume $n\cdot\mathrm{id}_A=0$, that the group algebra $(\mathbb Z/n)[G]$ is finite, and that for every point $x$ of $X$ the stalk of $A$ at the canonical geometric point over $x$ is an injective $(\mathbb Z/n)[G]$-module (hypothesis `hi`).
--
--   - `homAugmentationQuasiIso`: the augmentation $\mathcal H[0]\to\mathcal H^\bullet$ is a quasi-isomorphism.
--   - `injectiveComparison`, `injectiveComparisonPlus`: a chosen morphism of complexes from $\mathcal H^\bullet$ to the chosen injective resolution $I^\bullet$ of $\mathcal H$, compatible with the augmentations; the second is the same map between bounded-below complexes.
--   - `injectiveComparison_augmentation`: the augmentation of $\mathcal H^\bullet$ followed by the comparison is the augmentation of $I^\bullet$.
--   - `injectiveComparison_native_square`: in the derived category of abelian groups, the isomorphism $R\Gamma(X,\mathcal H)\cong\Gamma(X,\mathcal H^\bullet)$ (`globalHomDerivedIso`) followed by $\Gamma$ of the comparison equals the isomorphism $R\Gamma(X,\mathcal H)\cong\Gamma(X,I^\bullet)$ given by the injective resolution.
--
--   **Formalization Note.** Schemes, $G$, $M$ are in universe $0$. The comparison map is a choice (`resolutionToInjective`), unique only up to homotopy. A local instance records that the unit of the right derived functor of $\Gamma$ is invertible at $\mathcal H^\bullet$. The file also declares the local instance `homResolutionUnit`, not named above.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Mathlib.Algebra.Homology.DerivedCategory.Basic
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
import Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_75.hex_43.Thm_WeilConjectures_CurveTrace_DerivedResolution_viaResolutionPlusIso_compare_strict
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.DerivedResolution.injectiveComparisonUnit

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex Abelian

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {G M : Type} [Monoid G] [Finite G]
  [AddCommGroup M] [Finite M] (σ : G →* AddMonoid.End M)
  (A : Action (FiniteFields.Etale.SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point X x)) n A.V hA A.ρ))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

include hA hi in
theorem _root_.WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom := by
  have : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) := WeilConjectures.CurveTrace.FiniteHom.augmentation_quasiIso σ A n hA hi
  change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) 0 (0 : ℤ) rfl).inv ≫
    extendMap (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) ComplexShape.embeddingUpNat)
  infer_instance

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparison : WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A ⟶
    (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)).cochainComplex := by
  letI := WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso σ A n hA hi
  exact WeilConjectures.CurveTrace.resolutionToInjective (WeilConjectures.CurveTrace.FiniteHom.extendedResolution σ A) (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom
    (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A))

def _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparisonPlus : WeilConjectures.CurveTrace.FiniteHom.resolutionPlus σ A ⟶
    WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)) :=
  ObjectProperty.homMk (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_augmentation :
    WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A ≫ WeilConjectures.CurveTrace.FiniteHom.injectiveComparisonPlus σ A n hA hi =
      WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)) := by
  let := WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso σ A n hA hi
  apply ObjectProperty.hom_ext
  exact WeilConjectures.CurveTrace.resolutionToInjective_augmentation _ _ _

local instance _root_.WeilConjectures.CurveTrace.FiniteHom.homResolutionUnit :
    IsIso (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).obj (WeilConjectures.CurveTrace.FiniteHom.resolutionPlus σ A))) :=
  CategoryTheory.Abelian.isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (WeilConjectures.CurveTrace.Godement.integralSheaf X)
    (WeilConjectures.CurveTrace.FiniteHom.resolutionPlus σ A) 0 (WeilConjectures.CurveTrace.FiniteHom.extendedResolution_acyclic σ A)

attribute [local instance] WeilConjectures.CurveTrace.DerivedResolution.injectiveComparisonUnit

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_native_square :
    (WeilConjectures.CurveTrace.FiniteHom.globalHomDerivedIso σ A n hA hi).hom ≫ DerivedCategory.Q.map
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison σ A n hA hi)) =
      (WeilConjectures.CurveTrace.DerivedResolution.resolutionIso (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A))
        WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor).hom := by
  let := WeilConjectures.CurveTrace.FiniteHom.homAugmentationQuasiIso σ A n hA hi
  rw [WeilConjectures.CurveTrace.DerivedResolution.resolutionIso_factor]
  exact WeilConjectures.CurveTrace.DerivedResolution.viaResolutionPlusIso_compare_strict
    (WeilConjectures.CurveTrace.FiniteHom.resolutionPlus σ A) (WeilConjectures.CurveTrace.DerivedResolution.injectivePlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)))
    (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A)
    (WeilConjectures.CurveTrace.DerivedResolution.injectiveAugmentationPlus (WeilConjectures.CurveTrace.CompactSupportModel.resolution ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)))
    (WeilConjectures.CurveTrace.FiniteHom.injectiveComparisonPlus σ A n hA hi) (WeilConjectures.CurveTrace.FiniteHom.injectiveComparison_augmentation σ A n hA hi)
    WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor

end WeilConjectures.CurveTrace.FiniteHom

end


