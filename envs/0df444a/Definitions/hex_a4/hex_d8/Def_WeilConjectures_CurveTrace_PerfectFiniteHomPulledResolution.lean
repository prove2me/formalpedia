-- Prove2me | Definitions.hex_a4.hex_d8.Def_WeilConjectures_CurveTrace_PerfectFiniteHomPulledResolution
-- name    : WeilConjectures_CurveTrace_PerfectFiniteHomPulledResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:18:47.66362+00:00
-- url     : https://prove2.me/theorems/a4d831f8-e60d-5e92-b2d3-53c5a7c89b94
-- title:
--   The pullback along an isomorphism of the resolution of a sheaf of equivariant homomorphisms, a resolution when the stalks are injective, compared with the resolution of the pullback
-- statement:
--   Let $G$ be a finite monoid acting additively on a finite abelian group $M$ through $\sigma$. For an abelian sheaf $A$ with $G$-action on the small étale site of a scheme, applying the functor $\mathcal Hom_G(M,-)$ of additive equivariant maps to the normalized Godement resolution of $A$ gives the resolution complex of $\mathcal Hom_G(M,A)$. Let $f\colon X\to Y$ be an isomorphism of schemes and $A$ a sheaf with $G$-action on $Y$; write $\mathcal H=\mathcal Hom_G(M,A)$ and $\mathcal H^\bullet$ for its resolution complex.
--
--   - `FiniteHom.pulledResolutionNat`, `FiniteHom.pulledResolutionPlus`: the complex $f^*\mathcal H^\bullet$, indexed by $\mathbb N$ and as a bounded-below complex (abbreviations).
--   - `FiniteHom.pulledAugmentationNat`, `FiniteHom.pulledAugmentationPlus`: the augmentation $(f^*\mathcal H)[0]\to f^*\mathcal H^\bullet$ in the two versions.
--   - `FiniteHom.pulledComparisonPlus`: the comparison from $f^*\mathcal H^\bullet$ to the resolution complex of $\mathcal Hom_G(M,f^*A)$.
--   - `FiniteHom.pulledAugmentation_compare`: the augmentation followed by the comparison is the comparison isomorphism $f^*\mathcal H\cong\mathcal Hom_G(M,f^*A)$ followed by the augmentation of the target.
--   - `FiniteHom.pulledAugmentation_extended_square`: the pulled augmentation corresponds to $f^*$ of the augmentation of $\mathcal H^\bullet$ under the identification of $f^*$ of an extended complex with the extension of $f^*$ of the complex. This statement does not require $f$ to be an isomorphism.
--   - `FiniteHom.pulledAugmentation_quasiIso`: if $A$ is killed by $n$, $(\mathbb Z/n)[G]$ is finite and the stalks of $A$ at the canonical geometric points are injective $(\mathbb Z/n)[G]$-modules, the pulled augmentation is a quasi-isomorphism. This statement does not require $f$ to be an isomorphism.
--
--   **Formalization Note.** Schemes, $G$, $M$ are in universe $0$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsIso f]` is not a hypothesis of `pulledResolutionNat`, `pulledAugmentationNat`, `pulledResolutionPlus`, `pulledAugmentationPlus`, `pulledAugmentation_extended_square`, `pulledAugmentation_quasiIso`.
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
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_f3.hex_a6.Def_WeilConjectures_CurveTrace_ExtendedAugmentation
import Definitions.hex_20.hex_5a.Def_WeilConjectures_CurveTrace_PerfectFiniteHomComparison
import Definitions.hex_a8.hex_70.Def_WeilConjectures_CurveTrace_PerfectFiniteHomDerived
import Definitions.hex_c9.hex_44.Def_WeilConjectures_CurveTrace_PerfectFiniteHomEquations
import Definitions.hex_9d.hex_17.Def_WeilConjectures_CurveTrace_PerfectFiniteHomPullbackAugmentation
import Definitions.hex_74.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolution
import Definitions.hex_56.hex_19.Def_WeilConjectures_CurveTrace_PerfectFiniteHomResolutionPullback
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_52.hex_ec.Thm_WeilConjectures_CurveTrace_extendedAugmentation_square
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

abbrev _root_.WeilConjectures.CurveTrace.FiniteHom.pulledResolutionNat :=
  ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj (WeilConjectures.CurveTrace.FiniteHom.resolution σ A)

def _root_.WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationNat :
    (CochainComplex.single₀ (FiniteFields.Etale.SmallEtaleAbelianSheaf X)).obj
        ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)) ⟶ WeilConjectures.CurveTrace.FiniteHom.pulledResolutionNat f σ A :=
  WeilConjectures.CurveTrace.mappedAugmentationNat (FiniteFields.Etale.smallEtalePullback f) (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A)

abbrev _root_.WeilConjectures.CurveTrace.FiniteHom.pulledResolutionPlus : CochainComplex.Plus (FiniteFields.Etale.SmallEtaleAbelianSheaf X) :=
  ⟨(WeilConjectures.CurveTrace.FiniteHom.pulledResolutionNat f σ A).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩

def _root_.WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus : WeilConjectures.CurveTrace.DerivedResolution.singlePlus
    ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)) ⟶ WeilConjectures.CurveTrace.FiniteHom.pulledResolutionPlus f σ A :=
  ObjectProperty.homMk (WeilConjectures.CurveTrace.extendedAugmentation (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationNat f σ A))

def _root_.WeilConjectures.CurveTrace.FiniteHom.pulledComparisonPlus : WeilConjectures.CurveTrace.FiniteHom.pulledResolutionPlus f σ A ⟶
    WeilConjectures.CurveTrace.FiniteHom.resolutionPlus σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) :=
  ObjectProperty.homMk (extendMap (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A) ComplexShape.embeddingUpNat)

theorem _root_.WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_compare :
    WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A ≫ WeilConjectures.CurveTrace.FiniteHom.pulledComparisonPlus f σ A =
      ObjectProperty.homMk
        ((CochainComplex.singleFunctor (FiniteFields.Etale.SmallEtaleAbelianSheaf X) 0).map
          (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom) ≫
        WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A) := by
  apply ObjectProperty.hom_ext
  exact WeilConjectures.CurveTrace.extendedAugmentation_square (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationNat f σ A)
    (WeilConjectures.CurveTrace.FiniteHom.augmentation σ (((FiniteFields.Etale.smallEtalePullback f).mapAction G).obj A))
    (WeilConjectures.CurveTrace.FiniteHom.comparisonIso σ (FiniteFields.Etale.smallEtalePullback f) A).hom (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback f σ A)
    (WeilConjectures.CurveTrace.FiniteHom.resolutionPullback_augmentation f σ A)

omit [IsIso f] in
theorem _root_.WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_extended_square :
    (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom ≫ (WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback f) (WeilConjectures.CurveTrace.FiniteHom.resolution σ A)).inv =
      ((FiniteFields.Etale.smallEtalePullback f).mapCochainComplexSingleFunctor 0).inv.app ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.FiniteHom.augmentationPlus σ A).hom :=
  WeilConjectures.CurveTrace.extendedAugmentation_map_square (FiniteFields.Etale.smallEtalePullback f) (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A)

variable (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : Y, Injective (WeilConjectures.CurveTrace.TorsionActions.throughModule (WeilConjectures.Etale.sf (WeilConjectures.CurveTrace.Godement.point Y x)) n A.V hA A.ρ))

include hA hi in
omit [IsIso f] in
theorem _root_.WeilConjectures.CurveTrace.FiniteHom.pulledAugmentation_quasiIso : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationPlus f σ A).hom := by
  let : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A) := WeilConjectures.CurveTrace.FiniteHom.augmentation_quasiIso σ A n hA hi
  have : QuasiIso (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationNat f σ A) := by
    change QuasiIso ((singleMapHomologicalComplex (FiniteFields.Etale.smallEtalePullback f) (ComplexShape.up ℕ) 0).inv.app
      ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A) ≫
        ((FiniteFields.Etale.smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map (WeilConjectures.CurveTrace.FiniteHom.augmentation σ A))
    infer_instance
  change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat
      ((FiniteFields.Etale.smallEtalePullback f).obj ((WeilConjectures.CurveTrace.FiniteHom.functor σ).obj A)) 0 (0 : ℤ) rfl).inv ≫
    extendMap (WeilConjectures.CurveTrace.FiniteHom.pulledAugmentationNat f σ A) ComplexShape.embeddingUpNat)
  infer_instance

end WeilConjectures.CurveTrace.FiniteHom

end


