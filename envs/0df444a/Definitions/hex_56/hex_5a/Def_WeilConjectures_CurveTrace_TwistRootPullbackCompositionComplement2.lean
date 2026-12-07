-- Prove2me | Definitions.hex_56.hex_5a.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement2
-- name    : WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:11:10.13754+00:00
-- url     : https://prove2.me/theorems/565a12f1-edd0-58cf-b56d-f9dafde58833
-- title:
--   The pullback map on sections of Godement resolutions along a composite of two isomorphisms, compared with the composite of the pullback maps
-- statement:
--   Let $g\colon W\to X$ and $f\colon X\to Y$ be isomorphisms of schemes and $F$ an abelian sheaf on the small étale site of $Y$. For an isomorphism $u$ and a map $a\colon u^*F\to H$, `strictPullbackCoefficient u F a` is the map on global sections of normalized Godement resolutions (indexed by $\mathbb Z$) given by pullback along $u$ followed by the map induced by $a$.
--
--   - `Godement.strictPullbackCoefficient_f_id`: for $a=\mathrm{id}$, its component of degree $q$ is pullback of sections of the degree-$q$ Godement term followed by $\Gamma$ of the comparison of Godement terms.
--   - `Godement.strictPullbackCoefficient_comp_f`, `Godement.strictPullbackCoefficient_comp_hom`: the composite of the maps for $f$ and for $g$ (with identity coefficient maps) is pullback of sections along $g\,;f$ followed by $\Gamma$ of the twice-iterated comparison `pulledBaseChangeTwice f g F`; degreewise, and as morphisms of complexes.
--   - `Godement.pulledBaseChangeTwice_eq`: the twice-iterated comparison is the extension to $\mathbb Z$ of its $\mathbb N$-indexed version.
--   - `Godement.baseChange_augmentation_eq`, `Godement.augmentation_twicePlus`: the twice-iterated comparison and the comparison for the composite $g\,;f$ agree after precomposition with the augmentation of the pulled-back resolution, for $\mathbb N$-indexed complexes and for bounded-below complexes.
--   - `Godement.strictPullbackCoefficient_trans_hom`: the map for $g\,;f$ with coefficient map the canonical isomorphism $(g\,;f)^*F\cong g^*f^*F$ is pullback of sections along $g\,;f$ followed by $\Gamma$ of the extension of the comparison for the composite.
--
--   **Formalization Note.** Schemes are in universe $0$. The file does not itself conclude that the two maps of sections agree in the derived category; it provides the two expressions and the agreement on augmentations.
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
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
import Definitions.hex_69.hex_99.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_a1.hex_c1.Def_WeilConjectures_CurveTrace_PerfectGodementPulledResolution
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_cd.hex_95.Def_WeilConjectures_CurveTrace_TwistRootPullbackComposition
import Definitions.hex_ec.hex_1f.Def_WeilConjectures_CurveTrace_TwistRootPullbackCompositionComplement
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_90.hex_a2.Thm_WeilConjectures_CurveTrace_Godement_strictPullbackCoefficient_f
import Theorems.hex_99.hex_7e.Thm_WeilConjectures_CurveTrace_mapExtendIso_comp_hom
import Theorems.hex_e0.hex_26.Thm_WeilConjectures_CurveTrace_mapExtendIso_transformation
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]

section Strict

variable {S T : Scheme.{0}} (u : S ⟶ T) [IsIso u]

theorem _root_.WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f_id (F : FiniteFields.Etale.SmallEtaleAbelianSheaf T) (q : ℤ) :
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient u F (𝟙 _)).hom.f q =
      (WeilConjectures.CurveTrace.Godement.sectionsPullback u).app ((WeilConjectures.CurveTrace.Godement.Normalized.extended T F).X q) ≫
        (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := S)).map ((WeilConjectures.CurveTrace.Godement.pulledBaseChange u F).f q) := by
  have h1 : extendMap ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor S).map (𝟙 ((FiniteFields.Etale.smallEtalePullback u).obj F)))
      ComplexShape.embeddingUpNat = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, extendMap_id]
  rw [WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f, h1, HomologicalComplex.id_f]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end Strict

theorem _root_.WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_comp_f (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) (q : ℤ) :
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient f F (𝟙 _)).hom.f q ≫
      (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient g ((FiniteFields.Etale.smallEtalePullback f).obj F) (𝟙 _)).hom.f q =
    (WeilConjectures.CurveTrace.Godement.sectionsPullback (g ≫ f)).app ((WeilConjectures.CurveTrace.Godement.Normalized.extended Y F).X q) ≫
      (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).map ((WeilConjectures.CurveTrace.Godement.pulledBaseChangeTwice f g F).f q) := by
  rw [WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f_id, WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f_id]
  have hn := (WeilConjectures.CurveTrace.Godement.sectionsPullback g).naturality ((WeilConjectures.CurveTrace.Godement.pulledBaseChange f F).f q)
  have hc := WeilConjectures.CurveTrace.Godement.sectionsPullback_comp_app f g ((WeilConjectures.CurveTrace.Godement.Normalized.extended Y F).X q)
  simp only [Functor.comp_map] at hn
  rw [Category.assoc]
  erw [reassoc_of% hn]
  erw [reassoc_of% hc]
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f, CategoryTheory.Functor.map_comp]

theorem _root_.WeilConjectures.CurveTrace.Godement.pulledBaseChangeTwice_eq (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    WeilConjectures.CurveTrace.Godement.pulledBaseChangeTwice f g F = (WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback (g ≫ f)) (WeilConjectures.CurveTrace.Godement.Normalized.complex Y F)).hom ≫
      extendMap (WeilConjectures.CurveTrace.Godement.baseChangeTwiceNat f g F) ComplexShape.embeddingUpNat := by
  have hn := WeilConjectures.CurveTrace.mapExtendIso_naturality (FiniteFields.Etale.smallEtalePullback g) (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange f F)
  have hc := WeilConjectures.CurveTrace.mapExtendIso_comp_hom (FiniteFields.Etale.smallEtalePullback f) (FiniteFields.Etale.smallEtalePullback g) (WeilConjectures.CurveTrace.Godement.Normalized.complex Y F)
  have ht := WeilConjectures.CurveTrace.mapExtendIso_transformation (FiniteFields.Etale.smallEtalePullbackComp g f).hom (WeilConjectures.CurveTrace.Godement.Normalized.complex Y F)
  simp only [WeilConjectures.CurveTrace.Godement.pulledBaseChangeTwice, WeilConjectures.CurveTrace.Godement.pulledBaseChange, WeilConjectures.CurveTrace.Godement.baseChangeTwiceNat, CategoryTheory.Functor.map_comp,
    Category.assoc, extendMap_comp]
  erw [reassoc_of% hn]
  rw [← Category.assoc ((FiniteFields.Etale.smallEtalePullback g).mapHomologicalComplex (ComplexShape.up ℤ) |>.map _), ← hc]
  rw [← Category.assoc, ht, Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.Godement.baseChange_augmentation_eq (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationNat (g ≫ f) F ≫ WeilConjectures.CurveTrace.Godement.baseChangeTwiceNat f g F =
      WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationNat (g ≫ f) F ≫ WeilConjectures.CurveTrace.Godement.baseChangeCompNat f g F := by
  have hn : (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F) ≫
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app ((WeilConjectures.CurveTrace.Godement.Normalized.complex Y F).X 0) =
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F ≫
        (FiniteFields.Etale.smallEtalePullback g).map ((FiniteFields.Etale.smallEtalePullback f).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F)) :=
    (FiniteFields.Etale.smallEtalePullbackComp g f).hom.naturality _
  have hf : (FiniteFields.Etale.smallEtalePullback f).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F) ≫ (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange f F).f 0 =
      (WeilConjectures.CurveTrace.Godement.unit X).app ((FiniteFields.Etale.smallEtalePullback f).obj F) := WeilConjectures.CurveTrace.Godement.termBaseChange_zero_unit f F
  have hg : (FiniteFields.Etale.smallEtalePullback g).map ((WeilConjectures.CurveTrace.Godement.unit X).app ((FiniteFields.Etale.smallEtalePullback f).obj F)) ≫
      (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange g ((FiniteFields.Etale.smallEtalePullback f).obj F)).f 0 =
      (WeilConjectures.CurveTrace.Godement.unit W).app ((FiniteFields.Etale.smallEtalePullback g).obj ((FiniteFields.Etale.smallEtalePullback f).obj F)) :=
    WeilConjectures.CurveTrace.Godement.termBaseChange_zero_unit g ((FiniteFields.Etale.smallEtalePullback f).obj F)
  have hgf : (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F) ≫
      (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange (g ≫ f) F).f 0 = (WeilConjectures.CurveTrace.Godement.unit W).app ((FiniteFields.Etale.smallEtalePullback (g ≫ f)).obj F) :=
    WeilConjectures.CurveTrace.Godement.termBaseChange_zero_unit (g ≫ f) F
  have hu : (WeilConjectures.CurveTrace.Godement.unit W).app ((FiniteFields.Etale.smallEtalePullback (g ≫ f)).obj F) ≫
      ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor W).map ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)).f 0 =
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F ≫
        (WeilConjectures.CurveTrace.Godement.unit W).app ((FiniteFields.Etale.smallEtalePullback g).obj ((FiniteFields.Etale.smallEtalePullback f).obj F)) :=
    ((WeilConjectures.CurveTrace.Godement.unit W).naturality _).symm
  have key : (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F) ≫
      (FiniteFields.Etale.smallEtalePullbackComp g f).hom.app ((WeilConjectures.CurveTrace.Godement.Normalized.complex Y F).X 0) ≫
        (FiniteFields.Etale.smallEtalePullback g).map ((WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange f F).f 0) ≫
          (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange g ((FiniteFields.Etale.smallEtalePullback f).obj F)).f 0 =
      (FiniteFields.Etale.smallEtalePullback (g ≫ f)).map ((WeilConjectures.CurveTrace.Godement.unit Y).app F) ≫
        (WeilConjectures.CurveTrace.Godement.normalizedComplexBaseChange (g ≫ f) F).f 0 ≫
          ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor W).map ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)).f 0 := by
    rw [reassoc_of% hn, ← CategoryTheory.Functor.map_comp_assoc, hf, hg, reassoc_of% hgf, hu]
  apply from_single_hom_ext
  simp only [WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationNat, WeilConjectures.CurveTrace.Godement.baseChangeTwiceNat, WeilConjectures.CurveTrace.Godement.baseChangeCompNat, comp_f,
    singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f,
    WeilConjectures.CurveTrace.Godement.Normalized.augmentation_zero, NatTrans.mapHomologicalComplex_app_f, Category.assoc]
  rw [key]

theorem _root_.WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_comp_hom (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient f F (𝟙 _)).hom ≫
      (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient g ((FiniteFields.Etale.smallEtalePullback f).obj F) (𝟙 _)).hom =
    WeilConjectures.CurveTrace.Godement.sectionsPullbackComplex f g F ≫
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.pulledBaseChangeTwice f g F) := by
  ext q : 1
  rw [HomologicalComplex.comp_f, WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_comp_f]
  rfl

theorem _root_.WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_trans_hom (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient (g ≫ f) F ((FiniteFields.Etale.smallEtalePullbackComp g f).hom.app F)).hom =
    WeilConjectures.CurveTrace.Godement.sectionsPullbackComplex f g F ≫
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := W)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((WeilConjectures.CurveTrace.mapExtendIso (FiniteFields.Etale.smallEtalePullback (g ≫ f)) (WeilConjectures.CurveTrace.Godement.Normalized.complex Y F)).hom ≫
          extendMap (WeilConjectures.CurveTrace.Godement.baseChangeCompNat f g F) ComplexShape.embeddingUpNat) := by
  ext q : 1
  rw [WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f]
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.mapHomologicalComplex_app_f, extendMap_comp, CategoryTheory.Functor.map_comp,
    Category.assoc]

theorem _root_.WeilConjectures.CurveTrace.Godement.augmentation_twicePlus (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Y) :
    WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationPlus (g ≫ f) F ≫ WeilConjectures.CurveTrace.Godement.twicePlus f g F =
      WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationPlus (g ≫ f) F ≫ WeilConjectures.CurveTrace.Godement.compPlus f g F := by
  ext : 1
  change ((extendSingleIso ComplexShape.embeddingUpNat ((FiniteFields.Etale.smallEtalePullback (g ≫ f)).obj F) 0 (0 : ℤ)
      rfl).inv ≫ extendMap (WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationNat (g ≫ f) F) ComplexShape.embeddingUpNat) ≫
      extendMap (WeilConjectures.CurveTrace.Godement.baseChangeTwiceNat f g F) ComplexShape.embeddingUpNat =
    ((extendSingleIso ComplexShape.embeddingUpNat ((FiniteFields.Etale.smallEtalePullback (g ≫ f)).obj F) 0 (0 : ℤ)
      rfl).inv ≫ extendMap (WeilConjectures.CurveTrace.Godement.pulledNormalizedAugmentationNat (g ≫ f) F) ComplexShape.embeddingUpNat) ≫
      extendMap (WeilConjectures.CurveTrace.Godement.baseChangeCompNat f g F) ComplexShape.embeddingUpNat
  rw [Category.assoc, Category.assoc, ← extendMap_comp, ← extendMap_comp, WeilConjectures.CurveTrace.Godement.baseChange_augmentation_eq]

end WeilConjectures.CurveTrace.Godement

end


