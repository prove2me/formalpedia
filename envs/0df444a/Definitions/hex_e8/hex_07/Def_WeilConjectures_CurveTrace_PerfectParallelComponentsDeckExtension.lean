-- Prove2me | Definitions.hex_e8.hex_07.Def_WeilConjectures_CurveTrace_PerfectParallelComponentsDeckExtension
-- name    : WeilConjectures_CurveTrace_PerfectParallelComponentsDeckExtension
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:33:26.909481+00:00
-- url     : https://prove2.me/theorems/e807f107-ab31-5036-8e49-e06e84497509
-- title:
--   For a sheaf killed by $n$ with a monoid action, multiplication by an element on the Godement complex of group-algebra modules corresponds to the induced map on derived global sections
-- statement:
--   Let $X$ be a scheme, $F$ an abelian sheaf on its small étale site with $n\cdot\mathrm{id}_F=0$, $G$ a monoid, $\rho\colon G\to\operatorname{End}(F)$ a morphism of monoids and $g\in G$. The complex `Godement.Normalized.groupComplex` is the complex of $(\mathbb Z/n)[G]$-modules of global sections of the normalized Godement resolution of $F$, extended to degrees in $\mathbb Z$; `forgetGroupIso` is the isomorphism between its underlying complex of abelian groups and the complex of global sections of that resolution, and `groupDerivedIso` is the resulting isomorphism, in the derived category of abelian groups, between $R\Gamma(X,F)$ and the class of the underlying complex.
--
--   - `ParallelComponents.normalizedDeck_forget_square`: multiplication by $g$ on the underlying complex of the group complex, followed by `forgetGroupIso`, equals `forgetGroupIso` followed by the map on global sections of Godement resolutions induced by $\rho(g)$.
--   - `ParallelComponents.normalizedDeck_native_square`: the map $R\Gamma(X,\rho(g))$ followed by `groupDerivedIso` equals `groupDerivedIso` followed by the class of multiplication by $g$.
--
--   **Formalization Note.** $X$ is in universe $0$ and $G$ in `Type`; $G$ is only a monoid. The second statement uses the local derived-category instances of the project for abelian groups and for abelian sheaves. The file contains these two theorems only.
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
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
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
import Mathlib.Algebra.Homology.Homotopy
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.Basic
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
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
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
import Mathlib.RepresentationTheory.Rep.Iso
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_57.hex_99.Def_WeilConjectures_CurveTrace_LiftActionComplex
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_24.hex_a2.Def_WeilConjectures_CurveTrace_PerfectDerivedStrictSquare
import Definitions.hex_4c.hex_58.Def_WeilConjectures_CurveTrace_PerfectGodementGroupPullbackForget
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_88.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGroupScalarActionFactors
import Definitions.hex_32.hex_a9.Def_WeilConjectures_CurveTrace_PerfectLiftComplexGroupAction
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_d0.hex_15.Def_WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Theorems.hex_e0.hex_26.Thm_WeilConjectures_CurveTrace_mapExtendIso_transformation
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.ParallelComponents

variable (X : Scheme.{0}) (F : FiniteFields.Etale.SmallEtaleAbelianSheaf X) (n : ℕ) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F) (g : G)


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.normalizedDeck_forget_square :
    WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) G
        (WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X F n hF ρ) g ≫
      (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X F n hF ρ).hom =
    (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X F n hF ρ).hom ≫
      (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X (ρ g))).hom := by
  let V := forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) Ab.{1}
  let K := WeilConjectures.CurveTrace.Godement.Normalized.groupComplexNat X F n hF ρ
  let e := WeilConjectures.CurveTrace.Godement.groupNatForgetIso X F n hF ρ
  let d := WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) G
    (WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X F n hF ρ) g
  let b := (WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).map (ρ g)
  have h₀ := WeilConjectures.CurveTrace.mapExtendIso_transformation
    (WeilConjectures.CurveTrace.GroupScalarChange.underlyingGroupAction (ZMod n) G g) K
  have h₁ := congrArg (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}).map
    (WeilConjectures.CurveTrace.TorsionActions.forgetLiftComplexIso_groupAction n
      ((WeilConjectures.CurveTrace.Godement.Normalized.natSectionsFunctor X).obj F)
      (WeilConjectures.CurveTrace.Godement.Normalized.natTermKilled X F n hF)
      (WeilConjectures.CurveTrace.Godement.Normalized.natAction X F ρ) g)
  simp only [Functor.map_comp] at h₁
  have h₂ := WeilConjectures.CurveTrace.mapExtendIso_naturality WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor
    ((WeilConjectures.CurveTrace.Godement.Normalized.complexFunctor X).map (ρ g))
  have h := WeilConjectures.CurveTrace.comparison_inverse_tail
    ((WeilConjectures.CurveTrace.mapExtendIso V K).hom ≫ (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}).map e.hom)
    ((WeilConjectures.CurveTrace.mapExtendIso V K).hom ≫ (ComplexShape.embeddingUpNat.extendFunctor Ab.{1}).map e.hom)
    d (extendMap b ComplexShape.embeddingUpNat)
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (WeilConjectures.CurveTrace.Godement.Normalized.complex X F))
    (WeilConjectures.CurveTrace.mapExtendIso WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (WeilConjectures.CurveTrace.Godement.Normalized.complex X F))
    (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
      (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap X (ρ g))).hom
    (by
      rw [← Category.assoc]
      erw [h₀]
      simp only [Category.assoc]
      erw [h₁]
      rfl) h₂
  simpa only [WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc] using h

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale


theorem _root_.WeilConjectures.CurveTrace.ParallelComponents.normalizedDeck_native_square :
    DerivedCategory.Plus.ι.map (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (WeilConjectures.CurveTrace.Godement.Normalized.singleCoefficientMap X (ρ g)))) ≫
      (WeilConjectures.CurveTrace.Godement.Normalized.groupDerivedIso X F n hF ρ).hom =
    (WeilConjectures.CurveTrace.Godement.Normalized.groupDerivedIso X F n hF ρ).hom ≫ DerivedCategory.Q.map
      (WeilConjectures.CurveTrace.GroupScalarChange.complexGroupAction (ZMod n) G
        (WeilConjectures.CurveTrace.Godement.Normalized.groupComplex X F n hF ρ) g) := by
  have h := WeilConjectures.CurveTrace.comparison_inverse_tail
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X F).hom
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso X F).hom
    _ _ (DerivedCategory.Q.mapIso (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X F n hF ρ))
    (DerivedCategory.Q.mapIso (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso X F n hF ρ)) _
    (WeilConjectures.CurveTrace.Godement.Normalized.derivedGlobalSectionsIso_coefficient X (ρ g))
    (by
      simpa only [Functor.map_comp, Functor.mapIso_hom] using congrArg DerivedCategory.Q.map
        (WeilConjectures.CurveTrace.ParallelComponents.normalizedDeck_forget_square X F n hF ρ g))
  simpa only [WeilConjectures.CurveTrace.Godement.Normalized.groupDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] using h

end WeilConjectures.CurveTrace.ParallelComponents

end


