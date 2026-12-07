-- Prove2me | Definitions.hex_b1.hex_79.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointNormalized
-- name    : WeilConjectures_CurveTrace_PerfectClosedFinitePointNormalized
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:23.126961+00:00
-- url     : https://prove2.me/theorems/b1795854-8dd0-53e3-9211-0ecd83c07448
-- title:
--   Sections of the Godement resolution of a pushforward from a closed subscheme finite over a separably closed field receive a quasi-isomorphism from the global sections in degree $0$
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $K$ a separably closed field, $g\colon Z\to\operatorname{Spec}K$ a finite morphism and $F$ an abelian sheaf on the small étale site of $Z$. Write $G^\bullet(i_*F)$ for the normalized Godement resolution of $i_*F$ and $\Gamma$ for global sections.
--
--   - `closedFinitePoint_single_acyclic`: every term of the complex $(i_*F)[0]$ is Ext-acyclic for the constant sheaf $\mathbb Z$ on $X$.
--   - `closedFinitePoint_normalized_augmentation_quasiIso`: $\Gamma$ applied to the augmentation $(i_*F)[0]\to G^\bullet(i_*F)$ is a quasi-isomorphism.
--   - `closedFinitePointNormalizedMap`: the morphism of complexes of abelian groups $\Gamma(Z,F)[0]\to\Gamma(X,G^\bullet(i_*F))$ obtained from $\Gamma(Z,F)\cong\Gamma(X,i_*F)$ and the augmentation.
--   - `closedFinitePointNormalizedMap_quasiIso`: this morphism is a quasi-isomorphism.
--
--   **Formalization Note.** Schemes and $K$ are in universe $0$; complexes are indexed by $\mathbb Z$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsClosedImmersion i]` is not a hypothesis of `closedFinitePointNormalizedMap`.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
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
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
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
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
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
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_24.hex_61.Def_WeilConjectures_CurveTrace_PerfectClosedFinitePointDerived
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_8b.hex_13.Def_WeilConjectures_CurveTrace_PerfectPointGlobalSections
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
  {K : Type} [Field K] [IsSepClosed K] (g : Z ⟶ Spec (.of K)) [IsFinite g]
  (F : FiniteFields.Etale.SmallEtaleAbelianSheaf Z)

include g in
theorem _root_.WeilConjectures.CurveTrace.closedFinitePoint_single_acyclic (q : ℤ) :
    CategoryTheory.Abelian.IsExtAcyclic (WeilConjectures.CurveTrace.Godement.integralSheaf X)
      ((WeilConjectures.CurveTrace.DerivedResolution.singlePlus ((FiniteFields.Etale.smallEtalePushforward i).obj F)).obj.X q) := by
  by_cases h : q = 0
  · subst q
    exact (WeilConjectures.CurveTrace.closedFinitePoint_extAcyclic i g F).of_iso
      (singleObjXSelf (ComplexShape.up ℤ) 0 ((FiniteFields.Etale.smallEtalePushforward i).obj F)).symm
  · exact CategoryTheory.Abelian.IsExtAcyclic.of_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 ((FiniteFields.Etale.smallEtalePushforward i).obj F) q h)

include g in
theorem _root_.WeilConjectures.CurveTrace.closedFinitePoint_normalized_augmentation_quasiIso :
    QuasiIso (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus X ((FiniteFields.Etale.smallEtalePushforward i).obj F)).hom) :=
  CategoryTheory.Abelian.quasiIso_map_preadditiveCoyoneda (WeilConjectures.CurveTrace.Godement.integralSheaf X)
    (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus X ((FiniteFields.Etale.smallEtalePushforward i).obj F)).hom 0
    (WeilConjectures.CurveTrace.closedFinitePoint_single_acyclic i g F)
    (WeilConjectures.CurveTrace.Godement.Normalized.extended_acyclic X ((FiniteFields.Etale.smallEtalePushforward i).obj F))


def _root_.WeilConjectures.CurveTrace.closedFinitePointNormalizedMap :
    (CochainComplex.singleFunctor Ab.{1} 0).obj
      ((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := Z)).obj F) ⟶
    WeilConjectures.CurveTrace.Godement.Normalized.sections X ((FiniteFields.Etale.smallEtalePushforward i).obj F) :=
  (CochainComplex.singleFunctor Ab.{1} 0).map (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i F).hom ≫
    ((singleMapHomologicalComplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X))
      (ComplexShape.up ℤ) 0).app ((FiniteFields.Etale.smallEtalePushforward i).obj F)).inv ≫
      (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus X ((FiniteFields.Etale.smallEtalePushforward i).obj F)).hom)

include g in
theorem _root_.WeilConjectures.CurveTrace.closedFinitePointNormalizedMap_quasiIso :
    QuasiIso (WeilConjectures.CurveTrace.closedFinitePointNormalizedMap i F) := by
  let a := (CochainComplex.singleFunctor Ab.{1} 0).map (WeilConjectures.CurveTrace.pushforwardGlobalSectionsIso i F).hom
  let b := ((singleMapHomologicalComplex (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X))
    (ComplexShape.up ℤ) 0).app ((FiniteFields.Etale.smallEtalePushforward i).obj F)).inv
  let c := (((WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.augmentationPlus X ((FiniteFields.Etale.smallEtalePushforward i).obj F)).hom)
  have : QuasiIso a := quasiIso_of_isIso a
  have : QuasiIso b := quasiIso_of_isIso b
  have : QuasiIso c := WeilConjectures.CurveTrace.closedFinitePoint_normalized_augmentation_quasiIso i g F
  have : QuasiIso (b ≫ c) := quasiIso_comp b c
  exact quasiIso_comp a (b ≫ c)

end WeilConjectures.CurveTrace

end


