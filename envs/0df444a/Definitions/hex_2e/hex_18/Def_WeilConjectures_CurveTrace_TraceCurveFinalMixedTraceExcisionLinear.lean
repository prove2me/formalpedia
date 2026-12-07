-- Prove2me | Definitions.hex_2e.hex_18.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionLinear
-- name    : WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionLinear
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T09:09:50.460207+00:00
-- url     : https://prove2.me/theorems/2e18ec55-2fd3-57e6-81a9-f98a0f771854
-- title:
--   The second map of the excision sequence of Godement complexes of a constant sheaf along the reduced complement of an open commutes with the endomorphisms given by an automorphism preserving the open
-- statement:
--   Let $C$ and $U$ be schemes, $j\colon U\to C$ an open immersion, $a$, $b$ automorphisms of $U$ and $C$ with $b\circ j=j\circ a$, $n$ a natural number and $M$ a $\mathbb Z/n$-module, with constant sheaf $\underline M_C$. Let $\partial$ be the closed subscheme of $C$ defined by `mixedBoundaryIdeal j`, with inclusion $i$, $S$ the excision complex of $\underline M_C$ along $i$ with second morphism $g\colon\underline M_C\to S_3$, and $B\colon b^*S_3\to S_3$ the morphism `mixedBoundary_excisionThirdAction j a b h`. Let $A_n$ be the group algebra of the trivial group over $\mathbb Z/n$; `Godement.excisionGroupShortComplex` is the short complex of Godement complexes of $A_n$-modules of $S$, and `returnExcisionSequence j n M` its image under restriction of scalars to $\mathbb Z/n$.
--
--   - `Trace.FinalMixedTrace.returnForget_scalar_map`: for a morphism $f$ of complexes of $A_n$-modules, the morphism of complexes of abelian groups underlying the restriction of scalars of $f$ to $\mathbb Z/n$ is the morphism underlying $f$.
--   - `Trace.FinalMixedTrace.returnExcisionGroup_g_eq`: the second morphism of `excisionGroupShortComplex` is `Normalized.groupCoefficientMap` of $g$.
--   - `Trace.FinalMixedTrace.returnExcision_group_square`: on underlying complexes of abelian groups, the morphism induced by $g$ followed by `Godement.groupPullbackCoefficient` for $b$ and $B$ equals `groupPullbackCoefficient` for $b$ and the canonical isomorphism $b^*\underline M_C\cong\underline M_C$, followed by the morphism induced by $g$.
--   - `Trace.FinalMixedTrace.returnExcision_group_square'`: the same equality between morphisms of complexes of $A_n$-modules, with the second morphism of `excisionGroupShortComplex`.
--   - `Trace.FinalMixedTrace.returnExcision_middle_boundary_square`: the second morphism of `returnExcisionSequence` followed by `returnExcisionBoundaryAction j a b h n M` equals `returnExcisionMiddleAction j b n M` followed by that second morphism.
--   - `Trace.FinalMixedTrace.mixedExcisionLinearIso`: a local instance, the morphism of the automorphism $b$ is an isomorphism.
--
--   **Formalization Note.** Schemes are in universe $0$, $M$ in universe $1$; the trivial group is `PUnit`. No hypothesis is made on $C$, on $n$ or on $M$. In the compiled signatures, some hypotheses declared as variables in the file are absent: `(h : j ≫ b.hom = a.hom ≫ j)` is not a hypothesis of `returnExcisionGroup_g_eq`.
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
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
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
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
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
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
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
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Basic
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
import Mathlib.RingTheory.Finiteness.Projective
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
import Mathlib.SetTheory.Cardinal.Finite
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
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_57.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGodementGroupCoefficientSquare
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_da.hex_10.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientForget
import Definitions.hex_f4.hex_67.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupCoefficientMap
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_49.hex_a1.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionActions
import Definitions.hex_dd.hex_31.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionSquare
import Definitions.hex_88.hex_41.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryExcisionActionData
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedExcisionActionIso
attribute [local instance] WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedExcisionIso

noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

namespace WeilConjectures.CurveTrace.Trace.FinalMixedTrace

variable {U C : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j)
  (n : ℕ) (M : ModuleCat.{1} (ZMod n))

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedExcisionLinearIso : IsIso b.hom := b.isIso_hom


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnForget_scalar_map {P Q : CochainComplex (ModuleCat.{1} (WeilConjectures.CurveTrace.TrivialGroupScalars.A.{0} n)) ℤ}
    (f : P ⟶ Q) :
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((WeilConjectures.CurveTrace.TrivialGroupScalars.scalarFunctor.{0} n).mapHomologicalComplex (ComplexShape.up ℤ)).map f) =
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f := rfl


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionGroup_g_eq : (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)).g =
    WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C) (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M C)
      (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
      (1 : PUnit →* End _) (1 : PUnit →* End _)
      (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g
      (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp]) := rfl


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_group_square :
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C) (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) n (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g
        (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])) ≫
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) b.hom (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M))
        (fun _ => by
        change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])) =
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom
        (fun _ => by simp)) ≫
    ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap (X := C) (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) n (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g
        (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])) := by
  have hu := WeilConjectures.CurveTrace.Godement.Normalized.groupCoefficientMap_forget_square (X := C)
    (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g
    (fun _ => by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; rw [Category.comp_id, Category.id_comp])
  have hv := WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient_forget_square b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom
    (fun _ => by simp)
  have hw := WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient_forget_square (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) b.hom
    (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M))
    (fun _ => by
      change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])
  have hs : (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap C (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g)).hom ≫
      (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient b.hom (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃
        (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M))).hom =
      (WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
        (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom).hom ≫
      (WeilConjectures.CurveTrace.CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (WeilConjectures.CurveTrace.Godement.Normalized.plusCoefficientMap C (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).g)).hom :=
    congrArg (fun z => z.hom)
      (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.mixedExcision_middle_boundary_strict_square j a b h (AddCommGrpCat.of M))
  apply (cancel_mono (WeilConjectures.CurveTrace.Godement.Normalized.forgetGroupIso C (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
    (1 : PUnit →* End _)).hom).1
  exact (Category.assoc _ _ _).trans <| (_ ≫= hw).trans <| ((reassoc_of% hu) _).trans <|
    (_ ≫= hs).trans <| ((reassoc_of% hv) _).symm.trans <| (_ ≫= hu.symm).trans
      (Category.assoc _ _ _).symm


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_group_square' :
    (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M C)).g ≫
      (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) b.hom (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙
      FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n (WeilConjectures.Etale.const C (AddCommGrpCat.of M))
      (WeilConjectures.CurveTrace.constantModuleKilled n M C))
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M))
        (fun _ => by
        change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp])) =
    (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient b.hom (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C) (WeilConjectures.CurveTrace.constantModuleKilled n M C)
        (1 : PUnit →* End _) (1 : PUnit →* End _) (WeilConjectures.Etale.constIso b.hom (AddCommGrpCat.of M)).hom
        (fun _ => by simp)) ≫
      (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n
      (WeilConjectures.CurveTrace.constantModuleKilled n M C)).g := by
  rw [WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionGroup_g_eq]
  apply ((forget₂ (ModuleCat.{1} (MonoidAlgebra (ZMod n) PUnit.{1})) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  exact WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_group_square j a b h n M


theorem _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_middle_boundary_square :
    (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).g ≫ WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionBoundaryAction j a b h n M =
      WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction j b n M ≫ (WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence j n M).g := by
  simp only [WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionSequence, WeilConjectures.CurveTrace.Godement.excisionLambdaShortComplex, ShortComplex.map_g,
    WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionMiddleAction, WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionBoundaryAction]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcision_group_square' j a b h n M

end WeilConjectures.CurveTrace.Trace.FinalMixedTrace

end


