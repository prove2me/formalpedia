-- Prove2me | Definitions.hex_8b.hex_83.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceBoundaryNative
-- name    : WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceBoundaryNative
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T10:33:12.070828+00:00
-- url     : https://prove2.me/theorems/8b83e8b8-3ff4-54e8-97bc-86eafc9f4e74
-- title:
--   Reduced complement of a nonempty open of a smooth proper integral curve over an algebraically closed field: endomorphism of sections of a constant sheaf transported from the excision term
-- statement:
--   Let $C$ and $U$ be schemes, $j\colon U\to C$ an open immersion, $a$, $b$ automorphisms of $U$ and $C$ with $b\circ j=j\circ a$, $n$ a natural number and $M$ a $\mathbb Z/n$-module, with constant sheaves $\underline M_C$ and $\underline M_\partial$, where $\partial$ is the closed subscheme of $C$ defined by `mixedBoundaryIdeal j`, with inclusion $i$. Let $S_3$ be the third term of the excision complex of $\underline M_C$ along $i$, $B\colon b^*S_3\to S_3$ the morphism `mixedBoundary_excisionThirdAction j a b h`, and $A_\partial$ the complex `finitePointModuleModel` of $\underline M_\partial$, with $\Gamma(\partial,\underline M_\partial)$ in degree $0$.
--
--   - `Trace.FinalMixedTrace.returnBoundaryGroupAction`: the endomorphism of the third term of `Godement.excisionGroupShortComplex` of $\underline M_C$ along $i$ given by `Godement.groupPullbackCoefficient` for $b$ and $B$.
--
--   Suppose moreover that $K$ is an algebraically closed field, $C$ is integral, $d\colon C\to\operatorname{Spec}K$ is proper and smooth of relative dimension $1$, $U$ is nonempty, $n\ne0$ and $M$ is finite and projective over $\mathbb Z/n$. Let $e$ be the homotopy equivalence `constantExcisionClosedEquiv` between $A_\partial$ and the third term of `excisionLambdaShortComplex`.
--
--   - `Trace.FinalMixedTrace.returnBoundaryTransfer`: the endomorphism of $A_\partial$ composed of the direct map of $e$, `returnExcisionBoundaryAction j a b h n M` and the inverse map of $e$.
--   - `Trace.FinalMixedTrace.returnBoundaryTransferNativeIso`: an isomorphism, in the derived category of abelian groups, between the derived global sections of the sheaf $S_3$ on $C$ and the class of the complex of abelian groups underlying $A_\partial$.
--   - `Trace.FinalMixedTrace.boundaryNativeFinite`, `Trace.FinalMixedTrace.boundaryNativeIsoB`: two local instances, the morphism $d\circ i$ is finite, and the morphism of the automorphism $b$ is an isomorphism.
--
--   **Formalization Note.** Schemes are in universe $0$, $K$ in `Type`, $M$ in universe $1$. The file states no compatibility between these objects. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[IsIntegral C]` is not a hypothesis of `returnBoundaryGroupAction`; `[Nonempty U]` is not a hypothesis of `returnBoundaryGroupAction`; `[NeZero n]` is not a hypothesis of `returnBoundaryGroupAction`; `[Module.Finite (ZMod n) M]` is not a hypothesis of `returnBoundaryGroupAction`; `[Module.Projective (ZMod n) M]` is not a hypothesis of `returnBoundaryGroupAction`; `(h : j ≫ b.hom = a.hom ≫ j)` is not a hypothesis of `returnBoundaryTransferNativeIso`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.NegOnePow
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
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Filtered.Small
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Idempotents.Basic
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
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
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
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Minimal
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
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Flat.Basic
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
import Mathlib.Tactic.NoncommRing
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
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_fe.hex_7e.Def_WeilConjectures_CurveTrace_PerfectGodementExcision
import Definitions.hex_57.hex_b2.Def_WeilConjectures_CurveTrace_PerfectGodementGroupCoefficientSquare
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_f4.hex_94.Def_WeilConjectures_CurveTrace_PerfectTrivialGroupScalars
import Definitions.hex_49.hex_a1.Def_WeilConjectures_CurveTrace_TraceCurveFinalMixedTraceExcisionActions
import Definitions.hex_88.hex_41.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryExcisionActionData
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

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

variable {K : Type} [Field K] [IsAlgClosed K] {U C : Scheme.{0}} [IsIntegral C]
  (d : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d] [IsProper d]
  (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U]
  (a : Aut U) (b : Aut C) (h : j ≫ b.hom = a.hom ≫ j)
  (n : ℕ) [NeZero n] (M : ModuleCat.{1} (ZMod n))
  [Module.Finite (ZMod n) M] [Module.Projective (ZMod n) M]

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryNativeFinite : IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j

local instance _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.boundaryNativeIsoB : IsIso b.hom := b.isIso_hom

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale


def _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransfer : End (WeilConjectures.CurveTrace.finitePointModuleModel
    (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n
    (WeilConjectures.CurveTrace.constantModuleKilled n M _)) :=
  (WeilConjectures.CurveTrace.constantExcisionClosedEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M).hom ≫
    WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnExcisionBoundaryAction j a b h n M ≫
      (WeilConjectures.CurveTrace.constantExcisionClosedEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M).inv


def _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryTransferNativeIso :
    let F := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃
    DerivedCategory.Plus.ι.obj (WeilConjectures.CurveTrace.CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.DerivedResolution.singlePlus F))) ≅
    DerivedCategory.Q.obj (((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (WeilConjectures.CurveTrace.finitePointModuleModel
        (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M _))) := by
  let V := (forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)
  let e := WeilConjectures.CurveTrace.constantExcisionClosedEquiv (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d n M
  have : QuasiIso (V.map e.hom) :=
    ((forget₂ (ModuleCat.{1} (ZMod n)) Ab.{1}).mapHomotopyEquiv e).quasiIso_hom
  exact WeilConjectures.CurveTrace.Godement.Normalized.groupDerivedIso C (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙ FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (1 : PUnit →* End (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) ≪≫
    (asIso (DerivedCategory.Q.map (V.map e.hom))).symm


def _root_.WeilConjectures.CurveTrace.Trace.FinalMixedTrace.returnBoundaryGroupAction : End (WeilConjectures.CurveTrace.Godement.excisionGroupShortComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) n (WeilConjectures.CurveTrace.constantModuleKilled n M C)).X₃ := (WeilConjectures.CurveTrace.Godement.groupPullbackCoefficient (H := (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃) b.hom (WeilConjectures.Etale.excisionComplex (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι (WeilConjectures.Etale.const C (AddCommGrpCat.of M))).X₃ n (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙ FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) (WeilConjectures.CurveTrace.constantModuleKilled n M C)) (WeilConjectures.CurveTrace.TorsionActions.mapKilled (FiniteFields.Etale.smallEtalePullback (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ⋙ FiniteFields.Etale.smallEtalePushforward (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι) n
      (WeilConjectures.Etale.const C (AddCommGrpCat.of M)) (WeilConjectures.CurveTrace.constantModuleKilled n M C))
        (1 : PUnit →* End _) (1 : PUnit →* End _)
        (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundary_excisionThirdAction j a b h (AddCommGrpCat.of M))
        (fun _ => by
          change _ ≫ 𝟙 _ = (FiniteFields.Etale.smallEtalePullback b.hom).map (𝟙 _) ≫ _
          rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]))

end WeilConjectures.CurveTrace.Trace.FinalMixedTrace

end


