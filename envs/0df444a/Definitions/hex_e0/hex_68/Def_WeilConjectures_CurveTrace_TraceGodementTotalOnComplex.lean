-- Prove2me | Definitions.hex_e0.hex_68.Def_WeilConjectures_CurveTrace_TraceGodementTotalOnComplex
-- name    : WeilConjectures_CurveTrace_TraceGodementTotalOnComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T08:08:39.185368+00:00
-- url     : https://prove2.me/theorems/e068c35c-ffd0-5b7e-9bd7-578f182b3aca
-- title:
--   Frobenius-type maps on derived categories and on complexes attached to isomorphisms $F\,;E\cong F$ and $S\,;G\cong E\,;S$ of exact functors
-- statement:
--   All functors are exact additive functors between abelian categories with derived categories; they induce functors on (bounded-below) derived categories and act degreewise on complexes. $F\,;E$ denotes $F$ followed by $E$.
--
--   For $F\colon\mathcal A\to\mathcal B$, $E\colon\mathcal B\to\mathcal B$ and $\delta\colon F\,;E\cong F$:
--
--   - `descGenDerivedIso`, `descGenPlusIso`: the induced isomorphisms $F\,;E\cong F$ on derived and bounded-below derived categories.
--   - `descGenPlus`: for a complex $P$ zero below degree $m$, the morphism of complexes $E(F(P))\to F(P)$ given degreewise by $\delta$.
--
--   For $F_q\colon\mathcal A\to\mathcal A'$, $E\colon\mathcal A'\to\mathcal A'$, $S\colon\mathcal A'\to\mathcal B$, $G\colon\mathcal B\to\mathcal B$, $\delta\colon F_q\,;E\cong F_q$ and $\beta\colon S\,;G\cong E\,;S$:
--
--   - `tgPullPlus`: the bounded-below complex $S(F_q(P))$ (an abbreviation).
--   - `tgResIso`: the isomorphism between the derived $S\circ F_q$ of the class of $P$ and the class of $S(F_q(P))$.
--   - `tgFrobBeta`: the morphism from $G$ of the derived $S\circ F_q$ of the class of $P$ to itself, built from $\beta$ and $\delta$ on derived categories.
--   - `tgPullBeta`, `tgPullBetaPlus`: the natural transformation $(F_q\,;S)\,;G\to F_q\,;S$ built from $\beta$ and $\delta$, and the morphism of complexes $G(S(F_q(P)))\to S(F_q(P))$ it induces.
--   - `tgHtpyIso`: the isomorphism expressing that $G$ commutes with the localization from the bounded-below homotopy category to the derived category. All declarations are in the namespace `Trace`.
--
--   **Formalization Note.** Exactness is preservation of finite limits and colimits. Variables for a finite field and a scheme are declared but not used. No compatibility between `tgFrobBeta` and `tgPullBetaPlus` is stated in this file. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Abelian A]` is not a hypothesis of `tgPullBeta`; `[Abelian B]` is not a hypothesis of `tgPullBeta`; `[PreservesFiniteLimits F]` is not a hypothesis of `descGenPlus`; `[PreservesFiniteColimits F]` is not a hypothesis of `descGenPlus`; `[PreservesFiniteLimits E]` is not a hypothesis of `descGenPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteColimits E]` is not a hypothesis of `descGenPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[Abelian A']` is not a hypothesis of `tgPullBeta`; `[PreservesFiniteLimits Fq]` is not a hypothesis of `tgPullPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteColimits Fq]` is not a hypothesis of `tgPullPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteLimits S]` is not a hypothesis of `tgPullPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteColimits S]` is not a hypothesis of `tgPullPlus`, `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteLimits G]` is not a hypothesis of `tgPullBeta`, `tgPullBetaPlus`; `[PreservesFiniteColimits G]` is not a hypothesis of `tgPullBeta`, `tgPullBetaPlus`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Kernels
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.ModuleCat.AB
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
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
import Mathlib.Algebra.Homology.LeftResolution.Basic
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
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
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Unique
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
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Localization.Equivalence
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
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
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
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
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
import Mathlib.RingTheory.Flat.CategoryTheory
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
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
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
import Definitions.hex_b3.hex_cf.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexCoefficientExact
import Definitions.hex_4d.hex_91.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactDerivedPlus
import Definitions.hex_5d.hex_29.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexExactPlusComplex
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors
import Definitions.hex_92.hex_ec.Def_WeilConjectures_CurveTrace_TraceGodementTotalOnComplexShriek
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves WeilConjectures.Etale.hasDerivedCategoryModuleCat

section FrobTotal

open CategoryTheory.Abelian

section DescGeneric

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) (E : B ⥤ B) [F.Additive] [E.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (δ : F ⋙ E ≅ F)

include δ


def _root_.WeilConjectures.CurveTrace.Trace.descGenDerivedIso : F.mapDerivedCategory ⋙ E.mapDerivedCategory ≅ F.mapDerivedCategory :=
  WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedCompIso F E ≪≫ WeilConjectures.CurveTrace.FrameClass.DerivedLocal.derivedNatIso δ


def _root_.WeilConjectures.CurveTrace.Trace.descGenPlusIso : WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor F ⋙ WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor E ≅ WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor F :=
  NatIso.ofComponents
    (fun K => DerivedCategory.Plus.ι.preimageIso ((WeilConjectures.CurveTrace.Trace.descGenDerivedIso F E δ).app K.obj))
    (by
      intro K L u
      apply DerivedCategory.Plus.ι.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.app_hom]
      exact (WeilConjectures.CurveTrace.Trace.descGenDerivedIso F E δ).hom.naturality u.hom)


def _root_.WeilConjectures.CurveTrace.Trace.descGenPlus (P : CochainComplex A ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    E.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj ⟨P, m, inferInstance⟩) ⟶
      F.mapCochainComplexPlus.obj ⟨P, m, inferInstance⟩ :=
  ObjectProperty.homMk ((NatTrans.mapHomologicalComplex δ.hom (ComplexShape.up ℤ)).app P)

end DescGeneric

section TotalGeneric

variable {A A' B : Type*} [Category* A] [Category* A'] [Category* B] [Abelian A] [Abelian A']
  [Abelian B] [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B]
  (Fq : A ⥤ A') (E : A' ⥤ A') (S : A' ⥤ B) (G : B ⥤ B)
  [Fq.Additive] [E.Additive] [S.Additive] [G.Additive]
  [PreservesFiniteLimits Fq] [PreservesFiniteColimits Fq]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (δ : Fq ⋙ E ≅ Fq) (β : S ⋙ G ≅ E ⋙ S)

include δ β


abbrev _root_.WeilConjectures.CurveTrace.Trace.tgPullPlus (P : CochainComplex A ℤ) (m : ℤ) [P.IsStrictlyGE m] : CochainComplex.Plus B :=
  S.mapCochainComplexPlus.obj (Fq.mapCochainComplexPlus.obj ⟨P, m, inferInstance⟩)


def _root_.WeilConjectures.CurveTrace.Trace.tgResIso (P : CochainComplex A ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor S).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor Fq).obj (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) ≅
      DerivedCategory.Plus.Q.obj (WeilConjectures.CurveTrace.Trace.tgPullPlus Fq S P m) :=
  (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor S).mapIso (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso Fq ⟨P, m, inferInstance⟩) ≪≫
    WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusOnComplexIso S (Fq.mapCochainComplexPlus.obj ⟨P, m, inferInstance⟩)


def _root_.WeilConjectures.CurveTrace.Trace.tgFrobBeta (P : CochainComplex A ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor G).obj ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor S).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor Fq).obj (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))) ⟶
      (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor S).obj
        ((WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor Fq).obj (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩)) :=
  (WeilConjectures.CurveTrace.Trace.shriekGenPlusIso S G E β).hom.app _ ≫
    (WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor S).map ((WeilConjectures.CurveTrace.Trace.descGenPlusIso Fq E δ).hom.app
      (DerivedCategory.Plus.Q.obj ⟨P, m, inferInstance⟩))


def _root_.WeilConjectures.CurveTrace.Trace.tgPullBeta : (Fq ⋙ S) ⋙ G ⟶ Fq ⋙ S :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft Fq β.hom ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight δ.hom S


def _root_.WeilConjectures.CurveTrace.Trace.tgPullBetaPlus (P : CochainComplex A ℤ) (m : ℤ) [P.IsStrictlyGE m] :
    G.mapCochainComplexPlus.obj (WeilConjectures.CurveTrace.Trace.tgPullPlus Fq S P m) ⟶ WeilConjectures.CurveTrace.Trace.tgPullPlus Fq S P m :=
  ObjectProperty.homMk
    ((NatTrans.mapHomologicalComplex (WeilConjectures.CurveTrace.Trace.tgPullBeta Fq E S G δ β) (ComplexShape.up ℤ)).app P)


def _root_.WeilConjectures.CurveTrace.Trace.tgHtpyIso :
    G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ WeilConjectures.CurveTrace.CoefficientComplex.exactDerivedPlusFunctor G :=
  NatIso.ofComponents
    (fun K => DerivedCategory.Plus.ι.preimageIso (G.mapDerivedCategoryFactorsh.app K.obj).symm)
    (by
      intro K L u
      apply DerivedCategory.Plus.ι.map_injective
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage,
        Iso.symm_hom, Iso.app_inv]
      exact G.mapDerivedCategoryFactorsh.inv.naturality u.hom)

end TotalGeneric

end FrobTotal

end WeilConjectures.CurveTrace.Trace

end


