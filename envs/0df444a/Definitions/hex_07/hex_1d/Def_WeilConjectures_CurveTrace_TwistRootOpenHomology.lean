-- Prove2me | Definitions.hex_07.hex_1d.Def_WeilConjectures_CurveTrace_TwistRootOpenHomology
-- name    : WeilConjectures_CurveTrace_TwistRootOpenHomology
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T11:34:59.383058+00:00
-- url     : https://prove2.me/theorems/071dad94-e7f2-5b58-b2f1-5c77ec58eb9e
-- title:
--   Notation for the complexes of a nonempty open of a smooth proper integral curve over $\bar{\mathbb F}_q$ with coefficients $\mathbb Z/\ell^m$, $\ell\neq p$; $H^0$ of the boundary complex as sections
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with algebraic closure $\bar k$, $C$ an integral scheme, $d\colon C\to\operatorname{Spec}\bar k$ a proper morphism, smooth of relative dimension $1$, $j\colon Y\to C$ an open immersion with $Y$ nonempty, $\partial$ the closed subscheme of $C$ defined by `mixedBoundaryIdeal j`, with inclusion $i$, $\ell\ne p$ a prime, $\nu$ a natural number and $\Lambda=\mathbb Z/\ell^{\nu+1}$.
--
--   - `Twist.openProperModel`: the complex `constantCurvePerfectComplex` of $d$ with coefficient module $\Lambda$.
--   - `Twist.openBoundaryModel`: the complex `finitePointModuleModel` of the constant sheaf $\underline\Lambda_\partial$, with $\Gamma(\partial,\underline\Lambda_\partial)$ in degree $0$.
--   - `Twist.openBoundaryMap`: the morphism `constantCurveBoundaryMap` from `openProperModel` to `openBoundaryModel`.
--   - `Twist.openCoconeModel`: the complex `constantOpenCocone` for $i$, $d$ and $\Lambda$.
--   - `Twist.openTriangle`: the triangle of the mapping cocone of `openBoundaryMap`.
--   - `Twist.openBoundaryPoints`: the set of $\bar k$-points of $\partial$ (sections of $d\circ i$).
--   - `Twist.openBoundarySections`: the $\Lambda$-module $\Gamma(\partial,\underline\Lambda_\partial)$.
--   - `Twist.openBoundaryZeroEquiv`: the $\Lambda$-linear isomorphism between $H^0$ of `openBoundaryModel` and `openBoundarySections`.
--   - `Twist.openHomologyLevelNeZero`, `Twist.openHomologyBoundaryFinite`: two local instances, $\ell^{\nu+1}\ne0$ and $d\circ i$ is finite.
--
--   **Formalization Note.** Schemes are in universe $0$, $k$ in `Type`. The first seven declarations are abbreviations. The compiled declarations `openBoundaryModel`, `openBoundaryPoints`, `openBoundarySections` and `openBoundaryZeroEquiv` carry only the open immersion $j$ among the hypotheses above. In the compiled signatures, some hypotheses declared as variables in the file are absent: `[Finite k]` is not a hypothesis of `openBoundaryPoints`; `[CharP k p]` is not a hypothesis of `openBoundaryPoints`; `[IsIntegral C]` is not a hypothesis of `openBoundaryModel`, `openBoundaryPoints`, `openBoundarySections`, `openBoundaryZeroEquiv`; `[IsProper d]` is not a hypothesis of `openBoundaryPoints`; `[SmoothOfRelativeDimension 1 d]` is not a hypothesis of `openBoundaryPoints`; `[Nonempty Y]` is not a hypothesis of `openBoundaryModel`, `openBoundaryPoints`, `openBoundarySections`, `openBoundaryZeroEquiv`.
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
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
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
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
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
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_e8.hex_8e.Def_WeilConjectures_CurveTrace_PerfectConstantCurveActionModel
import Definitions.hex_e8.hex_70.Def_WeilConjectures_CurveTrace_PerfectConstantCurveBoundaryMap
import Definitions.hex_2c.hex_97.Def_WeilConjectures_CurveTrace_PerfectConstantOpenCocone
import Definitions.hex_4f.hex_85.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModel
import Definitions.hex_cc.hex_67.Def_WeilConjectures_CurveTrace_PerfectFinitePointConstantModules
import Definitions.hex_52.hex_91.Def_WeilConjectures_CurveTrace_PerfectFinitePointModules
import Definitions.hex_f3.hex_d6.Def_WeilConjectures_CurveTrace_PerfectProperCurveConstantModel
import Definitions.hex_1c.hex_39.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReduced
import Definitions.hex_8d.hex_de.Def_WeilConjectures_CurveTrace_TraceCurveFinishMixedBoundaryReducedFinite
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
set_option autoImplicit false

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex

open WeilConjectures.Etale WeilConjectures.CurveTrace

open WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 400000

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {C : Scheme.{0}} [IsIntegral C] (d : C ⟶ Spec (.of (AlgebraicClosure k)))
  [IsProper d] [SmoothOfRelativeDimension 1 d]
  {Y : Scheme.{0}} (j : Y ⟶ C) [IsOpenImmersion j] [Nonempty Y]
  (ℓ ν : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p)

local instance _root_.WeilConjectures.CurveTrace.Twist.openHomologyLevelNeZero : NeZero (ℓ ^ (ν + 1)) :=
  ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩

local instance _root_.WeilConjectures.CurveTrace.Twist.openHomologyBoundaryFinite : IsFinite ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) :=
  WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal_finite d j


abbrev _root_.WeilConjectures.CurveTrace.Twist.openProperModel := WeilConjectures.CurveTrace.constantCurvePerfectComplex d (ℓ ^ (ν + 1))
  (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)


abbrev _root_.WeilConjectures.CurveTrace.Twist.openBoundaryModel := WeilConjectures.CurveTrace.finitePointModuleModel
  (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))
  (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.constantModuleKilled (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) _)


abbrev _root_.WeilConjectures.CurveTrace.Twist.openBoundaryMap : WeilConjectures.CurveTrace.Twist.openProperModel p d ℓ ν hℓp ⟶ WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν :=
  WeilConjectures.CurveTrace.constantCurveBoundaryMap (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d (ℓ ^ (ν + 1))
    (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν)


abbrev _root_.WeilConjectures.CurveTrace.Twist.openCoconeModel := WeilConjectures.CurveTrace.constantOpenCocone (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι d (ℓ ^ (ν + 1))
  (WeilConjectures.CurveTrace.ProperCurveConstant.coefficient_invertible (k := k) p ℓ hℓp ν) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat


abbrev _root_.WeilConjectures.CurveTrace.Twist.openTriangle := CochainComplex.mappingCocone.triangle (WeilConjectures.CurveTrace.Twist.openBoundaryMap p d j ℓ ν hℓp)


abbrev _root_.WeilConjectures.CurveTrace.Twist.openBoundaryPoints :=
  WeilConjectures.Etale.FibPt ((WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subschemeι ≫ d) (𝟙 (Spec (.of (AlgebraicClosure k))))


abbrev _root_.WeilConjectures.CurveTrace.Twist.openBoundarySections := WeilConjectures.CurveTrace.finitePointSectionsModule
  (WeilConjectures.Etale.const (WeilConjectures.CurveTrace.Trace.MixedComponentAutomorphism.mixedBoundaryIdeal j).subscheme (AddCommGrpCat.of (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν)))
  (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.constantModuleKilled (ℓ ^ (ν + 1)) (WeilConjectures.CurveTrace.ProperCurveConstant.coefficientModule ℓ ν) _)


def _root_.WeilConjectures.CurveTrace.Twist.openBoundaryZeroEquiv :
    (WeilConjectures.CurveTrace.Twist.openBoundaryModel j ℓ ν).homology 0 ≃ₗ[ZMod (ℓ ^ (ν + 1))] WeilConjectures.CurveTrace.Twist.openBoundarySections j ℓ ν :=
  (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (WeilConjectures.CurveTrace.Twist.openBoundarySections j ℓ ν)).toLinearEquiv

end WeilConjectures.CurveTrace.Twist

end


