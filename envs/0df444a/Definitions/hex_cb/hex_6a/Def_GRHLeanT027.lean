-- Prove2me | Definitions.hex_cb.hex_6a.Def_GRHLeanT027
-- name    : GRHLeanT027
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T18:12:22.206232+00:00
-- url     : https://prove2.me/theorems/cb6afa40-648e-4bdc-8ed8-038d9c74f3a8
-- title:
--   Definitions bundle GRHLeanT027 of the (⋆) carve
-- statement:
--   A definitions bundle of the split of the formal proof of `GRHLean.exists_forall_star_inequality`, carved for this platform from the Lean development *GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality)* by Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf) ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean). The declarations and their proofs are that development's. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 72 declarations of that development: 16 definitions, 1 instance, 53 theorems and 2 other declarations. The definitions and types are `GRHLean.Parameters.c₀InE`, `GRHLean.Parameters.relDifferentGen`, `GRHLean.Shape.Form.GT`, `GRHLean.Shape.Form.besselH`, `GRHLean.Shape.Form.besselS`, `GRHLean.Shape.Form.unipotentBelow`, `GRHLean.Shape.Form.unitriGroup`, `GRHLean.floorOf`, `GRHLean.floorUnipotent`, `GRHLean.floorWeyl`, `GRHLean.frameImage`, `GRHLean.oppositeIndex`, `GRHLean.orbitPoint`, `GRHLean.simpleRootSum`, `GRHLean.weylElem`, `GRHLean.weylOn`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Lib.Adelic.Adeles.RationalPoints`, `Lib.Adelic.Hecke.HeckeBasic`, `Lib.Adelic.Poincare.BesselSubgroup`, `Lib.DiscreteSeries.Bruhat.EichlerMaps`, `Lib.DiscreteSeries.Bruhat.FloorGroups`, `Lib.General.Algebra.AdicRingHomExt`, `Lib.General.LinearAlgebra.ExtendColumns`, `Lib.General.NumberTheory.QuadFieldSplitting`, `New.Data.Different`.
--
--   **Imports.** It imports the bundles `GRHLeanT011`, `GRHLeanT012`, `GRHLeanT013`, `GRHLeanT014` and `GRHLeanT016` of this split.
--
--   **Imported by** (directly, in this split): the bundles `GRHLeanT040`, `GRHLeanT041`, `GRHLeanT042`, `GRHLeanT043` and `GRHLeanT044`; the statements `GRHLean.Filling.big_cell_unique` and `GRHLean.Filling.frameImage_mul`.
-- source:
--   Anthropic, the compact edition of the Lean proof of GRH for Dirichlet L-functions; the proof is Levent Alpöge's, with Claude (https://alpo.ge/remark.pdf), GRH for Dirichlet L-functions: the star inequality (GRHLean.exists_forall_star_inequality), https://github.com/lsernau/grh-lean (commit 72fead1); ported: the compact edition (folder grh-compact/src at this commit), ported to Lean 4.33.1 and Mathlib 0df444a3 with every declaration moved under the namespace GRHLean; Apache-2.0; definitions carved from that development

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_88.hex_c0.Def_GRHLeanT011
import Definitions.hex_25.hex_7a.Def_GRHLeanT012
import Definitions.hex_8d.hex_19.Def_GRHLeanT013
import Definitions.hex_0c.hex_20.Def_GRHLeanT014
import Definitions.hex_70.hex_af.Def_GRHLeanT016

section
-- module Solutions.GRHLean.Lib.Adelic.Adeles.RationalPoints
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Adeles of a number field: base change, discreteness and compact quotient, modulus
(known result; see Lib.Adelic.Adeles.IdeleHilbert90).

This file: Number field is a discrete cocompact lattice of covolume one in its adeles. Relative
different and discriminant of CM fields with 5040th roots; trace, norm, real embedding. Rational
points embed injectively and discretely in the adelic unitary group. -/

open _root_.NumberField _root_.NumberField.InfinitePlace _root_.Algebra _root_.Classical _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.MeasureTheory _root_.MeasureTheory _root_.Metric _root_.NumberField.IsCMField
  _root_.NumberField.IsTotallyComplex _root_.NumberField.IsTotallyReal

variable {E : Type*} [Field E] [PlaceEmbedding E]

lemma Φ_eq_or (φ : E →+* ℂ) : Φ (.mk φ) = φ ∨ star (Φ (.mk φ)) = φ := mk_eq_iff.1 (mk_Φ _)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Hecke.HeckeBasic
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Abstract Hecke operators of a pair (G,K), level eigenspaces, weighted class sums (known
result; see Lib.Adelic.Hecke.ClassMean).

This file: Abstract Hecke operators of (G,K): coset sums, functoriality, composition as
convolution. -/


open _root_.Set _root_.Classical _root_.Function _root_.Function.HasFiniteSupport _root_.GRHLean.DoubleCoset _root_.DoubleCoset _root_.QuotientGroup _root_.GRHLean.Finset _root_.Finset _root_.Set.Finset
variable {A G W W'} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W} {G'} [Group G']

variable {K K' f} {J : Subgroup G'} {F} (a : G' →* G) (L : W →ₗ[A] W') (h :
  HasFiniteCosets K f) {π'} (hf : ∀ g (k : K), f (g * k) = f g) (hf' : ∀ g k, χ' k * f (k * g) =
  f g) (h1 : v ∈ levelSpace (A := A) π K)

attribute [local simp] indicator heckeFun_sum mem_doubleCoset

lemma levelSpace_anti : K ≤ K' → levelSpace π K' ≤ levelSpace π K := by aesop_cat

attribute [local simp ←] mul_assoc smul_finsum' smul_smul

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.LinearAlgebra.ExtendColumns
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Poincaré series along a Bessel subgroup, unfolding; unipotent strong approximation (known
result; see Lib.Adelic.Poincare.BesselSubgroup).

This file: Kronecker products, parabolic, unitriangular, Levi, parahoric subgroups; Bessel subgroups
and frame of the space. Independent columns extend to an invertible matrix; standard inclusion is
injective. -/

noncomputable section

open _root_.Fin _root_.GRHLean.Finset _root_.Finset _root_.LinearEquiv _root_.GRHLean.Matrix _root_.Matrix

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S} [Fintype S] {a b c : S → Type}
  (A : ∀ s, Matrix (a s) (b s) R) {R'} [CommRing R'] (φ : R →+* R') {μ}

variable {n : Type*} [Fintype n] {α : Type*} [LinearOrder α] (lev : n → α) {r : n → n → Prop}

variable {lev : n → α} {𝔰 : Shape} {Z : Matrix n n R} (T : 𝔰.Form R) {T' : 𝔰.Form R'} [StarRing R']
  {k} (W : Type) [CommRing W] [IsLocalRing W] (τ : Fin k → ℕ) (ι : S ↪ n)

attribute [simp] Subgroup.copy

/-- The columns of γ at the frame indices, that is the image γf of the frame f = (e₁,…,e_ϱ,z). -/
abbrev frameImage (γ : Matrix 𝔰.BesselIndex _ R) := γ.submatrix id 𝔰.besselFrame

export _root_.GRHLean.Shape (besselFrame middleGram)

export _root_.GRHLean.Shape.Form (splitGram frameGram besselU besselU0)

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.Bruhat.FloorGroups
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.Filling.frameGram_inv _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.norm_det _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
(known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).

This file: Flag stabilisers, unipotent radicals, Levi factors and Weyl-torus elements of a unitary
group. -/

noncomputable section


open _root_.GRHLean.Matrix _root_.Matrix _root_.GRHLean.FI _root_.Sum _root_.Subgroup _root_.Ring _root_.Fintype
variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} (l : ℕ) {a : Fin 𝔰.ϱ}

/-- The floor of a basis index: a for e_{a+1} and e*_{a+1}, ϱ for z, and ϱ+1 for the basis
vectors of X₀. -/
def floorOf : 𝔰.BesselIndex → ℕ | inl a | eStar a => a | inr (inl (inl _)) => 𝔰.n | _ => 𝔰.ϱ

/-- The involution of the basis indices that exchanges e_a and e*_a and fixes the indices of the
middle block. -/
def oppositeIndex : 𝔰.BesselIndex → 𝔰.BesselIndex | inl a => eStar a | eStar a => inl a | i => i

attribute [simp] floorOf.eq_1 floorOf.eq_2 floorOf.eq_3 floorOf.eq_4 oppositeIndex.eq_1
  oppositeIndex.eq_2 oppositeIndex.eq_3

/-- For b ≤ ϱ and an isometry g, the vector g⁻¹f_{b+1}, where f = (e₁, …, e_ϱ, z) is the frame. -/
def orbitPoint b (g : T.G) := g⁻¹.1.1 *ᵥ Pi.single (𝔰.besselFrame b) 1

@[grind .] lemma floorOf_level_cases : ∀ i : 𝔰.BesselIndex, (floorOf i = level i ∨
  level i + floorOf i = 2 * 𝔰.ϱ) ∧ floorOf i < 𝔰.ϱ ∨
  level i = 𝔰.ϱ ∧ 𝔰.ϱ ≤ floorOf i ∧ floorOf i ≤ 𝔰.n := by simp [level]; lia

attribute [-simp] Fintype.sum_sum_type

lemma oppositeIndex_spec : ∀ i : 𝔰.BesselIndex, oppositeIndex (oppositeIndex i) = i ∧
  floorOf (oppositeIndex i) = floorOf i ∧ level (oppositeIndex i) + level i = 2 * 𝔰.ϱ :=
  by simp [level]; lia

omit [StarRing A] in
@[simp] lemma splitGram_eq_ite_oppositeIndex : ∀ i j, floorOf i < 𝔰.ϱ ∨ floorOf j < 𝔰.ϱ →
  T.splitGram i j = ite (oppositeIndex i = j) 1 0 := by simp [splitGram]

/-- The isometry e ↦ ce*, e* ↦ e/c̄, c = p(a), on the hyperbolic pair of each floor a < ϱ
satisfying P with p(a) a unit; it fixes the other basis vectors. -/
def weylOn (P : ℕ → Prop) (p : ℕ → A) :
  T.G := let M (p : ℕ → A) := of fun i j ↦ let s := P (floorOf j) ∧ floorOf j < 𝔰.ϱ ∧ IsUnit (p
      (floorOf j)); ite (i = ite s (oppositeIndex j) j) (ite s (ite (level j <
      𝔰.ϱ) (p (floorOf j)) (star (p (floorOf j)))⁻¹ʳ) 1) 0; by use ⟨M p,
    M (star p), ?_, ?_⟩ <;> ext <;> simp [M, mul_apply, apply_ite star,
    inverse_star] <;> grind [splitGram_eq_ite_oppositeIndex, oppositeIndex_spec, inverse_mul_cancel]

/-- The Weyl element w_p of length l: e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a on the first l
hyperbolic pairs, fixing the other basis vectors. -/
def weylElem (p : ℕ → Aˣ) : T.G := weylOn (· < l) (p ·)

/-- The Weyl element w_l(c): e_{l+1} ↦ ce*_{l+1}, e*_{l+1} ↦ e_{l+1}/c̄, fixing the other basis
vectors; it is 1 if l ≥ ϱ or c is not a unit. -/
def floorWeyl c := (weylOn (· = l) fun _ ↦ c : T.G)

attribute [local simp] weylOn weylElem floorWeyl level frameGram Matrix.mul_apply funext_iff

/-- The subgroup H_l of the unitary group fixing e_a and e*_a for a ≤ l; also z if l > ϱ, and
every basis vector if l > ϱ + 1. -/
def Shape.Form.GT := (agreeWithOneOn (fun _ j ↦ floorOf j < l) A).subgroupOf T.G

/-- The subgroup 𝒩_{<l} of the unitary group: block upper triangular with identity diagonal
blocks for e₁, …, e_l, V_l, e*_l, …, e*₁; for l ≥ ϱ it is 𝖴. -/
def Shape.Form.unipotentBelow :=
  (unitriangular (fun i ↦ ite (floorOf i < l) (level i) 𝔰.ϱ) A).subgroupOf T.G

/-- The group 𝒩_l = H_l ∩ 𝒩_{<l+1}, where H_l = U(V_l). -/
def floorUnipotent := T.GT l ⊓ T.unipotentBelow (l + 1)

/-- The subgroup Q_l of the unitary group: for l ≤ ϱ + 1, elements unitriangular on the first l
vectors of the frame (e₁, …, e_ϱ, z); otherwise 𝖴. -/
def Shape.Form.unitriGroup := (agreeWithOneOn (fun i j ↦ level j ≤ level i ∧
  (floorOf j ⊔ level j < l ∨ 𝔰.n < l)) A).subgroupOf T.G

export _root_.GRHLean.Shape.Form (GT unipotentBelow unitriGroup)

variable {l} {g s σ τ : T.G} {b : Fin 𝔰.n} {e v : 𝔰.BesselIndex → A} {P : ℕ → Prop} {p : ℕ → Aˣ}
  {j : ℕ}

lemma mem_floorGroup : g ∈ GT l ↔ ∀ i j, floorOf j < l → g.1 i j = (1 : Matrix ..) i j := .rfl

lemma floorGroup_apply (h : g ∈ GT l) i j (e : floorOf i < l ∧ floorOf i < 𝔰.ϱ ∨ floorOf j < l) :
  g.1 i j = (1 : Matrix ..)
  i j := e.elim (by simpa [mem_floorGroup.1 h, oppositeIndex_spec, ·,
  apply_ite] using congrFun₂ g.2 (oppositeIndex i) j) (h i j)

lemma mem_unipotentBelow : g ∈ unipotentBelow l ↔ ∀ i j, ite (floorOf j < l) (level j) 𝔰.ϱ ≤
  ite (floorOf i < l) (level i) 𝔰.ϱ → g.1 i j = (1 : Matrix ..) i j := .rfl

lemma mem_unitriGroup : g ∈ unitriGroup l ↔ ∀ i j, level j ≤ level i → floorOf j ⊔ level j < l ∨
  𝔰.n < l → g.1 i j = (1 : Matrix ..) i j := forall₂_congr (by simp)

lemma floorOf_besselFrame : floorOf (𝔰.besselFrame b) = b := b.lastCases (by simp) (by simp)

attribute [grind .] mem_floorGroup mem_unipotentBelow mem_unitriGroup floorOf_besselFrame
  level_besselFrame floorGroup_apply

attribute [local grind .] mem_besselU one_apply_ne mem_inf oppositeIndex_spec IsConcreteLE.le_iff
  floorUnipotent Antitone

@[simp] lemma mem_unitriGroup_of_mem_besselU : g ∈ besselU → g ∈ unitriGroup l := by grind

@[simp] lemma floorGroup_zero : T.GT 0 = ⊤ := by grind

/-- The top group Q_{ϱ+2} equals the Bessel unipotent group 𝖴. -/
@[simp] lemma unitriGroup_top_eq_besselU : unitriGroup (𝔰.ϱ + 2) = T.besselU := by ext; grind

@[simp] lemma mem_unitriGroup_of_mem_floorGroup : g ∈ GT l → g ∈ unitriGroup l := by grind

section

omit [StarRing A]

@[simp] lemma splitGram_col : ∀ i, floorOf i < 𝔰.ϱ → T.splitGram.col i =
  Pi.single (oppositeIndex i) 1 := by simp

@[simp] lemma splitGram_mulVec_pair : ∀ i, floorOf i < 𝔰.ϱ → (T.splitGram *ᵥ e) i =
  e (oppositeIndex i) ∧ (e ᵥ* T.splitGram) i = e (oppositeIndex i) :=
  by simp [splitGram, fromBlocks_mulVec, vecMul_fromBlocks]

lemma inclMatrix_val_mulVec u (i : 𝔰.BesselIndex) : (inclMatrix A Subtype.val *ᵥ u) i = if h : l ≤
  floorOf i then u ⟨i, h⟩ else 0 :=
  by split <;> simp [inclMatrix, mulVec_eq_sum, Subtype.coe_eq_iff, *]

end

@[simp] lemma floorWeyl_mem_floorGroup {c} : floorWeyl l c ∈ T.GT l := fun _ ↦ by simp; lia

lemma commute_weylOn {p} (h : ∀ a, P a → a < l) (hs : s ∈ GT l) : Commute (weylOn P p) s := by
  ext i; have := floorGroup_apply hs; simp [-Sum.forall] at *; rw [sum_eq_single
    (ite (P (floorOf i) ∧ floorOf i < 𝔰.ϱ ∧ IsUnit (p (floorOf i))) (oppositeIndex i) i)] <;> grind
    (splits := 20) only [oppositeIndex_spec]

@[simp] lemma weylElem_zero : (weylElem 0 p : T.G) = 1 := by aesop

@[simp] lemma weylElem_update c : (weylElem l (Function.update p l c) : T.G) =
  weylElem l p := by ext; simp; grind

lemma commute_weylElem : s ∈ GT l → Commute (weylElem l p) s := commute_weylOn (by lia)

@[simp] lemma weylElem_star : (weylElem l (star p) : T.G) = (weylElem l p)⁻¹ := by ext; rfl

lemma weylElem_mul_left_comm (h : s ∈ GT l) : weylElem l p * (s * g) = s * (weylElem l p * g) ∧
  (weylElem l p)⁻¹ * (s * g) =
  s * ((weylElem l p)⁻¹ * g) := by simp [← weylElem_star, (commute_weylElem h).left_comm, -weylElem]

/-- For s in Q_j and a < j (hyperbolic pairs indexed from 0), the row of s at e*_a equals that
of the identity matrix in every column other than those of the e*_b with b < a. -/
lemma unitriGroup_dual_row (hs : s ∈ unitriGroup j) (ha : a < j) k : (∀ b < a, k ≠ eStar b) →
    s.1 (eStar a) k = (1 : Matrix 𝔰.BesselIndex ..) (eStar a) k := by
  obtain _ := (mem_unitriGroup.1 (inv_mem hs) · (inl a)), congr($(U.form_mul_inv_eq s⁻¹) (inl a))
  simp_all [sum_sum_type]; grind [star_zero, star_one]

end

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.Adelic.Poincare.BesselSubgroup
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Known result: Poincaré series along a Bessel subgroup with unfolding, and unipotent strong
approximation. Here the series is built from a Bessel function cut off by a weight for the
arithmetic unipotent group. The sum of absolute values is uniformly bounded, and the pairing with a
form unfolds to an integral over the group. Source: A. Borel, Introduction to automorphic forms,
Proc. Sympos. Pure Math. 9 (1966) (Poincaré series); V. Platonov, A. Rapinchuk, Algebraic groups and
number theory (1994) §7.1; for the set-up, W. T. Gan, B. Gross, D. Prasad, Astérisque 346 (2012).

This file: Bessel subgroup S=UH of a unitary group: normality, factorisation, additive simple-root
character. -/
seal Finset.univ Finset.sum Finset.prod

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {h u : T.G}

/-- The subgroup 𝖧 of the unitary group of the whole space fixing every e_j, every e*_j and z;
it is U(X₀) when z is orthogonal to X₀. -/
noncomputable abbrev Shape.Form.besselH := T.GT 𝔰.n

/-- The Bessel subgroup 𝖲: the elements of the unitary group that are unitriangular on the frame
(e₁, …, e_ϱ, z); it contains the unipotent group 𝖴 and the group 𝖧. -/
noncomputable abbrev Shape.Form.besselS := T.unitriGroup 𝔰.n

export _root_.GRHLean.Shape.Form (besselH besselS)

attribute [local simp] FI.level entrywise

variable (s : T.G) {Q g}

/-- For s in the unitary group, the sum σ(s) of the entries just above the diagonal of the block
of s on the frame indices e₁,…,e_ϱ,z. -/
def simpleRootSum := ∑ a, s.1 (𝔰.besselFrame (.castSucc a)) (𝔰.besselFrame a.succ)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.DiscreteSeries.Bruhat.EichlerMaps
attribute [-instance] _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceSubtypeGeneralLinearGroupMemSubgroupU _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instInvolutiveStarFinPlace _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSigmaCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupU _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.G.mat_snd _root_.GRHLean.Gf.codRestrict_apply _root_.GRHLean.Gf.coe_inv _root_.GRHLean.Gf.coe_mul _root_.GRHLean.Gf.coe_mul' _root_.GRHLean.Gf.coe_one _root_.GRHLean.Gf.subtype_apply _root_.GRHLean.IsClassFunction _root_.GRHLean.Kf.map_apply _root_.GRHLean.QuadField.four_dvd_d_add_one _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.U.norm_det _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjugate_ne_self _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.map_star_complex _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of linear algebra and matrices (textbook or folklore).

Part of: Isotropic flags in unitary groups: Heisenberg radicals, big Bruhat cell, Haar measure
(known result; see Lib.DiscreteSeries.Bruhat.ComplexPlace).

Part of: Witt's extension theorem for hermitian forms; unimodular lattices; Iwasawa decomposition
(known result; see Lib.SiegelWeil.SingularForms.AdaptedHom).

This file: Hermitian form, Eichler transformations are isometries; leading minors invariant under
unitriangular groups. -/

open _root_.Fin _root_.Fintype _root_.GRHLean.Matrix _root_.Matrix

variable {A} [CommRing A] [StarRing A] {n} [Fintype n] (J : Matrix n n A) (x u : n → A) (ς : A)

attribute [local simp] dotProduct_mulVec ext_iff_mulVec mulVec_sub star_vecMul vecMulVec_mulVec
  frameGram eichlerMap funext_iff

variable {J : Matrix n n A} {x u : n → A} {ς : A} {𝔰} {T : Shape.Form 𝔰 A} {γ : T.G}

lemma eichlerMap_mulVec v :
  eichlerMap J x u ς *ᵥ v = v + (star u ⬝ᵥ J *ᵥ v) • x - (star x ⬝ᵥ J *ᵥ v) • (u + ς • x) := by simp

lemma exists_unitary_eq_eichlerMap : Jᴴ = J → star x ⬝ᵥ J *ᵥ x = 0 → star u ⬝ᵥ J *ᵥ x = 0 →
  ς + star ς = star u ⬝ᵥ J *ᵥ u → ∃ e : U J, e =
  eichlerMap J x u ς := by intros; use! eichlerMap J x u ς, eichlerMap J x (-u) (star ς) <;>
  simp [U, ← mulVec_mulVec, ← dotProduct_mulVec] <;> grind [star_form]

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.Algebra.AdicRingHomExt
attribute [-instance] _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.QuadField.instNeZeroNat _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFactPrimeValNat_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingRingOfIntegers_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of commutative and general algebra (textbook or folklore).

This file: Absolutely integrally closed rings: definition and permanence; Frobenius ring map. Normed
fields over Q_p; elementary lemmas on adic separation and completeness. Ring maps to p-adically
separated rings agree if they agree on dense elements. -/

open _root_.IsLocalization _root_.Polynomial _root_.Ideal _root_.Padic

variable {A B K} [CommRing A] [CommRing B] [Field K] [h : IsAIC A] {f : A →+* B} {P : B[X]}

namespace IsAIC

lemma isAlgClosed (h : IsAIC K) : IsAlgClosed K := .of_exists_root _ (h.1 · · ·.natDegree_pos)

lemma exists_root_of_coeffs_subset_range : ↑P.coeffs ⊆ Set.range f → P.Monic → 0 < P.natDegree →
  ∃ x, P.IsRoot x := by grind [=_ lifts_iff_coeffs_subset_range, →
  lifts_and_natDegree_eq_and_monic, → exists_root, → IsRoot.map (f := f)]

lemma of_surjective (s : (⇑f).Surjective) : IsAIC B :=
  ⟨fun _ ↦ h.exists_root_of_coeffs_subset_range fun x _ ↦ s x⟩

end IsAIC

export _root_.GRHLean.PadicIso (ιℓ)

export _root_.GRHLean.PadicPlace (ιₚ)

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.General.NumberTheory.QuadFieldSplitting
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Modulus.instFiniteElemFinPlacePlaces _root_.GRHLean.Parameters.instHeegD _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.compactSpace_LocInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableFinPlace _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResField _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFintypeSubmoduleResFieldForall _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceLocField _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instNumberFieldSubtypeMemIntermediateFieldFixedFieldOf _root_.GRHLean.instPolishSpaceLocField _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instProperSpaceLocField _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isOpen_ker_cycCharMod _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.FinPlace.mem_comap _root_.GRHLean.Gf.mem_supportedOn _root_.GRHLean.Gf.mem_trivialOn _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.coe_sqrtNegDInE _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_ResField_eq_zero _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.atPlace_atSplit _root_.GRHLean.boxIndicator_apply _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.evalAt_locGL _root_.GRHLean.evalAt_locGL_of_ne _root_.GRHLean.finAdele_add_apply _root_.GRHLean.finAdele_natCast_apply _root_.GRHLean.finAdele_neg_apply _root_.GRHLean.finAdele_one_apply _root_.GRHLean.finAdele_pow_apply _root_.GRHLean.finAdele_star_apply _root_.GRHLean.finAdele_sub_apply _root_.GRHLean.finAdele_zero_apply _root_.GRHLean.ideleAt_locIdele _root_.GRHLean.ideleAt_locIdele_of_ne _root_.GRHLean.idem_mem_Ô _root_.GRHLean.idem_of_mem _root_.GRHLean.idem_of_notMem _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.iwahoriDegree _root_.GRHLean.locIdele_of_ne _root_.GRHLean.locIdele_same _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_idelesUnitOff _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.q_star _root_.GRHLean.reduceAt_algebraMap _root_.GRHLean.reduceAt_eq_zero _root_.GRHLean.reduceAt_idem _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj _root_.GRHLean.v_star_apply _root_.GRHLean.volume_LocInt
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Primes and residue degrees, Frobenius on quadratic integers, lifting the exponent at 2.
Decomposition of rational primes in Q(√-d) by the Legendre symbol. -/

open _root_.Ideal _root_.FiniteField _root_.Int _root_.NumberField _root_.ZMod _root_.legendreSym _root_.Ideal.Quotient
  _root_.IsDedekindDomain.HeightOneSpectrum

variable {F} [Field F] [NumberField F] {d p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p]
  [PrimeSevenModEight d] (h2 : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (w : FinPlace F)

variable (F p) in
lemma FinPlace.exists_natCast_mem : ∃ w : FinPlace F, ↑p ∈ w.1 :=
  (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 F).elim
  fun ⟨P, i, ⟨e⟩⟩ ↦ ⟨⟨P, i, (by simp [·, NeZero.ne] at e)⟩, by simpa using e.le⟩

attribute [local instance] Quotient.field

lemma FinPlace.charP_quotient (h : ↑p ∈ w.1) : CharP (_ ⧸ w.1) p :=
  .of_eq_zero hp.1 (eq_zero_iff_mem.2 h)

attribute [local instance] ZMod.algebra

/-- For a finite place w of a number field F above the prime p there is f with Nw = p^f, such
that x^{pⁿ} ≡ x mod w holds for all integers x of F if and only if f divides n. -/
lemma FinPlace.exists_q_eq_pow (h : ↑p ∈ w.1) : ∃ f, w.q = p ^ f ∧ ∀ n, f ∣ n ↔ ∀ x,
  Ideal.Quotient.mk w.1 x ^ p ^ n = Ideal.Quotient.mk _ x := have := w.charP_quotient h
  ⟨_, .symm (pow_finrank_eq_natCard p (_ ⧸ w.1)), by simp [AlgHom.ext_iff, mk_surjective.forall,
    ← orderOf_frobeniusAlgHom, coe_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]⟩

lemma QuadField.map_sqrtNegDInt_sq :
  φ (sqrtNegDInt d) ^ 2 = -d := by simp [↓← map_pow, sqrtNegDInt_sq]

omit [Fact p.Prime] in
/-- For a prime d ≡ 7 mod 8, χ_K(p) = 1 when p = 2: the Legendre symbol (2/d) is 1, that is, 2
splits in K = ℚ(√−d). -/
lemma QuadField.chiK_two : p = 2 →
  chiK d p = 1 := by grind [chiK_eq_legendreSym, PrimeSevenModEight, at_two, χ₈_nat_eq_if_mod_eight]

lemma QuadField.legendreSym_eq_pow_of_sq_eq_neg (h2 : p ≠ 2) {x : R} (e : x ^ 2 = -d) : chiK d p =
  x ^ (p - 1) := by simpa [*, chiK_eq_legendreSym, neg_one_pow_eq_ite,
  quadratic_reciprocity' h2, neg_pow (d : R), pow_mul, ← p.two_mul_odd_div_two,
  hp.1.mod_two_eq_one_iff_ne_two, (by grind [PrimeSevenModEight] : d ≠ 2 ∧ Odd (d / 2))
  ] using congr((-1) ^ (p / 2) * (cast $(eq_pow p d) : R))

include h2 in
/-- Let d be a prime ≡ 7 mod 8, p an odd prime, φ : 𝓞_K → R a ring map to characteristic p, ε =
(1 + √−d)/2. Then x = φ(ε)^{p^n} if and only if 2x − 1 = (p/d)^n (2φ(ε) − 1). -/
lemma QuadField.eq_map_c₀_pow_iff n x : x = φ (c₀ d) ^ p ^ n ↔ 2 * x - 1 =
  chiK d p ^ n * φ (sqrtNegDInt d) := by
  rw [show _ * φ _ = φ (sqrtNegDInt d) ^ p ^ n by induction n <;> simp_all [pow_succ', pow_mul,
    mul_assoc, ← iterateFrobenius_def, ← pow_sub_one_mul hp.1.ne_zero,
    ← legendreSym_eq_pow_of_sq_eq_neg h2 (map_sqrtNegDInt_sq φ), -map_sub]]
  simp [← iterateFrobenius_def, IsUnit.mul_right_inj, map_ofNat, *, CharP.isUnit_ofNat_iff,
    p.prime_dvd_prime_iff_eq, Fact.out]

variable {q : ℤ} {o s d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))

/-- Let d be a prime ≡ 7 mod 8 and w a prime of K = ℚ(√−d) above the rational prime p. Then w
has absolute norm p if and only if the Legendre symbol (p/d) is not −1. -/
lemma QuadField.q_eq_iff_legendreSym_ne_neg_one (hw : ↑p ∈ w.1) [PrimeSevenModEight d] : w.q = p ↔
  chiK d p ≠ -1 := by
  obtain ⟨c, ⟨⟩⟩ := w.charP_quotient hw, w.exists_q_eq_pow hw, chiK_cases d p
  simp [*, hp.1.pow_eq_iff, ← Nat.dvd_one]
  apply Iff.trans ⟨(· (c₀ d)), fun _ ↦
    (by induction (different_eq_span_and_adjoin_c₀ d).2.ge (x := ·) ⟨⟩ using
    Algebra.adjoin_induction <;> simp_all [← frobenius_def])⟩
  obtain rfl | h := eq_or_ne p 2
  grind [chiK_two rfl, PrimeSevenModEight, c.1, congr(Ideal.Quotient.mk w $(c₀_mul_one_sub d)),
    map_natCast]
  erw [← pow_one p, eq_comm, eq_map_c₀_pow_iff h, eq_comm, mul_left_eq_self₀, ← sq_eq_zero_iff,
    map_sqrtNegDInt_sq]
  aesop (add simp [_root_.neg_one_eq_one_iff, ringChar.eq, (c.1), Nat.dvd_prime, Fact.out])

/-- Let d ≡ 3 mod 4 and let w lie above the prime p in K = ℚ(√−d). For some J the primes above p
are w and J, and either J = w, Nw = p², or Nw = NJ = p, (p) = wJ. -/
lemma QuadField.prime_inert_or_eq_mul (hw : ↑p ∈ w.1) : ∃ J, (∀ u, ↑p ∈ u.1 ↔ u = w ∨ u = J) ∧
    (w = J ∧ w.q = p ^ 2 ∨ w.q = p ∧ J.q = p ∧ span {↑p} = w.1 * J.1) :=
    (dvd_span_singleton.2 hw).elim fun J _ ↦ by by_cases J = ⊤
  <;> (have := by simpa [*, ← Nat.cast_mul, sq p ▸ hp.1.mul_eq_prime_sq_iff, w.2.1]
    using absNorm_span_eq_mul_star d p) <;> [use w; use (ofPrime (irreducible_of_irreducible_absNorm
  (this.2 ▸ hp.1)).prime)] <;> generalize_proofs <;> simp_all [← dvd_span_singleton, prime, ofPrime,
  sq, Prime.dvd_mul, prime_dvd_prime_iff_eq, IsDedekindDomain.HeightOneSpectrum.ext_iff]

end GRHLean
end

section
-- module Solutions.GRHLean.New.Data.Different
attribute [-instance] _root_.GRHLean.Data.hasLogBound_add _root_.GRHLean.Data.hasLogBound_mul _root_.GRHLean.Data.hasLogBound_natCast _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.Data.instHasLogBoundCastRealCeilIteEqBoolTrueOfHasLogUpperHAddAbsOfNat _root_.GRHLean.Data.instHasLogBoundCastRealHAddNat _root_.GRHLean.Data.instHasLogBoundCastRealHMulNat _root_.GRHLean.Data.instHasLogBoundCastRealHPowNat _root_.GRHLean.Data.instHasLogBoundExp _root_.GRHLean.Data.instHasLogBoundHDivRealHAddOfInv _root_.GRHLean.Data.instHasLogBoundHPowRealNatHMulCast _root_.GRHLean.Data.instHasLogBoundHPowRealNatOfNatS _root_.GRHLean.Data.instHasLogBoundLogBLog _root_.GRHLean.Data.instHasLogBoundLogX₁Log _root_.GRHLean.Data.instHasLogBoundOfNatReal _root_.GRHLean.Data.instHasLogBoundOfNatRealIteEqBoolTrue _root_.GRHLean.Data.instHasLogBoundPiIteRealEqBoolTrueOfNat _root_.GRHLean.Data.instHasLogBoundSqrtHDivRealOfNat _root_.GRHLean.Data.instHasLogLowerInvRealNegOfHasLogUpper _root_.GRHLean.Data.instHasLogUpperAbsReal _root_.GRHLean.Data.instHasLogUpperCastRealSLogLogX₁ _root_.GRHLean.Data.instHasLogUpperInvRealNegOfHasLogLower _root_.GRHLean.Data.instHasLogUpperLogHMulRealOfHAddAbs _root_.GRHLean.Data.instHasLogUpperLogHPowRealNatOfHMulCast _root_.GRHLean.Data.instHasLogUpperLogLogB _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.fintypeLinearHom _root_.GRHLean.fintypeStableSubspace _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instBorelSpaceUnits_solutions _root_.GRHLean.instCharZeroLocField _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunRepForallEndV_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeTypeForall_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instContinuousAddComplex_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instCountableMatrixOfFinite_solutions _root_.GRHLean.instCountableSubtypeMemSubgroup_solutions _root_.GRHLean.instCountable_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHLean.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHLean.instFactForallIsOpenAdicCompletionRingOfIntegersCarrierLocInt _root_.GRHLean.instFactNeENNRealOfNatTop_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHLean.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instIsStdStdSpace _root_.GRHLean.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMeasurableSpaceMatrix_solutions _root_.GRHLean.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHLean.instNeZeroMeasureQms _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMatrixOfCountable_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instPolishSpaceUnits_solutions _root_.GRHLean.instSMulCommClassComplexReal_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSecondCountableTopologySubtypeMem_new _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingSubtype𝔸fMemSubringÔ _root_.GRHLean.instStarRing𝔸f _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isAddHaarMeasure_pi _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.locallyCompactSpace_of_isClosed _root_.GRHLean.smulSubgroupSelf
attribute [-simp] _root_.GRHLean.CMLattice.monomialDeg _root_.GRHLean.IsClassFunction _root_.GRHLean.Parameters.coe_galOfPlaceInt _root_.GRHLean.Parameters.frobElem _root_.GRHLean.Parameters.mem_smul _root_.GRHLean.Space.isUnit_J _root_.GRHLean.Subgroup.FixesLeft _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.coe_fourierChar_eq_exp _root_.GRHLean.coeff_one_subst _root_.GRHLean.conjTranspose_map_toAdele _root_.GRHLean.constantCoeff_rescale _root_.GRHLean.constantCoeff_subst_eq _root_.GRHLean.constantCoeff_subst_mv _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mem_span_singleton_iff_exists_mul _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.pderiv_subst _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.rescale_smul _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.star_toAdele _root_.GRHLean.stdForm_conjTranspose _root_.GRHLean.subst_rescale_eq_subst_smul _root_.GRHLean.toAdele_half_add_half _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

Set-up for this proof: dictionaries between two encodings of the same objects.

This file: Parameters N₀, d; fields K, E; infinite places as a group; CM type. Dictionary between
places, Galois elements and residue classes; counts of all infinite places of E and of those
congruent to 1 modulo N₀. Permutation of infinite
places of E by an automorphism of ℂ over K. Roots of unity of K(ζ) are powers of ζ; the norm to K.
Different of K(ζ) over K and ℚ, monogenicity, imaginary generator, its size. -/

noncomputable section

section

open _root_.NumberField _root_.Polynomial _root_.IsCyclotomicExtension _root_.jacobiSym _root_.NumberField.InfinitePlace _root_.GRHLean.IsAlgClosed _root_.IsAlgClosed _root_.Polynomial.cyclotomic
  _root_.NeZero _root_.IsMulCommutative

namespace Parameters

variable (P : Parameters) (s) {p : ℕ}

attribute [local grind] _root_.GRHLean.Parameters
attribute [local grind! .] _root_.GRHLean.Parameters.instHeegD
lemma lt_d : 64 < P.d := by grind [→ dvd_trans]

end Parameters

open _root_.GRHLean.Finset _root_.Finset _root_.Fintype _root_.IsCoprime _root_.ZMod

variable {P : Parameters} {s} {ν : ℤ}

attribute [local grind] _root_.GRHLean.Parameters
lemma Parameters.galOfPlace_zeta v : P.galOfPlace s v (P.ζ s) =
  P.ζ s ^ (P.placeClass dvd_rfl v).1.val := by simp [placeClass, placeMulEquiv, ζ]

lemma Parameters.placeClass_placeOfInt (h : IsCoprime ν P.N₀) {m d} :
  (@placeClass P s m d (P.placeOfInt s ν)).1 = ν := by
  simp (disch := grind [Parameters, h.symm.of_isCoprime_of_dvd_left]) [placeClass, placeOfInt,
    unitsMap_val, towerDeg, coe_int_isUnit_iff_isCoprime, mul_left_iff, IsCoprime.pow_left, h.symm]

/-- For an integer ν prime to N₀, the element of Gal(E/K) attached to the infinite place named
by ν (`Parameters.placeOfInt`) sends the chosen primitive N₁-th root of unity ζ to ζ^ν. -/
lemma Parameters.galOfPlace_placeOfInt_zeta (h : IsCoprime ν P.N₀) :
  P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by simp [galOfPlace_zeta,
  placeClass_placeOfInt h, ← zpow_natCast, coe_intCast, Int.emod_def, zpow_sub₀,
  isPrimitiveRoot_zeta.ne_zero out, (isPrimitiveRoot_zeta.zpow_eq_one_iff_dvd _).2]

end

variable {P s} {y : Parameters.E P s}

lemma Parameters.prod_phi_eq_norm : ∏ v, Φ v y = Algebra.norm P.K y := by
  simp [← phi_algebraMap _ s 1, Φ, Algebra.norm_eq_prod_automorphisms, ← (galOfPlace ..).prod_comp]

namespace Parameters

open _root_.GRHLean.Ideal _root_.Ideal _root_.GRHLean.Finset _root_.Finset _root_.IntermediateField _root_.IsCyclotomicExtension _root_.NumberField _root_.Polynomial _root_.Algebra _root_.Ideal.Algebra
  _root_.NumberField.InfinitePlace _root_.RingOfIntegers _root_.NumberField.RingOfIntegers _root_.NeZero _root_.GRHLean.QuadField _root_.algebraMap _root_.NumberField.RingOfIntegers.algebraMap
variable {P s : _} {z : 𝓞 (E P s)}

/-- The image of c₀ = (1+√−d)/2 under the inclusion of the ring of integers of K into that of E. -/
abbrev c₀InE P s : 𝓞 (E P s) := c₀ P.d

attribute [local simp] isPrimitiveRoot_zetaInt pos ne map_ofNat different_eq_span_and_adjoin_c₀
  prod_pow prod_nonneg sqrtNegDInE

lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s :=
  ext (by simp [← map_star_CM, -sqrtNegDInE])

lemma star_zetaInt_pow_mul c : star (P.zetaInt s) ^ c * P.zetaInt s ^ c = 1 :=
  ext (by simp [isPrimitiveRoot_zeta.ne_zero])

lemma sqrtNegDInE_dvd :
  P.sqrtNegDInE s ∣ P.d := by simpa using congr(P.sqrtNegDInE s ∣ $(sqrtNegDInt_sq P.d))

lemma c₀InE_mul_one_sub P s : c₀InE P s * (1 - P.c₀InE s) = ↑((P.d + 1) / 4) := by
  simpa using congr(algebraMap _ (𝓞 _) $(c₀_mul_one_sub P.d))

lemma star_c₀InE P s :
  star (c₀InE P s) = 1 - P.c₀InE s := by grind [by simpa using @star_sqrtNegDInE P s]

instance instStablyUnramE : StablyUnram (P.E s) := ⟨_,
  isPrimitiveRoot_zeta.pow one_le (Nat.div_mul_cancel (by grw [N₁, ← P.3, towerDeg]; grind)).symm⟩

/-- Let z ∈ 𝓞_E be a primitive N₁-th root of unity and y the derivative of the N₁-th cyclotomic
polynomial at z. Then y divides N₁, y generates the different of E/K, and 𝓞_E = 𝓞_K[z]. -/
lemma relDifferent_spec (hz :
  IsPrimitiveRoot z (P.N₁ s)) : let y := (cyclotomic (P.N₁ s) _).derivative.eval z
  y ∣ P.N₁ s ∧ span {y} = differentIdeal (𝓞 P.K) _ ∧ (𝓞 P.K)[z] = ⊤ := by
  have hz' := hz.map_of_injective coe_injective
  have : IsCyclotomicExtension _ ℚ ℚ⟮_⟯ := hz'.intermediateField_adjoin_isCyclotomicExtension _
  have h := IsPrimitiveRoot.coe_submonoidClass_iff (M := P.E s) (B := IntermediateField ℚ (P.E s))
    (ζ := AdjoinSimple.gen ℚ _).1 hz'
  rcases hz.isRoot_cyclotomic one_le, (cyclotomic_eq_minpoly h one_le).trans (minpoly_coe
    h.toInteger) ▸ conductor_mul_differentIdeal _ ℚ _ _ (adjoin_primitive_root_eq_top h),
    congr($((cyclotomic.dvd_X_pow_sub_one (P.N₁ s) _).choose_spec).derivative.eval z * z)
  refine ⟨?d, have := (coprime_N₁_d ..).symm.cast.mono sqrtNegDInE_dvd ?d; .imp_left .symm
    (differentIdeal_eq_span_of_dvd P.K (adjoin_primitive_root_eq_top hz') (cyclotomic (P.N₁ s)
      _) ?_ ?_ (.trans ?_ (IsDedekindDomain.map_differentIdeal_dvd_differentIdeal ℤ _ _ (𝓞 ℚ⟮z.val⟯)
      ?_)))⟩ <;> simp_all [isCoprime_span_singleton_iff, ← derivative_map, ← eval_map_apply, hz.1,
    ← eval_map_algebraMap, conductor_eq_top_of_adjoin_eq_top, Rat.adjoin_singleton_eq_top,
    derivative_pow, mul_assoc, pow_sub_one_mul, mem_span_singleton] <;> trivial

/-- The integer P'(ζ) of E, P the N₁-th cyclotomic polynomial and ζ the chosen root; it
generates the different of E/K. -/
abbrev relDifferentGen P s := (cyclotomic (N₁ P s) _).derivative.eval (P.zetaInt s)

lemma relDifferentGen_dvd_N₁ : P.relDifferentGen s ∣ P.N₁ s := by simp [↓relDifferent_spec]

@[simp↓] lemma relDifferentGen_ne_zero P s :
  (relDifferentGen P s).val ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero out relDifferentGen_dvd_N₁

lemma different_eq_span_relDifferentGen_mul : differentIdeal ℤ _ =
  span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 P.K)]
  simp [← (relDifferent_spec isPrimitiveRoot_zetaInt).2, span_mul_span]

end Parameters
end

end GRHLean
end


