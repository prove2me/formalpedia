-- Prove2me | solution 1 for GRHPack.exists_isAnticyclotomicAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-11T06:51:23.319251+00:00
-- url     : https://prove2.me/submissions/b67b6b50-3ef8-480c-ae5d-1f6317d9896e

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Subalgebra.Matrix
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Monad
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Fintype
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_d5.hex_53.Def_GRHPackT284
import Definitions.hex_1e.hex_8e.Def_GRHPackT287

set_option maxHeartbeats 4000000

namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Places.TameInertia
attribute [-instance] _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.addCommGroupH _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instBorelSpaceUnits_solutions _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunRepForallEndV_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instCountableMatrixOfFinite_solutions _root_.GRHPack.instCountableSubtypeMemSubgroup_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupMin_solutions _root_.GRHPack.instDiscreteTopologySubtypeMemSubgroupSubgroupOf_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactNeENNRealOfNatTop_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHPack.instIsDomainPreTilt_solutions _root_.GRHPack.instIsHaarMeasureCountOfDiscreteTopology_solutions _root_.GRHPack.instIsInvInvariantOfIsMulRightInvariant_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsMulRightInvariantOfCompactSpace_solutions _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instLocallyCompactSpaceMatrixOfFinite_solutions _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasurableSpaceMatrix_solutions _root_.GRHPack.instMeasureSpaceMatrixOfFintype_solutions _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMatrixOfCountable_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instPolishSpaceUnits_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulDistribClass_solutions _root_.GRHPack.instSecondCountableTopologySubtypeMem_new _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAddHaarMeasure_pi _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.locallyCompactSpace_of_isClosed _root_.GRHPack.not_isUnit_p _root_.GRHPack.smulSubgroupSelf _root_.GRHPack.wittAction
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.IsClassFunction _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Subgroup.FixesLeft _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjGal_mem_inertiaGroup_iff _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.entryMask _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.lowerMask _root_.GRHPack.mem_OC _root_.GRHPack.mem_span_singleton_iff_exists_mul _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.smul_algebraMap_eq_algebraMap_smul _root_.GRHPack.smul_natCast' _root_.GRHPack.sphereDensity _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.trivialHecke _root_.GRHPack.twoPowDiagConj
set_option maxSynthPendingDepth 3

open GRHPack

/-! Part of: Hilbert ramification theory for infinite Galois extensions; ideles and ideal classes
(known result; see Lib.ClassField.Places.LocalFrobenius).

This file: Structure of tame inertia: acts through roots of uniformiser, Frobenius acts by q. -/

open _root_.Polynomial _root_.IsSepClosed _root_.MulAction _root_.GRHPack.Subgroup _root_.Subgroup _root_.Set _root_.QuotientGroup _root_.GRHPack.Finset _root_.Finset _root_.Set.Finset
variable {Γ k Ω} [Group Γ] [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A :
  ValuationSubring Ω} {π : kˣ} (hπ : IsUniformiser A π.1) {s} (hs : s ∈ inertiaGroup Γ A) {n : ℕ}
  (hn : A.valuation n = 1) {y} (hy : y ^ n = algebraMap k Ω π)

section

include hs

include hn

include hy

lemma inertia_pow_smul_div [SMulCommClass Γ k Ω]
    i : s ^ i • y / y = (s • y / y) ^ i := by induction i <;> simp [*,
          ne_zero_of_tame_root hn hy, pow_succ', mul_smul, ← smul_pow', ← mul_div,
  smul_root_eq_ratio_mul (b := _ • y) hs hn hy]

end

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.Lib.ClassField.Local.ArtinMapAtPlace
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.Fischer.instFiniteComplexSubmoduleElemMvPolynomialPolyDegreeLEOfFintype _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.finite_u1_classGroup _root_.GRHPack.fintypeLinearHom _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupComplexMemSubgroupUSignMatrixMaxCompactU _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupFinMemSubgroupBlockParahoric _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupMemSubgroupProIwahori _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instCompactSpaceSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteQuotSpanOfHasFiniteQuotientsOfNeZero _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFiniteSubmoduleElemMvPolynomialHomogeneousSubmodule _root_.GRHPack.instFintypeElemFinPlacePlacesDividing _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instInfiniteFinPlace _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instLiesOverRingOfIntegersAsIdealBelow _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMulActionPlaceAboveS _root_.GRHPack.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeBotFrobeniusDatumMostFrobeniiAt _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instStarRingResidueField_solutions _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.not_isUnit_p
attribute [-simp] _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.Gf.atPlace_componentOn _root_.GRHPack.Gf.atPlace_star_mem_iff _root_.GRHPack.Gf.mem_supportedOn _root_.GRHPack.Gf.mem_trivialOn _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.abelianLift_artinMap_adeleNorm _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.artinMap_locIdele _root_.GRHPack.atPlace_atSplits _root_.GRHPack.atSplit_mem_Kf _root_.GRHPack.atSplit_mem_supportedOn _root_.GRHPack.below_comap _root_.GRHPack.boxIndicator_apply _root_.GRHPack.circleChar_inv_apply _root_.GRHPack.cmConj_algebraMap _root_.GRHPack.cmConj_cmConj _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coeff_one_subst _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.conjGal_conjGal _root_.GRHPack.conjGal_mem_inertiaGroup_iff _root_.GRHPack.conjPlace_conjPlace _root_.GRHPack.conjugate_ne_self _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.cycChar_conjGal _root_.GRHPack.detOn_apply _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.entryMask _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.finIdeleAbs_locIdele _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_localNorm _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.relEval _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.sphereDensity _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_idem_conjClosure _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_mem_placesDividing _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.twoPowDiagConj _root_.GRHPack.unitary_smul_eq_mulVec
set_option maxSynthPendingDepth 3

open GRHPack

/-! Known result: Local class field theory, covering the invariant of the Brauer group, the Artin
map, norms and the tame symbol. It is proved here for henselian fields such as fixed fields of
decomposition groups, and the norm index in prime degree comes from Tate's lemma on the Herbrand
quotient. The Artin map sends uniformisers to geometric Frobenii. Source: J.-P. Serre, Local Fields
(1979), XII–XIV; J. S. Milne, Class Field Theory (v4.03), I and III 2.

This file: Local Artin map: norm functoriality, density, units to inertia, tame symbol, tame
generator. -/

attribute [-simp] map_smul one_apply

open _root_.Filter _root_.GRHPack.WithZero _root_.WithZero _root_.Units _root_.Module _root_.GRHPack.LinearMap _root_.LinearMap _root_.Classical _root_.GRHPack.Subgroup _root_.Subgroup _root_.DFunLike _root_.GRHPack.QZChar _root_.GRHPack.IsProGalois _root_.Valued
variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

variable [Algebra K Ω]

namespace IsPlaceOver

open _root_.Valuation

variable {A : ClosurePlace} (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- For A above w, there is a unit u of K_w whose local Artin image is the class of the chosen tame
generator of inertia and whose residue generates the multiplicative group of the residue field. -/
lemma exists_localArtin_eq_tameGenerator : ∃ u a, localArtin _ A w u = ⟦⟨_, h.tameGenerator.2.1⟩⟧ ∧
  (∀ z, z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, a⟩)) ∧ v u.1 = 1 := by
  have ⟨g, hg, e⟩ := h.exists_localArtin_eq (inv_mem h.tameGenerator.2) 0
  have ⟨π, y, u, Y, p⟩ := h.exists_tameGenerator.choose_spec (w.q - 1) ?N
  use g, (mem_unitGroup_iff ..).2 hg, e, (eq_top_iff' _).1 (eq_top_of_le_card _ (by
    erw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact let r := _; Nat.le_of_dvd (orderOf_pos r) (p.2 _ ((eq_of_val_sub_lt_one ?N (by rw
        [pow_right_comm, p.1, one_pow]) (by simp [exp_neg])
        (inertia_pow_smul_div h.tameGenerator.2 ?N Y _ ▸ (h.localArtin_tame_symbol u
      (by aesop) (e ▸ map_pow ..) Y).1 (residue_eq_iff_valuation_sub_lt_one.1 (val_inj.2
      (pow_orderOf_eq_one r))))).trans (map_one _))))), hg
  simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
end IsPlaceOver

end GRHPack
namespace GRHPack
-- module Solutions.GRHPack.New.Selmer.Corepresentable
attribute [-instance] _root_.GRHPack.AutChar.HasWeight.hasWeight_rankTwist _root_.GRHPack.AutChar.HasWeight.inv _root_.GRHPack.AutChar.HasWeight.mul_upsilonU1_pow _root_.GRHPack.AutChar.HasWeight.one _root_.GRHPack.AutChar.finite_tameChars _root_.GRHPack.CoeffRing.instPadicIntegerRingSubtypePadicAlgClMemSubalgebraPadicIntValSetRangeFiniteGaloisIntermediateFieldPadicMinMkIntegerNNRealValuationRestrictScalars _root_.GRHPack.Data.instFactPrimeG _root_.GRHPack.FrobGal.galAct _root_.GRHPack.FrobGal.smulCommClass_gal _root_.GRHPack.IsHermitianAction.instFintypeMulKernel _root_.GRHPack.IsSchwartzBruhat.comp_add _root_.GRHPack.IsSchwartzBruhat.comp_mulVec _root_.GRHPack.IsSchwartzBruhat.instCoeEndComplexForallForall𝔸fSchrodingerAct _root_.GRHPack.LevelPlaces.instCoeFunLevelFormForallGfForallWeylIndexInfinitePlaceComplex _root_.GRHPack.LevelPlaces.instFactEventuallyEqSubtypeGfMemSubgroupLevelOfSumChosenIndexTwistIndexPlaceAtComplexNhdsOfNatCoeMonoidHomCompForallGeneralLinearGroupResFieldReductionForall _root_.GRHPack.LevelPlaces.instFiniteDimensionalComplexLevelForm _root_.GRHPack.LevelPlaces.instInnerProductSpaceComplexLevelForm _root_.GRHPack.LevelPlaces.instNormedAddCommGroupLevelForm _root_.GRHPack.Lift.Chart.instIsAdicCompleteSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsHausdorffSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instIsMaximalSubtypeAinfMemSubalgebraWittFqFSMaxIdeal _root_.GRHPack.Lift.Chart.instNeZeroNatE _root_.GRHPack.Lift.DiagTensor.instDistribMulActionFrobGroup _root_.GRHPack.Lift.DiagTensor.instIsScalarTowerOfWittCFlat _root_.GRHPack.Lift.DiagTensor.instModule _root_.GRHPack.Lift.DiagTensor.instSMulCommClassFrobGroupPadicInt _root_.GRHPack.Lift.DiagTensor.instSMulDistribClassFrobGroupOfWittCFlat _root_.GRHPack.Lift.KummerChart.instCoeSortCoeffsType _root_.GRHPack.Lift.KummerChart.instFintypeLetter _root_.GRHPack.Lift.KummerChart.instOverGpSubtypeGMemSubgroupΓ' _root_.GRHPack.Lift.instAlgebraWittFqAinf _root_.GRHPack.Lift.instAlgebraWittFqWittCFlat _root_.GRHPack.Lift.instCoeSortGalLatticeType _root_.GRHPack.Lift.instFieldSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instFinitePadicIntCarrier _root_.GRHPack.Lift.instFinitePadicIntWittFq _root_.GRHPack.Lift.instFiniteSubtypeOFlatMemSubringFlatFq _root_.GRHPack.Lift.instHasEnoughRootsOfUnitySubtypeOFlatMemSubringFlatFqHSubNatHPowValOfNat _root_.GRHPack.Lift.instLinearOrderIdealOb _root_.GRHPack.Lift.instMulSemiringActionFrobGroupOFlat _root_.GRHPack.Lift.instSMulCommClassPadicIntAinfWittCFlat _root_.GRHPack.MaxIdealTensor.isTorsionFree_of_isReduced _root_.GRHPack.Modulus.instFiniteElemFinPlacePlaces _root_.GRHPack.Modulus.instFintypeResRing _root_.GRHPack.Modulus.isSchwartzBruhat_liftFn _root_.GRHPack.PEL.instFiniteSubtypeTor'FinRkMemAddSubgroupT _root_.GRHPack.PadicTest.algebraGenericRing _root_.GRHPack.PadicTest.instAlgebraOCProdRing _root_.GRHPack.PadicTest.instAlgebraOFlatTiltRing _root_.GRHPack.PadicTest.instCategory _root_.GRHPack.PadicTest.instIsAICR _root_.GRHPack.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHPack.PadicTest.instNontrivialProdRing _root_.GRHPack.PadicTest.isAdicComplete_prodRing _root_.GRHPack.PadicTest.isLocalization_generic _root_.GRHPack.Parameters.instCommGroupΦ _root_.GRHPack.Parameters.instSMulΦFinPlaceE _root_.GRHPack.PeriodMap.discreteTopology_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_latticeOver_lagrangian _root_.GRHPack.PeriodMap.isAppellHumbert_periodLattice _root_.GRHPack.QuadField.instNeZeroNat _root_.GRHPack.Space.instCompactSpaceQuotientForall𝔸AddSubgroupRatVectors _root_.GRHPack.Space.instContinuousEval𝒮Forall𝔸Complex _root_.GRHPack.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHPack.WeilData.hasWeight_upsilonU1_pow _root_.GRHPack.WeilData.hasWeight_upsilonU1_zpow _root_.GRHPack.WeilData.upsilonU1_hasWeight _root_.GRHPack.actAmax _root_.GRHPack.actBPlus _root_.GRHPack.actBcris _root_.GRHPack.actBdR _root_.GRHPack.actBdRPlus _root_.GRHPack.actOFlat _root_.GRHPack.addCommGroupH _root_.GRHPack.exists_padicTest_cover _root_.GRHPack.finite_hodgeTateMaps _root_.GRHPack.finite_levelSpace_smoothFormRep _root_.GRHPack.finite_torsionBy _root_.GRHPack.fintypeLinearHom _root_.GRHPack.fintypeStableSubspace _root_.GRHPack.flat_padicInt_of_algebra_padic _root_.GRHPack.instAlgebraAinfCarrierOFlat _root_.GRHPack.instAlgebraAinfOC _root_.GRHPack.instAlgebraAinfOFlat _root_.GRHPack.instAlgebraAinfWittCFlat _root_.GRHPack.instAlgebraBcrisBdR _root_.GRHPack.instAlgebraBcrisOfBPlus _root_.GRHPack.instAlgebraBdROfBdRPlus _root_.GRHPack.instAlgebraCarrierObjCommAlgPerfectRing _root_.GRHPack.instAlgebraPadicAlgClBdRPlus _root_.GRHPack.instAlgebraPadicBPlus _root_.GRHPack.instAlgebraPadicComplex_solutions _root_.GRHPack.instAlgebraPadicIntWittVector_solutions _root_.GRHPack.instAlgebraPointFn _root_.GRHPack.instAlgebraSubtypeMemSubring_solutions _root_.GRHPack.instAlgebraThickening _root_.GRHPack.instAlgebraWittVector_solutions _root_.GRHPack.instAlgebraZModCFlat _root_.GRHPack.instAlgebraZModOFlat _root_.GRHPack.instAwayBPlusCastAinfMuBcris _root_.GRHPack.instCharPResidueFieldOFlat _root_.GRHPack.instCharZeroAmax _root_.GRHPack.instCharZeroBdR _root_.GRHPack.instCoeFunFunctorForall_solutions _root_.GRHPack.instCoeFunHomFunctorForallObj_solutions _root_.GRHPack.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHPack.instCoeSortCrysTestType _root_.GRHPack.instCoeSortGroupOverGpType _root_.GRHPack.instCoeTypeForall_solutions _root_.GRHPack.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instCompactSpaceSubtypeGeneralLinearGroupLocFieldMemSubgroupKw _root_.GRHPack.instCompactSpaceSubtypeLocFieldMemSubringIntegerWithZeroMultiplicativeInt _root_.GRHPack.instCompatibleSMulPadicIntPadicCarrier_solutions _root_.GRHPack.instContinuousAddComplex_solutions _root_.GRHPack.instContinuousSMulGForall𝔸 _root_.GRHPack.instDiscreteTopologySubmoduleElemIntClassLatticeBotAddSubgroupAdelicTorsion _root_.GRHPack.instDiscreteTopologySubtypeUnits𝔸MemSubgroupPrincipalAdeleUnits _root_.GRHPack.instDistribMulActionGForall𝔸 _root_.GRHPack.instFactEventuallyEqSubtypeMemSubgroupComplexNhdsOfNatCoeMonoidHomForall_solutions _root_.GRHPack.instFactPrimeRingChar_solutions _root_.GRHPack.instFactPrimeValNat_solutions _root_.GRHPack.instFaithfulPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFaithfulPadicTestCommAlgOFlatTilt _root_.GRHPack.instFaithfulSMulAinfBPlus _root_.GRHPack.instFaithfulSMulAinfWittCFlat _root_.GRHPack.instFaithfulSMulBcrisBdR _root_.GRHPack.instFaithfulSMulBdRPlusOfBPlus _root_.GRHPack.instFaithfulSMulPadicIntWittVector_solutions _root_.GRHPack.instFiniteComplexSubmoduleElemSubtypeVGeneralLinearGroupFinCardLocFieldLocalFormRepMemSubmoduleLevelSpaceρProIwahoriOfNatMonoidHomSubgroupSubmoduleOfCyclicSpan _root_.GRHPack.instFiniteDualNumber_solutions _root_.GRHPack.instFiniteIndexSubtypeGeneralLinearGroup𝔸fMemSubgroupLevelGUSubgroupOf _root_.GRHPack.instFinitePadicComplexLinearMapToRingHomAlgHomPadicInt_solutions _root_.GRHPack.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHPack.instFiniteSemidirectProduct_solutions _root_.GRHPack.instFintypeAlgHomPadicIntPadicComplex_solutions _root_.GRHPack.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHPack.instFintypeStdClasses _root_.GRHPack.instFintypeSubmoduleResFieldForall _root_.GRHPack.instFlatAmaxBcris _root_.GRHPack.instFlatFromSpecStalk_solutions _root_.GRHPack.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHPack.instFullPadicTestCommAlgOCAlgFunctor _root_.GRHPack.instFullPadicTestCommAlgOFlatTilt _root_.GRHPack.instGeometricallyReducedOfSmooth_solutions _root_.GRHPack.instHasLimitDiscreteOverScheme_solutions _root_.GRHPack.instHasUniqueDivCarrierObjCommAlgIsCompleteTorsionFree _root_.GRHPack.instIsAddHaarMeasureProdVolume_solutions _root_.GRHPack.instIsAddHaarMeasureSubtype𝔸fMemAddSubgroupSelfAdjointVolume _root_.GRHPack.instIsAdicCompleteAinfSpanInsertSetSingletonXi _root_.GRHPack.instIsAdicCompleteSpanSingletonSetCastAmax _root_.GRHPack.instIsAlgClosedCFlat _root_.GRHPack.instIsAlgebraicPadicIntPadicAlgCl_solutions _root_.GRHPack.instIsCellOC _root_.GRHPack.instIsDiscreteValuationRingBdRPlus _root_.GRHPack.instIsDomainAmax _root_.GRHPack.instIsDomainBPlus _root_.GRHPack.instIsDomainBcris _root_.GRHPack.instIsDomainBdRPlus _root_.GRHPack.instIsIsoSchemeLeftOfOver_solutions _root_.GRHPack.instIsLevelLevelOf _root_.GRHPack.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHPack.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHPack.instIsOpenUnitsLocProd _root_.GRHPack.instIsPrecompleteOfFinite_solutions _root_.GRHPack.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHPack.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHPack.instIsScalarTowerAinfOFlatCarrier _root_.GRHPack.instIsScalarTowerBcrisBdR _root_.GRHPack.instIsScalarTowerCarrierObjCommAlgPerfectRing _root_.GRHPack.instIsScalarTowerPadicIntPadicAlgClBdRPlus _root_.GRHPack.instIsScalarTowerPadicIntPadicBPlus _root_.GRHPack.instIsScalarTowerPadicIntWittVector_solutions _root_.GRHPack.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHPack.instIsSchwartzBruhatCosetIndicator _root_.GRHPack.instIsSmoothRepGeneralLinearGroupFinCardLocFieldVComplexLocalFormRepρ _root_.GRHPack.instIsTorsionFreeBcrisTensorProductPadicInt _root_.GRHPack.instIsZLatticeRealClassLattice _root_.GRHPack.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instMeasureSpaceSubtype𝔸fMemAddSubgroupSelfAdjoint _root_.GRHPack.instModuleHOfCoeffAction _root_.GRHPack.instMonoFunctorPadicTestAbGluingIdCommAlgOFlat _root_.GRHPack.instMulActionGeneralLinearGroupMarkedTriple _root_.GRHPack.instMulSemiringActionCFlat _root_.GRHPack.instMulSemiringActionFrobGalTensorProductPadicIntAinf _root_.GRHPack.instNeZeroNatFactorial_solutions _root_.GRHPack.instNeZeroNatHSubHPowOfNat_solutions _root_.GRHPack.instNeZeroStar_solutions _root_.GRHPack.instNonemptyWeylIndex _root_.GRHPack.instNumberFieldAdjoinRoot_solutions _root_.GRHPack.instPerfectRingCarrierObjCommAlg _root_.GRHPack.instPerfectRingMultiplicativeOfModuleNNRat_solutions _root_.GRHPack.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHPack.instRingHomCompTriplePadicIntPadicComplexAlgebraMapToRingHomAlgHomOfId_solutions _root_.GRHPack.instSMulCommClassComplexReal_solutions _root_.GRHPack.instSMulCommClassFrobGalPadicBcris _root_.GRHPack.instSMulCommClassPadicIntOfIsScalarTowerOfSMulDistribClassAinf _root_.GRHPack.instSMulCommClassPadicIntWittVector_solutions _root_.GRHPack.instSMulDistribClassAinfWittCFlat _root_.GRHPack.instSMulDistribClassFrobGalAinfAmax _root_.GRHPack.instSMulDistribClassFrobGalAinfBPlus _root_.GRHPack.instSMulDistribClassFrobGalAmaxBPlus _root_.GRHPack.instSMulDistribClassFrobGalBcrisOfBPlus _root_.GRHPack.instSMulDistribClassGpBcrisBdR _root_.GRHPack.instSMulDistribClassGpBdR _root_.GRHPack.instSMulDistribClassGpBdRPlus _root_.GRHPack.instSMulDistribClassGpOfFrobGal _root_.GRHPack.instSemilocalFieldLocProd _root_.GRHPack.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHPack.instStarRingLocProd _root_.GRHPack.instTopologicalSpaceComplexPoint _root_.GRHPack.instTraceOne𝔸f _root_.GRHPack.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHPack.isAdelic_Ô _root_.GRHPack.isClosed_skewAdjoint _root_.GRHPack.isLocalizationAway_p_bPlus _root_.GRHPack.isProper_pi _root_.GRHPack.isSchwartzBruhat_boxIndicator _root_.GRHPack.isVacuum_vacuumFn _root_.GRHPack.not_isUnit_p _root_.GRHPack.perfectRing_locConstAlg _root_.GRHPack.stdLattice.isVacuum_finVac
attribute [-simp] _root_.GRHPack.AutChar.apply_det_ratEmbed _root_.GRHPack.BPlus.isUnit_p _root_.GRHPack.BPlus.iterate_frobEnd_algebraMap _root_.GRHPack.BdR.smul_algebraMap_qpBar _root_.GRHPack.BdRPlus.isUnit_iff _root_.GRHPack.CMLattice.monomialDeg _root_.GRHPack.CoeffRing.normLength_natCast_mul _root_.GRHPack.Filling.finAdeleMat_smul _root_.GRHPack.Filling.norm_selfDualChar _root_.GRHPack.Filling.ratToFin_mem_besselU _root_.GRHPack.Filling.ratToInf_apply _root_.GRHPack.Filling.realFrameGram_ratToInf _root_.GRHPack.Filling.simpleRootSum_ratToAdelic _root_.GRHPack.Filling.unipotentChar_one _root_.GRHPack.G.coe_det _root_.GRHPack.G.det_snd _root_.GRHPack.G.mat_ofMat _root_.GRHPack.G.mat_onHom _root_.GRHPack.G.mat_sum _root_.GRHPack.Grading.mem_unipotent _root_.GRHPack.IsClassFunction _root_.GRHPack.IsHeckeOfType.toAlgebraic_locIdele _root_.GRHPack.IsScalarFrame _root_.GRHPack.Kf.map_apply _root_.GRHPack.Lift.Chart.ainfToBPlus_mem_bicommutant _root_.GRHPack.Lift.Chart.frobEnd_pow_ainfToBPlus_z _root_.GRHPack.Lift.Chart.seriesEquiv_symm_z _root_.GRHPack.Lift.DiagTensor.map_mk _root_.GRHPack.Lift.DiagTensor.pair_mk _root_.GRHPack.Lift.DiagTensor.smul_mk _root_.GRHPack.Lift.FrobGroup.snd_inr _root_.GRHPack.Lift.FrobGroup.snd_φ _root_.GRHPack.Lift.KummerChart.Letter.stepBack _root_.GRHPack.Lift.KummerChart.coord₀_one _root_.GRHPack.Lift.KummerChart.frobE_ne_zero _root_.GRHPack.Lift.KummerChart.thetaPhiInv_phi_pow _root_.GRHPack.Lift.card_flatFq _root_.GRHPack.Lift.iterate_frobEnd_teichmuller _root_.GRHPack.Lift.phiInvToBdR_eq_zero_iff _root_.GRHPack.Lift.tau_ne_zero _root_.GRHPack.Lift.thetaPhiInv_smul _root_.GRHPack.Lift.thetaPhiInv_succ _root_.GRHPack.Modulus.factor_reduction _root_.GRHPack.Modulus.primAddChar_reduction _root_.GRHPack.Modulus.reduction_algebraMap _root_.GRHPack.PadicTest.ker_theta _root_.GRHPack.Parameters.mem_smul _root_.GRHPack.PeriodMap.mem_latticeOver _root_.GRHPack.PeriodMap.thetaCoord_mem_thetaSpace _root_.GRHPack.PeriodMap.torsionLift_zero _root_.GRHPack.PeriodPair.IsIsogeny _root_.GRHPack.QuadField.four_dvd_d_add_one _root_.GRHPack.Space.Splitting.chiAdelic_unitary _root_.GRHPack.Space.Splitting.coord_mul_frame _root_.GRHPack.Space.Splitting.coord_mul_frame_mul _root_.GRHPack.Space.finHeisOp_vacElem _root_.GRHPack.Space.heisRep_left_rho _root_.GRHPack.Space.idem_univ _root_.GRHPack.Space.omega_finHeisOp _root_.GRHPack.Space.projOn_integrated _root_.GRHPack.Space.projOn_vacElem _root_.GRHPack.Space.projOn_ϱ _root_.GRHPack.Space.ratMap_mul_toAdele _root_.GRHPack.Space.semichar_ne_zero _root_.GRHPack.TwistingData.one_add_val_sub_one_sub _root_.GRHPack.U.block_val _root_.GRHPack.WeilData.baseChange_upsilonU1 _root_.GRHPack.adeleOfLocal_mem_integralOff _root_.GRHPack.adelicSum_real_eq_realVec _root_.GRHPack.adicFiltration _root_.GRHPack.aeval_radical_charpoly _root_.GRHPack.algebraMap_mem_hodgeFil_zero _root_.GRHPack.algebraMap_pow_card_pred_eq_one _root_.GRHPack.below_comap _root_.GRHPack.blockEmb_mem_Gamma_iff _root_.GRHPack.boxIndicator_apply _root_.GRHPack.card_algHom_eq_finrank _root_.GRHPack.charTwist_comp_evalZero _root_.GRHPack.coe_fourierChar_eq_exp _root_.GRHPack.coefEnd_tmul _root_.GRHPack.coeff_one_subst _root_.GRHPack.compactMean_eq_self _root_.GRHPack.conjAtSplit_mem_GU _root_.GRHPack.conjAtSplit_unitary _root_.GRHPack.constantCoeff_rescale _root_.GRHPack.constantCoeff_subst_eq _root_.GRHPack.constantCoeff_subst_mv _root_.GRHPack.dataInner_pairWeil _root_.GRHPack.detFin _root_.GRHPack.detOn_apply _root_.GRHPack.det_atPlace _root_.GRHPack.det_fst _root_.GRHPack.dualComponent_conjAtSplit _root_.GRHPack.ellVal_ell _root_.GRHPack.ellVal_pow _root_.GRHPack.entryMask _root_.GRHPack.epsPow_one _root_.GRHPack.evalAt_conjAtSplit _root_.GRHPack.evalPlaces_adeleOfLocal _root_.GRHPack.evalZero_comp _root_.GRHPack.finVec_zero _root_.GRHPack.frameTorsionClass_ratLift _root_.GRHPack.frobEnd_algebraMap _root_.GRHPack.frobEnd_tau _root_.GRHPack.frobEnd_teichmuller _root_.GRHPack.genIndex_algebraMap _root_.GRHPack.ideleAbs_det_map_toAdele _root_.GRHPack.index_pPowMultiples _root_.GRHPack.intAdeleMap_iterate _root_.GRHPack.intDiagonal _root_.GRHPack.inverse_star_unit _root_.GRHPack.isBiInvariant_basicDoubleCoset _root_.GRHPack.isUnit_reduceAt_unitary _root_.GRHPack.iwahoriDegree _root_.GRHPack.latticeMeasure_stdLattice _root_.GRHPack.levelGU_inf_one _root_.GRHPack.lowerMask _root_.GRHPack.mul_mem_partialCosets_iff _root_.GRHPack.mv_constantCoeff_eq _root_.GRHPack.norm_fromBlocks _root_.GRHPack.norm_unitary_fst _root_.GRHPack.not_p_dvd_xi _root_.GRHPack.p_mul_X _root_.GRHPack.pairChar_apply _root_.GRHPack.partialHecke_top_eq_zero _root_.GRHPack.pderiv_subst _root_.GRHPack.piUnits_val_apply_ne_zero _root_.GRHPack.pow_pred_eq_one_iff _root_.GRHPack.ratCoordMatrix_stdSpace _root_.GRHPack.realWeil_vacVector_zero _root_.GRHPack.rescale_smul _root_.GRHPack.residueOrZero_eq_zero _root_.GRHPack.smul_eq_mat_mulVec _root_.GRHPack.smul_frobEnd _root_.GRHPack.sphereDensity _root_.GRHPack.star_evalPlaces _root_.GRHPack.star_mem_placesAbove _root_.GRHPack.star_normNegOne_mul_self _root_.GRHPack.stdForm_homSigns _root_.GRHPack.stdForm_mul_stdForm_mul _root_.GRHPack.stdLattice.norm_psi₀ _root_.GRHPack.stdLattice.star_mulVec_dot_mulVec _root_.GRHPack.stdLattice.traceOneAdele_add_star _root_.GRHPack.subst_rescale_eq_subst_smul _root_.GRHPack.thetaAmax_algebraMap _root_.GRHPack.thetaBPlus_ainf _root_.GRHPack.thetaBPlus_algebraMap_Amax _root_.GRHPack.thetaBdR_ainf _root_.GRHPack.thetaBdR_algebraMap_BPlus _root_.GRHPack.thetaBdR_algebraMap_qpBar _root_.GRHPack.thetaBdR_smul _root_.GRHPack.theta_iterate_frobEnd_mu _root_.GRHPack.theta_smul _root_.GRHPack.theta_tau_ne_zero _root_.GRHPack.theta_teichmuller _root_.GRHPack.theta_xi _root_.GRHPack.toBesselH_mem _root_.GRHPack.torsionClass_eq_zero _root_.GRHPack.twoPowDiagConj _root_.GRHPack.untilt_epsTilt _root_.GRHPack.volume_codifferent
set_option maxSynthPendingDepth 3

open GRHPack

/-! Set-up for this proof: Galois cohomology in degrees ≤ 2: Shapiro, Hilbert 90, Kummer, symbols,
Herbrand quotient. Source: J.-P. Serre, Galois Cohomology (1997); Neukirch–Schmidt–Wingberg,
Cohomology of Number Fields (2nd ed. 2008), Ch. I, VI; Atiyah–Wall, Cohomology of groups, in
Cassels–Fröhlich (1967), IV §8. Form here: Explicit continuous cocycles only; Shapiro's lemma only
as injectivity; corestriction is summation on functions on a coset space; Tate's lemma on the
Herbrand quotient is an index formula for a group of prime order.

Set-up for this proof: Ribet's method with congruent blocks and tied auxiliary primes. Ribet's
method in any rank, with congruent blocks and tied primes, gives a Hecke element, polynomial in the
tie parameters, that kills a determinant vanishing on lifts modulo the ties. On lifts it has no term
below the product of all parameters, whose coefficient has valuation bounded without the even
classes. Literature: Fitting-ideal forms of Ribet's method are known for distinct blocks in any rank
and congruent characters in rank 2. Related work: Dasgupta–Kakde–Silliman–Wang, The residually
indistinguishable case of Ribet's method for GL2, 2023; Bellaïche–Chenevier, Families of Galois
representations and Selmer groups, 2009; Urban, Selmer groups and the Eisenstein–Klingen ideal,
2001.

Part of: One anticyclotomic twist makes all Selmer groups short (see New.Selmer.TwistForRows).

Part of: Tied conditions at new primes shrink Selmer groups (see New.Selmer.TwistTheorem).

This file: New primes with anticyclotomic characters, auxiliary sets, families of interpolated
L-values. Anticyclotomic character of order ℓ^N ramified at one new prime with prescribed Frobenius.
Even classes, new places with tame generators, triangular system of primes. Balanced
representations, pencils of tied primes, ties, twists at a point. Selmer groups are finitely
presented: cocycles unramified off S read at finitely many points. -/

open _root_.Fintype _root_.IsDiscreteValuationRing _root_.Module _root_.Multiplicative _root_.NonarchimedeanGroup _root_.GRHPack.QZ _root_.QuotientGroup _root_.GRHPack.Set _root_.Set
  _root_.GRHPack.Subgroup _root_.Subgroup _root_.Submodule _root_.Matrix.Module

variable (E) [Field E] [UnramCMField E] {E'} [Field E'] [UnramCMField E'] (S I' :
  Finset (FinPlace E')) {q ℓ : ℕ}

variable {E : Type} [Field E] [UnramCMField E]

variable {E₁ : Type} [Field E₁] [UnramCMField E₁] {ℓ' : ℕ} [ThePrime ℓ] {E Λ J : Type} [Field E]
  [UnramCMField E] [CommRing Λ] {e'} (ν) (w' : J → FinPlace E) (τ φ :
  J → Gal(Ω/E)) (a' : Gal(Ω/E)) (S Q : Finset (FinPlace E))

/-- Let z lie in the normal closure of inertia at a finite set R, off S, S̄ and ℓ. Near z is a
Frobenius σ at a prime P ∉ R ∪ R̄ of prime norm ≡ 1 mod ℓ^N, with an anticyclotomic h to
ℤ/ℓ^N of modulus P, trivial at σ, S and ℓ, sending an inertial γ to 1. -/
lemma exists_isAnticyclotomicAt_oai [ThePrime ℓ'] N (S : Finset (FinPlace E₁)) {R} (h₀ : R.Finite) {z W}
  (h : z ∈ normalClosure (inertiaAbove (R \ (.conjClosure S ∪ placesDividing E₁ ℓ')))) (hW :
  W ∈ nhds z) : ∃ P ∉ R.conjClosure, P.q.Prime ∧ ∃ l : AuxPrimeData E₁ (ℓ' ^ N), l.φ ∈ W ∧
  l.h l.φ = 1 ∧ ∀ T ⊆ ↑S ∪ placesDividing E₁ ℓ', IsAnticyclotomicAt T P l := by
  choose T hS _ B _ using
    exists_sup_idelesUnitOff_eq_top (star '' S ∪ S ∪ placesDividing E₁ ℓ').toFinite _ h₀
  choose s hs using (SUnit.dirichlet_unit_theorem hS).1.1
  choose y hy using (IsAIC.exists_pow_eq (ℓ' ^ N) <| algebraMap E₁ Ω ·)
  choose P hP hp A hA σ H F G using chebotarev ((isOpen_ker_cycCharMod.1.inter (by simp
    [isOpen_iInter_of_finite, stabilizer_isOpen_of_isIntegral])).inter
    isOpen_setOfPred_eventually_nhds) ⟨z, ((cycCharMod Ω (ℓ' ^ N)).ker ⊓ ⨅ u : s,
    MulAction.stabilizer _ (y u.1.1)).normalCore.normalClosure_le_normal (by
    rintro g ⟨v, r, A, a, hg⟩ b; refine
    ⟨cycCharMod_of_mem_inertiaGroup (hg.conj b) ?z, Subgroup.mem_iInf.2 fun u ↦
    inertia_fixes_root_of_unit (hg.conj b)
    ?z (hy _) ((a.smul b).valuationVia_eq_one_iff.2 (u.1.2 _ ?_)) ?_⟩ <;> simp_all [(a.smul
    b).valuation_natCast_eq_one_iff, placesDividing, (B v _).mt]) h 1, hW⟩ (hS.union h₀.cj)
  choose k hk using (Nat.modEq_iff_exists_eq_add hp.pos).1 ((F.mem_ker_cycCharMod_iff
    (by simp [hA.valuation_natCast_eq_one_iff]; grind [placesDividing])).1 H.1.1).symm
  choose _ _ e o _ using hA.exists_localArtin_eq_tameGenerator
  let r := (LocInt P).unitGroupToResidueFieldUnits.comp (.mk' (fun t ↦
    ⟨t * uniformizer P ^ (Valued.v t.1).log,
    (Valued.v.mem_unitGroup_iff ..).2 (by simp [WithZero.exp_neg])⟩)
      (by simp [Subtype.ext_iff, zpow_add]; grind))
  have R t (h : Valued.v (t.1 - 1) < 1) : r t = 1 := Units.ext
    (residue_eq_iff_valuation_sub_lt_one.2 (by simpa [by simpa using Valued.v.map_one_add_of_lt h]))
  have n := (orderOf_eq_card_of_forall_mem_zpowers o).trans (card_ResField P ▸ Nat.card_units _)
  let f := (monoidHomOfForallMemZpowers o (g' := ofAdd (1 : ZMod (ℓ' ^ N))) (by simp [*])).comp r
  have L t : r (t ^ k) = 1 → f t = 1 := (o (r t)).elim fun _ e ↦ by
    simpa [f, ← e, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, n, hk] using
      Int.dvd_of_mul_dvd_mul_right (by grind [hp.one_lt])
  choose η hθ using (((mk' (principalIdele (K := E₁)).range).domRestrict
    (idelesUnitOff T)).liftOfSurjective (MonoidHom.range_eq_top.1
    (comap_injective (mk'_surjective _) (by simpa)))).symm.surjective ⟨(f.comp _).domRestrict _, by
    simp; rintro ⟨_, b⟩ ⟨_, ⟨⟩⟩
    exact mem_span.1 (hs.ge (x := ⟨_, principalIdele_mem_idelesUnitOff.1 b⟩) ⟨⟩)
      ((f.comp (ideleAt P)).comp
    (principalIdele.domRestrict _)).ker.toAddSubgroup.toIntSubmodule fun u hu ↦ L _ (R _ (by
    have v := by simpa [NeZero.ne, ← hy, valuationVia] using
      hA.valuationVia_eq_one_iff.2 (u.2 P (by grind))
    simpa using! (v_algebraMap_eq_valuation (u.1.1 ^ k - 1)).trans_lt
      (hA.isEquiv.lt_one_iff_lt_one.1 (by simpa [← (Subgroup.mem_iInf.1 H.1.2 ⟨_, hu⟩).symm,
      pow_add, pow_mul, *, ← mul_one_sub, Valuation.map_sub_swap] using F.2 _ v.le))))⟩
  let θ := η.comp (mk' _)
  have V a h : θ a = f (ideleAt P a) := congr($hθ.1 ⟨a, h⟩)
  choose h hh d using exists_comp_artinMap Gal(Ω/E₁) (θ.comp (.id _ / starMulAut.toMonoidHom))
    ((continuous_of_continuousAt_one _ ((((Continuous.of_isOpen_ker f (isOpen_of_forall_pow_mem
    (by simp) (pow_index_mem _))).comp_continuousOn (by fun_prop)).congr
    V).continuousAt ((isOpen_idelesUnitOff T).mem_nhds (by simp)))).comp (continuous_id.div'
    continuous_star)) fun x ↦ le_comap_mk' _ η.ker ⟨x / star x, by aesop⟩
  have g := d _ _ (hA.artinAt_eq_of_localArtin_eq e ▸ artinMap_locIdele ..)
  simp [star_locIdele, ↓locIdele_mem_idelesUnitOff, *, f, r, (isSplit_of_q_prime hp).symm] at g
  have F := by simpa using F.mul_iff.2 (hA.tameGenerator ^ (h σ⁻¹).toAdd.val).2
  exact ⟨P, hP ∘ .inr, hp, ⟨A, _, _, h⟩, (G _ F).2.self_of_nhds, by ext; simp [g], fun _ t
    ↦ ⟨⟨(hh.1 · ⟨⟩), θ, (le_comap_mk' _ η.ker ⟨·, rfl⟩), by grind [mem_idelesUnitOff, star_star,
    MonoidHom.comp_apply], d⟩, by simp [*], hA, F, by grind, hA.tameGenerator.2, g, rfl⟩⟩

end GRHPack
theorem solution : type_of% @GRHPack.exists_isAnticyclotomicAt_oai := @GRHPack.exists_isAnticyclotomicAt_oai
