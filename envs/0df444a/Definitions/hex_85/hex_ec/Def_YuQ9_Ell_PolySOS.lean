-- Prove2me | Definitions.hex_85.hex_ec.Def_YuQ9_Ell_PolySOS
-- name    : YuQ9_Ell_PolySOS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:50:48.341121+00:00
-- url     : https://prove2.me/theorems/85ece782-8d52-566e-9449-d73bf33df715
-- title:
--   YuQ9.Ell.PolySOS: verbatim lift of upstream YuQ9/Ell/PolySOS.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/PolySOS.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 111 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Mathlib
import Definitions.hex_c5.hex_bb.Def_OAIQ852BL000
import Definitions.hex_b1.hex_67.Def_OAIQ852BL001
import Definitions.hex_45.hex_d1.Def_OAIQ852BL002
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Group.Action.Equidecomp
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Submonoid.Pointwise
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.AlgebraicGeometry.Morphisms.LocalClosure
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.IsUniquelyCodimOneFace
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Fin2
import Mathlib.Data.Fin.Init
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PFunctor.Multivariate.M
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Divisibility
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Category.Profinite.Nobeling.Successor
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.PolySOS`: Soundness of the Universal 4D Polynomial SOS & 1D Bernstein Checkers

Proves soundness of `YuQ9.Ell.PolySOSEval` against real arithmetic and `YuQ9.Ell.TwoPointValid`:
1. `IntTree` binary-trie evaluation soundness (`evalTree_zero`, `evalTree_addChecked`, `evalTree_allZero`).
2. Injectivity of the Macaulay simplex encoding `encode4` and real monomial decoder `monVal4`.
3. Arbitrary-degree 1D Bernstein & de Casteljau soundness (`checkPolyNonneg01_sound`,
   `checkPolyNonnegIcc_sound`) — reused by `SqrtIdealSOS` and `Claim4Scalar`.
4. Nonnegativity of `C C^T` (`evalCCT_nonneg`) and diagonally dominant `R` (`evalDiagDom_nonneg`).
5. Universal `twoPointValid_of_twoPtOp_and_corners` (from 4 corner checks + `Δ_r F ≥ 0` + boundedness).
6. Main theorems:
   * `twoPointValid_of_polySOS`: `checkPolySOSCert cert = true → TwoPointValid r (polyPhi cert)`.
   * `U_Phi_le_of_polyU1D`: `checkPolySOSCert cert = true → checkPolyU1D cert u = true → U_Phi (polyPhi cert) τ μ ≤ U_cert`.
   * `lorenz_one_func_of_polySOS`: direct 1-function Lorenz bound `E[(T_{r'} h - τ)_+] ≤ U_cert`.
-/

namespace YuQ9.Ell

open Finset Set
open YuQ9.Ell.PolySOSEval

/-! ## 1. Basic Integer & Boolean Soundness Helpers -/

lemma band_eq_true_iff (a b : Bool) : PolySOSEval.band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [PolySOSEval.band]

lemma blt_eq_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

lemma beq_eq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by
  simp

lemma beq_eq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beq_eq_true_iff]

lemma shiftLeft_one_eq_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul]

lemma intNonneg_sound {z : Int} (h : intNonneg z = true) : (0 : ℝ) ≤ (z : ℝ) := by
  cases z with
  | ofNat n =>
    change (0 : ℝ) ≤ ((n : ℤ) : ℝ)
    exact_mod_cast Nat.zero_le n
  | negSucc n => simp [intNonneg] at h

lemma intPos_sound {z : Int} (h : intPos z = true) : (0 : ℝ) < (z : ℝ) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [intPos] at h
    | succ m =>
      change (0 : ℝ) < (((m + 1 : ℕ) : ℤ) : ℝ)
      exact_mod_cast Nat.succ_pos m
  | negSucc n => simp [intPos] at h

lemma intLe_sound {a b : Int} (h : intLe a b = true) : (a : ℝ) ≤ (b : ℝ) := by
  have h1 := intNonneg_sound h
  push_cast at h1
  linarith

lemma intLt_sound {a b : Int} (h : intLt a b = true) : (a : ℝ) < (b : ℝ) := by
  have h1 := intPos_sound h
  push_cast at h1
  linarith

lemma intEq_sound {a b : Int} (h : intEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [intEq] at h ⊢
  · exact h
  · exact h

lemma intAbs_cast (z : Int) : ((intAbs z : Int) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n =>
    change ((n : ℤ) : ℝ) = |((n : ℤ) : ℝ)|
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  | negSucc n =>
    change (((n + 1 : ℕ) : ℤ) : ℝ) = |(Int.negSucc n : ℝ)|
    rw [Int.cast_negSucc, Int.cast_natCast, abs_neg, abs_of_nonneg (by positivity)]

lemma pow2Int_cast (k : Nat) : ((pow2Int k : Int) : ℝ) = (2 : ℝ) ^ k := by
  unfold pow2Int
  rw [shiftLeft_one_eq_pow]
  change (((2 ^ k : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ k
  push_cast; rfl

lemma intPowAux_eq (x : Int) (k : Nat) (acc : Int) :
    intPowAux x k acc = acc * x ^ k := by
  induction k generalizing acc with
  | zero => simp [intPowAux]
  | succ k ih =>
    simp only [intPowAux, withInt_eq, ih]
    ring

lemma intPow_cast (x : Int) (k : Nat) : ((intPow x k : Int) : ℝ) = (x : ℝ) ^ k := by
  unfold intPow
  rw [intPowAux_eq, one_mul]
  norm_cast

lemma chooseNat_eq_choose (n k : Nat) : chooseNat n k = Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [chooseNat]
  | succ n ih =>
    cases k with
    | zero => simp [chooseNat]
    | succ k => simp [chooseNat, Nat.choose_succ_succ, ih]

lemma dotAux_eq (a b : List Int) (acc : Int) (K : Nat) (hK : min a.length b.length ≤ K) :
    (dotAux a b acc : ℝ) =
      (acc : ℝ) + ∑ k ∈ Finset.range K, (a.getD k 0 : ℝ) * (b.getD k 0 : ℝ) := by
  induction a generalizing b acc K with
  | nil =>
    simp only [dotAux, List.getD_nil, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [dotAux, List.getD_nil, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    | cons y ys =>
      cases K with
      | zero => simp at hK
      | succ K =>
        have hK' : min xs.length ys.length ≤ K := by
          simp only [List.length_cons] at hK; omega
        simp only [dotAux, withInt_eq]
        rw [ih ys (acc + x * y) K hK', Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, Int.cast_add, Int.cast_mul]
        ring

lemma dot_eq_sum (a b : List Int) (K : Nat) (hK : min a.length b.length ≤ K) :
    (dot a b : ℝ) = ∑ k ∈ Finset.range K, (a.getD k 0 : ℝ) * (b.getD k 0 : ℝ) := by
  unfold dot
  rw [dotAux_eq a b 0 K hK]
  simp

/-! ## 2. `IntTree` Binary-Trie Evaluation Soundness -/

/-- Real evaluation of an `IntTree d` given a monomial valuation `monVal : ℕ → ℝ`. -/
def evalTree {d : Nat} (monVal : Nat → ℝ) (base stride : Nat) : IntTree d → ℝ
  | .leaf v => (v : ℝ) * monVal base
  | .node l r =>
    evalTree monVal base (2 * stride) l + evalTree monVal (base + stride) (2 * stride) r

lemma evalTree_zero (d : Nat) (monVal : Nat → ℝ) (base stride : Nat) :
    evalTree monVal base stride (IntTree.zero d) = 0 := by
  induction d generalizing base stride with
  | zero => simp [IntTree.zero, evalTree]
  | succ d ih =>
    simp only [IntTree.zero, evalTree, ih, add_zero]

lemma evalTree_allZero {d : Nat} (monVal : Nat → ℝ) (base stride : Nat) (t : IntTree d)
    (h : IntTree.allZero t = true) :
    evalTree monVal base stride t = 0 := by
  induction t generalizing base stride with
  | leaf v =>
    have hv : v = 0 := intEq_sound h
    simp [evalTree, hv]
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := (band_eq_true_iff _ _).mp h
    simp only [evalTree, ihl base (2 * stride) hl, ihr (base + stride) (2 * stride) hr, add_zero]

lemma evalTree_addAtAux {d : Nat} (monVal : Nat → ℝ) (base stride idx : Nat) (delta : Int)
    (t : IntTree d) (hidx : idx < 2 ^ d) :
    evalTree monVal base stride (IntTree.addAtAux idx delta t) =
      evalTree monVal base stride t + (delta : ℝ) * monVal (base + stride * idx) := by
  induction t generalizing base stride idx with
  | leaf v =>
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    simp only [IntTree.addAtAux, withInt_eq, evalTree, mul_zero, add_zero, Int.cast_add]
    ring
  | node l r ihl ihr =>
    rename_i d'
    have hdiv : idx / 2 < 2 ^ d' := by
      have : 2 ^ (d' + 1) = 2 * 2 ^ d' := by ring
      omega
    simp only [IntTree.addAtAux]
    split_ifs with hmod
    · have hm : idx % 2 = 0 := (beq_eq_true_iff _ _).mp hmod
      have heq : base + 2 * stride * (idx / 2) = base + stride * idx := by
        have : 2 * (idx / 2) = idx := by omega
        linarith [show 2 * stride * (idx / 2) = stride * (2 * (idx / 2)) by ring,
          show stride * (2 * (idx / 2)) = stride * idx by rw [this]]
      rw [withIntTree_eq]
      change evalTree monVal base (2 * stride) (IntTree.addAtAux (idx / 2) delta l) +
          evalTree monVal (base + stride) (2 * stride) r =
          evalTree monVal base (2 * stride) l + evalTree monVal (base + stride) (2 * stride) r +
            (delta : ℝ) * monVal (base + stride * idx)
      rw [ihl base (2 * stride) (idx / 2) hdiv, heq]
      ring
    · have hm : idx % 2 = 1 := by
        have hne : idx % 2 ≠ 0 := fun he => hmod ((beq_eq_true_iff _ _).mpr he)
        omega
      have heq : base + stride + 2 * stride * (idx / 2) = base + stride * idx := by
        have : 2 * (idx / 2) + 1 = idx := by omega
        have h1 : stride + 2 * stride * (idx / 2) = stride * (2 * (idx / 2) + 1) := by ring
        rw [add_assoc, h1, this]
      rw [withIntTree_eq]
      change evalTree monVal base (2 * stride) l +
          evalTree monVal (base + stride) (2 * stride) (IntTree.addAtAux (idx / 2) delta r) =
          evalTree monVal base (2 * stride) l + evalTree monVal (base + stride) (2 * stride) r +
            (delta : ℝ) * monVal (base + stride * idx)
      rw [ihr (base + stride) (2 * stride) (idx / 2) hdiv, heq]
      ring

lemma evalTree_addChecked {d : Nat} (monVal : Nat → ℝ) (idx : Nat) (delta : Int)
    (st : IntTree d × Bool) (hok : (IntTree.addChecked idx delta st).2 = true) :
    st.2 = true ∧
    evalTree monVal 0 1 (IntTree.addChecked idx delta st).1 =
      evalTree monVal 0 1 st.1 + (delta : ℝ) * monVal idx := by
  rcases st with ⟨t, b⟩
  cases b with
  | false => simp [IntTree.addChecked] at hok
  | true =>
    refine ⟨rfl, ?_⟩
    unfold IntTree.addChecked at hok ⊢
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split_ifs at hok ⊢ with hzero
    · have hd0 : delta = 0 := intEq_sound hzero
      simp [hd0]
    · simp only [withNat_eq, withInt_eq] at hok ⊢
      split_ifs at hok ⊢ with hlt
      · have hlt' : idx < 2 ^ d := by
          have := (blt_eq_true_iff _ _).mp hlt
          rwa [shiftLeft_one_eq_pow] at this
        rw [withIntTree_eq, evalTree_addAtAux monVal 0 1 idx delta t hlt']
        simp

/-! ## 3. Injectivity of Macaulay Simplex Encoding `encode4` -/

private lemma tri2_eq (n : Nat) : n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private lemma tri3_eq (n : Nat) : n * (n + 1) * (n + 2) / 6 = Nat.choose (n + 2) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : (n + 1) * (n + 2) * (n + 3) = 3 * ((n + 1) * (n + 2)) + n * (n + 1) * (n + 2) := by ring
    have hdvd2 : 2 ∣ (n + 1) * (n + 2) := by
      rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (n + 2), by rw [hk]; ring⟩
      · exact ⟨(n + 1) * (k + 1), by
          have h2 : n + 2 = 2 * (k + 1) := by omega
          rw [h2]; ring⟩
    have h6 : 6 ∣ 3 * ((n + 1) * (n + 2)) := by
      obtain ⟨q, hq⟩ := hdvd2; exact ⟨q, by linarith⟩
    rw [hstep, Nat.add_div_of_dvd_right h6, ih, Nat.choose_succ_succ (n + 2) 2]
    have hq : 3 * ((n + 1) * (n + 2)) / 6 = (n + 1) * (n + 2) / 2 := by
      obtain ⟨q, hq⟩ := hdvd2
      rw [hq]; omega
    rw [hq, tri2_eq]

private lemma tri4_eq (n : Nat) :
    n * (n + 1) * (n + 2) * (n + 3) / 24 = Nat.choose (n + 3) 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hstep : (n + 1) * (n + 2) * (n + 3) * (n + 4) =
        4 * ((n + 1) * (n + 2) * (n + 3)) + n * (n + 1) * (n + 2) * (n + 3) := by ring
    have hdvd6 : 6 ∣ (n + 1) * (n + 2) * (n + 3) := by
      have h3 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
      have h1 : (n + 3).descFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
        have : n + 3 - 2 = n + 1 := by omega
        have : n + 3 - 1 = n + 2 := by omega
        have : n + 3 - 0 = n + 3 := by omega
        rw [‹n + 3 - 2 = n + 1›, ‹n + 3 - 1 = n + 2›, ‹n + 3 - 0 = n + 3›]; ring
      rw [h1] at h3
      exact ⟨(n + 3).choose 3, by simpa [Nat.factorial] using h3⟩
    have h24 : 24 ∣ 4 * ((n + 1) * (n + 2) * (n + 3)) := by
      obtain ⟨q, hq⟩ := hdvd6; exact ⟨q, by linarith⟩
    rw [hstep, Nat.add_div_of_dvd_right h24, ih, Nat.choose_succ_succ (n + 3) 3]
    have hq : 4 * ((n + 1) * (n + 2) * (n + 3)) / 24 = (n + 1) * (n + 2) * (n + 3) / 6 := by
      obtain ⟨q, hq⟩ := hdvd6
      rw [hq]; omega
    rw [hq, tri3_eq]

lemma encode4_eq_choose (a b c d : Nat) :
    encode4 a b c d =
      Nat.choose (a + b + c + d + 3) 4 +
      Nat.choose (b + c + d + 2) 3 +
      Nat.choose (c + d + 1) 2 + d := by
  unfold encode4
  dsimp only
  rw [tri4_eq, tri3_eq, tri2_eq]
  have h1 : a + (b + (c + d)) = a + b + c + d := by omega
  have h2 : b + (c + d) = b + c + d := by omega
  rw [h1, h2]

private lemma choose_strict_mono_step (s1 s2 s3 s4 : Nat)
    (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) (h34 : s3 ≤ s4) :
    Nat.choose (s3 + 2) 3 + Nat.choose (s2 + 1) 2 + s1 < Nat.choose (s4 + 3) 3 := by
  have hb1 : Nat.choose (s2 + 1) 2 + s1 < Nat.choose (s2 + 2) 2 := by
    have h : Nat.choose (s2 + 2) 2 = Nat.choose (s2 + 1) 1 + Nat.choose (s2 + 1) 2 :=
      Nat.choose_succ_succ (s2 + 1) 1
    rw [Nat.choose_one_right] at h; omega
  have hb2 : Nat.choose (s3 + 2) 3 + Nat.choose (s2 + 1) 2 + s1 < Nat.choose (s3 + 3) 3 := by
    have hmono : Nat.choose (s2 + 2) 2 ≤ Nat.choose (s3 + 2) 2 :=
      Nat.choose_le_choose 2 (by omega)
    have h : Nat.choose (s3 + 3) 3 = Nat.choose (s3 + 2) 2 + Nat.choose (s3 + 2) 3 :=
      Nat.choose_succ_succ (s3 + 2) 2
    omega
  have hmono3 : Nat.choose (s3 + 3) 3 ≤ Nat.choose (s4 + 3) 3 :=
    Nat.choose_le_choose 3 (by omega)
  omega

/-- `encode4 : ℕ⁴ → ℕ` is injective. -/
theorem encode4_injective :
    Function.Injective (fun p : Nat × Nat × Nat × Nat => encode4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  dsimp only at h
  rw [encode4_eq_choose, encode4_eq_choose] at h
  set s1 := d; set s2 := c + d; set s3 := b + c + d; set s4 := a + b + c + d
  set t1 := d'; set t2 := c' + d'; set t3 := b' + c' + d'; set t4 := a' + b' + c' + d'
  have hs4 : s4 = t4 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := choose_strict_mono_step s1 s2 s3 s4 (by omega) (by omega) (by omega)
      have h2 : Nat.choose (s4 + 4) 4 = Nat.choose (s4 + 3) 3 + Nat.choose (s4 + 3) 4 :=
        Nat.choose_succ_succ (s4 + 3) 3
      have h3 : Nat.choose (s4 + 4) 4 ≤ Nat.choose (t4 + 3) 4 :=
        Nat.choose_le_choose 4 (by omega)
      omega
    · have h1 := choose_strict_mono_step t1 t2 t3 t4 (by omega) (by omega) (by omega)
      have h2 : Nat.choose (t4 + 4) 4 = Nat.choose (t4 + 3) 3 + Nat.choose (t4 + 3) 4 :=
        Nat.choose_succ_succ (t4 + 3) 3
      have h3 : Nat.choose (t4 + 4) 4 ≤ Nat.choose (s4 + 3) 4 :=
        Nat.choose_le_choose 4 (by omega)
      omega
  have h' : Nat.choose (s3 + 2) 3 + Nat.choose (s2 + 1) 2 + s1 =
            Nat.choose (t3 + 2) 3 + Nat.choose (t2 + 1) 2 + t1 := by
    rw [hs4] at h; omega
  have hs3 : s3 = t3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb1 : Nat.choose (s2 + 1) 2 + s1 < Nat.choose (s2 + 2) 2 := by
        have hc : Nat.choose (s2 + 2) 2 = Nat.choose (s2 + 1) 1 + Nat.choose (s2 + 1) 2 :=
          Nat.choose_succ_succ (s2 + 1) 1
        rw [Nat.choose_one_right] at hc; omega
      have hmono : Nat.choose (s2 + 2) 2 ≤ Nat.choose (s3 + 2) 2 :=
        Nat.choose_le_choose 2 (by omega)
      have h2 : Nat.choose (s3 + 3) 3 = Nat.choose (s3 + 2) 2 + Nat.choose (s3 + 2) 3 :=
        Nat.choose_succ_succ (s3 + 2) 2
      have h3 : Nat.choose (s3 + 3) 3 ≤ Nat.choose (t3 + 2) 3 :=
        Nat.choose_le_choose 3 (by omega)
      omega
    · have hb1 : Nat.choose (t2 + 1) 2 + t1 < Nat.choose (t2 + 2) 2 := by
        have hc : Nat.choose (t2 + 2) 2 = Nat.choose (t2 + 1) 1 + Nat.choose (t2 + 1) 2 :=
          Nat.choose_succ_succ (t2 + 1) 1
        rw [Nat.choose_one_right] at hc; omega
      have hmono : Nat.choose (t2 + 2) 2 ≤ Nat.choose (t3 + 2) 2 :=
        Nat.choose_le_choose 2 (by omega)
      have h2 : Nat.choose (t3 + 3) 3 = Nat.choose (t3 + 2) 2 + Nat.choose (t3 + 2) 3 :=
        Nat.choose_succ_succ (t3 + 2) 2
      have h3 : Nat.choose (t3 + 3) 3 ≤ Nat.choose (s3 + 2) 3 :=
        Nat.choose_le_choose 3 (by omega)
      omega
  have h'' : Nat.choose (s2 + 1) 2 + s1 = Nat.choose (t2 + 1) 2 + t1 := by
    rw [hs3] at h'; omega
  have hs2 : s2 = t2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb1 : Nat.choose (s2 + 1) 2 + s1 < Nat.choose (s2 + 2) 2 := by
        have hc : Nat.choose (s2 + 2) 2 = Nat.choose (s2 + 1) 1 + Nat.choose (s2 + 1) 2 :=
          Nat.choose_succ_succ (s2 + 1) 1
        rw [Nat.choose_one_right] at hc; omega
      have h3 : Nat.choose (s2 + 2) 2 ≤ Nat.choose (t2 + 1) 2 :=
        Nat.choose_le_choose 2 (by omega)
      omega
    · have hb1 : Nat.choose (t2 + 1) 2 + t1 < Nat.choose (t2 + 2) 2 := by
        have hc : Nat.choose (t2 + 2) 2 = Nat.choose (t2 + 1) 1 + Nat.choose (t2 + 1) 2 :=
          Nat.choose_succ_succ (t2 + 1) 1
        rw [Nat.choose_one_right] at hc; omega
      have h3 : Nat.choose (t2 + 2) 2 ≤ Nat.choose (s2 + 1) 2 :=
        Nat.choose_le_choose 2 (by omega)
      omega
  have hs1 : s1 = t1 := by rw [hs2] at h''; omega
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  have hc : c = c' := by omega
  have hd : d = d' := by omega
  subst ha; subst hb; subst hc; subst hd; rfl

/-- Real monomial valuation indexed by `encode4`. -/
noncomputable def monVal4 (x y H K : ℝ) (k : Nat) : ℝ := by
  classical
  exact if h : ∃ p : Nat × Nat × Nat × Nat, encode4 p.1 p.2.1 p.2.2.1 p.2.2.2 = k then
    let p := Classical.choose h
    x ^ p.1 * y ^ p.2.1 * H ^ p.2.2.1 * K ^ p.2.2.2
  else 0

lemma monVal4_encode4 (x y H K : ℝ) (a b c d : Nat) :
    monVal4 x y H K (encode4 a b c d) = x ^ a * y ^ b * H ^ c * K ^ d := by
  have hex : ∃ p : Nat × Nat × Nat × Nat, encode4 p.1 p.2.1 p.2.2.1 p.2.2.2 = encode4 a b c d :=
    ⟨(a, b, c, d), rfl⟩
  unfold monVal4
  simp only [dif_pos hex]
  have hp : Classical.choose hex = (a, b, c, d) :=
    encode4_injective (Classical.choose_spec hex)
  rw [hp]

lemma monVal4_encode4_even (x y H K : ℝ) (m : Mon4) (heven : (m.2.2.1 + m.2.2.2) % 2 = 0) :
    monVal4 x y H K (encode4 m.1 m.2.1 m.2.2.1 m.2.2.2) =
      (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2 +
       x ^ m.1 * y ^ m.2.1 * (-H) ^ m.2.2.1 * (-K) ^ m.2.2.2) / 2 := by
  rw [monVal4_encode4, neg_pow H, neg_pow K]
  have hsign : (-1 : ℝ) ^ m.2.2.1 * (-1 : ℝ) ^ m.2.2.2 = 1 := by
    rw [← pow_add, Even.neg_one_pow (Nat.even_iff.mpr heven)]
  calc x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2
      = (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2 +
         ((-1 : ℝ) ^ m.2.2.1 * (-1 : ℝ) ^ m.2.2.2) *
           (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2)) / 2 := by rw [hsign]; ring
    _ = _ := by ring

lemma evalMon4_odd_avg_zero (x y H K : ℝ) (m : Mon4) (hodd : (m.2.2.1 + m.2.2.2) % 2 ≠ 0) :
    (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2 +
     x ^ m.1 * y ^ m.2.1 * (-H) ^ m.2.2.1 * (-K) ^ m.2.2.2) / 2 = 0 := by
  rw [neg_pow H, neg_pow K]
  have hsign : (-1 : ℝ) ^ m.2.2.1 * (-1 : ℝ) ^ m.2.2.2 = -1 := by
    rw [← pow_add, Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  calc (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2 +
        x ^ m.1 * y ^ m.2.1 * ((-1 : ℝ) ^ m.2.2.1 * H ^ m.2.2.1) *
          ((-1 : ℝ) ^ m.2.2.2 * K ^ m.2.2.2)) / 2
      = (1 + (-1 : ℝ) ^ m.2.2.1 * (-1 : ℝ) ^ m.2.2.2) *
          (x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2) / 2 := by ring
    _ = 0 := by rw [hsign]; ring

/-! ## 4. Generic 1D Polynomial & Bernstein Soundness -/

/-- Real evaluation of a univariate integer polynomial `[a₀, a₁, ...]`. -/
def evalPoly1 : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly1 cs x

lemma evalPoly1_eq_sum (a : List Int) (x : ℝ) :
    evalPoly1 a x = ∑ k ∈ Finset.range a.length, (a.getD k 0 : ℝ) * x ^ k := by
  induction a with
  | nil => simp [evalPoly1]
  | cons c cs ih =>
    simp only [evalPoly1, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, pow_zero, mul_one, ih, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring

lemma evalPoly1_polyAdd (a b : List Int) (x : ℝ) :
    evalPoly1 (polyAdd a b) x = evalPoly1 a x + evalPoly1 b x := by
  induction a generalizing b with
  | nil => simp [polyAdd, evalPoly1]
  | cons a0 as ih =>
    cases b with
    | nil => simp [polyAdd, evalPoly1]
    | cons b0 bs =>
      simp only [polyAdd, withInt_eq, evalPoly1, ih bs, Int.cast_add]
      ring

lemma evalPoly1_polyScale (c : Int) (a : List Int) (x : ℝ) :
    evalPoly1 (polyScale c a) x = (c : ℝ) * evalPoly1 a x := by
  induction a with
  | nil => simp [polyScale, evalPoly1]
  | cons a0 as ih =>
    simp only [polyScale, withInt_eq, evalPoly1, ih, Int.cast_mul]
    ring

lemma evalPoly1_polyMulLin (c0 c1 : Int) (a : List Int) (x : ℝ) :
    evalPoly1 (polyMulLin c0 c1 a) x = ((c0 : ℝ) + (c1 : ℝ) * x) * evalPoly1 a x := by
  unfold polyMulLin
  rw [evalPoly1_polyAdd, evalPoly1_polyScale]
  simp only [evalPoly1, Int.cast_zero, zero_add, evalPoly1_polyScale]
  ring

lemma evalPoly1_polySubAffine (lo span den : Int) {hden : (den : ℝ) ≠ 0} (a : List Int) (t : ℝ) :
    evalPoly1 (polySubAffine lo span den a) t =
      (den : ℝ) ^ (a.length - 1) * evalPoly1 a (((lo : ℝ) + (span : ℝ) * t) / (den : ℝ)) := by
  induction a with
  | nil => simp [polySubAffine, evalPoly1]
  | cons c rest ih =>
    cases rest with
    | nil => simp [polySubAffine, evalPoly1]
    | cons r0 rs =>
      simp only [polySubAffine, evalPoly1_polyAdd, evalPoly1_polyMulLin, withInt_eq, id,
        List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih]
      simp only [evalPoly1, mul_zero, add_zero, Int.cast_mul, intPow_cast]
      rw [pow_succ']
      field_simp [hden]

lemma evalPoly1_zerosList (n : Nat) (x : ℝ) : evalPoly1 (zerosList n) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zerosList, evalPoly1, ih]

lemma evalPoly1_addAtList (idx : Nat) (val : Int) (a : List Int) (hidx : idx < a.length) (x : ℝ) :
    evalPoly1 (addAtList idx val a) x = evalPoly1 a x + (val : ℝ) * x ^ idx := by
  induction a generalizing idx with
  | nil => simp at hidx
  | cons a0 as ih =>
    cases idx with
    | zero =>
      simp only [addAtList, withInt_eq, evalPoly1, pow_zero, mul_one, Int.cast_add]
      ring
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hidx
      simp only [addAtList, evalPoly1, ih k hidx, pow_succ']
      ring

lemma length_addAtList (idx : Nat) (val : Int) (a : List Int) :
    (addAtList idx val a).length = a.length := by
  induction a generalizing idx with
  | nil => simp [addAtList]
  | cons a0 as ih =>
    cases idx with
    | zero => simp [addAtList, withInt_eq]
    | succ k => simp [addAtList, ih k]

lemma length_zerosList (n : Nat) : (zerosList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zerosList, ih]

/-- Real evaluation of a degree-`n` Bernstein polynomial (`b.length = n + 1`). -/
def evalBernList (b : List Int) (t : ℝ) : ℝ :=
  match b with
  | [] => 0
  | _ :: rest =>
    let d := rest.length
    ∑ j ∈ Finset.range (d + 1),
      (b.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j)

private lemma lcmChooseAux_pos (d k acc : Nat) (hk : k ≤ d) (hacc : 0 < acc) :
    0 < lcmChooseAux d k acc := by
  induction k generalizing acc with
  | zero => simpa [lcmChooseAux] using hacc
  | succ k ih =>
    unfold lcmChooseAux
    refine ih (Nat.lcm acc (chooseNat d (k + 1))) (by omega) ?_
    have hch : 0 < chooseNat d (k + 1) := by
      rw [chooseNat_eq_choose]; exact Nat.choose_pos hk
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hacc.ne' hch.ne')

lemma lcmChoose_pos (d : Nat) : 0 < lcmChoose d :=
  lcmChooseAux_pos d d 1 le_rfl Nat.zero_lt_one

private lemma dvd_lcmChooseAux (d k acc : Nat) : acc ∣ lcmChooseAux d k acc := by
  induction k generalizing acc with
  | zero => exact dvd_refl _
  | succ k ih =>
    unfold lcmChooseAux
    exact dvd_trans (Nat.dvd_lcm_left acc _) (ih _)

private lemma choose_dvd_lcmChooseAux (d m k acc : Nat) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    chooseNat d k ∣ lcmChooseAux d m acc := by
  induction m generalizing acc with
  | zero => omega
  | succ m ih =>
    unfold lcmChooseAux
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact dvd_trans (Nat.dvd_lcm_right acc _) (dvd_lcmChooseAux d m _)
    · exact ih _ (by omega)

lemma choose_dvd_lcmChoose (d k : Nat) (hk : k ≤ d) : chooseNat d k ∣ lcmChoose d := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [chooseNat]
  · exact choose_dvd_lcmChooseAux d d k 1 hpos hk

private lemma length_scaleMonForBern (d L k : Nat) (a : List Int) :
    (scaleMonForBern d L k a).length = a.length := by
  induction a generalizing k with
  | nil => rfl
  | cons _ _ ih => simp [scaleMonForBern, withInt_eq, ih]

private lemma getD_scaleMonForBern (d L k0 j : Nat) (a : List Int) (hj : j < a.length) :
    (scaleMonForBern d L k0 a).getD j 0 =
      Int.ofNat (L / chooseNat d (k0 + j)) * a.getD j 0 := by
  induction a generalizing k0 j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [scaleMonForBern, withInt_eq]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      simp only [scaleMonForBern, withInt_eq, List.getD_cons_succ]
      rw [ih (k0 + 1) j hj]
      have : k0 + 1 + j = k0 + (j + 1) := by omega
      rw [this]

private lemma bernEntryAux_eq (j k0 : Nat) (w : List Int) (acc : Int) (hjk : j < k0 + w.length) :
    (bernEntryAux j k0 w acc : ℝ) =
      (acc : ℝ) + ∑ i ∈ Finset.range (j + 1 - k0),
        (Nat.choose j (k0 + i) : ℝ) * (w.getD i 0 : ℝ) := by
  induction w generalizing k0 acc with
  | nil =>
    simp only [List.length_nil, add_zero] at hjk
    have : j + 1 - k0 = 0 := by omega
    simp [bernEntryAux, this]
  | cons wk rest ih =>
    unfold bernEntryAux
    split_ifs with hlt
    · have hjk' : j < k0 := (blt_eq_true_iff _ _).mp hlt
      have : j + 1 - k0 = 0 := by omega
      simp [this]
    · have hle : k0 ≤ j := by
        by_contra hc
        have : Nat.blt j k0 = true := (blt_eq_true_iff _ _).mpr (by omega)
        exact hlt this
      have hsub : j + 1 - k0 = (j + 1 - (k0 + 1)) + 1 := by omega
      simp only [withInt_eq]
      rw [ih (k0 + 1) (acc + Int.ofNat (chooseNat j k0) * wk) (by simp at hjk; omega)]
      rw [hsub, Finset.sum_range_succ']
      simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, Int.cast_add, Int.cast_mul,
        Int.cast_natCast, chooseNat_eq_choose]
      have hshift : ∀ i, k0 + (i + 1) = k0 + 1 + i := fun i => by omega
      have hsum_eq :
          ∑ i ∈ Finset.range (j + 1 - (k0 + 1)),
            (Nat.choose j (k0 + 1 + i) : ℝ) * (rest.getD i 0 : ℝ) =
          ∑ i ∈ Finset.range (j + 1 - (k0 + 1)),
            (Nat.choose j (k0 + (i + 1)) : ℝ) * (rest.getD i 0 : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [hshift i]
      rw [hsum_eq]
      change (acc : ℝ) + ((Nat.choose j k0 : ℤ) : ℝ) * (wk : ℝ) + _ = _
      push_cast; ring

private lemma length_monToBernRows (w : List Int) (j n : Nat) :
    (monToBernRows w j n).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [monToBernRows, ih]

private lemma getD_monToBernRows (w : List Int) (j0 n idx : Nat) (hidx : idx < n) :
    (monToBernRows w j0 n).getD idx 0 = bernEntryAux (j0 + idx) 0 w 0 := by
  induction n generalizing j0 idx with
  | zero => omega
  | succ n ih =>
    cases idx with
    | zero => simp [monToBernRows]
    | succ idx =>
      simp only [monToBernRows, List.getD_cons_succ]
      rw [ih (j0 + 1) idx (by omega)]
      congr 1; omega

/-- Exact monomial-to-Bernstein identity for arbitrary degree `d = a.length - 1`:
`evalBernList (monToBern a) t = lcmChoose d * evalPoly1 a t`. -/
theorem evalBernList_monToBern (a : List Int) (t : ℝ) :
    evalBernList (monToBern a) t = (lcmChoose (a.length - 1) : ℝ) * evalPoly1 a t := by
  cases a with
  | nil => simp [monToBern, evalBernList, evalPoly1]
  | cons a0 rest =>
    set d := rest.length
    set L := lcmChoose d
    set w := scaleMonForBern d L 0 (a0 :: rest)
    have hw_len : w.length = d + 1 := by
      dsimp [w]; rw [length_scaleMonForBern]; simp [d]
    have hmb_eq : monToBern (a0 :: rest) = monToBernRows w 0 (d + 1) := rfl
    have hmb_cons : ∃ b0 brest, monToBern (a0 :: rest) = b0 :: brest ∧ brest.length = d := by
      rw [hmb_eq]
      refine ⟨bernEntryAux 0 0 w 0, monToBernRows w 1 d, rfl, length_monToBernRows w 1 d⟩
    obtain ⟨b0, brest, hmb_def, hbrest_len⟩ := hmb_cons
    have hLHS : evalBernList (monToBern (a0 :: rest)) t =
        ∑ j ∈ Finset.range (d + 1),
          ((monToBernRows w 0 (d + 1)).getD j 0 : ℝ) * (Nat.choose d j : ℝ) *
            t ^ j * (1 - t) ^ (d - j) := by
      rw [hmb_def]; unfold evalBernList; dsimp only; rw [hbrest_len, ← hmb_def, hmb_eq]
    rw [hLHS, evalPoly1_eq_sum]
    simp only [List.length_cons, Nat.add_sub_cancel]
    -- Expand each Bernstein entry `j` as a sum over `k ≤ j`.
    have hterm : ∀ j ∈ Finset.range (d + 1),
        ((monToBernRows w 0 (d + 1)).getD j 0 : ℝ) * (Nat.choose d j : ℝ) *
          t ^ j * (1 - t) ^ (d - j) =
        ∑ k ∈ Finset.range (d + 1),
          if k ≤ j then
            ((Nat.choose j k : ℝ) * (w.getD k 0 : ℝ)) * (Nat.choose d j : ℝ) *
              t ^ j * (1 - t) ^ (d - j)
          else 0 := by
      intro j hj
      have hjd : j < d + 1 := Finset.mem_range.mp hj
      rw [getD_monToBernRows w 0 (d + 1) j hjd, zero_add,
        bernEntryAux_eq j 0 w 0 (by omega)]
      simp only [Int.cast_zero, zero_add, Nat.sub_zero, zero_add]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      have hsub : Finset.range (j + 1) ⊆ Finset.range (d + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (d + 1)).filter (fun k => k ≤ j) = Finset.range (j + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hwk : (w.getD k 0 : ℝ) * (Nat.choose d k : ℝ) =
        (L : ℝ) * ((a0 :: rest).getD k 0 : ℝ) := by
      have hg := getD_scaleMonForBern d L 0 k (a0 :: rest) (by simp [d]; omega)
      dsimp [w]
      rw [hg, zero_add]
      simp only [Int.cast_mul, Int.cast_ofNat]
      have hdvd : chooseNat d k ∣ L := choose_dvd_lcmChoose d k hkd
      have hmul : (L / chooseNat d k) * chooseNat d k = L := Nat.div_mul_cancel hdvd
      have hmulR : ((L / chooseNat d k : Nat) : ℝ) * (Nat.choose d k : ℝ) = (L : ℝ) := by
        rw [← chooseNat_eq_choose]; exact_mod_cast hmul
      calc ((L / chooseNat d k : Nat) : ℝ) * ((a0 :: rest).getD k 0 : ℝ) * (Nat.choose d k : ℝ)
          = (((L / chooseNat d k : Nat) : ℝ) * (Nat.choose d k : ℝ)) * ((a0 :: rest).getD k 0 : ℝ) := by ring
        _ = (L : ℝ) * ((a0 :: rest).getD k 0 : ℝ) := by rw [hmulR]
    -- Reindex `j ∈ [k, d]` as `j = k + m` for `m ∈ range (d - k + 1)`.
    have hreidx :
        (∑ j ∈ Finset.range (d + 1),
          if k ≤ j then
            ((Nat.choose j k : ℝ) * (w.getD k 0 : ℝ)) * (Nat.choose d j : ℝ) *
              t ^ j * (1 - t) ^ (d - j)
          else 0) =
        ∑ m ∈ Finset.range (d - k + 1),
          ((w.getD k 0 : ℝ) * (Nat.choose d k : ℝ) * t ^ k) *
            ((Nat.choose (d - k) m : ℝ) * t ^ m * (1 - t) ^ (d - k - m)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2; omega
      · intro m hm
        refine ⟨k + m, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hch : Nat.choose d j * Nat.choose j k = Nat.choose d k * Nat.choose (d - k) (j - k) := by
          exact Nat.choose_mul (n := d) (k := j) (s := k) hj.2
        have hchR : (Nat.choose d j : ℝ) * (Nat.choose j k : ℝ) =
            (Nat.choose d k : ℝ) * (Nat.choose (d - k) (j - k) : ℝ) := by exact_mod_cast hch
        have hpow : t ^ j = t ^ k * t ^ (j - k) := by
          rw [← pow_add, Nat.add_sub_of_le hj.2]
        have hsub : d - j = d - k - (j - k) := by omega
        rw [hpow, hsub]
        calc ((Nat.choose j k : ℝ) * (w.getD k 0 : ℝ)) * (Nat.choose d j : ℝ) *
              (t ^ k * t ^ (j - k)) * (1 - t) ^ (d - k - (j - k))
            = (w.getD k 0 : ℝ) * ((Nat.choose d j : ℝ) * (Nat.choose j k : ℝ)) *
                t ^ k * t ^ (j - k) * (1 - t) ^ (d - k - (j - k)) := by ring
          _ = (w.getD k 0 : ℝ) * ((Nat.choose d k : ℝ) * (Nat.choose (d - k) (j - k) : ℝ)) *
                t ^ k * t ^ (j - k) * (1 - t) ^ (d - k - (j - k)) := by rw [hchR]
          _ = ((w.getD k 0 : ℝ) * (Nat.choose d k : ℝ) * t ^ k) *
                ((Nat.choose (d - k) (j - k) : ℝ) * t ^ (j - k) * (1 - t) ^ (d - k - (j - k))) := by ring
    rw [hreidx, ← Finset.mul_sum, hwk]
    have hbinom : (∑ m ∈ Finset.range (d - k + 1),
        (Nat.choose (d - k) m : ℝ) * t ^ m * (1 - t) ^ (d - k - m)) = 1 := by
      have h1 := add_pow t (1 - t) (d - k)
      rw [show t + (1 - t) = 1 by ring, one_pow] at h1
      calc ∑ m ∈ Finset.range (d - k + 1),
            (Nat.choose (d - k) m : ℝ) * t ^ m * (1 - t) ^ (d - k - m)
          = ∑ m ∈ Finset.range (d - k + 1),
            t ^ m * (1 - t) ^ (d - k - m) * (Nat.choose (d - k) m : ℝ) :=
              Finset.sum_congr rfl fun m _ => by ring
        _ = 1 := h1.symm
    rw [hbinom, mul_one]; ring

/-! ### De Casteljau Subdivision Identities -/

private lemma length_dcStep (b : List Int) : (dcStep b).length = b.length - 1 := by
  induction b with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b0 bs =>
      simp only [dcStep, withInt_eq, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      omega

private lemma getD_dcStep (b : List Int) (j : Nat) (hj : j + 1 < b.length) :
    (dcStep b).getD j 0 = b.getD j 0 + b.getD (j + 1) 0 := by
  induction b generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => simp at hj
    | cons b0 bs =>
      cases j with
      | zero => simp [dcStep, withInt_eq]
      | succ j =>
        have hj' : j + 1 < (b0 :: bs).length := by simp only [List.length_cons] at hj ⊢; omega
        simp only [dcStep, withInt_eq, List.getD_cons_succ]
        exact ih j hj'

private lemma dcStep_dropLast (b : List Int) :
    dcStep b.dropLast = (dcStep b).dropLast := by
  induction b with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b0 bs =>
      cases bs with
      | nil => simp [dcStep, withInt_eq]
      | cons c cs =>
        have h1 : (a :: b0 :: c :: cs).dropLast = a :: (b0 :: c :: cs).dropLast :=
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)
        have h2 : (b0 :: c :: cs).dropLast = b0 :: (c :: cs).dropLast :=
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)
        have h3 : dcStep (a :: b0 :: c :: cs) = (a + b0) :: dcStep (b0 :: c :: cs) := by
          simp [dcStep, withInt_eq]
        have hne : dcStep (b0 :: c :: cs) ≠ [] := by simp [dcStep, withInt_eq]
        rw [h1, h2, h3, List.dropLast_cons_of_ne_nil hne]
        simp only [dcStep, withInt_eq]
        congr 1
        rw [← h2, ih]
        simp [dcStep, withInt_eq]

private lemma length_dcLeftGo (k : Nat) (b : List Int) (hb : b.length = k + 1) :
    (dcLeftGo k b).length = k + 1 := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => simp at hb
    | cons a _ => simp [dcLeftGo]
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons a rest =>
      simp only [dcLeftGo, withInt_eq, List.length_cons]
      have hlen : (dcStep (a :: rest)).length = k + 1 := by
        rw [length_dcStep, hb]; omega
      rw [ih _ hlen]

private lemma dropLast_dcLeftGo (k : Nat) (b : List Int) (hb : b.length = k + 2) :
    (dcLeftGo (k + 1) b).dropLast = (dcLeftGo k b.dropLast).map (fun x => 2 * x) := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => simp at hb
    | cons a rest =>
      cases rest with
      | nil => simp at hb
      | cons b0 bs =>
        cases bs with
        | nil =>
          simp [dcLeftGo, dcStep, pow2Int, withInt_eq]
        | cons _ _ => simp at hb
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons a rest =>
      have hrest_ne : rest ≠ [] := by intro he; rw [he] at hb; simp at hb
      have hdrop : (a :: rest).dropLast = a :: rest.dropLast := List.dropLast_cons_of_ne_nil hrest_ne
      have hstep_len : (dcStep (a :: rest)).length = k + 2 := by
        rw [length_dcStep, hb]; omega
      have hne_tail : dcLeftGo (k + 1) (dcStep (a :: rest)) ≠ [] := by
        intro he
        have := length_dcLeftGo (k + 1) (dcStep (a :: rest)) hstep_len
        rw [he] at this; simp at this
      have hdl : dcLeftGo (k + 2) (a :: rest) =
          (pow2Int (k + 2) * a) :: dcLeftGo (k + 1) (dcStep (a :: rest)) := by
        simp [dcLeftGo, withInt_eq]
      have hdl2 : dcLeftGo (k + 1) (a :: rest.dropLast) =
          (pow2Int (k + 1) * a) :: dcLeftGo k (dcStep (a :: rest.dropLast)) := by
        simp [dcLeftGo, withInt_eq]
      rw [hdl, List.dropLast_cons_of_ne_nil hne_tail, hdrop, hdl2, List.map_cons]
      congr 1
      · have hp : pow2Int (k + 2) = 2 * pow2Int (k + 1) := by
          unfold pow2Int
          rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow, pow_succ']
          change ((2 * 2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ (k + 1) : ℕ) : ℤ)
          push_cast; rfl
        rw [hp]; ring
      · rw [ih (dcStep (a :: rest)) hstep_len, ← dcStep_dropLast, hdrop]

/-- Pascal split of a degree-`(d + 1)` Bernstein polynomial into `dropLast` and `tail`. -/
private lemma evalBernList_pascal (a : Int) (b0 : Int) (bs : List Int) (t : ℝ) :
    evalBernList (a :: b0 :: bs) t =
      (1 - t) * evalBernList (a :: b0 :: bs).dropLast t +
      t * evalBernList (b0 :: bs) t := by
  set d := bs.length
  set L := a :: b0 :: bs
  have hL_drop : L.dropLast = a :: (b0 :: bs).dropLast :=
    List.dropLast_cons_of_ne_nil (List.cons_ne_nil b0 bs)
  have hdrop_len : (b0 :: bs).dropLast.length = d := by
    rw [List.length_dropLast]; simp [d]
  have hLHS : evalBernList L t =
      ∑ j ∈ Finset.range (d + 2),
        (L.getD j 0 : ℝ) * (Nat.choose (d + 1) j : ℝ) * t ^ j * (1 - t) ^ (d + 1 - j) := by
    simp [L, d, evalBernList]
  have hR1 : evalBernList L.dropLast t =
      ∑ j ∈ Finset.range (d + 1),
        (L.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j) := by
    rw [hL_drop]; unfold evalBernList; dsimp only; rw [hdrop_len]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j < d + 1 := Finset.mem_range.mp hj
    have hgd : (a :: (b0 :: bs).dropLast).getD j 0 = L.getD j 0 := by
      rw [← hL_drop, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_dropLast, if_pos (by simp [L, d]; omega)]
    rw [hgd]
  have hR2 : evalBernList (b0 :: bs) t =
      ∑ j ∈ Finset.range (d + 1),
        (L.getD (j + 1) 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j) := by
    unfold evalBernList; rfl
  rw [hLHS, hR1, hR2, Finset.mul_sum, Finset.mul_sum]
  -- Split `range (d + 2)` into `j = 0`, `1 ≤ j ≤ d`, and `j = d + 1` using `C(d+1, j) = C(d, j) + C(d, j-1)`.
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : (L.getD (d + 1) 0 : ℝ) * (Nat.choose (d + 1) (d + 1) : ℝ) *
      t ^ (d + 1) * (1 - t) ^ (d + 1 - (d + 1)) =
      t * ((L.getD (d + 1) 0 : ℝ) * (Nat.choose d d : ℝ) * t ^ d * (1 - t) ^ (d - d)) := by
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, pow_succ']; ring
  have hfirst : (L.getD 0 0 : ℝ) * (Nat.choose (d + 1) 0 : ℝ) *
      t ^ 0 * (1 - t) ^ (d + 1 - 0) =
      (1 - t) * ((L.getD 0 0 : ℝ) * (Nat.choose d 0 : ℝ) * t ^ 0 * (1 - t) ^ (d - 0)) := by
    simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one, pow_succ']; ring
  rw [hlast, hfirst]
  have hmid :
      (∑ k ∈ Finset.range d,
        (L.getD (k + 1) 0 : ℝ) * (Nat.choose (d + 1) (k + 1) : ℝ) *
          t ^ (k + 1) * (1 - t) ^ (d + 1 - (k + 1))) =
      (∑ k ∈ Finset.range d,
        (1 - t) * ((L.getD (k + 1) 0 : ℝ) * (Nat.choose d (k + 1) : ℝ) *
          t ^ (k + 1) * (1 - t) ^ (d - (k + 1)))) +
      (∑ k ∈ Finset.range d,
        t * ((L.getD (k + 1) 0 : ℝ) * (Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd : k < d := Finset.mem_range.mp hk
    rw [Nat.choose_succ_succ d k, Nat.cast_add]
    have hp1 : (1 - t) ^ (d + 1 - (k + 1)) = (1 - t) * (1 - t) ^ (d - (k + 1)) := by
      have : d + 1 - (k + 1) = (d - (k + 1)) + 1 := by omega
      rw [this, pow_succ']
    have hp2 : d + 1 - (k + 1) = d - k := by omega
    have hpt : t ^ (k + 1) = t * t ^ k := pow_succ' t k
    calc (L.getD (k + 1) 0 : ℝ) * ((Nat.choose d k : ℝ) + (Nat.choose d (k + 1) : ℝ)) *
          t ^ (k + 1) * (1 - t) ^ (d + 1 - (k + 1))
        = (L.getD (k + 1) 0 : ℝ) * (Nat.choose d (k + 1) : ℝ) * t ^ (k + 1) *
            ((1 - t) * (1 - t) ^ (d - (k + 1))) +
          (L.getD (k + 1) 0 : ℝ) * (Nat.choose d k : ℝ) * (t * t ^ k) * (1 - t) ^ (d - k) := by
          rw [← hp1, ← hpt, hp2]; ring
      _ = _ := by ring
  rw [hmid]
  have hs1 : ∑ j ∈ Finset.range (d + 1),
      (1 - t) * ((L.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j)) =
      (∑ k ∈ Finset.range d,
        (1 - t) * ((L.getD (k + 1) 0 : ℝ) * (Nat.choose d (k + 1) : ℝ) *
          t ^ (k + 1) * (1 - t) ^ (d - (k + 1)))) +
      (1 - t) * ((L.getD 0 0 : ℝ) * (Nat.choose d 0 : ℝ) * t ^ 0 * (1 - t) ^ (d - 0)) :=
    Finset.sum_range_succ' _ d
  have hs2 : ∑ j ∈ Finset.range (d + 1),
      t * ((L.getD (j + 1) 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j)) =
      (∑ k ∈ Finset.range d,
        t * ((L.getD (k + 1) 0 : ℝ) * (Nat.choose d k : ℝ) * t ^ k * (1 - t) ^ (d - k))) +
      t * ((L.getD (d + 1) 0 : ℝ) * (Nat.choose d d : ℝ) * t ^ d * (1 - t) ^ (d - d)) :=
    Finset.sum_range_succ _ d
  rw [hs1, hs2]; ring

private lemma evalBernList_map_two (b : List Int) (t : ℝ) :
    evalBernList (b.map (fun x => 2 * x)) t = 2 * evalBernList b t := by
  cases b with
  | nil => simp [evalBernList]
  | cons x xs =>
    simp only [List.map_cons, evalBernList, List.length_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j < (x :: xs).length := by
      simp only [List.length_cons]; exact Finset.mem_range.mp hj
    have hgd : ((2 * x) :: xs.map (fun y => 2 * y)).getD j 0 = 2 * (x :: xs).getD j 0 := by
      rw [← List.map_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hjd]
      simp
    rw [hgd, Int.cast_mul, Int.cast_ofNat]; ring

private lemma evalBernList_half_step (a b0 : Int) (bs : List Int) (t : ℝ) :
    evalBernList (a :: b0 :: bs) (t / 2) =
      (1 - t) * evalBernList (a :: b0 :: bs).dropLast (t / 2) +
      (t / 2) * evalBernList (dcStep (a :: b0 :: bs)) (t / 2) := by
  rw [evalBernList_pascal a b0 bs (t / 2)]
  set L := a :: b0 :: bs
  set d := bs.length
  have hdrop : evalBernList L.dropLast (t / 2) =
      ∑ j ∈ Finset.range (d + 1),
        (L.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * (t / 2) ^ j * (1 - t / 2) ^ (d - j) := by
    have h1 : L.dropLast = a :: (b0 :: bs).dropLast :=
      List.dropLast_cons_of_ne_nil (List.cons_ne_nil b0 bs)
    rw [h1]; unfold evalBernList; dsimp only
    have hlen : (b0 :: bs).dropLast.length = d := by rw [List.length_dropLast]; simp [d]
    rw [hlen]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j < d + 1 := Finset.mem_range.mp hj
    rw [← h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_dropLast, if_pos (by simp [L, d]; omega)]
  have hstep : evalBernList (dcStep L) (t / 2) =
      ∑ j ∈ Finset.range (d + 1),
        ((L.getD j 0 : ℝ) + (L.getD (j + 1) 0 : ℝ)) *
          (Nat.choose d j : ℝ) * (t / 2) ^ j * (1 - t / 2) ^ (d - j) := by
    have hne : dcStep L = (a + b0) :: dcStep (b0 :: bs) := by simp [L, dcStep, withInt_eq]
    rw [hne]; unfold evalBernList; dsimp only
    have hlen : (dcStep (b0 :: bs)).length = d := by rw [length_dcStep]; simp [d]
    rw [hlen, ← hne]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j + 1 < L.length := by
      have := Finset.mem_range.mp hj; simp [L, d]; omega
    rw [getD_dcStep L j hjd, Int.cast_add]
  have htail : evalBernList (b0 :: bs) (t / 2) =
      ∑ j ∈ Finset.range (d + 1),
        (L.getD (j + 1) 0 : ℝ) * (Nat.choose d j : ℝ) * (t / 2) ^ j * (1 - t / 2) ^ (d - j) := by
    unfold evalBernList; rfl
  have hsum : evalBernList (dcStep L) (t / 2) =
      evalBernList L.dropLast (t / 2) + evalBernList (b0 :: bs) (t / 2) := by
    rw [hstep, hdrop, htail, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]; ring

private lemma evalBernList_dcLeftGo (k : Nat) (b : List Int) (hb : b.length = k + 1) (t : ℝ) :
    evalBernList (dcLeftGo k b) t = (2 : ℝ) ^ k * evalBernList b (t / 2) := by
  induction k generalizing b with
  | zero =>
    cases b with
    | nil => simp at hb
    | cons a rest =>
      cases rest with
      | nil => simp [dcLeftGo, evalBernList]
      | cons _ _ => simp at hb
  | succ k ih =>
    cases b with
    | nil => simp at hb
    | cons a rest =>
      cases rest with
      | nil => simp at hb
      | cons b0 bs =>
        set L := a :: b0 :: bs
        have hstep_len : (dcStep L).length = k + 1 := by
          rw [length_dcStep, hb]; omega
        have hdrop_len : L.dropLast.length = k + 1 := by
          rw [List.length_dropLast, hb]; omega
        -- `dcLeftGo (k + 1) L = (pow2Int (k+1) * a) :: dcLeftGo k (dcStep L)`
        have hne_tail : ∃ c0 cs, dcLeftGo k (dcStep L) = c0 :: cs := by
          cases h : dcLeftGo k (dcStep L) with
          | nil =>
            have := length_dcLeftGo k (dcStep L) hstep_len
            rw [h] at this; simp at this
          | cons c0 cs => exact ⟨c0, cs, rfl⟩
        obtain ⟨c0, cs, htail_eq⟩ := hne_tail
        have hdc_eq : dcLeftGo (k + 1) L = (pow2Int (k + 1) * a) :: c0 :: cs := by
          simp only [dcLeftGo, withInt_eq, htail_eq, L]
        rw [hdc_eq, evalBernList_pascal, ← hdc_eq, dropLast_dcLeftGo k L hb,
          evalBernList_map_two, ← htail_eq]
        rw [ih L.dropLast hdrop_len, ih (dcStep L) hstep_len]
        rw [evalBernList_half_step a b0 bs t]
        rw [pow_succ']
        ring

/-- Left-half de Casteljau identity: `evalBernList (dcLeft b) t = 2^(b.length - 1) * evalBernList b (t / 2)`. -/
theorem evalBernList_dcLeft (b : List Int) (t : ℝ) :
    evalBernList (dcLeft b) t = (2 : ℝ) ^ (b.length - 1) * evalBernList b (t / 2) := by
  cases b with
  | nil => simp [dcLeft, evalBernList]
  | cons a rest =>
    exact evalBernList_dcLeftGo rest.length (a :: rest) rfl t

/-- Reversal symmetry of Bernstein polynomials: `evalBernList b.reverse t = evalBernList b (1 - t)`. -/
lemma evalBernList_reverse (b : List Int) (t : ℝ) :
    evalBernList b.reverse t = evalBernList b (1 - t) := by
  cases b with
  | nil => simp [evalBernList]
  | cons a rest =>
    set L := a :: rest
    set d := rest.length
    have hrev_cons : ∃ r0 rs, L.reverse = r0 :: rs ∧ rs.length = d := by
      cases h : L.reverse with
      | nil =>
        have := congrArg List.length h
        simp [L] at this
      | cons r0 rs =>
        have := congrArg List.length h
        simp only [List.length_reverse, List.length_cons, L, d] at this
        exact ⟨r0, rs, rfl, by omega⟩
    obtain ⟨r0, rs, hrev_eq, hrs_len⟩ := hrev_cons
    have hLHS : evalBernList L.reverse t =
        ∑ j ∈ Finset.range (d + 1),
          (L.reverse.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * t ^ j * (1 - t) ^ (d - j) := by
      rw [hrev_eq]; unfold evalBernList; dsimp only; rw [hrs_len, ← hrev_eq]
    have hRHS : evalBernList L (1 - t) =
        ∑ j ∈ Finset.range (d + 1),
          (L.getD j 0 : ℝ) * (Nat.choose d j : ℝ) * (1 - t) ^ j * (1 - (1 - t)) ^ (d - j) := rfl
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun j _ => d - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2; omega
    · intro k hk; refine ⟨d - k, ?_, by simp only [Finset.mem_range] at hk; omega⟩
      simp only [Finset.mem_range] at hk ⊢; omega
    · intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hgd : L.reverse.getD j 0 = L.getD (d - j) 0 := by
        have hlen1 : j < L.reverse.length := by simp [L]; omega
        have hlen2 : d - j < L.length := by simp [L]; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2]
        simp only [Option.getD_some, List.getElem_reverse]
        have hidx_eq : L.length - 1 - j = d - j := by simp [L, d]
        simp only [hidx_eq]
      rw [hgd, Nat.choose_symm hjd, show 1 - (1 - t) = t by ring, show d - (d - j) = j by omega]
      ring

/-- Right-half de Casteljau identity: `evalBernList (dcRight b) t = 2^(b.length - 1) * evalBernList b ((1 + t) / 2)`. -/
theorem evalBernList_dcRight (b : List Int) (t : ℝ) :
    evalBernList (dcRight b) t = (2 : ℝ) ^ (b.length - 1) * evalBernList b ((1 + t) / 2) := by
  unfold dcRight
  rw [evalBernList_reverse, evalBernList_dcLeft, List.length_reverse, evalBernList_reverse]
  have : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  rw [this]

private lemma allIntNonneg_getD {b : List Int} (h : allIntNonneg b = true) (j : Nat) :
    (0 : ℝ) ≤ (b.getD j 0 : ℝ) := by
  induction b generalizing j with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := (band_eq_true_iff _ _).mp h
    cases j with
    | zero => simpa using intNonneg_sound hx
    | succ j => exact ih hxs j

lemma allIntNonneg_evalBernList {b : List Int} (h : allIntNonneg b = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ evalBernList b t := by
  cases b with
  | nil => simp [evalBernList]
  | cons x xs =>
    unfold evalBernList
    refine Finset.sum_nonneg fun j _ => ?_
    have hcoeff := allIntNonneg_getD h j
    have ht0 : 0 ≤ t := ht.1
    have h1mt : 0 ≤ 1 - t := by linarith [ht.2]
    positivity

/-- Soundness of `checkBTree`: if `checkBTree b tr = true`, then `evalBernList b t ≥ 0` on `[0, 1]`. -/
theorem checkBTree_sound :
    ∀ (tr : BTree) (b : List Int), checkBTree b tr = true →
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ evalBernList b t := by
  intro tr
  induction tr with
  | leaf =>
    intro b h t ht
    exact allIntNonneg_evalBernList h ht
  | split l r ihl ihr =>
    intro b h t ht
    unfold checkBTree at h
    rw [withIntList_eq] at h
    obtain ⟨hl, hr⟩ := (band_eq_true_iff _ _).mp h
    rw [withIntList_eq] at hr
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (b.length - 1) := by positivity
    rcases le_total t (1 / 2) with htL | htR
    · have hy : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hpos := ihl (dcLeft b) hl (2 * t) hy
      rw [evalBernList_dcLeft, show 2 * t / 2 = t by ring] at hpos
      exact nonneg_of_mul_nonneg_right hpos h2pos
    · have hy : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hpos := ihr (dcRight b) hr (2 * t - 1) hy
      rw [evalBernList_dcRight, show (1 + (2 * t - 1)) / 2 = t by ring] at hpos
      exact nonneg_of_mul_nonneg_right hpos h2pos

/-- Soundness of `checkPolyNonneg01`: if `checkPolyNonneg01 a tr = true`, then `evalPoly1 a t ≥ 0` on `[0, 1]`. -/
theorem checkPolyNonneg01_sound {a : List Int} {tr : BTree}
    (h : checkPolyNonneg01 a tr = true) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ evalPoly1 a t := by
  unfold checkPolyNonneg01 at h
  rw [withIntList_eq] at h
  intro t ht
  have hb := checkBTree_sound tr (monToBern a) h t ht
  rw [evalBernList_monToBern] at hb
  have hLpos : (0 : ℝ) < (lcmChoose (a.length - 1) : ℝ) := by exact_mod_cast lcmChoose_pos _
  exact nonneg_of_mul_nonneg_right hb hLpos

/-- Soundness of `checkPolyNonnegIcc`: if `checkPolyNonnegIcc lo hi den a tr = true` and `lo ≤ hi`,
then `evalPoly1 a x ≥ 0` for all `x ∈ [lo / den, hi / den]`. -/
theorem checkPolyNonnegIcc_sound {lo hi : Int} {den : Nat} {a : List Int} {tr : BTree}
    (h : checkPolyNonnegIcc lo hi den a tr = true) (hle : lo ≤ hi) :
    ∀ x ∈ Icc ((lo : ℝ) / (den : ℝ)) ((hi : ℝ) / (den : ℝ)), 0 ≤ evalPoly1 a x := by
  unfold checkPolyNonnegIcc at h
  obtain ⟨hden, hsub⟩ := (band_eq_true_iff _ _).mp h
  rw [withIntList_eq] at hsub
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hden
  have hdenI_ne : ((Int.ofNat den : Int) : ℝ) ≠ 0 := by
    change ((den : ℤ) : ℝ) ≠ 0; exact_mod_cast hden_pos.ne'
  intro x hx
  rcases eq_or_lt_of_le (show (lo : ℝ) ≤ (hi : ℝ) by exact_mod_cast hle) with heq | hlt
  · have hx_eq : x = ((lo : ℝ) + ((hi - lo : Int) : ℝ) * 0) / (den : ℝ) := by
      have : x = (lo : ℝ) / (den : ℝ) := le_antisymm (by rw [← heq] at hx; exact hx.2) hx.1
      rw [this]; ring
    have h0 := checkPolyNonneg01_sound hsub 0 ⟨le_rfl, zero_le_one⟩
    rw [evalPoly1_polySubAffine (hden := hdenI_ne)] at h0
    have hcast : ((Int.ofNat den : Int) : ℝ) = (den : ℝ) := by change ((den : ℤ) : ℝ) = _; simp
    rw [hcast, ← hx_eq] at h0
    exact nonneg_of_mul_nonneg_right h0 (pow_pos hden_pos _)
  · set t : ℝ := ((den : ℝ) * x - (lo : ℝ)) / ((hi : ℝ) - (lo : ℝ))
    have hspan : 0 < (hi : ℝ) - (lo : ℝ) := by linarith
    have ht0 : 0 ≤ t := by
      dsimp [t]; apply div_nonneg _ hspan.le
      have := (div_le_iff₀ hden_pos).mp hx.1; linarith
    have ht1 : t ≤ 1 := by
      dsimp [t]; rw [div_le_one hspan]
      have := (le_div_iff₀ hden_pos).mp hx.2; linarith
    have hpt := checkPolyNonneg01_sound hsub t ⟨ht0, ht1⟩
    rw [evalPoly1_polySubAffine (hden := hdenI_ne)] at hpt
    have hcast : ((Int.ofNat den : Int) : ℝ) = (den : ℝ) := by change ((den : ℤ) : ℝ) = _; simp
    rw [hcast, Int.cast_sub] at hpt
    have hxeq : ((lo : ℝ) + ((hi : ℝ) - (lo : ℝ)) * t) / (den : ℝ) = x := by
      dsimp [t]; field_simp [hden_pos.ne', hspan.ne']; ring
    rw [hxeq] at hpt
    exact nonneg_of_mul_nonneg_right hpt (pow_pos hden_pos _)

/-! ## 5. General `C C^T` and Diagonally-Dominant `R` Nonnegativity -/

/-- Sum `∑_i (dot r_i r_i) v_i² + 2 ∑_{i < j} (dot r_i r_j) v_i v_j`. -/
def quadCCT : List (List Int) → List ℝ → ℝ
  | rI :: rs, vI :: vs =>
    (dot rI rI : ℝ) * vI * vI +
      2 * vI * ((rs.zip vs).foldl (fun acc (rJ, vJ) => acc + (dot rI rJ : ℝ) * vJ) 0) +
      quadCCT rs vs
  | _, _ => 0

private lemma foldl_add_shift {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]
    ring

/-- Maximum row length in a list of integer rows. -/
def maxRowLen : List (List Int) → Nat
  | [] => 0
  | r :: rs => max r.length (maxRowLen rs)

/-- `k`-th column linear combination `∑_i r_{i, k} v_i`. -/
def colLinComb (k : Nat) : List (List Int) → List ℝ → ℝ
  | r :: rs, v :: vs => (r.getD k 0 : ℝ) * v + colLinComb k rs vs
  | _, _ => 0

private lemma zip_dot_sum (rI : List Int) (rs : List (List Int)) (vs : List ℝ)
    (K : Nat) (hK : rI.length ≤ K) :
    (rs.zip vs).foldl (fun acc (rJ, vJ) => acc + (dot rI rJ : ℝ) * vJ) 0 =
      ∑ k ∈ Finset.range K, (rI.getD k 0 : ℝ) * colLinComb k rs vs := by
  induction rs generalizing vs with
  | nil => simp [colLinComb]
  | cons rJ rs' ih =>
    cases vs with
    | nil => simp [colLinComb]
    | cons vJ vs' =>
      simp only [List.zip_cons_cons, List.foldl_cons, zero_add, colLinComb]
      rw [foldl_add_shift, ih vs', dot_eq_sum rI rJ K (le_trans (Nat.min_le_left _ _) hK),
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Exact sum-of-squares identity `quadCCT rows vals = ∑_{k < K} (colLinComb k rows vals)²`. -/
lemma quadCCT_eq_sum_sq (rows : List (List Int)) (vals : List ℝ) (K : Nat)
    (hK : maxRowLen rows ≤ K) :
    quadCCT rows vals = ∑ k ∈ Finset.range K, (colLinComb k rows vals) ^ 2 := by
  induction rows generalizing vals with
  | nil => simp [quadCCT, colLinComb]
  | cons rI rs ih =>
    cases vals with
    | nil => simp [quadCCT, colLinComb]
    | cons vI vs =>
      simp only [maxRowLen, Nat.max_le] at hK
      simp only [quadCCT, colLinComb]
      rw [ih vs hK.2, dot_eq_sum rI rI K (by simpa using hK.1), zip_dot_sum rI rs vs K hK.1]
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring

/-- Every `C C^T` quadratic form is unconditionally nonnegative. -/
theorem quadCCT_nonneg (rows : List (List Int)) (vals : List ℝ) :
    0 ≤ quadCCT rows vals := by
  rw [quadCCT_eq_sum_sq rows vals (maxRowLen rows) le_rfl]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Diagonally-dominant sparse symmetric quadratic form `∑ d_i v_i² + ∑_{(i,j,c) ∈ rOff} 2 c v_i v_j`. -/
def quadDiag (rDiag : List Int) (vals : List ℝ) : ℝ :=
  (rDiag.zip vals).foldl (fun acc (d, v) => acc + (d : ℝ) * v * v) 0

def quadOff (rOff : List (Nat × Nat × Int)) (vals : List ℝ) : ℝ :=
  rOff.foldl (fun acc (i, j, c) => acc + 2 * (c : ℝ) * vals.getD i 0 * vals.getD j 0) 0

private lemma rowAbsSum_eq (i : Nat) (rOff : List (Nat × Nat × Int)) (acc : Int) :
    (rowAbsSum i rOff acc : ℝ) =
      (acc : ℝ) + rOff.foldl (fun s (a, b, v) =>
        s + if a = i ∨ b = i then |(v : ℝ)| else 0) 0 := by
  induction rOff generalizing acc with
  | nil => simp [rowAbsSum]
  | cons e rest ih =>
    rcases e with ⟨a, b, v⟩
    simp only [rowAbsSum, List.foldl_cons, zero_add]
    rw [foldl_add_shift]
    by_cases hcond : a = i ∨ b = i
    · have hbool : Bool.or (Nat.beq a i) (Nat.beq b i) = true := by
        rcases hcond with rfl | rfl <;> simp
      rw [if_pos hbool, if_pos hcond, withInt_eq, ih (acc + intAbs v), Int.cast_add, intAbs_cast]
      ring
    · have hbool : Bool.or (Nat.beq a i) (Nat.beq b i) = false := by
        push Not at hcond
        simp [(beq_eq_false_iff _ _).mpr hcond.1, (beq_eq_false_iff _ _).mpr hcond.2]
      rw [if_neg (by simp [hbool]), if_neg hcond, ih acc]
      ring

private lemma quadOff_ge_neg_abs (rOff : List (Nat × Nat × Int)) (vals : List ℝ)
    (hbnd : checkOffBounds vals.length rOff = true) :
    -(∑ k ∈ Finset.range vals.length,
        (rowAbsSum k rOff 0 : ℝ) * vals.getD k 0 * vals.getD k 0) ≤
      quadOff rOff vals := by
  induction rOff with
  | nil => simp [quadOff, rowAbsSum]
  | cons e rest ih =>
    rcases e with ⟨i, j, c⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_bnd, hrest⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_bnd
    have hij' : i < j := (blt_eq_true_iff _ _).mp hij
    have hj' : j < vals.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < vals.length := lt_trans hij' hj'
    have hih := ih hrest
    -- Split `quadOff ((i,j,c) :: rest)`
    have hq_cons : quadOff ((i, j, c) :: rest) vals =
        2 * (c : ℝ) * vals.getD i 0 * vals.getD j 0 + quadOff rest vals := by
      unfold quadOff; simp only [List.foldl_cons, zero_add]
      rw [foldl_add_shift]
    -- Elementary AM-GM: `-|c| (vi² + vj²) ≤ 2 c vi vj`
    have hamgm : -(|(c : ℝ)| * vals.getD i 0 * vals.getD i 0 +
                  |(c : ℝ)| * vals.getD j 0 * vals.getD j 0) ≤
        2 * (c : ℝ) * vals.getD i 0 * vals.getD j 0 := by
      rcases le_total 0 (c : ℝ) with hc | hc
      · rw [abs_of_nonneg hc]
        nlinarith [mul_nonneg hc (sq_nonneg (vals.getD i 0 + vals.getD j 0))]
      · rw [abs_of_nonpos hc]
        nlinarith [mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg (vals.getD i 0 - vals.getD j 0))]
    -- Split `∑_k rowAbsSum k ((i,j,c) :: rest) * vk²`
    have hsum_split :
        (∑ k ∈ Finset.range vals.length,
          (rowAbsSum k ((i, j, c) :: rest) 0 : ℝ) * vals.getD k 0 * vals.getD k 0) =
        |(c : ℝ)| * vals.getD i 0 * vals.getD i 0 +
        |(c : ℝ)| * vals.getD j 0 * vals.getD j 0 +
        ∑ k ∈ Finset.range vals.length,
          (rowAbsSum k rest 0 : ℝ) * vals.getD k 0 * vals.getD k 0 := by
      have hrow : ∀ k : Nat,
          (rowAbsSum k ((i, j, c) :: rest) 0 : ℝ) =
          (if i = k ∨ j = k then |(c : ℝ)| else 0) + (rowAbsSum k rest 0 : ℝ) := by
        intro k
        rw [rowAbsSum_eq k ((i, j, c) :: rest) 0, rowAbsSum_eq k rest 0]
        simp only [Int.cast_zero, zero_add, List.foldl_cons]
        rw [foldl_add_shift]
      simp_rw [hrow, add_mul, Finset.sum_add_distrib]
      congr 1
      have hpair : ∑ k ∈ Finset.range vals.length,
          (if i = k ∨ j = k then |(c : ℝ)| else 0) * vals.getD k 0 * vals.getD k 0 =
          ∑ k ∈ ({i, j} : Finset Nat),
            (if i = k ∨ j = k then |(c : ℝ)| else 0) * vals.getD k 0 * vals.getD k 0 := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
          push Not at hnot
          rw [if_neg (by rintro (rfl | rfl) <;> [exact hnot.1 rfl; exact hnot.2 rfl])]
          ring
      rw [hpair, Finset.sum_pair (ne_of_lt hij')]
      simp
    rw [hq_cons, hsum_split]
    linarith

private lemma quadDiag_ge_rowAbs (rOff : List (Nat × Nat × Int)) (rDiag : List Int)
    (vals : List ℝ) (k0 : Nat)
    (hlen : rDiag.length = vals.length)
    (hdom : checkDiagDomRows rOff k0 rDiag = true) :
    ∑ idx ∈ Finset.range vals.length,
        (rowAbsSum (k0 + idx) rOff 0 : ℝ) * vals.getD idx 0 * vals.getD idx 0 ≤
      quadDiag rDiag vals := by
  induction rDiag generalizing vals k0 with
  | nil =>
    cases vals with
    | nil => simp [quadDiag]
    | cons _ _ => simp at hlen
  | cons d ds ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold checkDiagDomRows at hdom
      obtain ⟨hd, hds⟩ := (band_eq_true_iff _ _).mp hdom
      have hd' : (rowAbsSum k0 rOff 0 : ℝ) ≤ (d : ℝ) := intLe_sound hd
      have hq : quadDiag (d :: ds) (v :: vs) = (d : ℝ) * v * v + quadDiag ds vs := by
        unfold quadDiag; simp only [List.zip_cons_cons, List.foldl_cons, zero_add]
        rw [foldl_add_shift]
      rw [hq, List.length_cons, Finset.sum_range_succ']
      simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ]
      have hrest := ih vs (k0 + 1) hlen hds
      have hshift :
          ∑ idx ∈ Finset.range vs.length,
            (rowAbsSum (k0 + (idx + 1)) rOff 0 : ℝ) * vs.getD idx 0 * vs.getD idx 0 =
          ∑ idx ∈ Finset.range vs.length,
            (rowAbsSum (k0 + 1 + idx) rOff 0 : ℝ) * vs.getD idx 0 * vs.getD idx 0 :=
        Finset.sum_congr rfl fun idx _ => by rw [show k0 + (idx + 1) = k0 + 1 + idx by omega]
      rw [hshift]
      have h0 : (rowAbsSum k0 rOff 0 : ℝ) * v * v ≤ (d : ℝ) * v * v := by
        have hv2 : 0 ≤ v * v := mul_self_nonneg v
        nlinarith
      linarith

/-- Any diagonally-dominant sparse symmetric quadratic form `R` is nonnegative. -/
theorem quadDiagDom_nonneg {rDiag : List Int} {rOff : List (Nat × Nat × Int)} {vals : List ℝ}
    (hlen : rDiag.length = vals.length)
    (hdom : checkDiagDom rDiag rOff = true) :
    0 ≤ quadDiag rDiag vals + quadOff rOff vals := by
  unfold checkDiagDom at hdom
  obtain ⟨hbnd, hrows⟩ := (band_eq_true_iff _ _).mp hdom
  rw [hlen] at hbnd
  have h1 := quadOff_ge_neg_abs rOff vals hbnd
  have h2 := quadDiag_ge_rowAbs rOff rDiag vals 0 hlen hrows
  simp only [zero_add] at h2
  linarith

/-! ## 6. Universal `TwoPointValid` Construction from `Δ_r F ≥ 0` + 4 Corners -/

/-- **Universal Subsolution Lift (used by both `PolySOS` and `SqrtIdealSOS`):**
If `F : ℝ → ℝ → ℝ` is bounded on `[0, 1]²`, satisfies `0 ≤ twoPtOp r F a b h k` on `[0, 1]⁴`
(for `|r| ≤ 1`), and satisfies the 4 corner bounds `F 0 0 ≤ 0`, `F 0 1 ≤ 0`, `F 1 0 ≤ 0`,
`F 1 1 ≤ 1`, then `Φ a b := max (F a b) (max 0 (a + b - 1))` satisfies `TwoPointValid r Φ`. -/
theorem twoPointValid_of_twoPtOp_and_corners {r : ℝ} (hr : |r| ≤ 1)
    {F : ℝ → ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |F a b| ≤ M)
    (h2pt : ∀ a b h k : ℝ,
      a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      0 ≤ twoPtOp r F a b h k)
    (hc00 : F 0 0 ≤ 0) (hc01 : F 0 1 ≤ 0) (hc10 : F 1 0 ≤ 0) (hc11 : F 1 1 ≤ 1) :
    TwoPointValid r (fun a b => max (F a b) (max 0 (a + b - 1))) := by
  -- Separate convexity from `twoPtOp ≥ 0` + boundedness via `convexOn_Icc_of_midpoint_bounded`.
  have hconvL : ∀ b ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun a => F a b) := by
    intro b hb
    refine convexOn_Icc_of_midpoint_bounded hM (fun a ha => hbd a ha b hb) ?_
    intro x hx y hy
    have h := h2pt ((x + y) / 2) b ((x - y) / 2) 0
      (by convert hx using 1; ring) (by convert hy using 1; ring)
      (by simpa using hb) (by simpa using hb)
    rw [twoPtOp_zero_k, show (x + y) / 2 + (x - y) / 2 = x by ring,
      show (x + y) / 2 - (x - y) / 2 = y by ring] at h
    linarith
  have hconvR : ∀ a ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun b => F a b) := by
    intro a ha
    refine convexOn_Icc_of_midpoint_bounded hM (fun b hb => hbd a ha b hb) ?_
    intro x hx y hy
    have h := h2pt a ((x + y) / 2) 0 ((x - y) / 2)
      (by simpa using ha) (by simpa using ha)
      (by convert hx using 1; ring) (by convert hy using 1; ring)
    rw [twoPtOp_zero_h, show (x + y) / 2 + (x - y) / 2 = x by ring,
      show (x + y) / 2 - (x - y) / 2 = y by ring] at h
    linarith
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- Deduce all 4 edges and interior upper bound `F a b ≤ a * b ≤ 1`.
  have hF0b : ∀ b ∈ Icc (0 : ℝ) 1, F 0 b ≤ 0 := fun b hb => by
    have hc := (hconvR 0 h01).2 h01 h11 (by linarith [hb.2] : 0 ≤ 1 - b) hb.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    nlinarith [hb.1, hb.2]
  have hFa0 : ∀ a ∈ Icc (0 : ℝ) 1, F a 0 ≤ 0 := fun a ha => by
    have hc := (hconvL 0 h01).2 h01 h11 (by linarith [ha.2] : 0 ≤ 1 - a) ha.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    nlinarith [ha.1, ha.2]
  have hF1b : ∀ b ∈ Icc (0 : ℝ) 1, F 1 b ≤ b := fun b hb => by
    have hc := (hconvR 1 h11).2 h01 h11 (by linarith [hb.2] : 0 ≤ 1 - b) hb.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    nlinarith [hb.1, hb.2]
  have hFa1 : ∀ a ∈ Icc (0 : ℝ) 1, F a 1 ≤ a := fun a ha => by
    have hc := (hconvL 1 h11).2 h01 h11 (by linarith [ha.2] : 0 ≤ 1 - a) ha.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    nlinarith [ha.1, ha.2]
  have hFab : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, F a b ≤ 1 := fun a ha b hb => by
    have hc := (hconvL b hb).2 h01 h11 (by linarith [ha.2] : 0 ≤ 1 - a) ha.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    have h0 := hF0b b hb
    have h1 := hF1b b hb
    nlinarith [ha.1, ha.2, hb.1, hb.2]
  refine
    { mem_Icc := fun a ha b hb =>
        ⟨le_trans (le_max_left 0 (a + b - 1)) (le_max_right _ _),
         max_le (hFab a ha b hb) (max_le zero_le_one (by linarith [ha.2, hb.2]))⟩
      zero_left := fun b hb => by
        have hm : max (0 : ℝ) (0 + b - 1) = 0 := max_eq_left (by linarith [hb.2])
        rw [hm]; exact max_eq_right (hF0b b hb)
      zero_right := fun a ha => by
        have hm : max (0 : ℝ) (a + 0 - 1) = 0 := max_eq_left (by linarith [ha.2])
        rw [hm]; exact max_eq_right (hFa0 a ha)
      one_left := fun b hb => by
        have hm : max (0 : ℝ) (1 + b - 1) = b := by
          rw [show (1 : ℝ) + b - 1 = b by ring]; exact max_eq_right hb.1
        rw [hm]; exact max_eq_right (hF1b b hb)
      one_right := fun a ha => by
        have hm : max (0 : ℝ) (a + 1 - 1) = a := by
          rw [show a + (1 : ℝ) - 1 = a by ring]; exact max_eq_right ha.1
        rw [hm]; exact max_eq_right (hFa1 a ha)
      twoPt_nonneg := ?_ }
  intro a b h k hahp hahm hbkp hbkm
  have hr' := abs_le.mp hr
  have hw1 : 0 ≤ (1 + r) / 4 := by linarith
  have hw2 : 0 ≤ (1 - r) / 4 := by linarith
  set Φ : ℝ → ℝ → ℝ := fun u v => max (F u v) (max 0 (u + v - 1))
  have hmon : ∀ G : ℝ → ℝ → ℝ, (∀ u v, G u v ≤ Φ u v) →
      ((1 + r) / 4) * (G (a + h) (b + k) + G (a - h) (b - k)) +
      ((1 - r) / 4) * (G (a + h) (b - k) + G (a - h) (b + k)) ≤
      ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
      ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) := by
    intro G hG
    gcongr <;> apply hG
  have hL_ge_F : F a b ≤
      ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
      ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) := by
    have hF := h2pt a b h k hahp hahm hbkp hbkm
    unfold twoPtOp at hF
    have := hmon F (fun u v => le_max_left _ _)
    linarith
  have hL_ge_0 : (0 : ℝ) ≤
      ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
      ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) := by
    have h1 := hmon (fun _ _ => (0 : ℝ)) (fun u v => le_trans (le_max_left 0 _) (le_max_right _ _))
    linarith
  have hL_ge_aff : a + b - 1 ≤
      ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
      ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) := by
    have h1 := hmon (fun u v => u + v - 1) (fun u v => le_trans (le_max_right 0 _) (le_max_right _ _))
    have hid : ((1 + r) / 4) * ((a + h + (b + k) - 1) + (a - h + (b - k) - 1)) +
        ((1 - r) / 4) * ((a + h + (b - k) - 1) + (a - h + (b + k) - 1)) = a + b - 1 := by ring
    linarith
  unfold twoPtOp
  have hmax : Φ a b ≤
      ((1 + r) / 4) * (Φ (a + h) (b + k) + Φ (a - h) (b - k)) +
      ((1 - r) / 4) * (Φ (a + h) (b - k) + Φ (a - h) (b + k)) :=
    max_le hL_ge_F (max_le hL_ge_0 hL_ge_aff)
  linarith

/-! ## 7. Exact 4D `PolySOS` Soundness -/

/-- Real evaluation of `P_xy(x, y) = ∑_{(i,j,c)} c x^i y^j` (before dividing by `pDen`). -/
def evalPolyXY (pTerms : List (Nat × Nat × Int)) (x y : ℝ) : ℝ :=
  pTerms.foldl (fun acc (i, j, c) => acc + (c : ℝ) * x ^ i * y ^ j) 0

/-- Real evaluation of `P(a, b) = (1 / pDen) * P_xy(2a - 1, 2b - 1)`. -/
noncomputable def evalPolyAB (pTerms : List (Nat × Nat × Int)) (pDen : Nat) (a b : ℝ) : ℝ :=
  evalPolyXY pTerms (2 * a - 1) (2 * b - 1) / (pDen : ℝ)

/-- Certified 2-point subsolution `Φ(a, b) = max(P(a, b), max(0, a + b - 1))`. -/
noncomputable def polyPhi (cert : PolySOSCert) (a b : ℝ) : ℝ :=
  max (evalPolyAB cert.pTerms cert.pDen a b) (max 0 (a + b - 1))

private lemma evalCornerPoly_eq (pTerms : List (Nat × Nat × Int)) (cx cy : Int) :
    (evalCornerPoly pTerms cx cy : ℝ) = evalPolyXY pTerms (cx : ℝ) (cy : ℝ) := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (acc : Int),
      ((l.foldl (fun (a : Int) (i, j, c) => withInt (a + c * intPow cx i * intPow cy j) id) acc : Int) : ℝ) =
      l.foldl (fun a (i, j, c) => a + (c : ℝ) * (cx : ℝ) ^ i * (cy : ℝ) ^ j) (acc : ℝ) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons t ts ih =>
      intro acc
      rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [withInt_eq, id, ih]
      simp [intPow_cast]
  simpa [evalCornerPoly, evalPolyXY] using hgen pTerms 0

private lemma evalPolyXY_bounded (pTerms : List (Nat × Nat × Int)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      |evalPolyXY pTerms x y| ≤ M := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (init : ℝ),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
        |l.foldl (fun acc (i, j, c) => acc + (c : ℝ) * x ^ i * y ^ j) init| ≤ M := by
    intro l
    induction l with
    | nil =>
      intro init
      exact ⟨|init|, abs_nonneg _, fun _ _ _ _ => le_rfl⟩
    | cons t ts ih =>
      intro init
      rcases t with ⟨i, j, c⟩
      obtain ⟨M0, hM0, hts⟩ := ih 0
      refine ⟨|init| + |(c : ℝ)| + M0, by positivity, fun x hx y hy => ?_⟩
      simp only [List.foldl_cons]
      have hsh := foldl_add_shift ts (fun (p : Nat × Nat × Int) => (p.2.2 : ℝ) * x ^ p.1 * y ^ p.2.1)
        (init + (c : ℝ) * x ^ i * y ^ j)
      rw [hsh]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      have hy1 : |y| ≤ 1 := abs_le.mpr hy
      have hterm : |(c : ℝ) * x ^ i * y ^ j| ≤ |(c : ℝ)| := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow]
        have hxi : |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        have hyj : |y| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg y) hy1
        have hxy : |x| ^ i * |y| ^ j ≤ 1 := mul_le_one₀ hxi (pow_nonneg (abs_nonneg y) j) hyj
        calc |(c : ℝ)| * |x| ^ i * |y| ^ j = |(c : ℝ)| * (|x| ^ i * |y| ^ j) := by ring
          _ ≤ |(c : ℝ)| * 1 := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
          _ = |(c : ℝ)| := mul_one _
      have hts0 := hts x hx y hy
      calc |init + (c : ℝ) * x ^ i * y ^ j +
              ts.foldl (fun acc (p : Nat × Nat × Int) => acc + (p.2.2 : ℝ) * x ^ p.1 * y ^ p.2.1) 0|
          ≤ |init + (c : ℝ) * x ^ i * y ^ j| +
            |ts.foldl (fun acc (p : Nat × Nat × Int) => acc + (p.2.2 : ℝ) * x ^ p.1 * y ^ p.2.1) 0| :=
              abs_add_le _ _
        _ ≤ |init| + |(c : ℝ) * x ^ i * y ^ j| + M0 := by
              have hab := abs_add_le init ((c : ℝ) * x ^ i * y ^ j)
              exact add_le_add hab hts0
        _ ≤ |init| + |(c : ℝ)| + M0 := by linarith
  exact hgen pTerms 0

/-- Real evaluation of `Lin4` forms and sparse 4D polynomials. -/
def evalLin4 (l : Lin4) (x y H K : ℝ) : ℝ :=
  match l with
  | .xpH  => 1 + x + H
  | .xmH  => 1 - x - H
  | .xpNH => 1 + x - H
  | .xmNH => 1 - x + H
  | .ypK  => 1 + y + K
  | .ymK  => 1 - y - K
  | .ypNK => 1 + y - K
  | .ymNK => 1 - y + K

def evalMon4 (m : Mon4) (x y H K : ℝ) : ℝ :=
  x ^ m.1 * y ^ m.2.1 * H ^ m.2.2.1 * K ^ m.2.2.2

def evalSparse4 (p : List (Mon4 × Int)) (x y H K : ℝ) : ℝ :=
  p.foldl (fun acc (m, c) => acc + (c : ℝ) * evalMon4 m x y H K) 0

lemma evalLin4_nonneg (l : Lin4) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalLin4 l (2 * a - 1) (2 * b - 1) (2 * h) (2 * k) := by
  cases l <;> unfold evalLin4 <;>
    linarith [hahp.1, hahp.2, hahm.1, hahm.2, hbkp.1, hbkp.2, hbkm.1, hbkm.2]

private lemma evalSparse4_lin4Terms (l : Lin4) (x y H K : ℝ) :
    evalSparse4 (lin4Terms l) x y H K = evalLin4 l x y H K := by
  cases l <;> simp [lin4Terms, evalSparse4, evalMon4, evalLin4] <;> ring

private lemma evalSparse4_addTerm (m : Mon4) (c : Int) (p : List (Mon4 × Int)) (x y H K : ℝ) :
    evalSparse4 (addTermSparse4 m c p) x y H K =
      evalSparse4 p x y H K + (c : ℝ) * evalMon4 m x y H K := by
  induction p with
  | nil =>
    unfold addTermSparse4
    split_ifs with h0
    · simp [evalSparse4, intEq_sound h0]
    · simp [evalSparse4]
  | cons t ts ih =>
    rcases t with ⟨m', c'⟩
    unfold addTermSparse4
    by_cases heq : (m == m') = true
    · rw [if_pos heq]
      have hm : m = m' := beq_iff_eq.mp heq
      subst hm
      dsimp only
      by_cases hsum : intEq (c + c') 0 = true
      · rw [if_pos hsum]
        have hs : c + c' = 0 := intEq_sound hsum
        have hc' : (c' : ℝ) + (c : ℝ) = 0 := by exact_mod_cast (add_comm c' c ▸ hs)
        have hcons : evalSparse4 ((m, c') :: ts) x y H K =
            (c' : ℝ) * evalMon4 m x y H K + evalSparse4 ts x y H K := by
          unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
        rw [hcons]
        linear_combination -hc' * evalMon4 m x y H K
      · rw [if_neg hsum]
        have h1 : evalSparse4 ((m, c + c') :: ts) x y H K =
            ((c + c' : Int) : ℝ) * evalMon4 m x y H K + evalSparse4 ts x y H K := by
          unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
        have h2 : evalSparse4 ((m, c') :: ts) x y H K =
            (c' : ℝ) * evalMon4 m x y H K + evalSparse4 ts x y H K := by
          unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
        rw [h1, h2]; push_cast; ring
    · rw [if_neg heq]
      have h1 : evalSparse4 ((m', c') :: addTermSparse4 m c ts) x y H K =
          (c' : ℝ) * evalMon4 m' x y H K + evalSparse4 (addTermSparse4 m c ts) x y H K := by
        unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      have h2 : evalSparse4 ((m', c') :: ts) x y H K =
          (c' : ℝ) * evalMon4 m' x y H K + evalSparse4 ts x y H K := by
        unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      rw [h1, h2, ih]; ring

private lemma evalSparse4_mul (p q : List (Mon4 × Int)) (x y H K : ℝ) :
    evalSparse4 (mulSparse4 p q) x y H K =
      evalSparse4 p x y H K * evalSparse4 q x y H K := by
  have hinner : ∀ (m1 : Mon4) (c1 : Int) (q' acc : List (Mon4 × Int)),
      evalSparse4 (q'.foldl (fun a (m2, c2) => addTermSparse4 (mulMon4 m1 m2) (c1 * c2) a) acc) x y H K =
        evalSparse4 acc x y H K + (c1 : ℝ) * evalMon4 m1 x y H K * evalSparse4 q' x y H K := by
    intro m1 c1 q'
    induction q' with
    | nil => intro acc; simp [evalSparse4]
    | cons t ts ih =>
      intro acc; rcases t with ⟨m2, c2⟩
      simp only [List.foldl_cons]
      rw [ih, evalSparse4_addTerm]
      have hmul : evalMon4 (mulMon4 m1 m2) x y H K = evalMon4 m1 x y H K * evalMon4 m2 x y H K := by
        unfold mulMon4 evalMon4; simp only [pow_add]; ring
      have hq : evalSparse4 ((m2, c2) :: ts) x y H K =
          (c2 : ℝ) * evalMon4 m2 x y H K + evalSparse4 ts x y H K := by
        unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      rw [hmul, hq, Int.cast_mul]; ring
  have houter : ∀ (p' acc : List (Mon4 × Int)),
      evalSparse4 (p'.foldl (fun a (m1, c1) =>
        q.foldl (fun a2 (m2, c2) => addTermSparse4 (mulMon4 m1 m2) (c1 * c2) a2) a) acc) x y H K =
        evalSparse4 acc x y H K + evalSparse4 p' x y H K * evalSparse4 q x y H K := by
    intro p'
    induction p' with
    | nil => intro acc; simp [evalSparse4]
    | cons t ts ih =>
      intro acc; rcases t with ⟨m1, c1⟩
      simp only [List.foldl_cons]
      rw [ih, hinner]
      have hp : evalSparse4 ((m1, c1) :: ts) x y H K =
          (c1 : ℝ) * evalMon4 m1 x y H K + evalSparse4 ts x y H K := by
        unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      rw [hp]; ring
  unfold mulSparse4
  rw [houter p []]
  simp [evalSparse4]

lemma evalSparse4_expandLin4Prod (ls : List Lin4) (x y H K : ℝ) :
    evalSparse4 (expandLin4Prod ls) x y H K =
      (ls.map (fun l => evalLin4 l x y H K)).prod := by
  induction ls with
  | nil => simp [expandLin4Prod, evalSparse4, evalMon4]
  | cons l ls ih =>
    simp only [expandLin4Prod, List.map_cons, List.prod_cons]
    rw [evalSparse4_mul, evalSparse4_lin4Terms, ih]

lemma evalSparse4_expandLin4Prod_nonneg (ls : List Lin4) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalSparse4 (expandLin4Prod ls) (2 * a - 1) (2 * b - 1) (2 * h) (2 * k) := by
  rw [evalSparse4_expandLin4Prod]
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (evalLin4_nonneg l hahp hahm hbkp hbkm) ih

/-! ### Exact Binomial Identity for `addLhsDelta` -/

private lemma addDeltaTermQ_sound {d : Nat} (rNum rDen c_scaled : Int) (i j p q : Nat)
    (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (addDeltaTermQ rNum rDen c_scaled i j p q st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (addDeltaTermQ rNum rDen c_scaled i j p q st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 +
      (c_scaled : ℝ) * ∑ q' ∈ Finset.range (q + 1),
        if (p = 0 ∧ q' = 0) then 0
        else if p % 2 = 0 ∧ q' % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j q' : ℝ) *
            x ^ (i - p) * y ^ (j - q') * H ^ p * K ^ q'
        else if p % 2 = 1 ∧ q' % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j q' : ℝ) *
            x ^ (i - p) * y ^ (j - q') * H ^ p * K ^ q'
        else 0 := by
  induction q with
  | zero =>
    unfold addDeltaTermQ at hok ⊢
    simp only [zero_add, Finset.sum_range_one]
    by_cases hcond : Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) = true
    · rw [if_pos hcond] at hok ⊢
      obtain ⟨hpe, hp0⟩ := Bool.and_eq_true_iff.mp hcond
      have hpe' : p % 2 = 0 := (beq_eq_true_iff _ _).mp hpe
      have hp0' : 0 < p := (blt_eq_true_iff _ _).mp hp0
      obtain ⟨hst, hev⟩ := evalTree_addChecked (monVal4 x y H K) _ _ st hok
      refine ⟨hst, ?_⟩
      rw [hev, monVal4_encode4, if_neg (by omega), if_pos ⟨hpe', trivial⟩]
      simp only [Int.cast_mul, chooseNat_eq_choose, Nat.choose_zero_right,
        Nat.cast_one, Nat.sub_zero, pow_zero, mul_one]
      change evalTree (monVal4 x y H K) 0 1 st.1 +
          (c_scaled : ℝ) * (rDen : ℝ) * ((Nat.choose i p : ℤ) : ℝ) * (x ^ (i - p) * y ^ j * H ^ p) = _
      push_cast; ring
    · rw [if_neg hcond] at hok ⊢
      refine ⟨hok, ?_⟩
      have hnot : ¬ (p % 2 = 0 ∧ 0 < p) := by
        intro ⟨h1, h2⟩
        apply hcond
        rw [Bool.and_eq_true_iff]
        exact ⟨(beq_eq_true_iff _ _).mpr h1, (blt_eq_true_iff _ _).mpr h2⟩
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hodd : p % 2 ≠ 0 := by omega
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  | succ q ih =>
    set st1 := addDeltaTermQ rNum rDen c_scaled i j p q st
    have hstep : st1.2 = true ∧
        evalTree (monVal4 x y H K) 0 1 (addDeltaTermQ rNum rDen c_scaled i j p (q + 1) st).1 =
        evalTree (monVal4 x y H K) 0 1 st1.1 +
        (c_scaled : ℝ) * (
          if (p = 0 ∧ q + 1 = 0) then 0
          else if p % 2 = 0 ∧ (q + 1) % 2 = 0 then
            (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j (q + 1) : ℝ) *
              x ^ (i - p) * y ^ (j - (q + 1)) * H ^ p * K ^ (q + 1)
          else if p % 2 = 1 ∧ (q + 1) % 2 = 1 then
            (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j (q + 1) : ℝ) *
              x ^ (i - p) * y ^ (j - (q + 1)) * H ^ p * K ^ (q + 1)
          else 0) := by
      unfold addDeltaTermQ at hok ⊢
      dsimp only at hok ⊢
      set pOdd := Nat.beq (Nat.mod p 2) 1
      set qOdd := Nat.beq (Nat.mod (q + 1) 2) 1
      by_cases hev : Bool.and (!pOdd) (!qOdd) = true
      · rw [if_pos hev] at hok ⊢
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hev
        have hp0 : p % 2 = 0 := by
          have h1' : Nat.beq (Nat.mod p 2) 1 = false := by
            cases h : pOdd <;> simp_all [pOdd]
          have := (beq_eq_false_iff _ _).mp h1'; change p % 2 ≠ 1 at this; omega
        have hq0 : (q + 1) % 2 = 0 := by
          have h2' : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by
            cases h : qOdd <;> simp_all [qOdd]
          have := (beq_eq_false_iff _ _).mp h2'; change (q + 1) % 2 ≠ 1 at this; omega
        obtain ⟨hst1, hev1⟩ := evalTree_addChecked (monVal4 x y H K) _ _ st1 hok
        refine ⟨hst1, ?_⟩
        rw [hev1, monVal4_encode4, if_neg (by omega), if_pos ⟨hp0, hq0⟩]
        simp only [Int.cast_mul, chooseNat_eq_choose]
        change evalTree (monVal4 x y H K) 0 1 st1.1 +
            (c_scaled : ℝ) * (rDen : ℝ) * (((Nat.choose i p * Nat.choose j (q + 1) : ℕ) : ℤ) : ℝ) *
              (x ^ (i - p) * y ^ (j - (q + 1)) * H ^ p * K ^ (q + 1)) = _
        push_cast; ring
      · rw [if_neg hev] at hok ⊢
        by_cases hodd : Bool.and pOdd qOdd = true
        · rw [if_pos hodd] at hok ⊢
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hodd
          have hp1 : p % 2 = 1 := (beq_eq_true_iff _ _).mp h1
          have hq1 : (q + 1) % 2 = 1 := (beq_eq_true_iff _ _).mp h2
          obtain ⟨hst1, hev1⟩ := evalTree_addChecked (monVal4 x y H K) _ _ st1 hok
          refine ⟨hst1, ?_⟩
          rw [hev1, monVal4_encode4, if_neg (by omega), if_neg (by omega), if_pos ⟨hp1, hq1⟩]
          simp only [Int.cast_mul, chooseNat_eq_choose]
          change evalTree (monVal4 x y H K) 0 1 st1.1 +
              (c_scaled : ℝ) * (rNum : ℝ) * (((Nat.choose i p * Nat.choose j (q + 1) : ℕ) : ℤ) : ℝ) *
                (x ^ (i - p) * y ^ (j - (q + 1)) * H ^ p * K ^ (q + 1)) = _
          push_cast; ring
        · rw [if_neg hodd] at hok ⊢
          refine ⟨hok, ?_⟩
          have hn1 : ¬ (p % 2 = 0 ∧ (q + 1) % 2 = 0) := by
            rintro ⟨h1, h2⟩
            apply hev
            have hp_f : pOdd = false := (beq_eq_false_iff (Nat.mod p 2) 1).mpr (by change p % 2 ≠ 1; omega)
            have hq_f : qOdd = false := (beq_eq_false_iff (Nat.mod (q + 1) 2) 1).mpr (by change (q + 1) % 2 ≠ 1; omega)
            rw [hp_f, hq_f]; rfl
          have hn2 : ¬ (p % 2 = 1 ∧ (q + 1) % 2 = 1) := by
            rintro ⟨h1, h2⟩
            apply hodd
            have hp_t : pOdd = true := (beq_eq_true_iff (Nat.mod p 2) 1).mpr h1
            have hq_t : qOdd = true := (beq_eq_true_iff (Nat.mod (q + 1) 2) 1).mpr h2
            rw [hp_t, hq_t]; rfl
          rw [if_neg (by omega), if_neg hn1, if_neg hn2]; ring
    obtain ⟨hst, hprev⟩ := ih hstep.1
    refine ⟨hst, ?_⟩
    rw [hstep.2, hprev]
    rw [Finset.sum_range_succ (n := q + 1)]
    ring

private lemma addDeltaTermP_sound {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat)
    (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (addDeltaTermP rNum rDen c_scaled i j p st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (addDeltaTermP rNum rDen c_scaled i j p st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 +
      (c_scaled : ℝ) * ∑ p' ∈ Finset.range (p + 1), ∑ q' ∈ Finset.range (j + 1),
        if (p' = 0 ∧ q' = 0) then 0
        else if p' % 2 = 0 ∧ q' % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
            x ^ (i - p') * y ^ (j - q') * H ^ p' * K ^ q'
        else if p' % 2 = 1 ∧ q' % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p' : ℝ) * (Nat.choose j q' : ℝ) *
            x ^ (i - p') * y ^ (j - q') * H ^ p' * K ^ q'
        else 0 := by
  induction p with
  | zero =>
    simpa [addDeltaTermP, Finset.sum_range_one] using
      addDeltaTermQ_sound rNum rDen c_scaled i j 0 j x y H K st hok
  | succ p ih =>
    unfold addDeltaTermP at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hst1, hq⟩ := addDeltaTermQ_sound rNum rDen c_scaled i j (p + 1) j x y H K _ hok
    obtain ⟨hst, hp⟩ := ih hst1
    refine ⟨hst, ?_⟩
    rw [hq, hp]
    rw [Finset.sum_range_succ (n := p + 1)]
    ring

/-- Exact algebraic identity matching the even/odd binomial sum to `rDen * twoPtOp (rNum/rDen)` on a monomial `x^i y^j`. -/
private lemma monomial_twoPtOp_binomial (rNum rDen : ℝ) (i j : Nat) (x y H K : ℝ) :
    ((rDen + rNum) / 4) * ((x + H) ^ i * (y + K) ^ j + (x - H) ^ i * (y - K) ^ j) +
    ((rDen - rNum) / 4) * ((x + H) ^ i * (y - K) ^ j + (x - H) ^ i * (y + K) ^ j) -
    rDen * (x ^ i * y ^ j) =
    ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
      if (p = 0 ∧ q = 0) then 0
      else if p % 2 = 0 ∧ q % 2 = 0 then
        rDen * (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q
      else if p % 2 = 1 ∧ q % 2 = 1 then
        rNum * (Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q
      else 0 := by
  have hexp : ∀ (s1 s2 : ℝ),
      (x + s1 * H) ^ i * (y + s2 * K) ^ j =
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (s1 ^ p * s2 ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q) := by
    intro s1 s2
    rw [add_comm x (s1 * H), add_pow, add_comm y (s2 * K), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_pow, mul_pow]; ring
  have hpp := hexp 1 1
  have hmm := hexp (-1) (-1)
  have hpm := hexp 1 (-1)
  have hmp := hexp (-1) 1
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hpp hmm hpm hmp
  rw [hpp, hmm, hpm, hmp]
  -- Combine all 4 double sums into one double sum!
  have hcomb :
      ((rDen + rNum) / 4) *
        ((∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            ((1 : ℝ) ^ p * (1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
              x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q)) +
         (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
              x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q))) +
      ((rDen - rNum) / 4) *
        ((∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            ((1 : ℝ) ^ p * (-1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
              x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q)) +
         (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
            ((-1 : ℝ) ^ p * (1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
              x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q))) =
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        (if p % 2 = 0 ∧ q % 2 = 0 then rDen
         else if p % 2 = 1 ∧ q % 2 = 1 then rNum else 0) *
        ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
          x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hcoeff :
        ((rDen + rNum) / 4) * ((1 : ℝ) ^ p * (1 : ℝ) ^ q + (-1 : ℝ) ^ p * (-1 : ℝ) ^ q) +
        ((rDen - rNum) / 4) * ((1 : ℝ) ^ p * (-1 : ℝ) ^ q + (-1 : ℝ) ^ p * (1 : ℝ) ^ q) =
        if p % 2 = 0 ∧ q % 2 = 0 then rDen
        else if p % 2 = 1 ∧ q % 2 = 1 then rNum else 0 := by
      rcases Nat.even_or_odd p with hp | hp <;> rcases Nat.even_or_odd q with hq | hq
      · rw [hp.neg_one_pow, hq.neg_one_pow, if_pos ⟨Nat.even_iff.mp hp, Nat.even_iff.mp hq⟩]; ring
      · rw [hp.neg_one_pow, hq.neg_one_pow, if_neg (by have := Nat.odd_iff.mp hq; omega),
          if_neg (by have := Nat.even_iff.mp hp; omega)]; ring
      · rw [hp.neg_one_pow, hq.neg_one_pow, if_neg (by have := Nat.odd_iff.mp hp; omega),
          if_neg (by have := Nat.even_iff.mp hq; omega)]; ring
      · rw [hp.neg_one_pow, hq.neg_one_pow, if_neg (by have := Nat.odd_iff.mp hp; omega),
          if_pos ⟨Nat.odd_iff.mp hp, Nat.odd_iff.mp hq⟩]; ring
    calc ((rDen + rNum) / 4) *
          (((1 : ℝ) ^ p * (1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q) +
           ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q)) +
         ((rDen - rNum) / 4) *
          (((1 : ℝ) ^ p * (-1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q) +
           ((-1 : ℝ) ^ p * (1 : ℝ) ^ q) * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q))
        = (((rDen + rNum) / 4) * ((1 : ℝ) ^ p * (1 : ℝ) ^ q + (-1 : ℝ) ^ p * (-1 : ℝ) ^ q) +
           ((rDen - rNum) / 4) * ((1 : ℝ) ^ p * (-1 : ℝ) ^ q + (-1 : ℝ) ^ p * (1 : ℝ) ^ q)) *
          ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q) := by ring
      _ = _ := by rw [hcoeff]
  rw [hcomb]
  -- Subtract the `(p, q) = (0, 0)` term `rDen * x^i * y^j`.
  have h00 : rDen * (x ^ i * y ^ j) =
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (j + 1),
        if (p = 0 ∧ q = 0) then
          rDen * ((Nat.choose i p : ℝ) * (Nat.choose j q : ℝ) *
            x ^ (i - p) * y ^ (j - q) * H ^ p * K ^ q)
        else 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro q _ hq; rw [if_neg (by tauto)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ => if_neg (by tauto)
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h
  rw [h00, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h0 : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h0; simp
  · rw [if_neg h0, if_neg h0, sub_zero]
    split_ifs <;> ring

private lemma addLhsDelta_sound {d : Nat} (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) (x y H K : ℝ)
    (st : IntTree d × Bool) (hok : (addLhsDelta rNum rDen lhsScale pTerms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (addLhsDelta rNum rDen lhsScale pTerms st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 +
      (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (x + H) (y + K) + evalPolyXY pTerms (x - H) (y - K)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY pTerms (x + H) (y - K) + evalPolyXY pTerms (x - H) (y + K)) -
        (rDen : ℝ) * evalPolyXY pTerms x y) := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (st0 : IntTree d × Bool),
      (l.foldl (fun acc (i, j, c) =>
        withInt (Int.ofNat lhsScale * c) fun cs => addDeltaTermP rNum (Int.ofNat rDen) cs i j i acc) st0).2 = true →
      st0.2 = true ∧
      evalTree (monVal4 x y H K) 0 1
        (l.foldl (fun acc (i, j, c) =>
          withInt (Int.ofNat lhsScale * c) fun cs => addDeltaTermP rNum (Int.ofNat rDen) cs i j i acc) st0).1 =
      evalTree (monVal4 x y H K) 0 1 st0.1 +
      (lhsScale : ℝ) * (
        (((rDen : ℝ) + (rNum : ℝ)) / 4) *
          (evalPolyXY l (x + H) (y + K) + evalPolyXY l (x - H) (y - K)) +
        (((rDen : ℝ) - (rNum : ℝ)) / 4) *
          (evalPolyXY l (x + H) (y - K) + evalPolyXY l (x - H) (y + K)) -
        (rDen : ℝ) * evalPolyXY l x y) := by
    intro l
    induction l with
    | nil => intro st0 h; exact ⟨h, by simp [evalPolyXY]⟩
    | cons t ts ih =>
      intro st0 h
      rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons] at h ⊢
      dsimp only at h ⊢
      rw [withInt_eq] at h ⊢
      obtain ⟨hst1, hts⟩ := ih _ h
      obtain ⟨hst0, ht⟩ := addDeltaTermP_sound rNum (Int.ofNat rDen) (Int.ofNat lhsScale * c) i j i x y H K st0 hst1
      refine ⟨hst0, ?_⟩
      rw [hts, ht]
      have hbin := monomial_twoPtOp_binomial (rNum : ℝ) (rDen : ℝ) i j x y H K
      have hrD : ((Int.ofNat rDen : Int) : ℝ) = (rDen : ℝ) := by change ((rDen : ℤ) : ℝ) = _; simp
      have hlS : ((Int.ofNat lhsScale : Int) : ℝ) = (lhsScale : ℝ) := by change ((lhsScale : ℤ) : ℝ) = _; simp
      rw [hrD, ← hbin]
      have hcons : ∀ (u v : ℝ),
          evalPolyXY ((i, j, c) :: ts) u v = (c : ℝ) * u ^ i * v ^ j + evalPolyXY ts u v := by
        intro u v; unfold evalPolyXY; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      rw [hcons (x + H) (y + K), hcons (x - H) (y - K), hcons (x + H) (y - K),
        hcons (x - H) (y + K), hcons x y, Int.cast_mul, hlS]
      ring
  exact hgen pTerms st hok

/-! ### Exact Even-Part Evaluation for `subPolySOSBlock` -/

private lemma addEvenMultMon_sound {d : Nat} (multPoly : List (Mon4 × Int)) (mon : Mon4)
    (coeff : Int) (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (addEvenMultMon multPoly mon coeff st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (addEvenMultMon multPoly mon coeff st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 +
      (coeff : ℝ) *
        (evalSparse4 multPoly x y H K * evalMon4 mon x y H K +
         evalSparse4 multPoly x y (-H) (-K) * evalMon4 mon x y (-H) (-K)) / 2 := by
  unfold addEvenMultMon at hok ⊢
  split_ifs at hok ⊢ with h0
  · have hc0 : coeff = 0 := intEq_sound h0
    exact ⟨hok, by simp [hc0]⟩
  · simp only [withInt_eq] at hok ⊢
    have hgen : ∀ (mp : List (Mon4 × Int)) (st0 : IntTree d × Bool),
        (mp.foldl (fun acc t =>
          if Nat.beq (((mulMon4 mon t.1).2.2.1 + (mulMon4 mon t.1).2.2.2) % 2) 0 then
            IntTree.addChecked (encode4 (mulMon4 mon t.1).1 (mulMon4 mon t.1).2.1
              (mulMon4 mon t.1).2.2.1 (mulMon4 mon t.1).2.2.2) (coeff * t.2) acc
          else acc) st0).2 = true →
        st0.2 = true ∧
        evalTree (monVal4 x y H K) 0 1
          (mp.foldl (fun acc t =>
            if Nat.beq (((mulMon4 mon t.1).2.2.1 + (mulMon4 mon t.1).2.2.2) % 2) 0 then
              IntTree.addChecked (encode4 (mulMon4 mon t.1).1 (mulMon4 mon t.1).2.1
                (mulMon4 mon t.1).2.2.1 (mulMon4 mon t.1).2.2.2) (coeff * t.2) acc
            else acc) st0).1 =
        evalTree (monVal4 x y H K) 0 1 st0.1 +
        (coeff : ℝ) *
          (evalSparse4 mp x y H K * evalMon4 mon x y H K +
           evalSparse4 mp x y (-H) (-K) * evalMon4 mon x y (-H) (-K)) / 2 := by
      intro mp
      induction mp with
      | nil => intro st0 h; exact ⟨h, by simp [evalSparse4]⟩
      | cons t ts ih =>
        intro st0 h
        rcases t with ⟨mm, mc⟩
        rw [List.foldl_cons] at h ⊢
        dsimp only at h ⊢
        obtain ⟨hst1, hts⟩ := ih _ h
        have hmp_cons : ∀ (H' K' : ℝ),
            evalSparse4 ((mm, mc) :: ts) x y H' K' =
              (mc : ℝ) * evalMon4 mm x y H' K' + evalSparse4 ts x y H' K' := by
          intro H' K'; unfold evalSparse4; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
        have hmul_mon : ∀ (H' K' : ℝ),
            evalMon4 mm x y H' K' * evalMon4 mon x y H' K' =
              evalMon4 (mulMon4 mon mm) x y H' K' := by
          intro H' K'; unfold evalMon4 mulMon4; simp only [pow_add]; ring
        set m := mulMon4 mon mm
        by_cases hev : Nat.beq ((m.2.2.1 + m.2.2.2) % 2) 0 = true
        · rw [if_pos hev] at hst1 hts ⊢
          have hev' : (m.2.2.1 + m.2.2.2) % 2 = 0 := (beq_eq_true_iff _ _).mp hev
          obtain ⟨hst0, hadd⟩ := evalTree_addChecked (monVal4 x y H K) _ _ st0 hst1
          refine ⟨hst0, ?_⟩
          rw [hts, hadd, monVal4_encode4_even x y H K m hev', hmp_cons H K, hmp_cons (-H) (-K)]
          have h1 := hmul_mon H K
          have h2 := hmul_mon (-H) (-K)
          unfold evalMon4 at h1 h2 ⊢
          simp only [Int.cast_mul]
          linear_combination -((coeff : ℝ) * (mc : ℝ) / 2) * h1 - ((coeff : ℝ) * (mc : ℝ) / 2) * h2
        · rw [if_neg hev] at hst1 hts ⊢
          have hodd' : (m.2.2.1 + m.2.2.2) % 2 ≠ 0 := by
            intro h0; exact hev ((beq_eq_true_iff _ _).mpr h0)
          refine ⟨hst1, ?_⟩
          rw [hts, hmp_cons H K, hmp_cons (-H) (-K)]
          have h1 := hmul_mon H K
          have h2 := hmul_mon (-H) (-K)
          have hzero := evalMon4_odd_avg_zero x y H K m hodd'
          unfold evalMon4 at h1 h2 ⊢
          linear_combination -((coeff : ℝ) * (mc : ℝ) / 2) * h1 -
            ((coeff : ℝ) * (mc : ℝ) / 2) * h2 - (coeff : ℝ) * (mc : ℝ) * hzero
    exact hgen multPoly st hok

private lemma subCCTInner_sound {d : Nat} (multPoly : List (Mon4 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon4) (rs : List (List Int)) (ms : List Mon4)
    (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (subCCTInner multPoly cScale rowI monI rs ms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (subCCTInner multPoly cScale rowI monI rs ms st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 -
      (cScale : ℝ) * (
        evalSparse4 multPoly x y H K *
          (2 * evalMon4 monI x y H K *
            ((rs.zip (ms.map (fun m => evalMon4 m x y H K))).foldl
              (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0)) +
        evalSparse4 multPoly x y (-H) (-K) *
          (2 * evalMon4 monI x y (-H) (-K) *
            ((rs.zip (ms.map (fun m => evalMon4 m x y (-H) (-K)))).foldl
              (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0))) / 2 := by
  induction rs generalizing ms st with
  | nil => exact ⟨hok, by simp [subCCTInner]⟩
  | cons rowJ rs' ih =>
    cases ms with
    | nil => exact ⟨hok, by simp [subCCTInner]⟩
    | cons monJ ms' =>
      simp only [subCCTInner, withInt_eq, id] at hok ⊢
      obtain ⟨hst1, hrest⟩ := ih ms' _ hok
      obtain ⟨hst0, hstep⟩ := addEvenMultMon_sound multPoly (mulMon4 monI monJ)
        (-(2 * cScale * dot rowI rowJ)) x y H K st hst1
      refine ⟨hst0, ?_⟩
      rw [hrest, hstep]
      have hmul : ∀ (H' K' : ℝ),
          evalMon4 (mulMon4 monI monJ) x y H' K' =
            evalMon4 monI x y H' K' * evalMon4 monJ x y H' K' := by
        intro H' K'; unfold evalMon4 mulMon4; simp only [pow_add]; ring
      have hfold : ∀ (H' K' : ℝ),
          (((rowJ :: rs').zip ((monJ :: ms').map (fun m => evalMon4 m x y H' K'))).foldl
            (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0) =
          (dot rowI rowJ : ℝ) * evalMon4 monJ x y H' K' +
          ((rs'.zip (ms'.map (fun m => evalMon4 m x y H' K'))).foldl
            (fun acc (rJ, vJ) => acc + (dot rowI rJ : ℝ) * vJ) 0) := by
        intro H' K'
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
        rw [foldl_add_shift]
      rw [hmul H K, hmul (-H) (-K), hfold H K, hfold (-H) (-K)]
      push_cast; ring

private lemma subCCTAndDiag_sound {d : Nat} (multPoly : List (Mon4 × Int)) (cScale rScale : Int)
    (rows : List (List Int)) (rDiag : List Int) (ms : List Mon4)
    (hlen1 : rows.length = ms.length) (hlen2 : rDiag.length = ms.length)
    (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (subCCTAndDiag multPoly cScale rScale rows rDiag ms st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (subCCTAndDiag multPoly cScale rScale rows rDiag ms st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 -
      (evalSparse4 multPoly x y H K *
        ((cScale : ℝ) * quadCCT rows (ms.map (fun m => evalMon4 m x y H K)) +
         (rScale : ℝ) * quadDiag rDiag (ms.map (fun m => evalMon4 m x y H K))) +
       evalSparse4 multPoly x y (-H) (-K) *
        ((cScale : ℝ) * quadCCT rows (ms.map (fun m => evalMon4 m x y (-H) (-K))) +
         (rScale : ℝ) * quadDiag rDiag (ms.map (fun m => evalMon4 m x y (-H) (-K))))) / 2 := by
  induction rows generalizing rDiag ms st with
  | nil =>
    cases ms with
    | nil =>
      cases rDiag with
      | nil => exact ⟨hok, by simp [subCCTAndDiag, quadCCT, quadDiag]⟩
      | cons _ _ => simp at hlen2
    | cons _ _ => simp at hlen1
  | cons rowI rs ih =>
    cases rDiag with
    | nil => cases ms <;> simp at hlen1 hlen2
    | cons dI ds =>
      cases ms with
      | nil => simp at hlen1
      | cons monI ms' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen1 hlen2
        simp only [subCCTAndDiag, withInt_eq, id] at hok ⊢
        obtain ⟨hst2, hrest⟩ := ih ds ms' hlen1 hlen2 _ hok
        obtain ⟨hst1, hinner⟩ := subCCTInner_sound multPoly cScale rowI monI rs ms' x y H K _ hst2
        obtain ⟨hst0, hdiag⟩ := addEvenMultMon_sound multPoly (mulMon4 monI monI)
          (-(cScale * dot rowI rowI + rScale * dI)) x y H K st hst1
        refine ⟨hst0, ?_⟩
        rw [hrest, hinner, hdiag]
        have hmul : ∀ (H' K' : ℝ),
            evalMon4 (mulMon4 monI monI) x y H' K' =
              evalMon4 monI x y H' K' * evalMon4 monI x y H' K' := by
          intro H' K'; unfold evalMon4 mulMon4; simp only [pow_add]; ring
        have hqd : ∀ (H' K' : ℝ),
            quadDiag (dI :: ds) ((monI :: ms').map (fun m => evalMon4 m x y H' K')) =
              (dI : ℝ) * evalMon4 monI x y H' K' * evalMon4 monI x y H' K' +
              quadDiag ds (ms'.map (fun m => evalMon4 m x y H' K')) := by
          intro H' K'; unfold quadDiag
          simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons, zero_add]
          rw [foldl_add_shift]
        rw [hmul H K, hmul (-H) (-K), hqd H K, hqd (-H) (-K)]
        simp only [List.map_cons, quadCCT]
        push_cast; ring

private lemma subROff_sound {d : Nat} (multPoly : List (Mon4 × Int)) (rScale : Int)
    (basis : List Mon4) (rOff : List (Nat × Nat × Int))
    (hbnd : checkOffBounds basis.length rOff = true)
    (x y H K : ℝ) (st : IntTree d × Bool)
    (hok : (subROff multPoly rScale basis rOff st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 x y H K) 0 1 (subROff multPoly rScale basis rOff st).1 =
      evalTree (monVal4 x y H K) 0 1 st.1 -
      (evalSparse4 multPoly x y H K *
        ((rScale : ℝ) * quadOff rOff (basis.map (fun m => evalMon4 m x y H K))) +
       evalSparse4 multPoly x y (-H) (-K) *
        ((rScale : ℝ) * quadOff rOff (basis.map (fun m => evalMon4 m x y (-H) (-K))))) / 2 := by
  induction rOff generalizing st with
  | nil => exact ⟨hok, by simp [subROff, quadOff]⟩
  | cons e rest ih =>
    rcases e with ⟨i, j, v⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_b, hrest_b⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_b
    have hj' : j < basis.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < basis.length := lt_trans ((blt_eq_true_iff _ _).mp hij) hj'
    unfold subROff at hok ⊢
    rw [List.foldl_cons] at hok ⊢
    dsimp only at hok ⊢
    rw [withInt_eq, id] at hok ⊢
    obtain ⟨hst1, hrest⟩ := ih hrest_b _ hok
    unfold subROff at hrest
    obtain ⟨hst0, hstep⟩ := addEvenMultMon_sound multPoly
      (mulMon4 (getMon4D basis i) (getMon4D basis j)) (-(2 * rScale * v)) x y H K st hst1
    refine ⟨hst0, ?_⟩
    rw [hrest, hstep]
    have hget : ∀ (idx : Nat) (hidx : idx < basis.length) (H' K' : ℝ),
        evalMon4 (getMon4D basis idx) x y H' K' =
          (basis.map (fun m => evalMon4 m x y H' K')).getD idx 0 := by
      intro idx hidx H' K'
      unfold getMon4D
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hidx]
      simp
    have hmul : ∀ (H' K' : ℝ),
        evalMon4 (mulMon4 (getMon4D basis i) (getMon4D basis j)) x y H' K' =
          (basis.map (fun m => evalMon4 m x y H' K')).getD i 0 *
          (basis.map (fun m => evalMon4 m x y H' K')).getD j 0 := by
      intro H' K'
      rw [← hget i hi' H' K', ← hget j hj' H' K']
      unfold evalMon4 mulMon4; simp only [pow_add]; ring
    have hqo : ∀ (H' K' : ℝ),
        quadOff ((i, j, v) :: rest) (basis.map (fun m => evalMon4 m x y H' K')) =
          2 * (v : ℝ) * (basis.map (fun m => evalMon4 m x y H' K')).getD i 0 *
            (basis.map (fun m => evalMon4 m x y H' K')).getD j 0 +
          quadOff rest (basis.map (fun m => evalMon4 m x y H' K')) := by
      intro H' K'; unfold quadOff; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
    rw [hmul H K, hmul (-H) (-K), hqo H K, hqo (-H) (-K)]
    push_cast; ring

private lemma subPolySOSBlock_le {d : Nat} (blk : PolySOSBlock) {a b h k : ℝ}
    (hahp : a + h ∈ Icc (0 : ℝ) 1) (hahm : a - h ∈ Icc (0 : ℝ) 1)
    (hbkp : b + k ∈ Icc (0 : ℝ) 1) (hbkm : b - k ∈ Icc (0 : ℝ) 1)
    (st : IntTree d × Bool) (hok : (subPolySOSBlock blk st).2 = true) :
    st.2 = true ∧
    evalTree (monVal4 (2 * a - 1) (2 * b - 1) (2 * h) (2 * k)) 0 1 (subPolySOSBlock blk st).1 ≤
      evalTree (monVal4 (2 * a - 1) (2 * b - 1) (2 * h) (2 * k)) 0 1 st.1 := by
  unfold subPolySOSBlock at hok ⊢
  rcases st with ⟨t, ok⟩
  cases ok with
  | false => simp at hok
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hcs : checkBlockStruct blk = true
    · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      unfold checkBlockStruct at hcs
      obtain ⟨hcS, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hrS, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hlenC, hcs⟩ := (band_eq_true_iff _ _).mp hcs
      obtain ⟨hlenR, hdom⟩ := (band_eq_true_iff _ _).mp hcs
      have hlenC' : blk.cRows.length = blk.basis.length := Nat.eq_of_beq_eq_true hlenC
      have hlenR' : blk.rDiag.length = blk.basis.length := Nat.eq_of_beq_eq_true hlenR
      have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
        unfold checkDiagDom at hdom
        have := ((band_eq_true_iff _ _).mp hdom).1
        rwa [hlenR'] at this
      set x := 2 * a - 1; set y := 2 * b - 1; set H := 2 * h; set K := 2 * k
      obtain ⟨hst1, hroff⟩ := subROff_sound (expandLin4Prod blk.mult) blk.rScale blk.basis blk.rOff hbnd x y H K _ hok
      obtain ⟨_, hdiag⟩ := subCCTAndDiag_sound (expandLin4Prod blk.mult) blk.cScale blk.rScale
        blk.cRows blk.rDiag blk.basis hlenC' hlenR' x y H K (t, true) hst1
      refine ⟨trivial, ?_⟩
      rw [hroff, hdiag]
      -- Both `+ (H, K)` and `- (H, K)` terms are nonnegative!
      have hg_pos : 0 ≤ evalSparse4 (expandLin4Prod blk.mult) x y H K :=
        evalSparse4_expandLin4Prod_nonneg blk.mult hahp hahm hbkp hbkm
      have hg_neg : 0 ≤ evalSparse4 (expandLin4Prod blk.mult) x y (-H) (-K) := by
        have h1 := evalSparse4_expandLin4Prod_nonneg blk.mult (h := -h) (k := -k)
          (by simpa [sub_eq_add_neg] using hahm) (by simpa [sub_neg_eq_add] using hahp)
          (by simpa [sub_eq_add_neg] using hbkm) (by simpa [sub_neg_eq_add] using hbkp)
        convert h1 using 2 <;> ring
      have hcS' : (0 : ℝ) ≤ (blk.cScale : ℝ) := intNonneg_sound hcS
      have hrS' : (0 : ℝ) ≤ (blk.rScale : ℝ) := intNonneg_sound hrS
      have hq_nn : ∀ (H' K' : ℝ),
          0 ≤ (blk.cScale : ℝ) * quadCCT blk.cRows (blk.basis.map (fun m => evalMon4 m x y H' K')) +
              (blk.rScale : ℝ) * (quadDiag blk.rDiag (blk.basis.map (fun m => evalMon4 m x y H' K')) +
                quadOff blk.rOff (blk.basis.map (fun m => evalMon4 m x y H' K'))) := by
        intro H' K'
        refine add_nonneg (mul_nonneg hcS' (quadCCT_nonneg _ _)) (mul_nonneg hrS' ?_)
        exact quadDiagDom_nonneg (by rw [List.length_map]; exact hlenR') hdom
      have hnn1 := mul_nonneg hg_pos (hq_nn H K)
      have hnn2 := mul_nonneg hg_neg (hq_nn (-H) (-K))
      linarith
    · have hf : checkBlockStruct blk = false := Bool.eq_false_iff.mpr hcs
      simp [hf] at hok

/-- **Main 4D `PolySOS` Soundness Theorem:**
If `checkPolySOSCert cert = true`, then `polyPhi cert` satisfies `TwoPointValid (rNum / rDen)`. -/
theorem twoPointValid_of_polySOS {cert : PolySOSCert} (hcert : checkPolySOSCert cert = true) :
    TwoPointValid ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (polyPhi cert) := by
  unfold checkPolySOSCert at hcert
  dsimp only at hcert
  split_ifs at hcert with hpar
  have hokP : (band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkPolyCorners cert.pDen cert.pTerms)))))) = true := by
    cases h : band (Nat.blt 0 cert.rDen) _ <;> simp_all
  obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum0, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum1, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hlhsS, hcorn⟩ := (band_eq_true_iff _ _).mp hokP
  have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hlhs_pos : (0 : ℝ) < (cert.lhsScale : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hlhsS
  have hr0 : 0 ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ) :=
    div_nonneg (intNonneg_sound hrNum0) hrDen_pos.le
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 :=
    (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  have hr_abs : |(cert.rNum : ℝ) / (cert.rDen : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  -- Unpack 4 corner inequalities
  unfold checkPolyCorners at hcorn
  obtain ⟨hc00, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc01, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc10, hc11⟩ := (band_eq_true_iff _ _).mp hcorn
  have hP00 : evalPolyAB cert.pTerms cert.pDen 0 0 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc00; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP01 : evalPolyAB cert.pTerms cert.pDen 0 1 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc01; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP10 : evalPolyAB cert.pTerms cert.pDen 1 0 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc10; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP11 : evalPolyAB cert.pTerms cert.pDen 1 1 ≤ 1 := by
    unfold evalPolyAB
    rw [div_le_one hpDen_pos]
    have := intLe_sound hc11; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  -- Boundedness of `evalPolyAB` on `[0, 1]²`
  obtain ⟨M0, hM0, hbd0⟩ := evalPolyXY_bounded cert.pTerms
  have hbdAB : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |evalPolyAB cert.pTerms cert.pDen a b| ≤ M0 / (cert.pDen : ℝ) := by
    intro a ha b hb
    unfold evalPolyAB
    rw [abs_div, abs_of_pos hpDen_pos]
    exact div_le_div_of_nonneg_right
      (hbd0 (2 * a - 1) ⟨by linarith [ha.1], by linarith [ha.2]⟩
            (2 * b - 1) ⟨by linarith [hb.1], by linarith [hb.2]⟩) hpDen_pos.le
  -- Unpack tree identity: `st2.2 = true ∧ allZero st2.1 = true`
  obtain ⟨hst2_ok, hzero⟩ := (band_eq_true_iff _ _).mp hcert
  -- Apply `twoPointValid_of_twoPtOp_and_corners`
  refine twoPointValid_of_twoPtOp_and_corners hr_abs (div_nonneg hM0 hpDen_pos.le)
    hbdAB ?_ hP00 hP01 hP10 hP11
  intro a b h k hahp hahm hbkp hbkm
  set x := 2 * a - 1; set y := 2 * b - 1; set H := 2 * h; set K := 2 * k
  -- Fold over `cert.blocks` monotonically decreases `evalTree`!
  have hfold_blocks : ∀ (blks : List PolySOSBlock) (st : IntTree cert.depth × Bool),
      (blks.foldl (fun acc blk => subPolySOSBlock blk acc) st).2 = true →
      st.2 = true ∧
      evalTree (monVal4 x y H K) 0 1 (blks.foldl (fun acc blk => subPolySOSBlock blk acc) st).1 ≤
        evalTree (monVal4 x y H K) 0 1 st.1 := by
    intro blks
    induction blks with
    | nil => intro st hst; exact ⟨hst, le_rfl⟩
    | cons blk rest ih =>
      intro st hst
      simp only [List.foldl_cons] at hst ⊢
      obtain ⟨h1, hle1⟩ := ih _ hst
      obtain ⟨h0, hle0⟩ := subPolySOSBlock_le blk hahp hahm hbkp hbkm st h1
      exact ⟨h0, le_trans hle1 hle0⟩
  obtain ⟨hst1_ok, hle_blocks⟩ := hfold_blocks cert.blocks _ hst2_ok
  have heval_zero : evalTree (monVal4 x y H K) 0 1
      (cert.blocks.foldl (fun acc blk => subPolySOSBlock blk acc)
        (addLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms (IntTree.zero cert.depth, true))).1 = 0 :=
    evalTree_allZero _ 0 1 _ hzero
  obtain ⟨_, hlhs_eq⟩ := addLhsDelta_sound cert.rNum cert.rDen cert.lhsScale cert.pTerms x y H K
    (IntTree.zero cert.depth, true) hst1_ok
  rw [evalTree_zero, zero_add] at hlhs_eq
  have hlhs_nn : 0 ≤ (cert.lhsScale : ℝ) * (
      (((cert.rDen : ℝ) + (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y + K) + evalPolyXY cert.pTerms (x - H) (y - K)) +
      (((cert.rDen : ℝ) - (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y - K) + evalPolyXY cert.pTerms (x - H) (y + K)) -
      (cert.rDen : ℝ) * evalPolyXY cert.pTerms x y) := by
    linarith
  have hinner_nn := nonneg_of_mul_nonneg_right hlhs_nn hlhs_pos
  unfold twoPtOp evalPolyAB
  have hx1 : 2 * (a + h) - 1 = x + H := by dsimp [x, H]; ring
  have hx2 : 2 * (a - h) - 1 = x - H := by dsimp [x, H]; ring
  have hy1 : 2 * (b + k) - 1 = y + K := by dsimp [y, K]; ring
  have hy2 : 2 * (b - k) - 1 = y - K := by dsimp [y, K]; ring
  rw [hx1, hx2, hy1, hy2]
  have hscale_eq :
      ((1 + (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y + K) / (cert.pDen : ℝ) +
         evalPolyXY cert.pTerms (x - H) (y - K) / (cert.pDen : ℝ)) +
      ((1 - (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y - K) / (cert.pDen : ℝ) +
         evalPolyXY cert.pTerms (x - H) (y + K) / (cert.pDen : ℝ)) -
      evalPolyXY cert.pTerms x y / (cert.pDen : ℝ) =
      ((((cert.rDen : ℝ) + (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y + K) + evalPolyXY cert.pTerms (x - H) (y - K)) +
       (((cert.rDen : ℝ) - (cert.rNum : ℝ)) / 4) *
        (evalPolyXY cert.pTerms (x + H) (y - K) + evalPolyXY cert.pTerms (x - H) (y + K)) -
       (cert.rDen : ℝ) * evalPolyXY cert.pTerms x y) / ((cert.rDen : ℝ) * (cert.pDen : ℝ)) := by
    field_simp [hrDen_pos.ne', hpDen_pos.ne']
  rw [hscale_eq]
  exact div_nonneg hinner_nn (mul_nonneg hrDen_pos.le hpDen_pos.le)

/-! ## 8. 1D Legendre-Dual Upper Bound Soundness (`checkPolyU1D`) -/

private lemma polySliceY_sound (muNum : Int) (muDen deg : Nat) {hmu : (muDen : ℝ) ≠ 0}
    (pTerms : List (Nat × Nat × Int)) (y : ℝ)
    (hok : (polySliceY muNum muDen deg pTerms).2 = true) :
    (polySliceY muNum muDen deg pTerms).1.length = deg + 1 ∧
    evalPoly1 (polySliceY muNum muDen deg pTerms).1 y =
      (muDen : ℝ) ^ deg * evalPolyXY pTerms (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) y := by
  have hgen : ∀ (l : List (Nat × Nat × Int)) (st : List Int × Bool),
      st.1.length = deg + 1 →
      (l.foldl (fun (acc, ok) (i, j, c) =>
        if !ok then (acc, false)
        else if Nat.blt deg i || Nat.blt deg j then (acc, false)
        else
          let term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
          (addAtList j term acc, true)) st).2 = true →
      st.2 = true ∧
      (l.foldl (fun (acc, ok) (i, j, c) =>
        if !ok then (acc, false)
        else if Nat.blt deg i || Nat.blt deg j then (acc, false)
        else
          let term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
          (addAtList j term acc, true)) st).1.length = deg + 1 ∧
      evalPoly1 (l.foldl (fun (acc, ok) (i, j, c) =>
        if !ok then (acc, false)
        else if Nat.blt deg i || Nat.blt deg j then (acc, false)
        else
          let term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
          (addAtList j term acc, true)) st).1 y =
      evalPoly1 st.1 y + (muDen : ℝ) ^ deg * evalPolyXY l (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) y := by
    intro l
    induction l with
    | nil => intro st hlen h; exact ⟨h, hlen, by simp [evalPolyXY]⟩
    | cons t ts ih =>
      intro st hlen h
      rcases t with ⟨i, j, c⟩
      rcases st with ⟨acc, ok⟩
      cases ok with
      | false =>
        simp only [List.foldl_cons, Bool.not_false, ↓reduceIte] at h
        have hfalse : ∀ (l' : List (Nat × Nat × Int)) (a : List Int),
            (l'.foldl (fun (acc, ok) (i, j, c) =>
              if !ok then (acc, false)
              else if Nat.blt deg i || Nat.blt deg j then (acc, false)
              else
                let term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
                (addAtList j term acc, true)) (a, false)).2 = false := by
          intro l'; induction l' with
          | nil => intro _; rfl
          | cons _ _ ih' => intro _; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ih' _
        rw [hfalse] at h; simp at h
      | true =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        split_ifs at h ⊢ with hbad
        · have hfalse : ∀ (l' : List (Nat × Nat × Int)) (a : List Int),
              (l'.foldl (fun (acc, ok) (i, j, c) =>
                if !ok then (acc, false)
                else if Nat.blt deg i || Nat.blt deg j then (acc, false)
                else
                  let term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
                  (addAtList j term acc, true)) (a, false)).2 = false := by
            intro l'; induction l' with
            | nil => intro _; rfl
            | cons _ _ ih' => intro _; simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]; exact ih' _
          rw [hfalse] at h; simp at h
        · have hi : i ≤ deg := by
            have : Nat.blt deg i = false := by
              cases h1 : Nat.blt deg i <;> simp_all
            by_contra hc; exact Bool.false_ne_true (this.symm.trans ((blt_eq_true_iff _ _).mpr (by omega)))
          have hj : j < deg + 1 := by
            have : Nat.blt deg j = false := by
              cases h1 : Nat.blt deg j <;> simp_all
            by_contra hc; exact Bool.false_ne_true (this.symm.trans ((blt_eq_true_iff _ _).mpr (by omega)))
          set term := withInt (c * intPow (Int.ofNat muDen - 2 * muNum) i * intPow (Int.ofNat muDen) (deg - i)) id
          have hlen1 : (addAtList j term acc).length = deg + 1 := by rw [length_addAtList]; exact hlen
          obtain ⟨_, hlen2, hts⟩ := ih (addAtList j term acc, true) hlen1 h
          refine ⟨trivial, hlen2, ?_⟩
          have hj_acc : j < acc.length := by simp only at hlen; omega
          rw [hts, evalPoly1_addAtList j term acc hj_acc]
          have hxy : evalPolyXY ((i, j, c) :: ts) (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) y =
              (c : ℝ) * (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) ^ i * y ^ j +
              evalPolyXY ts (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) y := by
            unfold evalPolyXY; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
          rw [hxy]; dsimp only [term]; rw [withInt_eq]
          simp only [id, Int.cast_mul, intPow_cast, Int.cast_sub, Int.cast_ofNat]
          have hpow : (((muDen : ℝ) - 2 * (muNum : ℝ)) ^ i * (muDen : ℝ) ^ (deg - i)) =
              (muDen : ℝ) ^ deg * (1 - 2 * ((muNum : ℝ) / (muDen : ℝ))) ^ i := by
            have h1 : 1 - 2 * ((muNum : ℝ) / (muDen : ℝ)) =
                ((muDen : ℝ) - 2 * (muNum : ℝ)) / (muDen : ℝ) := by field_simp [hmu]
            rw [h1, div_pow, show (muDen : ℝ) ^ deg = (muDen : ℝ) ^ (deg - i) * (muDen : ℝ) ^ i by
              rw [← pow_add, Nat.sub_add_cancel hi]]
            field_simp [hmu]
          linear_combination (c : ℝ) * y ^ j * hpow
  obtain ⟨_, hlen, hev⟩ := hgen pTerms (zerosList (deg + 1), true) (length_zerosList _) hok
  rw [evalPoly1_zerosList, zero_add] at hev
  exact ⟨hlen, hev⟩

/-- **1D Legendre-Dual Soundness (`checkPolyU1D`):**
If `checkPolySOSCert cert = true` and `checkPolyU1D cert u = true`, then
`U_Phi (polyPhi cert) τ μ ≤ U_cert`. -/
theorem U_Phi_le_of_polyU1D {cert : PolySOSCert} {u : PolyU1DCert}
    (_hcert : checkPolySOSCert cert = true) (hu : checkPolyU1D cert u = true) :
    U_Phi (polyPhi cert) ((u.tauNum : ℝ) / (u.tauDen : ℝ)) ((u.muNum : ℝ) / (u.muDen : ℝ)) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  unfold checkPolyU1D at hu
  dsimp only at hu
  split_ifs at hu with hpar hslice
  have hokP : (band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen) (Nat.blt 0 u.deg))))) = true := by
    cases h : band (Nat.blt 0 cert.pDen) _ <;> simp_all
  have hslice_ok : (polySliceY u.muNum u.muDen u.deg cert.pTerms).2 = true := by
    cases h : (polySliceY u.muNum u.muDen u.deg cert.pTerms).2 <;> simp_all
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hmuDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htauDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨huDen, _⟩ := (band_eq_true_iff _ _).mp hokP
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hmuDen_pos : (0 : ℝ) < (u.muDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hmuDen
  have htauDen_pos : (0 : ℝ) < (u.tauDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp htauDen
  have huDen_pos : (0 : ℝ) < (u.uDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp huDen
  unfold U_Phi
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  have hnonneg := checkPolyNonneg01_sound hu α hα
  rw [evalPoly1_polyAdd, evalPoly1_polyScale,
    evalPoly1_polySubAffine (hden := by norm_num)] at hnonneg
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_pow, one_mul, div_one] at hnonneg
  have hslice_ev := (polySliceY_sound u.muNum u.muDen u.deg (hmu := hmuDen_pos.ne')
    cert.pTerms (-1 + 2 * α) hslice_ok).2
  rw [hslice_ev] at hnonneg
  simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_neg,
    Int.cast_sub, Int.cast_ofNat, intPow_cast] at hnonneg
  -- Divide by `S = muDen^deg * pDen * tauDen * uDen > 0`
  have hS_pos : (0 : ℝ) < (u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ) := by
    positivity
  have hP_le : (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α -
      evalPolyAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
    unfold evalPolyAB
    have hx : 2 * (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) - 1 = 1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ)) := by ring
    have hy : 2 * α - 1 = -1 + 2 * α := by ring
    rw [hx, hy]
    have hdiff : ((u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α) / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α) *
        ((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ)) =
        (u.tauDen : ℝ) * (u.uDen : ℝ) *
          ((u.muDen : ℝ) ^ u.deg *
            evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α)) +
        ((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uNum : ℝ) +
          α * -((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * ((u.tauDen : ℝ) - (u.tauNum : ℝ)) *
            (u.uDen : ℝ))) := by
      field_simp [hpDen_pos.ne', htauDen_pos.ne', huDen_pos.ne']
      ring
    have h0 : 0 ≤ (u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α) / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α :=
      nonneg_of_mul_nonneg_left (by rw [hdiff]; exact hnonneg) hS_pos
    linarith
  have hΦ_ge : evalPolyAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      polyPhi cert (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α := le_max_left _ _
  linarith

/-- **Direct 1-Function Lorenz Bound from `PolySOS` + `PolyU1D`:**
For any `0 ≤ r' ≤ cert.rNum / cert.rDen` and any `[0, 1]`-valued `h` with `E[h] ≤ μ ≤ 1`,
`E[(T_{r'} h - τ)_+] ≤ U_cert`. -/
theorem lorenz_one_func_of_polySOS {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cert : PolySOSCert} {u : PolyU1DCert}
    (hcert : checkPolySOSCert cert = true) (hu : checkPolyU1D cert u = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hEh : QStab.E h ≤ (u.muNum : ℝ) / (u.muDen : ℝ))
    (hmu1 : (u.muNum : ℝ) / (u.muDen : ℝ) ≤ 1) :
    QStab.E (fun x => max (QStab.T r' h x - (u.tauNum : ℝ) / (u.tauDen : ℝ)) 0) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  have hvalid := twoPointValid_of_polySOS hcert
  -- Extract `rNum / rDen ≤ 1` from `hcert`
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 := by
    unfold checkPolySOSCert at hcert
    dsimp only at hcert
    split_ifs at hcert with hpar
    have hokP : (band (Nat.blt 0 cert.rDen)
        (band (intNonneg cert.rNum)
          (band (intLe cert.rNum (Int.ofNat cert.rDen))
            (band (Nat.blt 0 cert.pDen)
              (band (Nat.blt 0 cert.lhsScale)
                (checkPolyCorners cert.pDen cert.pTerms)))))) = true := by
      cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
    obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨hrNum1, _⟩ := (band_eq_true_iff _ _).mp hokP
    have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
    exact (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  exact (lorenz_one_func_box hr'0 hrr hr1 hvalid hh hEh hmu1 _).trans
    (U_Phi_le_of_polyU1D hcert hu)

/-! ## 8. Universal 4D Kronecker Uniqueness & Fast `PolySOSCertKron` Soundness -/

section Kron4Uniqueness

private lemma int_add_eq' (a b : Int) : a.add b = a + b := rfl
private lemma int_sub_eq' (a b : Int) : a.sub b = a - b := rfl
private lemma int_mul_eq' (a b : Int) : a.mul b = a * b := rfl
private lemma int_neg_eq' (a : Int) : a.neg = -a := rfl
private lemma nat_add_eq' (a b : Nat) : a.add b = a + b := rfl
private lemma nat_mul_eq' (a b : Nat) : a.mul b = a * b := rfl
private lemma nat_mod_eq' (a b : Nat) : a.mod b = a % b := rfl
private lemma nat_shiftLeft_eq' (a s : Nat) : a.shiftLeft s = a * 2 ^ s := Nat.shiftLeft_eq a s
private lemma ble_eq_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by
  simpa using (Nat.ble_eq : (Nat.ble a b = true) = (a ≤ b))

/-- Exact integer shift identity `intShiftLeft c s = c * 2^s`. -/
theorem intShiftLeft_eq (c : Int) (s : Nat) :
    intShiftLeft c s = c * (2 : ℤ) ^ s := by
  cases c with
  | ofNat n =>
    simp only [intShiftLeft, Int.ofNat_eq_natCast, nat_shiftLeft_eq']
    push_cast; ring
  | negSucc n =>
    simp only [intShiftLeft, Int.negSucc_eq, Int.ofNat_eq_natCast, int_neg_eq',
      nat_add_eq', nat_shiftLeft_eq']
    push_cast; ring

/-- 4D Kronecker evaluation point `i ↦ (2 : ℤ) ^ (B * (D + 1) ^ i.val)`. -/
def kronPt4 (D B : Nat) (i : Fin 4) : ℤ :=
  (2 : ℤ) ^ (B * (D + 1) ^ i.val)

/-- Base-`(D + 1)` slot index of a 4D multi-index `m : Fin 4 →₀ ℕ`. -/
def slotMv4 (D : Nat) (m : Fin 4 →₀ ℕ) : Nat :=
  m 0 + (D + 1) * (m 1 + (D + 1) * (m 2 + (D + 1) * m 3))

/-- Total degree bound on `MvPolynomial (Fin 4) ℤ`: every support monomial has `∑ m i ≤ D`. -/
def HasTotDeg4 (D : Nat) (f : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∀ m ∈ f.support, m 0 + m 1 + m 2 + m 3 ≤ D

/-- Per-coordinate degree bound on `MvPolynomial (Fin 4) ℤ`: every support monomial has `m i ≤ D`. -/
def HasCoordDeg4 (D : Nat) (f : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∀ m ∈ f.support, ∀ i : Fin 4, m i ≤ D

theorem hasCoordDeg4_of_tot {D : Nat} {f : MvPolynomial (Fin 4) ℤ} (h : HasTotDeg4 D f) :
    HasCoordDeg4 D f := by
  intro m hm i
  have ht := h m hm
  fin_cases i
  · exact le_trans (by omega : m 0 ≤ m 0 + m 1 + m 2 + m 3) ht
  · exact le_trans (by omega : m 1 ≤ m 0 + m 1 + m 2 + m 3) ht
  · exact le_trans (by omega : m 2 ≤ m 0 + m 1 + m 2 + m 3) ht
  · exact le_trans (by omega : m 3 ≤ m 0 + m 1 + m 2 + m 3) ht

theorem hasTotDeg4_zero (D : Nat) : HasTotDeg4 D 0 := by
  intro m hm; simp at hm

theorem hasTotDeg4_C (D : Nat) (c : ℤ) : HasTotDeg4 D (MvPolynomial.C c) := by
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    have : (MvPolynomial.C c : MvPolynomial (Fin 4) ℤ).coeff m = 0 := by
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
    exact MvPolynomial.mem_support_iff.mp hm this
  subst hm0; simp

theorem hasTotDeg4_mono {D1 D2 : Nat} {f : MvPolynomial (Fin 4) ℤ}
    (h : HasTotDeg4 D1 f) (hle : D1 ≤ D2) : HasTotDeg4 D2 f :=
  fun m hm => le_trans (h m hm) hle

theorem hasTotDeg4_neg {D : Nat} {f : MvPolynomial (Fin 4) ℤ} (h : HasTotDeg4 D f) :
    HasTotDeg4 D (-f) := by
  intro m hm; rw [MvPolynomial.support_neg] at hm; exact h m hm

theorem hasTotDeg4_add {D : Nat} {f g : MvPolynomial (Fin 4) ℤ}
    (hf : HasTotDeg4 D f) (hg : HasTotDeg4 D g) : HasTotDeg4 D (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm' | hm'
  · exact hf m hm'
  · exact hg m hm'

theorem hasTotDeg4_sub {D : Nat} {f g : MvPolynomial (Fin 4) ℤ}
    (hf : HasTotDeg4 D f) (hg : HasTotDeg4 D g) : HasTotDeg4 D (f - g) := by
  rw [sub_eq_add_neg]; exact hasTotDeg4_add hf (hasTotDeg4_neg hg)

theorem hasTotDeg4_mul {D1 D2 : Nat} {f g : MvPolynomial (Fin 4) ℤ}
    (hf : HasTotDeg4 D1 f) (hg : HasTotDeg4 D2 g) : HasTotDeg4 (D1 + D2) (f * g) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hm) with ⟨m1, hm1, m2, hm2, rfl⟩
  have h1 := hf m1 hm1
  have h2 := hg m2 hm2
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

theorem hasTotDeg4_smul_C {D : Nat} {f : MvPolynomial (Fin 4) ℤ} (c : ℤ)
    (hf : HasTotDeg4 D f) : HasTotDeg4 D (MvPolynomial.C c * f) := by
  simpa [zero_add] using hasTotDeg4_mul (hasTotDeg4_C 0 c) hf

/-- L1 norm of a 4-variable integer polynomial `∑ |coeff m|`. -/
noncomputable def l1Norm4 (f : MvPolynomial (Fin 4) ℤ) : Nat :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

theorem l1Norm4_zero : l1Norm4 0 = 0 := by simp [l1Norm4]

theorem l1Norm4_monomial (m : Fin 4 →₀ ℕ) (c : ℤ) :
    l1Norm4 (MvPolynomial.monomial m c) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc; simp [l1Norm4]
  · simp [l1Norm4, MvPolynomial.support_monomial, hc]

theorem l1Norm4_C (c : ℤ) : l1Norm4 (MvPolynomial.C c) = c.natAbs := by
  have h : (MvPolynomial.C c : MvPolynomial (Fin 4) ℤ) = MvPolynomial.monomial 0 c := by
    ext m; simp [MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, eq_comm]
  rw [h, l1Norm4_monomial]

theorem l1Norm4_neg (f : MvPolynomial (Fin 4) ℤ) : l1Norm4 (-f) = l1Norm4 f := by
  simp [l1Norm4, MvPolynomial.support_neg]

private theorem l1Norm4_eq_sum_of_subset (f : MvPolynomial (Fin 4) ℤ)
    {S : Finset (Fin 4 →₀ ℕ)} (hS : f.support ⊆ S) :
    l1Norm4 f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold l1Norm4
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]; rfl

theorem l1Norm4_add_le (f g : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (f + g) ≤ l1Norm4 f + l1Norm4 g := by
  set S := f.support ∪ g.support
  have hfS : f.support ⊆ S := Finset.subset_union_left
  have hgS : g.support ⊆ S := Finset.subset_union_right
  have hfgS : (f + g).support ⊆ S := MvPolynomial.support_add
  rw [l1Norm4_eq_sum_of_subset (f + g) hfgS, l1Norm4_eq_sum_of_subset f hfS,
      l1Norm4_eq_sum_of_subset g hgS, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem l1Norm4_sub_le (f g : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (f - g) ≤ l1Norm4 f + l1Norm4 g := by
  rw [sub_eq_add_neg]; simpa [l1Norm4_neg] using l1Norm4_add_le f (-g)

private theorem l1Norm4_monomial_mul_le (a : Fin 4 →₀ ℕ) (c : ℤ) (g : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (MvPolynomial.monomial a c * g) ≤ c.natAbs * l1Norm4 g := by
  rw [MvPolynomial.as_sum g, Finset.mul_sum]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      l1Norm4 (∑ b ∈ S, MvPolynomial.monomial a c * MvPolynomial.monomial b (g.coeff b)) ≤
        ∑ b ∈ S, c.natAbs * (g.coeff b).natAbs := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [l1Norm4_zero]
    | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, Finset.sum_insert hbs]
      refine (l1Norm4_add_le _ _).trans ?_
      rw [MvPolynomial.monomial_mul, l1Norm4_monomial, Int.natAbs_mul]
      exact Nat.add_le_add_left ih _
  simpa [l1Norm4, Finset.mul_sum] using hsum g.support

theorem l1Norm4_mul_le (f g : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (f * g) ≤ l1Norm4 f * l1Norm4 g := by
  rw [MvPolynomial.as_sum f, Finset.sum_mul]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      l1Norm4 (∑ a ∈ S, MvPolynomial.monomial a (f.coeff a) * g) ≤
        ∑ a ∈ S, (f.coeff a).natAbs * l1Norm4 g := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [l1Norm4_zero]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (l1Norm4_add_le _ _).trans (Nat.add_le_add (l1Norm4_monomial_mul_le a _ g) ih)
  simpa [l1Norm4, Finset.sum_mul] using hsum f.support

theorem coeff_abs_le_l1Norm4 (f : MvPolynomial (Fin 4) ℤ) (m : Fin 4 →₀ ℕ) :
    |f.coeff m| ≤ (l1Norm4 f : ℤ) := by
  by_cases hm : m ∈ f.support
  · have hle : (f.coeff m).natAbs ≤ l1Norm4 f :=
      Finset.single_le_sum (f := fun x => (f.coeff x).natAbs) (fun _ _ => Nat.zero_le _) hm
    have hcast : ((f.coeff m).natAbs : ℤ) ≤ (l1Norm4 f : ℤ) := by exact_mod_cast hle
    simpa [Int.natCast_natAbs] using hcast
  · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
    exact Nat.cast_nonneg _

private theorem slotMv4_lt (D : Nat) (m : Fin 4 →₀ ℕ) (hm : ∀ i : Fin 4, m i ≤ D) :
    slotMv4 D m < (D + 1) ^ 4 := by
  have h0 : m 0 < D + 1 := Nat.lt_succ_of_le (hm 0)
  have h1 : m 1 ≤ D := hm 1
  have h2 : m 2 ≤ D := hm 2
  have h3 : m 3 ≤ D := hm 3
  have step : ∀ a b x : Nat, a ≤ D → b < x → a + (D + 1) * b < (D + 1) * x := by
    intro a b x ha hb
    have hb1 : b + 1 ≤ x := hb
    calc a + (D + 1) * b < (D + 1) + (D + 1) * b := by omega
      _ = (D + 1) * (b + 1) := by ring
      _ ≤ (D + 1) * x := Nat.mul_le_mul_left _ hb1
  have t3 : m 3 < D + 1 := Nat.lt_succ_of_le h3
  have t2 : m 2 + (D + 1) * m 3 < (D + 1) * (D + 1) := step _ _ _ h2 t3
  have t1 : m 1 + (D + 1) * (m 2 + (D + 1) * m 3) < (D + 1) * ((D + 1) * (D + 1)) := step _ _ _ h1 t2
  have t0 : m 0 + (D + 1) * (m 1 + (D + 1) * (m 2 + (D + 1) * m 3)) <
      (D + 1) * ((D + 1) * ((D + 1) * (D + 1))) := step _ _ _ (hm 0) t1
  simpa [slotMv4, pow_succ, mul_assoc] using t0

private theorem slotMv4_inj (D : Nat) {m1 m2 : Fin 4 →₀ ℕ}
    (h1 : ∀ i : Fin 4, m1 i ≤ D) (h2 : ∀ i : Fin 4, m2 i ≤ D)
    (heq : slotMv4 D m1 = slotMv4 D m2) : m1 = m2 := by
  have hb : 0 < D + 1 := Nat.succ_pos D
  have step : ∀ a b x y : Nat, a ≤ D → b ≤ D → a + (D + 1) * x = b + (D + 1) * y → a = b ∧ x = y := by
    intro a b x y ha hb' h
    have hmod := congrArg (· % (D + 1)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    have hdiv := congrArg (· / (D + 1)) h
    rw [Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add, zero_add] at hdiv
    exact ⟨hmod, hdiv⟩
  unfold slotMv4 at heq
  obtain ⟨e0, r1⟩ := step _ _ _ _ (h1 0) (h2 0) heq
  obtain ⟨e1, r2⟩ := step _ _ _ _ (h1 1) (h2 1) r1
  obtain ⟨e2, e3⟩ := step _ _ _ _ (h1 2) (h2 2) r2
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

private theorem kronPt4_prod (D B : Nat) (m : Fin 4 →₀ ℕ) :
    ((2 : ℤ) ^ B) ^ (slotMv4 D m) = ∏ i : Fin 4, (kronPt4 D B i) ^ (m i) := by
  rw [Fin.prod_univ_four]
  simp only [kronPt4, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, ← pow_mul, ← pow_add]
  congr 1
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3, slotMv4]
  ring

/-- Helper coefficient list for 4D Kronecker packing. -/
noncomputable def kronList4 (D : Nat) (f : MvPolynomial (Fin 4) ℤ) : List ℤ :=
  List.ofFn fun n : Fin ((D + 1) ^ 4) =>
    ∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m

private theorem kronList4_length (D : Nat) (f : MvPolynomial (Fin 4) ℤ) :
    (kronList4 D f).length = (D + 1) ^ 4 :=
  List.length_ofFn

private theorem ieval_kronList4 {D B : Nat} {f : MvPolynomial (Fin 4) ℤ}
    (hdeg : HasCoordDeg4 D f) :
    YuQ9.Cert.ieval ((2 : ℤ) ^ B) (kronList4 D f) = MvPolynomial.aeval (kronPt4 D B) f := by
  have hKpos : 0 < (D + 1) ^ 4 := pow_pos (Nat.succ_pos D) 4
  rw [YuQ9.Cert.ieval_eq_sum]
  have h1 : ∑ j : Fin (kronList4 D f).length, (kronList4 D f)[j] * ((2 : ℤ) ^ B) ^ j.val =
      ∑ n : Fin ((D + 1) ^ 4),
        (∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val := by
    refine Finset.sum_bij (fun j _ => ⟨j.val, by rw [← kronList4_length D f]; exact j.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun n _ => ⟨⟨n.val, by rw [kronList4_length D f]; exact n.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => ?_)
    have hget : (kronList4 D f)[j] =
        ∑ m ∈ f.support.filter (fun m => slotMv4 D m = j.val), f.coeff m := by
      change (List.ofFn fun n : Fin ((D + 1) ^ 4) =>
        ∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m)[j.val]'(by
          rw [List.length_ofFn, ← kronList4_length D f]; exact j.isLt) = _
      rw [List.getElem_ofFn]
    rw [hget]
  rw [h1]
  have h2 : ∑ n : Fin ((D + 1) ^ 4),
        (∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m) * ((2 : ℤ) ^ B) ^ n.val =
      ∑ n : Fin ((D + 1) ^ 4),
        ∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotMv4 D m) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2]
  rw [h2]
  let slotFin : (Fin 4 →₀ ℕ) → Fin ((D + 1) ^ 4) :=
    fun m => if h : slotMv4 D m < (D + 1) ^ 4 then ⟨slotMv4 D m, h⟩ else ⟨0, hKpos⟩
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := f.support) (t := (Finset.univ : Finset (Fin ((D + 1) ^ 4))))
    (g := slotFin) (fun _ _ => Finset.mem_univ _)
    (fun m => f.coeff m * ((2 : ℤ) ^ B) ^ (slotMv4 D m))
  have hfib' : ∑ n : Fin ((D + 1) ^ 4),
        ∑ m ∈ f.support.filter (fun m => slotMv4 D m = n.val), f.coeff m * ((2 : ℤ) ^ B) ^ (slotMv4 D m) =
      ∑ m ∈ f.support, f.coeff m * ((2 : ℤ) ^ B) ^ (slotMv4 D m) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hs⟩; refine ⟨hm, Fin.ext ?_⟩; simp [slotFin, hs]
    · rintro ⟨hm, hsf⟩
      refine ⟨hm, ?_⟩
      have hv := congrArg Fin.val hsf
      have hlt : slotMv4 D m < (D + 1) ^ 4 := slotMv4_lt D m (hdeg m hm)
      simpa [slotFin, hlt] using hv
  rw [hfib', MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  have hcast : (algebraMap ℤ ℤ) (f.coeff m) = f.coeff m := rfl
  rw [hcast]
  congr 1
  exact kronPt4_prod D B m

private theorem kronList4_get_of_mem {D : Nat} {f : MvPolynomial (Fin 4) ℤ}
    (hdeg : HasCoordDeg4 D f) {m : Fin 4 →₀ ℕ} (hm : m ∈ f.support) :
    f.coeff m ∈ kronList4 D f := by
  have hlt : slotMv4 D m < (D + 1) ^ 4 := slotMv4_lt D m (hdeg m hm)
  unfold kronList4
  rw [List.mem_ofFn]
  refine ⟨⟨slotMv4 D m, hlt⟩, ?_⟩
  dsimp only
  have hsing : f.support.filter (fun m' => slotMv4 D m' = slotMv4 D m) = {m} := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm', hs⟩; exact slotMv4_inj D (hdeg m' hm') (hdeg m hm) hs
    · rintro rfl; exact ⟨hm, rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- **Universal 4D Kronecker Uniqueness (`mvPoly4_eq_zero_of_kron_zero`):**
Reused by BOTH `PolySOSCertKron` and `SqrtSOSCertKron`!
If every monomial of `f : MvPolynomial (Fin 4) ℤ` has partial degrees `≤ D`, `l1Norm4 f < 2^B`,
and `f` vanishes at the 4D Kronecker point `kronPt4 D B`, then `f = 0` formally. -/
theorem mvPoly4_eq_zero_of_kron_zero {D B : Nat} {f : MvPolynomial (Fin 4) ℤ}
    (hdeg : HasCoordDeg4 D f)
    (hmaj : l1Norm4 f < 2 ^ B)
    (heval : MvPolynomial.aeval (kronPt4 D B) f = 0) :
    f = 0 := by
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ B := pow_pos (by norm_num) B
  have hall0 : ∀ c ∈ kronList4 D f, c = 0 := by
    refine YuQ9.Cert.eq_zero_of_ieval_zero h2pos (kronList4 D f)
      (by rw [ieval_kronList4 hdeg, heval]) fun c hc => ?_
    have hcm : c = 0 ∨ ∃ m ∈ f.support, c = f.coeff m := by
      unfold kronList4 at hc
      rw [List.mem_ofFn] at hc
      obtain ⟨n, rfl⟩ := hc
      by_cases hne : (f.support.filter (fun m => slotMv4 D m = n.val)).Nonempty
      · obtain ⟨m, hm⟩ := hne
        rw [Finset.mem_filter] at hm
        right; refine ⟨m, hm.1, ?_⟩
        rw [Finset.sum_eq_single m]
        · intro m' hm' hneq
          rw [Finset.mem_filter] at hm'
          exact absurd (slotMv4_inj D (hdeg m' hm'.1) (hdeg m hm.1) (hm'.2.trans hm.2.symm)) hneq
        · intro hnot; exact absurd (Finset.mem_filter.mpr hm) hnot
      · left; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
    have habs : |c| ≤ (l1Norm4 f : ℤ) := by
      rcases hcm with rfl | ⟨m, _, rfl⟩
      · simp
      · exact coeff_abs_le_l1Norm4 f m
    have hlt : (l1Norm4 f : ℤ) < (2 : ℤ) ^ B := by exact_mod_cast hmaj
    linarith
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ f.support
  · exact hall0 _ (kronList4_get_of_mem hdeg hm)
  · exact MvPolynomial.notMem_support_iff.mp hm

/-! ### `PolySOSCertKron` Polynomial Representation & Soundness -/

/-- The 4-variable monomial `X₀^ix X₁^iy X₂^iH X₃^iK` in `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def mon4Mv (m : Mon4) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.monomial
    (Finsupp.single (0 : Fin 4) m.1 + Finsupp.single 1 m.2.1 +
     Finsupp.single 2 m.2.2.1 + Finsupp.single 3 m.2.2.2) 1

private theorem mon4Mv_eq_prod (m : Mon4) :
    mon4Mv m = MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ m.2.1 *
      MvPolynomial.X 2 ^ m.2.2.1 * MvPolynomial.X 3 ^ m.2.2.2 := by
  unfold mon4Mv
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]

private theorem hasTotDeg4_mon4Mv (m : Mon4) :
    HasTotDeg4 (mon4TotDeg m) (mon4Mv m) := by
  intro k hk
  unfold mon4Mv at hk
  have h1 := MvPolynomial.support_monomial_subset hk
  simp only [Finset.mem_singleton] at h1
  subst h1
  simp [mon4TotDeg, Finsupp.single_apply]

private theorem l1Norm4_C_mul_mon4Mv (c : ℤ) (m : Mon4) :
    l1Norm4 (MvPolynomial.C c * mon4Mv m) = c.natAbs := by
  unfold mon4Mv
  rw [MvPolynomial.C_mul_monomial, mul_one, l1Norm4_monomial]

private theorem aeval_kron_C_mul_mon4Mv (D B : Nat) (c : ℤ) (m : Mon4) :
    MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C c * mon4Mv m) =
      intShiftLeft c (Nat.mul B (slot4 (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) m)) := by
  rw [mon4Mv_eq_prod, map_mul, map_mul, map_mul, map_mul, MvPolynomial.aeval_C,
      map_pow, map_pow, map_pow, map_pow,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      intShiftLeft_eq]
  simp only [kronPt4, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Int.coe_castRingHom, eq_intCast, Int.cast_id, ← pow_mul, ← pow_add, slot4, nat_mul_eq']
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3]
  congr 1; congr 1; ring

private theorem aeval_real_C (v : Fin 4 → ℝ) (c : ℤ) :
    MvPolynomial.aeval v (MvPolynomial.C c) = (c : ℝ) := by
  simp [MvPolynomial.aeval_C]

private theorem aeval_real_mon4Mv (x y H K : ℝ) (m : Mon4) :
    MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (mon4Mv m) = evalMon4 m x y H K := by
  rw [mon4Mv_eq_prod]
  simp [evalMon4]

private theorem mon4OddHK_iff (m : Mon4) :
    mon4OddHK m = true ↔ (m.2.2.1 + m.2.2.2) % 2 = 1 := by
  unfold mon4OddHK
  rw [nat_mod_eq', beq_eq_true_iff]

/-- Negation of `(H, K)` as an algebra endomorphism on `MvPolynomial (Fin 4) ℤ`. -/
noncomputable def flipHK : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2, -MvPolynomial.X 3]

private theorem flipHK_C (c : ℤ) : flipHK (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [flipHK]

private theorem flipHK_mon4Mv (m : Mon4) :
    flipHK (mon4Mv m) = (if mon4OddHK m then -1 else 1) * mon4Mv m := by
  unfold flipHK
  rw [mon4Mv_eq_prod]
  simp only [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hneg : (-MvPolynomial.X 2 : MvPolynomial (Fin 4) ℤ) ^ m.2.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2 =
      ((-1 : MvPolynomial (Fin 4) ℤ) ^ (m.2.2.1 + m.2.2.2)) *
        (MvPolynomial.X 2 ^ m.2.2.1 * MvPolynomial.X 3 ^ m.2.2.2) := by
    rw [neg_pow, neg_pow, pow_add]; ring
  have hpow : (-1 : MvPolynomial (Fin 4) ℤ) ^ (m.2.2.1 + m.2.2.2) = if mon4OddHK m then -1 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one (m.2.2.1 + m.2.2.2) with h0 | h1
    · have hf : ¬ (mon4OddHK m = true) := by rw [mon4OddHK_iff]; omega
      rw [if_neg hf]
      exact Even.neg_one_pow (Nat.even_iff.mpr h0)
    · have ht : mon4OddHK m = true := (mon4OddHK_iff m).mpr h1
      rw [if_pos ht]
      exact Odd.neg_one_pow (Nat.odd_iff.mpr h1)
  have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ m.1 * MvPolynomial.X 1 ^ m.2.1 *
        (-MvPolynomial.X 2) ^ m.2.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2 =
      MvPolynomial.X 0 ^ m.1 * MvPolynomial.X 1 ^ m.2.1 *
        ((-MvPolynomial.X 2) ^ m.2.2.1 * (-MvPolynomial.X 3) ^ m.2.2.2) := by ring
  rw [h1, hneg, hpow]
  ring

private theorem aeval_real_flipHK (x y H K : ℝ) (f : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (flipHK f) =
      MvPolynomial.aeval (![x, y, -H, -K] : Fin 4 → ℝ) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [flipHK]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;> simp [flipHK]

private theorem monomial_eq_C_mul_mon4Mv (m : Fin 4 →₀ ℕ) (c : ℤ) :
    MvPolynomial.monomial m c = MvPolynomial.C c * mon4Mv (m 0, m 1, m 2, m 3) := by
  unfold mon4Mv
  rw [MvPolynomial.C_mul_monomial, mul_one]
  refine congrArg (fun k => MvPolynomial.monomial k c) ?_
  ext i
  fin_cases i <;> simp [Finsupp.single_apply]

private theorem hasTotDeg4_flipHK {D : Nat} {f : MvPolynomial (Fin 4) ℤ} (hf : HasTotDeg4 D f) :
    HasTotDeg4 D (flipHK f) := by
  rw [MvPolynomial.as_sum f, map_sum]
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)), (∀ m ∈ S, m 0 + m 1 + m 2 + m 3 ≤ D) →
      HasTotDeg4 D (∑ m ∈ S, flipHK (MvPolynomial.monomial m (f.coeff m))) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simpa using hasTotDeg4_zero D
    | insert m s hms ih =>
      rw [Finset.sum_insert hms]
      refine hasTotDeg4_add ?_ (ih fun m' hm' => hS m' (Finset.mem_insert_of_mem hm'))
      rw [monomial_eq_C_mul_mon4Mv, map_mul, flipHK_C, flipHK_mon4Mv]
      have hd : HasTotDeg4 D (mon4Mv (m 0, m 1, m 2, m 3)) :=
        hasTotDeg4_mono (hasTotDeg4_mon4Mv _) (hS m (Finset.mem_insert_self m s))
      split_ifs
      · simpa using hasTotDeg4_smul_C (f.coeff m) (hasTotDeg4_neg hd)
      · simpa using hasTotDeg4_smul_C (f.coeff m) hd
  exact hsum f.support hf

private theorem l1Norm4_flipHK (f : MvPolynomial (Fin 4) ℤ) :
    l1Norm4 (flipHK f) ≤ l1Norm4 f := by
  have hsum : ∀ (S : Finset (Fin 4 →₀ ℕ)),
      l1Norm4 (∑ m ∈ S, flipHK (MvPolynomial.monomial m (f.coeff m))) ≤
        ∑ m ∈ S, (f.coeff m).natAbs := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [l1Norm4_zero]
    | insert m s hms ih =>
      rw [Finset.sum_insert hms, Finset.sum_insert hms]
      refine (l1Norm4_add_le _ _).trans (Nat.add_le_add ?_ ih)
      rw [monomial_eq_C_mul_mon4Mv, map_mul, flipHK_C, flipHK_mon4Mv]
      split_ifs
      · rw [neg_one_mul, mul_neg, l1Norm4_neg, l1Norm4_C_mul_mon4Mv]
      · rw [one_mul, l1Norm4_C_mul_mon4Mv]
  have hf : flipHK f = ∑ m ∈ f.support, flipHK (MvPolynomial.monomial m (f.coeff m)) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
  rw [hf]
  exact hsum f.support

/-- Formal `MvPolynomial (Fin 4) ℤ` for one sparse list `List (Mon4 × Int)`. -/
noncomputable def sparse4Mv : List (Mon4 × Int) → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | (m, c) :: rest => MvPolynomial.C c * mon4Mv m + sparse4Mv rest

private theorem sparse4Mv_eval_real (p : List (Mon4 × Int)) (x y H K : ℝ) :
    MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (sparse4Mv p) = evalSparse4 p x y H K := by
  induction p with
  | nil => simp [sparse4Mv, evalSparse4]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [sparse4Mv, map_add, map_mul, aeval_real_C, aeval_real_mon4Mv, ih]
    unfold evalSparse4
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift (init := (c : ℝ) * evalMon4 m x y H K)
      (f := fun (a : Mon4 × Int) => (a.2 : ℝ) * evalMon4 a.1 x y H K)]

private theorem sparse4Mv_kron_pos (D B : Nat) (p : List (Mon4 × Int)) (acc : Int) :
    evalMultKronPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) p acc =
      acc + MvPolynomial.aeval (kronPt4 D B) (sparse4Mv p) := by
  induction p generalizing acc with
  | nil => simp [evalMultKronPosAux, sparse4Mv]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [evalMultKronPosAux, withInt_eq, sparse4Mv, map_add, ih,
      aeval_kron_C_mul_mon4Mv, int_add_eq']
    ring

private theorem sparse4Mv_kron_both (D B : Nat) (p : List (Mon4 × Int)) (ap an : Int) :
    evalMultKronBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) p ap an =
      (ap + MvPolynomial.aeval (kronPt4 D B) (sparse4Mv p),
       an + MvPolynomial.aeval (kronPt4 D B) (flipHK (sparse4Mv p))) := by
  induction p generalizing ap an with
  | nil => simp [evalMultKronBothAux, sparse4Mv]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [evalMultKronBothAux, withInt_eq, sparse4Mv, map_add, ih]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [int_add_eq', aeval_kron_C_mul_mon4Mv]; ring
    · dsimp only; rw [map_mul, flipHK_C, flipHK_mon4Mv]
      split_ifs
      · rw [int_sub_eq', neg_one_mul, mul_neg, map_neg, aeval_kron_C_mul_mon4Mv]; ring
      · rw [int_add_eq', one_mul, aeval_kron_C_mul_mon4Mv]; ring

private theorem sparse4L1Aux_eq (p : List (Mon4 × Int)) (acc : Nat) :
    sparse4L1Aux p acc = acc + sparse4L1Aux p 0 := by
  induction p generalizing acc with
  | nil => simp [sparse4L1Aux]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [sparse4L1Aux, withNat_eq, zero_add]
    rw [ih (acc + c.natAbs), ih c.natAbs]
    omega

private theorem l1Norm4_sparse4Mv (p : List (Mon4 × Int)) :
    l1Norm4 (sparse4Mv p) ≤ sparse4L1Aux p 0 := by
  induction p with
  | nil => simp [sparse4Mv, l1Norm4_zero]
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    simp only [sparse4Mv, sparse4L1Aux, withNat_eq, zero_add]
    rw [sparse4L1Aux_eq ts c.natAbs]
    exact (l1Norm4_add_le _ _).trans (by rw [l1Norm4_C_mul_mon4Mv]; exact Nat.add_le_add_left ih _)

private theorem sparse4_deg_addTerm {D : Nat} {m : Mon4} {c : Int} {p : List (Mon4 × Int)}
    (hm : mon4TotDeg m ≤ D) (hp : ∀ t ∈ p, mon4TotDeg t.1 ≤ D) :
    ∀ t ∈ addTermSparse4 m c p, mon4TotDeg t.1 ≤ D := by
  induction p with
  | nil =>
    unfold addTermSparse4; split_ifs <;> simp [hm]
  | cons t ts ih =>
    rcases t with ⟨m', c'⟩
    unfold addTermSparse4
    have hm' : mon4TotDeg m' ≤ D := hp (m', c') (List.mem_cons_self ..)
    have hts : ∀ t ∈ ts, mon4TotDeg t.1 ≤ D := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    by_cases heq : (m == m') = true
    · rw [if_pos heq]; dsimp only
      split_ifs
      · exact hts
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hm', hts x hx']
    · rw [if_neg heq]
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exacts [hm', ih hts x hx']

private theorem sparse4_deg_expandLin4Prod (ms : List Lin4) :
    ∀ t ∈ expandLin4Prod ms, mon4TotDeg t.1 ≤ ms.length := by
  induction ms with
  | nil => simp [expandLin4Prod, mon4TotDeg]
  | cons l ls ih =>
    simp only [expandLin4Prod, List.length_cons]
    have hl : ∀ t ∈ lin4Terms l, mon4TotDeg t.1 ≤ 1 := by
      cases l <;> decide
    have hmul : ∀ (p q : List (Mon4 × Int)) (dp dq : Nat),
        (∀ t ∈ p, mon4TotDeg t.1 ≤ dp) → (∀ t ∈ q, mon4TotDeg t.1 ≤ dq) →
        ∀ t ∈ mulSparse4 p q, mon4TotDeg t.1 ≤ dp + dq := by
      intro p q dp dq hp hq
      unfold mulSparse4
      have hfold : ∀ (p' acc : List (Mon4 × Int)),
          (∀ t ∈ p', mon4TotDeg t.1 ≤ dp) → (∀ t ∈ acc, mon4TotDeg t.1 ≤ dp + dq) →
          ∀ t ∈ p'.foldl (fun a (m1, c1) =>
            q.foldl (fun a2 (m2, c2) => addTermSparse4 (mulMon4 m1 m2) (c1 * c2) a2) a) acc,
            mon4TotDeg t.1 ≤ dp + dq := by
        intro p'
        induction p' with
        | nil => intro acc _ hacc; exact hacc
        | cons u us ihp =>
          intro acc hu hacc
          rcases u with ⟨m1, c1⟩
          have hm1 : mon4TotDeg m1 ≤ dp := hu (m1, c1) (List.mem_cons_self ..)
          have hus : ∀ t ∈ us, mon4TotDeg t.1 ≤ dp := fun t ht => hu t (List.mem_cons_of_mem _ ht)
          apply ihp _ hus
          have hqfold : ∀ (q' acc2 : List (Mon4 × Int)),
              (∀ t ∈ q', mon4TotDeg t.1 ≤ dq) → (∀ t ∈ acc2, mon4TotDeg t.1 ≤ dp + dq) →
              ∀ t ∈ q'.foldl (fun a2 (m2, c2) => addTermSparse4 (mulMon4 m1 m2) (c1 * c2) a2) acc2,
                mon4TotDeg t.1 ≤ dp + dq := by
            intro q'
            induction q' with
            | nil => intro acc2 _ ha2; exact ha2
            | cons v vs ihq =>
              intro acc2 hv ha2
              rcases v with ⟨m2, c2⟩
              have hm2 : mon4TotDeg m2 ≤ dq := hv (m2, c2) (List.mem_cons_self ..)
              have hvs : ∀ t ∈ vs, mon4TotDeg t.1 ≤ dq := fun t ht => hv t (List.mem_cons_of_mem _ ht)
              apply ihq _ hvs
              refine sparse4_deg_addTerm ?_ ha2
              unfold mon4TotDeg at hm1 hm2 ⊢; unfold mulMon4; dsimp only; omega
          exact hqfold q acc hq hacc
      exact hfold p [] hp (fun _ h => nomatch h)
    have := hmul (lin4Terms l) (expandLin4Prod ls) 1 ls.length hl ih
    intro t ht; have := this t ht; omega

private theorem hasTotDeg4_sparse4Mv {D : Nat} {p : List (Mon4 × Int)}
    (hp : ∀ t ∈ p, mon4TotDeg t.1 ≤ D) : HasTotDeg4 D (sparse4Mv p) := by
  induction p with
  | nil => exact hasTotDeg4_zero D
  | cons t ts ih =>
    rcases t with ⟨m, c⟩
    exact hasTotDeg4_add
      (hasTotDeg4_smul_C c (hasTotDeg4_mono (hasTotDeg4_mon4Mv m) (hp (m, c) (List.mem_cons_self ..))))
      (ih fun u hu => hp u (List.mem_cons_of_mem _ hu))

/-- Formal `MvPolynomial (Fin 4) ℤ` for one column `∑ c_i m_i`. -/
noncomputable def colMv : List Int → List Mon4 → MvPolynomial (Fin 4) ℤ
  | c :: cs, m :: ms => MvPolynomial.C c * mon4Mv m + colMv cs ms
  | _, _ => 0

private theorem listIntL1Aux_eq (xs : List Int) (acc : Nat) :
    listIntL1Aux xs acc = acc + listIntL1 xs := by
  unfold listIntL1
  induction xs generalizing acc with
  | nil => simp [listIntL1Aux]
  | cons x xs ih =>
    simp only [listIntL1Aux, withNat_eq, zero_add]
    rw [ih (acc + x.natAbs), ih x.natAbs]; omega

private theorem l1Norm4_colMv : ∀ (cs : List Int) (ms : List Mon4),
    l1Norm4 (colMv cs ms) ≤ listIntL1 cs
  | [], _ => by simp [colMv, l1Norm4_zero]
  | _ :: _, [] => by simp [colMv, l1Norm4_zero]
  | c :: cs, m :: ms => by
    simp only [colMv, listIntL1, listIntL1Aux, withNat_eq, zero_add]
    rw [listIntL1Aux_eq cs c.natAbs]
    exact (l1Norm4_add_le _ _).trans (by rw [l1Norm4_C_mul_mon4Mv]; exact Nat.add_le_add_left (l1Norm4_colMv cs ms) _)

private theorem hasTotDeg4_colMv {d : Nat} : ∀ (cs : List Int) (ms : List Mon4),
    (∀ m ∈ ms, mon4TotDeg m ≤ d) → HasTotDeg4 d (colMv cs ms)
  | [], _, _ => hasTotDeg4_zero d
  | _ :: _, [], _ => hasTotDeg4_zero d
  | c :: cs, m :: ms, hms =>
    hasTotDeg4_add
      (hasTotDeg4_smul_C c (hasTotDeg4_mono (hasTotDeg4_mon4Mv m) (hms m (List.mem_cons_self ..))))
      (hasTotDeg4_colMv cs ms fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))

private theorem evalColKronPosAux_eq (D B : Nat) :
    ∀ (cs : List Int) (ms : List Mon4) (acc : Int),
      evalColKronPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) cs ms acc =
        acc + MvPolynomial.aeval (kronPt4 D B) (colMv cs ms)
  | [], _, acc => by simp [evalColKronPosAux, colMv]
  | _ :: _, [], acc => by simp [evalColKronPosAux, colMv]
  | c :: cs, m :: ms, acc => by
    simp only [evalColKronPosAux, colMv, map_add]
    split_ifs with h0
    · rw [intEq_sound h0, map_zero, zero_mul, map_zero, zero_add]
      exact evalColKronPosAux_eq D B cs ms acc
    · simp only [withInt_eq]
      rw [evalColKronPosAux_eq D B cs ms, int_add_eq', aeval_kron_C_mul_mon4Mv]
      ring

private theorem evalColKronBothAux_eq (D B : Nat) :
    ∀ (cs : List Int) (ms : List Mon4) (ap an : Int),
      evalColKronBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) cs ms ap an =
        (ap + MvPolynomial.aeval (kronPt4 D B) (colMv cs ms),
         an + MvPolynomial.aeval (kronPt4 D B) (flipHK (colMv cs ms)))
  | [], _, ap, an => by simp [evalColKronBothAux, colMv]
  | _ :: _, [], ap, an => by simp [evalColKronBothAux, colMv]
  | c :: cs, m :: ms, ap, an => by
    unfold evalColKronBothAux
    by_cases h0 : intEq c 0 = true
    · rw [if_pos h0]
      have hc0 : c = 0 := intEq_sound h0
      subst hc0
      simp only [colMv, map_zero, zero_mul, zero_add]
      exact evalColKronBothAux_eq D B cs ms ap an
    · rw [if_neg h0]
      dsimp only
      simp only [withInt_eq]
      rw [evalColKronBothAux_eq D B cs ms]
      simp only [colMv, map_add]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [int_add_eq', aeval_kron_C_mul_mon4Mv]; ring
      · dsimp only; rw [map_mul, flipHK_C, flipHK_mon4Mv]
        split_ifs
        · rw [int_sub_eq', neg_one_mul, mul_neg, map_neg, aeval_kron_C_mul_mon4Mv]; ring
        · rw [int_add_eq', one_mul, aeval_kron_C_mul_mon4Mv]; ring

/-- Formal sum of squares `∑_{col ∈ cols} (colMv col basis)^2`. -/
noncomputable def sumColsMv (basis : List Mon4) : List (List Int) → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | col :: cols => colMv col basis * colMv col basis + sumColsMv basis cols

private theorem sumColL1SqAux_eq (cols : List (List Int)) (acc : Nat) :
    sumColL1SqAux cols acc = acc + sumColL1SqAux cols 0 := by
  induction cols generalizing acc with
  | nil => simp [sumColL1SqAux]
  | cons col rest ih =>
    simp only [sumColL1SqAux, withNat_eq, zero_add]
    rw [ih (acc + listIntL1 col * listIntL1 col), ih (listIntL1 col * listIntL1 col)]
    omega

private theorem l1Norm4_sumColsMv (basis : List Mon4) (cols : List (List Int)) :
    l1Norm4 (sumColsMv basis cols) ≤ sumColL1SqAux cols 0 := by
  induction cols with
  | nil => simp [sumColsMv, l1Norm4_zero]
  | cons col rest ih =>
    simp only [sumColsMv, sumColL1SqAux, withNat_eq, zero_add]
    rw [sumColL1SqAux_eq rest (listIntL1 col * listIntL1 col)]
    refine (l1Norm4_add_le _ _).trans (Nat.add_le_add ?_ ih)
    exact (l1Norm4_mul_le _ _).trans (Nat.mul_le_mul (l1Norm4_colMv col basis) (l1Norm4_colMv col basis))

private theorem hasTotDeg4_sumColsMv {d : Nat} (basis : List Mon4) (cols : List (List Int))
    (hb : ∀ m ∈ basis, mon4TotDeg m ≤ d) : HasTotDeg4 (d + d) (sumColsMv basis cols) := by
  induction cols with
  | nil => exact hasTotDeg4_zero _
  | cons col rest ih =>
    exact hasTotDeg4_add
      (hasTotDeg4_mul (hasTotDeg4_colMv col basis hb) (hasTotDeg4_colMv col basis hb)) ih

private theorem sumColsMv_eval_nonneg (basis : List Mon4) (cols : List (List Int)) (x y H K : ℝ) :
    0 ≤ MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (sumColsMv basis cols) := by
  induction cols with
  | nil => simp [sumColsMv]
  | cons col rest ih =>
    simp only [sumColsMv, map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

private theorem sumColsKronPosAux_eq (D B : Nat) (basis : List Mon4) (cols : List (List Int)) (acc : Int) :
    sumColsKronPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis cols acc =
      acc + MvPolynomial.aeval (kronPt4 D B) (sumColsMv basis cols) := by
  induction cols generalizing acc with
  | nil => simp [sumColsKronPosAux, sumColsMv]
  | cons col rest ih =>
    simp only [sumColsKronPosAux, withInt_eq, sumColsMv, map_add, map_mul]
    rw [evalColKronPosAux_eq, zero_add, ih, int_add_eq', int_mul_eq']
    ring

private theorem sumColsKronBothAux_eq (D B : Nat) (basis : List Mon4) (cols : List (List Int)) (sp sn : Int) :
    sumColsKronBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis cols sp sn =
      (sp + MvPolynomial.aeval (kronPt4 D B) (sumColsMv basis cols),
       sn + MvPolynomial.aeval (kronPt4 D B) (flipHK (sumColsMv basis cols))) := by
  induction cols generalizing sp sn with
  | nil => simp [sumColsKronBothAux, sumColsMv]
  | cons col rest ih =>
    simp only [sumColsKronBothAux, evalColKronBothAux_eq, zero_add, withInt_eq,
      sumColsMv, map_add, map_mul]
    rw [ih]
    refine Prod.ext ?_ ?_ <;> (dsimp only; rw [int_add_eq', int_mul_eq']; ring)

/-- Formal `MvPolynomial (Fin 4) ℤ` for `rDiag` and `rOff`. -/
noncomputable def rDiagMv : List Int → List Mon4 → MvPolynomial (Fin 4) ℤ
  | d :: ds, m :: ms => MvPolynomial.C d * mon4Mv (mulMon4 m m) + rDiagMv ds ms
  | _, _ => 0

noncomputable def rOffMv (basis : List Mon4) : List (Nat × Nat × Int) → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | (i, j, v) :: rest =>
    MvPolynomial.C (2 * v) * mon4Mv (mulMon4 (getMon4D basis i) (getMon4D basis j)) + rOffMv basis rest

private theorem rDiagMv_flipHK : ∀ (ds : List Int) (ms : List Mon4),
    flipHK (rDiagMv ds ms) = rDiagMv ds ms
  | [], _ => by simp [rDiagMv]
  | _ :: _, [] => by simp [rDiagMv]
  | d :: ds, m :: ms => by
    simp only [rDiagMv, map_add, map_mul, flipHK_C, flipHK_mon4Mv, rDiagMv_flipHK ds ms]
    have hev : ¬ (mon4OddHK (mulMon4 m m) = true) := by
      rw [mon4OddHK_iff]; unfold mulMon4; dsimp only; omega
    rw [if_neg hev, one_mul]

private theorem evalRDiagKronAux_eq (D B : Nat) : ∀ (ds : List Int) (ms : List Mon4) (acc : Int),
    evalRDiagKronAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) ds ms acc =
      acc + MvPolynomial.aeval (kronPt4 D B) (rDiagMv ds ms)
  | [], _, acc => by simp [evalRDiagKronAux, rDiagMv]
  | _ :: _, [], acc => by simp [evalRDiagKronAux, rDiagMv]
  | d :: ds, m :: ms, acc => by
    simp only [evalRDiagKronAux, rDiagMv, map_add]
    split_ifs with h0
    · rw [intEq_sound h0, map_zero, zero_mul, map_zero, zero_add]
      exact evalRDiagKronAux_eq D B ds ms acc
    · simp only [withInt_eq]
      rw [evalRDiagKronAux_eq D B ds ms, int_add_eq', aeval_kron_C_mul_mon4Mv]
      ring

private theorem evalROffKronPosAux_eq (D B : Nat) (basis : List Mon4)
    (rOff : List (Nat × Nat × Int)) (acc : Int) :
    evalROffKronPosAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis rOff acc =
      acc + MvPolynomial.aeval (kronPt4 D B) (rOffMv basis rOff) := by
  induction rOff generalizing acc with
  | nil => simp [evalROffKronPosAux, rOffMv]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    simp only [evalROffKronPosAux, rOffMv, map_add]
    split_ifs with h0
    · rw [intEq_sound h0, mul_zero, map_zero, zero_mul, map_zero, zero_add]
      exact ih acc
    · simp only [withInt_eq]
      rw [ih, int_add_eq', int_mul_eq', aeval_kron_C_mul_mon4Mv]
      ring

private theorem evalROffKronBothAux_eq (D B : Nat) (basis : List Mon4)
    (rOff : List (Nat × Nat × Int)) (ap an : Int) :
    evalROffKronBothAux B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) basis rOff ap an =
      (ap + MvPolynomial.aeval (kronPt4 D B) (rOffMv basis rOff),
       an + MvPolynomial.aeval (kronPt4 D B) (flipHK (rOffMv basis rOff))) := by
  induction rOff generalizing ap an with
  | nil => simp [evalROffKronBothAux, rOffMv]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold evalROffKronBothAux
    by_cases h0 : intEq v 0 = true
    · rw [if_pos h0]
      have hv0 : v = 0 := intEq_sound h0
      subst hv0
      simp only [rOffMv, mul_zero, map_zero, zero_mul, zero_add]
      exact ih ap an
    · rw [if_neg h0]
      dsimp only
      simp only [withInt_eq]
      rw [ih]
      simp only [rOffMv, map_add]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [int_add_eq', int_mul_eq', aeval_kron_C_mul_mon4Mv]; ring
      · dsimp only; rw [map_mul, flipHK_C, flipHK_mon4Mv]
        split_ifs
        · rw [int_sub_eq', int_mul_eq', neg_one_mul, mul_neg, map_neg, aeval_kron_C_mul_mon4Mv]; ring
        · rw [int_add_eq', int_mul_eq', one_mul, aeval_kron_C_mul_mon4Mv]; ring

private theorem rOffL1Aux_eq (rOff : List (Nat × Nat × Int)) (acc : Nat) :
    rOffL1Aux rOff acc = acc + rOffL1Aux rOff 0 := by
  induction rOff generalizing acc with
  | nil => simp [rOffL1Aux]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    simp only [rOffL1Aux, withNat_eq, zero_add]
    rw [ih (acc + v.natAbs), ih v.natAbs]; omega

private theorem l1Norm4_rDiagMv : ∀ (ds : List Int) (ms : List Mon4),
    l1Norm4 (rDiagMv ds ms) ≤ listIntL1 ds
  | [], _ => by simp [rDiagMv, l1Norm4_zero]
  | _ :: _, [] => by simp [rDiagMv, l1Norm4_zero]
  | d :: ds, m :: ms => by
    simp only [rDiagMv, listIntL1, listIntL1Aux, withNat_eq, zero_add]
    rw [listIntL1Aux_eq ds d.natAbs]
    exact (l1Norm4_add_le _ _).trans (by rw [l1Norm4_C_mul_mon4Mv]; exact Nat.add_le_add_left (l1Norm4_rDiagMv ds ms) _)

private theorem l1Norm4_rOffMv (basis : List Mon4) (rOff : List (Nat × Nat × Int)) :
    l1Norm4 (rOffMv basis rOff) ≤ 2 * rOffL1Aux rOff 0 := by
  induction rOff with
  | nil => simp [rOffMv, l1Norm4_zero]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    simp only [rOffMv, rOffL1Aux, withNat_eq, zero_add]
    rw [rOffL1Aux_eq ts v.natAbs]
    refine (l1Norm4_add_le _ _).trans ?_
    rw [l1Norm4_C_mul_mon4Mv, Int.natAbs_mul]
    have h2 : (2 : Int).natAbs = 2 := rfl
    rw [h2]; omega

private theorem hasTotDeg4_rDiagMv {d : Nat} : ∀ (ds : List Int) (ms : List Mon4),
    (∀ m ∈ ms, mon4TotDeg m ≤ d) → HasTotDeg4 (d + d) (rDiagMv ds ms)
  | [], _, _ => hasTotDeg4_zero _
  | _ :: _, [], _ => hasTotDeg4_zero _
  | c :: ds, m :: ms, hms => by
    have hm : mon4TotDeg (mulMon4 m m) ≤ d + d := by
      have := hms m (List.mem_cons_self ..)
      unfold mon4TotDeg at this ⊢; unfold mulMon4; dsimp only; omega
    exact hasTotDeg4_add
      (hasTotDeg4_smul_C c (hasTotDeg4_mono (hasTotDeg4_mon4Mv _) hm))
      (hasTotDeg4_rDiagMv ds ms fun m' hm' => hms m' (List.mem_cons_of_mem _ hm'))

private theorem hasTotDeg4_rOffMv {d : Nat} (basis : List Mon4) (rOff : List (Nat × Nat × Int))
    (hb : ∀ m ∈ basis, mon4TotDeg m ≤ d) : HasTotDeg4 (d + d) (rOffMv basis rOff) := by
  have hget : ∀ idx, mon4TotDeg (getMon4D basis idx) ≤ d := by
    intro idx
    unfold getMon4D
    by_cases hlt : idx < basis.length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact hb _ (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      simp [mon4TotDeg]
  induction rOff with
  | nil => exact hasTotDeg4_zero _
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    have hm : mon4TotDeg (mulMon4 (getMon4D basis i) (getMon4D basis j)) ≤ d + d := by
      have hi := hget i; have hj := hget j
      unfold mon4TotDeg at hi hj ⊢; unfold mulMon4; dsimp only; omega
    exact hasTotDeg4_add
      (hasTotDeg4_smul_C (2 * v) (hasTotDeg4_mono (hasTotDeg4_mon4Mv _) hm)) ih

private theorem rDiagMv_eval_real (x y H K : ℝ) :
    ∀ (ds : List Int) (ms : List Mon4),
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (rDiagMv ds ms) =
        quadDiag ds (ms.map fun m => evalMon4 m x y H K)
  | [], _ => by simp [rDiagMv, quadDiag]
  | _ :: _, [] => by simp [rDiagMv, quadDiag]
  | d :: ds, m :: ms => by
    simp only [rDiagMv, map_add, map_mul, aeval_real_C, aeval_real_mon4Mv,
      List.map_cons, rDiagMv_eval_real x y H K ds ms]
    have hsq : evalMon4 (mulMon4 m m) x y H K = evalMon4 m x y H K * evalMon4 m x y H K := by
      simp [evalMon4, mulMon4, pow_add]; ring
    rw [hsq]
    unfold quadDiag
    simp only [List.zip_cons_cons, List.foldl_cons, zero_add]
    rw [foldl_add_shift (init := (d : ℝ) * evalMon4 m x y H K * evalMon4 m x y H K)]; ring

private theorem rOffMv_eval_real (x y H K : ℝ) (basis : List Mon4) (rOff : List (Nat × Nat × Int))
    (hbnd : checkOffBounds basis.length rOff = true) :
    MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (rOffMv basis rOff) =
      quadOff rOff (basis.map fun m => evalMon4 m x y H K) := by
  have hget : ∀ idx < basis.length, evalMon4 (getMon4D basis idx) x y H K =
      (basis.map fun m => evalMon4 m x y H K).getD idx 0 := by
    intro idx hlt
    unfold getMon4D
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  induction rOff with
  | nil => simp [rOffMv, quadOff]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_jb, hrest⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_jb
    have hij' : i < j := (blt_eq_true_iff _ _).mp hij
    have hj' : j < basis.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < basis.length := Nat.lt_trans hij' hj'
    simp only [rOffMv, map_add, map_mul, aeval_real_C, aeval_real_mon4Mv, ih hrest]
    have hmul : evalMon4 (mulMon4 (getMon4D basis i) (getMon4D basis j)) x y H K =
        evalMon4 (getMon4D basis i) x y H K * evalMon4 (getMon4D basis j) x y H K := by
      simp [evalMon4, mulMon4, pow_add]; ring
    rw [hmul, hget i hi', hget j hj']
    unfold quadOff
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift
      (init := 2 * (v : ℝ) * (basis.map fun m => evalMon4 m x y H K).getD i 0 *
        (basis.map fun m => evalMon4 m x y H K).getD j 0)
      (f := fun (t : Nat × Nat × Int) => 2 * (t.2.2 : ℝ) *
        (basis.map fun m => evalMon4 m x y H K).getD t.1 0 *
        (basis.map fun m => evalMon4 m x y H K).getD t.2.1 0)]
    push_cast; ring

/-- Formal polynomial `g(+) Q(+) + g(-) Q(-)` for one `PolySOSBlockKron`. -/
noncomputable def blockMv (blk : PolySOSBlockKron) : MvPolynomial (Fin 4) ℤ :=
  let g := sparse4Mv (expandLin4Prod blk.mult)
  let q := MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
           MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff)
  g * q + flipHK (g * q)

private theorem allEvenHKMult_flipHK : ∀ (p : List (Mon4 × Int)),
    allEvenHKMult p = true → flipHK (sparse4Mv p) = sparse4Mv p
  | [], _ => by simp [sparse4Mv]
  | (m, c) :: rest, h => by
    unfold allEvenHKMult at h
    obtain ⟨hm, hrest⟩ := (band_eq_true_iff _ _).mp h
    have hodd : mon4OddHK m = false := by cases h0 : mon4OddHK m <;> simp_all
    simp only [sparse4Mv, map_add, map_mul, flipHK_C, flipHK_mon4Mv, hodd,
      Bool.false_eq_true, ↓reduceIte, one_mul, allEvenHKMult_flipHK rest hrest]

private theorem allSameParity_colMv (par : Bool) :
    ∀ (cs : List Int) (ms : List Mon4),
      allSameParity par ms = true →
      flipHK (colMv cs ms) = (if par then -1 else 1) * colMv cs ms
  | [], _, _ => by simp [colMv]
  | _ :: _, [], _ => by simp [colMv]
  | c :: cs, m :: ms, h => by
    unfold allSameParity at h
    obtain ⟨hm, hrest⟩ := (band_eq_true_iff _ _).mp h
    have hpar : mon4OddHK m = par := beq_iff_eq.mp hm
    simp only [colMv, map_add, map_mul, flipHK_C, flipHK_mon4Mv, hpar,
      allSameParity_colMv par cs ms hrest]
    ring

private theorem allSameParity_sumColsMv (par : Bool) (basis : List Mon4) (cols : List (List Int))
    (h : allSameParity par basis = true) :
    flipHK (sumColsMv basis cols) = sumColsMv basis cols := by
  induction cols with
  | nil => simp [sumColsMv]
  | cons col rest ih =>
    simp only [sumColsMv, map_add, map_mul, allSameParity_colMv par col basis h, ih]
    cases par <;> simp <;> ring

private theorem allSameParity_getMon4D (par : Bool) (basis : List Mon4)
    (h : allSameParity par basis = true) {idx : Nat} (hlt : idx < basis.length) :
    mon4OddHK (getMon4D basis idx) = par := by
  unfold getMon4D
  rw [List.getD_eq_getElem _ _ hlt]
  have hall : ∀ (ms : List Mon4), allSameParity par ms = true → ∀ m ∈ ms, mon4OddHK m = par := by
    intro ms
    induction ms with
    | nil => intro _ _ hm; nomatch hm
    | cons x xs ih =>
      intro hms m hm
      unfold allSameParity at hms
      obtain ⟨hx, hxs⟩ := (band_eq_true_iff _ _).mp hms
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact beq_iff_eq.mp hx
      · exact ih hxs m hm'
  exact hall basis h _ (List.getElem_mem hlt)

private theorem allSameParity_rOffMv (par : Bool) (basis : List Mon4) (rOff : List (Nat × Nat × Int))
    (h : allSameParity par basis = true) (hbnd : checkOffBounds basis.length rOff = true) :
    flipHK (rOffMv basis rOff) = rOffMv basis rOff := by
  induction rOff with
  | nil => simp [rOffMv]
  | cons t ts ih =>
    rcases t with ⟨i, j, v⟩
    unfold checkOffBounds at hbnd
    obtain ⟨hij_jb, hrest⟩ := (band_eq_true_iff _ _).mp hbnd
    obtain ⟨hij, hj⟩ := (band_eq_true_iff _ _).mp hij_jb
    have hij' : i < j := (blt_eq_true_iff _ _).mp hij
    have hj' : j < basis.length := (blt_eq_true_iff _ _).mp hj
    have hi' : i < basis.length := Nat.lt_trans hij' hj'
    have hpi := allSameParity_getMon4D par basis h hi'
    have hpj := allSameParity_getMon4D par basis h hj'
    have hev : ¬ (mon4OddHK (mulMon4 (getMon4D basis i) (getMon4D basis j)) = true) := by
      rw [mon4OddHK_iff]
      unfold mulMon4; dsimp only
      cases par
      · have hi0 : ((getMon4D basis i).2.2.1 + (getMon4D basis i).2.2.2) % 2 ≠ 1 := fun h1 => by
          have := (mon4OddHK_iff _).mpr h1; simp [hpi] at this
        have hj0 : ((getMon4D basis j).2.2.1 + (getMon4D basis j).2.2.2) % 2 ≠ 1 := fun h1 => by
          have := (mon4OddHK_iff _).mpr h1; simp [hpj] at this
        omega
      · have hi1 : ((getMon4D basis i).2.2.1 + (getMon4D basis i).2.2.2) % 2 = 1 :=
          (mon4OddHK_iff _).mp hpi
        have hj1 : ((getMon4D basis j).2.2.1 + (getMon4D basis j).2.2.2) % 2 = 1 :=
          (mon4OddHK_iff _).mp hpj
        omega
    simp only [rOffMv, map_add, map_mul, flipHK_C, flipHK_mon4Mv, if_neg hev, one_mul, ih hrest]

private theorem checkBlockInvOk_flipHK (blk : PolySOSBlockKron)
    (hinv : checkBlockInvOk (expandLin4Prod blk.mult) blk.basis = true)
    (hbnd : checkOffBounds blk.basis.length blk.rOff = true) :
    let g := sparse4Mv (expandLin4Prod blk.mult)
    let q := MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
             MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff)
    flipHK (g * q) = g * q := by
  intro g q
  unfold checkBlockInvOk at hinv
  obtain ⟨hmult, hbas⟩ := (band_eq_true_iff _ _).mp hinv
  have hg : flipHK g = g := allEvenHKMult_flipHK _ hmult
  have hq : flipHK q = q := by
    cases hb : blk.basis with
    | nil =>
      have hoff : blk.rOff = [] := by
        cases ho : blk.rOff with
        | nil => rfl
        | cons t ts =>
          rcases t with ⟨i, j, v⟩
          rw [hb, ho] at hbnd
          unfold checkOffBounds at hbnd
          obtain ⟨h1, _⟩ := (band_eq_true_iff _ _).mp hbnd
          obtain ⟨_, h2⟩ := (band_eq_true_iff _ _).mp h1
          have := (blt_eq_true_iff _ _).mp h2
          simp at this
      have hsc : sumColsMv [] blk.cCols = 0 := by
        induction blk.cCols with
        | nil => rfl
        | cons c cs ih => simp [sumColsMv, colMv, ih]
      simp [q, hb, hoff, hsc, rDiagMv, rOffMv]
    | cons m0 ms =>
      rw [hb] at hbas
      have hall : allSameParity (mon4OddHK m0) (m0 :: ms) = true := by
        unfold allSameParity
        exact (band_eq_true_iff _ _).mpr ⟨beq_self_eq_true _, hbas⟩
      rw [← hb] at hall
      simp only [q, map_add, map_mul, flipHK_C,
        allSameParity_sumColsMv _ _ _ hall, rDiagMv_flipHK,
        allSameParity_rOffMv _ _ _ hall hbnd]
  rw [map_mul, hg, hq]

private theorem evalBlockKron_eq (D B : Nat) (blk : PolySOSBlockKron)
    (hok : checkBlockStructKron D blk (expandLin4Prod blk.mult) = true) :
    evalBlockKron B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1))
      (expandLin4Prod blk.mult) blk = MvPolynomial.aeval (kronPt4 D B) (blockMv blk) := by
  unfold checkBlockStructKron at hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hrlen, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hdom, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hinv⟩ := (band_eq_true_iff _ _).mp hok
  have hrlen' : blk.rDiag.length = blk.basis.length := (beq_eq_true_iff _ _).mp hrlen
  have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
    unfold checkDiagDom at hdom
    rw [hrlen'] at hdom
    exact ((band_eq_true_iff _ _).mp hdom).1
  have hC : ∀ z : ℤ, MvPolynomial.aeval (kronPt4 D B) (MvPolynomial.C z) = z := fun z => by simp
  unfold evalBlockKron blockMv
  dsimp only
  split_ifs with hbi
  · rw [if_pos hbi] at hinv
    have hfl := checkBlockInvOk_flipHK blk hinv hbnd
    dsimp only at hfl
    rw [hfl, map_add, map_mul, map_add, map_mul, map_mul, map_add,
        hC, hC,
        sparse4Mv_kron_pos, sumColsKronPosAux_eq, evalRDiagKronAux_eq, evalROffKronPosAux_eq]
    simp only [zero_add, int_add_eq', int_mul_eq']
    ring
  · rw [sparse4Mv_kron_both, sumColsKronBothAux_eq, evalRDiagKronAux_eq, evalROffKronBothAux_eq]
    dsimp only
    simp only [zero_add, map_add, map_mul, flipHK_C, hC,
      rDiagMv_flipHK, int_add_eq', int_mul_eq']

private theorem allBasisDegOk_sound {D multLen : Nat} {basis : List Mon4}
    (h : allBasisDegOk D multLen basis = true) :
    ∀ m ∈ basis, 2 * mon4TotDeg m + multLen ≤ D := by
  induction basis with
  | nil => intro _ hm; nomatch hm
  | cons m ms ih =>
    unfold allBasisDegOk at h
    obtain ⟨hm, hms⟩ := (band_eq_true_iff _ _).mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (ble_eq_true_iff _ _).mp hm
    · exact ih hms x hx'

private theorem blockMv_props {D : Nat} (blk : PolySOSBlockKron)
    (hok : checkBlockStructKron D blk (expandLin4Prod blk.mult) = true) :
    HasTotDeg4 D (blockMv blk) ∧
    l1Norm4 (blockMv blk) ≤ blockKronL1 (expandLin4Prod blk.mult) blk ∧
    ∀ a b h k : ℝ, a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      0 ≤ MvPolynomial.aeval (![2 * a - 1, 2 * b - 1, 2 * h, 2 * k] : Fin 4 → ℝ) (blockMv blk) := by
  unfold checkBlockStructKron at hok
  obtain ⟨hc0, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hr0, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨_, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hrlen, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hdom, hok⟩ := (band_eq_true_iff _ _).mp hok
  obtain ⟨hdeg, _⟩ := (band_eq_true_iff _ _).mp hok
  have hrlen' : blk.rDiag.length = blk.basis.length := (beq_eq_true_iff _ _).mp hrlen
  have hbnd : checkOffBounds blk.basis.length blk.rOff = true := by
    unfold checkDiagDom at hdom; rw [hrlen'] at hdom; exact ((band_eq_true_iff _ _).mp hdom).1
  have hbas := allBasisDegOk_sound hdeg
  let dHalf := (D - blk.mult.length) / 2
  have hbas_d : ∀ m ∈ blk.basis, mon4TotDeg m ≤ dHalf := by
    intro m hm; have := hbas m hm; omega
  have hg_deg : HasTotDeg4 blk.mult.length (sparse4Mv (expandLin4Prod blk.mult)) :=
    hasTotDeg4_sparse4Mv (sparse4_deg_expandLin4Prod blk.mult)
  have hq_deg : HasTotDeg4 (dHalf + dHalf)
      (MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
       MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff)) :=
    hasTotDeg4_add
      (hasTotDeg4_smul_C _ (hasTotDeg4_sumColsMv _ _ hbas_d))
      (hasTotDeg4_smul_C _ (hasTotDeg4_add (hasTotDeg4_rDiagMv _ _ hbas_d) (hasTotDeg4_rOffMv _ _ hbas_d)))
  have hgq_deg : HasTotDeg4 D
      (sparse4Mv (expandLin4Prod blk.mult) *
        (MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
         MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff))) := by
    by_cases hne : blk.basis = []
    · have hsc : sumColsMv [] blk.cCols = 0 := by
        induction blk.cCols with
        | nil => rfl
        | cons _ _ ih => simp [sumColsMv, colMv, ih]
      have hoff : blk.rOff = [] := by
        cases ho : blk.rOff with
        | nil => rfl
        | cons t ts =>
          rcases t with ⟨i, j, v⟩
          rw [hne, ho] at hbnd; unfold checkOffBounds at hbnd
          obtain ⟨h1, _⟩ := (band_eq_true_iff _ _).mp hbnd
          obtain ⟨_, h2⟩ := (band_eq_true_iff _ _).mp h1
          have := (blt_eq_true_iff _ _).mp h2; simp at this
      simp [hne, hsc, hoff, rDiagMv, rOffMv, hasTotDeg4_zero]
    · obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil blk.basis hne
      have hml : blk.mult.length ≤ D := by have := hbas m0 hm0; omega
      exact hasTotDeg4_mono (hasTotDeg4_mul hg_deg hq_deg) (by omega)
  refine ⟨hasTotDeg4_add hgq_deg (hasTotDeg4_flipHK hgq_deg), ?_, ?_⟩
  · -- L1 bound
    unfold blockMv blockKronL1
    dsimp only
    set p := sparse4Mv (expandLin4Prod blk.mult) *
      (MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
       MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff))
    have hfl : l1Norm4 (flipHK p) ≤ l1Norm4 p := l1Norm4_flipHK p
    have hprod : l1Norm4 p ≤
      sparse4L1Aux (expandLin4Prod blk.mult) 0 *
        (blk.cScale.natAbs * sumColL1SqAux blk.cCols 0 +
         blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)) := by
      refine (l1Norm4_mul_le _ _).trans (Nat.mul_le_mul (l1Norm4_sparse4Mv _) ?_)
      refine (l1Norm4_add_le _ _).trans (Nat.add_le_add ?_ ?_)
      · exact (l1Norm4_mul_le _ _).trans (by rw [l1Norm4_C]; exact Nat.mul_le_mul_left _ (l1Norm4_sumColsMv _ _))
      · refine (l1Norm4_mul_le _ _).trans ?_
        rw [l1Norm4_C]
        exact Nat.mul_le_mul_left _ ((l1Norm4_add_le _ _).trans
          (Nat.add_le_add (l1Norm4_rDiagMv _ _) (l1Norm4_rOffMv _ _)))
    have hadd := l1Norm4_add_le p (flipHK p)
    calc l1Norm4 (p + flipHK p)
        ≤ l1Norm4 p + l1Norm4 (flipHK p) := hadd
      _ ≤ 2 * l1Norm4 p := by omega
      _ ≤ 2 * (sparse4L1Aux (expandLin4Prod blk.mult) 0 *
            (blk.cScale.natAbs * sumColL1SqAux blk.cCols 0 +
             blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0))) :=
          Nat.mul_le_mul_left 2 hprod
      _ = 2 * sparse4L1Aux (expandLin4Prod blk.mult) 0 *
            (blk.cScale.natAbs * sumColL1SqAux blk.cCols 0 +
             blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)) := by ring
  · -- Nonnegativity over ℝ
    intro a b h k hahp hahm hbkp hbkm
    unfold blockMv
    dsimp only
    rw [map_add, aeval_real_flipHK]
    have hpt : ∀ (h' k' : ℝ), a + h' ∈ Icc (0 : ℝ) 1 → a - h' ∈ Icc (0 : ℝ) 1 →
        b + k' ∈ Icc (0 : ℝ) 1 → b - k' ∈ Icc (0 : ℝ) 1 →
        0 ≤ MvPolynomial.aeval (![2 * a - 1, 2 * b - 1, 2 * h', 2 * k'] : Fin 4 → ℝ)
          (sparse4Mv (expandLin4Prod blk.mult) *
            (MvPolynomial.C blk.cScale * sumColsMv blk.basis blk.cCols +
             MvPolynomial.C blk.rScale * (rDiagMv blk.rDiag blk.basis + rOffMv blk.basis blk.rOff))) := by
      intro h' k' ha1 ha2 hb1 hb2
      rw [map_mul, map_add, map_mul, map_mul, map_add, aeval_real_C, aeval_real_C,
          sparse4Mv_eval_real, rDiagMv_eval_real, rOffMv_eval_real _ _ _ _ _ _ hbnd]
      have hg_nn : 0 ≤ evalSparse4 (expandLin4Prod blk.mult) (2 * a - 1) (2 * b - 1) (2 * h') (2 * k') :=
        evalSparse4_expandLin4Prod_nonneg blk.mult ha1 ha2 hb1 hb2
      have hc_nn : (0 : ℝ) ≤ (blk.cScale : ℝ) := intNonneg_sound hc0
      have hr_nn : (0 : ℝ) ≤ (blk.rScale : ℝ) := intNonneg_sound hr0
      have hsc_nn := sumColsMv_eval_nonneg blk.basis blk.cCols (2 * a - 1) (2 * b - 1) (2 * h') (2 * k')
      have hdd_nn := quadDiagDom_nonneg (vals := blk.basis.map fun m => evalMon4 m (2 * a - 1) (2 * b - 1) (2 * h') (2 * k'))
        (by rw [hrlen', List.length_map]) hdom
      exact mul_nonneg hg_nn (add_nonneg (mul_nonneg hc_nn hsc_nn) (mul_nonneg hr_nn hdd_nn))
    have h1 := hpt h k hahp hahm hbkp hbkm
    have h2 := hpt (-h) (-k) (by simpa [sub_eq_add_neg] using hahm) (by simpa [sub_neg_eq_add] using hahp)
      (by simpa [sub_eq_add_neg] using hbkm) (by simpa [sub_neg_eq_add] using hbkp)
    have hneg : (![2 * a - 1, 2 * b - 1, -(2 * h), -(2 * k)] : Fin 4 → ℝ) =
        ![2 * a - 1, 2 * b - 1, 2 * (-h), 2 * (-k)] := by
      funext i; fin_cases i <;> simp <;> ring
    rw [hneg]
    exact add_nonneg h1 h2

/-- Formal `MvPolynomial (Fin 4) ℤ` for `2 * lhsScale * rDen * pDen * Δ_r P`. -/
noncomputable def deltaTermMvQ (rNum rDen c2 : Int) (i j p : Nat) : Nat → MvPolynomial (Fin 4) ℤ
  | 0 =>
    if Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) then
      MvPolynomial.C (c2 * rDen * Int.ofNat (chooseNat i p)) * mon4Mv (i - p, j, p, 0)
    else 0
  | q + 1 =>
    let q' := q + 1
    let prev := deltaTermMvQ rNum rDen c2 i j p q
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      prev + MvPolynomial.C (c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')) * mon4Mv (i - p, j - q', p, q')
    else if Bool.and pOdd qOdd then
      prev + MvPolynomial.C (c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')) * mon4Mv (i - p, j - q', p, q')
    else prev

noncomputable def deltaTermMvP (rNum rDen c2 : Int) (i j : Nat) : Nat → MvPolynomial (Fin 4) ℤ
  | 0 => deltaTermMvQ rNum rDen c2 i j 0 j
  | p + 1 => deltaTermMvP rNum rDen c2 i j p + deltaTermMvQ rNum rDen c2 i j (p + 1) j

noncomputable def lhsDeltaMv (rNum : Int) (rDen lhsScale : Nat) (pTerms : List (Nat × Nat × Int)) :
    MvPolynomial (Fin 4) ℤ :=
  pTerms.foldl (fun acc (i, j, c) => acc + deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) 0

private theorem evalDeltaKronQ_eq (D B : Nat) (rNum rDen c2 : Int) (i j p : Nat) :
    ∀ (q : Nat) (acc : Int),
      evalDeltaKronQ B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen c2 i j p q acc =
        acc + MvPolynomial.aeval (kronPt4 D B) (deltaTermMvQ rNum rDen c2 i j p q)
  | 0, acc => by
    unfold evalDeltaKronQ deltaTermMvQ
    split_ifs
    · simp only [withInt_eq, id, aeval_kron_C_mul_mon4Mv, int_add_eq']
    · simp
  | q + 1, acc => by
    unfold evalDeltaKronQ deltaTermMvQ
    dsimp only
    rw [evalDeltaKronQ_eq D B rNum rDen c2 i j p q acc]
    split_ifs
    · simp only [withInt_eq, id, map_add, aeval_kron_C_mul_mon4Mv, int_add_eq']; ring
    · simp only [withInt_eq, id, map_add, aeval_kron_C_mul_mon4Mv, int_add_eq']; ring
    · rfl

private theorem evalDeltaKronP_eq (D B : Nat) (rNum rDen c2 : Int) (i j : Nat) :
    ∀ (p : Nat) (acc : Int),
      evalDeltaKronP B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen c2 i j p acc =
        acc + MvPolynomial.aeval (kronPt4 D B) (deltaTermMvP rNum rDen c2 i j p)
  | 0, acc => evalDeltaKronQ_eq D B rNum rDen c2 i j 0 j acc
  | p + 1, acc => by
    unfold evalDeltaKronP deltaTermMvP
    rw [evalDeltaKronP_eq D B rNum rDen c2 i j p acc, evalDeltaKronQ_eq, map_add]
    ring

private theorem evalLhsDeltaKron_eq (D B : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) :
    evalLhsDeltaKron B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum rDen lhsScale pTerms =
      MvPolynomial.aeval (kronPt4 D B) (lhsDeltaMv rNum rDen lhsScale pTerms) := by
  unfold evalLhsDeltaKron lhsDeltaMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (accI : Int) (accP : MvPolynomial (Fin 4) ℤ),
      accI = MvPolynomial.aeval (kronPt4 D B) accP →
      ps.foldl (fun acc (i, j, c) =>
        withInt (Int.ofNat (2 * lhsScale) * c) fun c2 =>
          evalDeltaKronP B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) rNum (Int.ofNat rDen) c2 i j i acc) accI =
      MvPolynomial.aeval (kronPt4 D B)
        (ps.foldl (fun acc (i, j, c) => acc + deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) accP) := by
    intro ps
    induction ps with
    | nil => intro _ _ h; exact h
    | cons t ts ih =>
      intro accI accP h
      rcases t with ⟨i, j, c⟩
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only
      rw [withInt_eq]
      exact ih _ _ (by rw [evalDeltaKronP_eq, map_add, h])
  exact hgen pTerms 0 0 (by simp)

private theorem hasTotDeg4_deltaTermMvQ {D : Nat} (rNum rDen c2 : Int) {i j p : Nat}
    (hij : i + j ≤ D) (hp : p ≤ i) :
    ∀ q ≤ j, HasTotDeg4 D (deltaTermMvQ rNum rDen c2 i j p q)
  | 0, _ => by
    unfold deltaTermMvQ
    split_ifs
    · refine hasTotDeg4_smul_C _ (hasTotDeg4_mono (hasTotDeg4_mon4Mv _) ?_)
      simp only [mon4TotDeg]; omega
    · exact hasTotDeg4_zero D
  | q + 1, hq => by
    unfold deltaTermMvQ
    dsimp only
    have hprev := hasTotDeg4_deltaTermMvQ rNum rDen c2 hij hp q (by omega)
    split_ifs
    · refine hasTotDeg4_add hprev (hasTotDeg4_smul_C _ (hasTotDeg4_mono (hasTotDeg4_mon4Mv _) ?_))
      simp only [mon4TotDeg]; omega
    · refine hasTotDeg4_add hprev (hasTotDeg4_smul_C _ (hasTotDeg4_mono (hasTotDeg4_mon4Mv _) ?_))
      simp only [mon4TotDeg]; omega
    · exact hprev

private theorem hasTotDeg4_deltaTermMvP {D : Nat} (rNum rDen c2 : Int) {i j : Nat}
    (hij : i + j ≤ D) : ∀ p ≤ i, HasTotDeg4 D (deltaTermMvP rNum rDen c2 i j p)
  | 0, hp => hasTotDeg4_deltaTermMvQ rNum rDen c2 hij hp j le_rfl
  | p + 1, hp =>
    hasTotDeg4_add (hasTotDeg4_deltaTermMvP rNum rDen c2 hij p (by omega))
      (hasTotDeg4_deltaTermMvQ rNum rDen c2 hij hp j le_rfl)

private theorem l1Norm4_deltaTermMvQ {rNum : Int} {rDen : Nat} (c2 : Int)
    (hr : rNum.natAbs ≤ rDen) (i j p : Nat) :
    ∀ q : Nat, l1Norm4 (deltaTermMvQ rNum (Int.ofNat rDen) c2 i j p q) ≤
      c2.natAbs * rDen * chooseNat i p * (∑ k ∈ Finset.range (q + 1), chooseNat j k)
  | 0 => by
    unfold deltaTermMvQ
    simp only [Nat.zero_add, Finset.sum_range_one, chooseNat, mul_one]
    split_ifs
    · rw [l1Norm4_C_mul_mon4Mv, Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; exact le_rfl
    · rw [l1Norm4_zero]; exact Nat.zero_le _
  | q + 1 => by
    unfold deltaTermMvQ
    dsimp only
    rw [Finset.sum_range_succ, mul_add]
    have hprev := l1Norm4_deltaTermMvQ c2 hr i j p q
    split_ifs
    · refine (l1Norm4_add_le _ _).trans (Nat.add_le_add hprev ?_)
      rw [l1Norm4_C_mul_mon4Mv, Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; ring_nf; exact le_rfl
    · refine (l1Norm4_add_le _ _).trans (Nat.add_le_add hprev ?_)
      rw [l1Norm4_C_mul_mon4Mv, Int.natAbs_mul, Int.natAbs_mul]
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
      have h1 : c2.natAbs * rNum.natAbs * (chooseNat i p * chooseNat j (q + 1)) ≤
          c2.natAbs * rDen * (chooseNat i p * chooseNat j (q + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
      linarith
    · exact hprev.trans (Nat.le_add_right _ _)

private theorem chooseNat_sum_eq (n : Nat) :
    ∑ k ∈ Finset.range (n + 1), chooseNat n k = 2 ^ n := by
  have h : ∑ k ∈ Finset.range (n + 1), chooseNat n k = ∑ k ∈ Finset.range (n + 1), Nat.choose n k :=
    Finset.sum_congr rfl fun k _ => chooseNat_eq_choose n k
  rw [h, Nat.sum_range_choose]

private theorem l1Norm4_deltaTermMvP {rNum : Int} {rDen : Nat} (c2 : Int)
    (hr : rNum.natAbs ≤ rDen) (i j : Nat) :
    ∀ p : Nat, l1Norm4 (deltaTermMvP rNum (Int.ofNat rDen) c2 i j p) ≤
      c2.natAbs * rDen * (∑ k ∈ Finset.range (p + 1), chooseNat i k) * 2 ^ j
  | 0 => by
    simpa [deltaTermMvP, Finset.sum_range_one, chooseNat, chooseNat_sum_eq] using
      l1Norm4_deltaTermMvQ c2 hr i j 0 j
  | p + 1 => by
    unfold deltaTermMvP
    rw [Finset.sum_range_succ, mul_add, add_mul]
    refine (l1Norm4_add_le _ _).trans (Nat.add_le_add (l1Norm4_deltaTermMvP c2 hr i j p) ?_)
    simpa [chooseNat_sum_eq] using l1Norm4_deltaTermMvQ c2 hr i j (p + 1) j

private theorem lhsDeltaMv_deg_and_l1 {D : Nat} {rNum : Int} {rDen lhsScale : Nat}
    {pTerms : List (Nat × Nat × Int)}
    (hr : rNum.natAbs ≤ rDen) (hdeg : allPTermsDegOk D pTerms = true) :
    HasTotDeg4 D (lhsDeltaMv rNum rDen lhsScale pTerms) ∧
    l1Norm4 (lhsDeltaMv rNum rDen lhsScale pTerms) ≤
      lhsDeltaL1Aux (2 * lhsScale * rDen) pTerms 0 := by
  unfold lhsDeltaMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (accP : MvPolynomial (Fin 4) ℤ) (accN : Nat),
      allPTermsDegOk D ps = true →
      HasTotDeg4 D accP →
      l1Norm4 accP ≤ accN →
      HasTotDeg4 D (ps.foldl (fun acc (i, j, c) =>
        acc + deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) accP) ∧
      l1Norm4 (ps.foldl (fun acc (i, j, c) =>
        acc + deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) accP) ≤
        lhsDeltaL1Aux (2 * lhsScale * rDen) ps accN := by
    intro ps
    induction ps with
    | nil => intro accP accN _ hd hl; exact ⟨hd, hl⟩
    | cons t ts ih =>
      intro accP accN hps hd hl
      rcases t with ⟨i, j, c⟩
      unfold allPTermsDegOk at hps
      obtain ⟨hij, hts⟩ := (band_eq_true_iff _ _).mp hps
      have hij' : i + j ≤ D := (ble_eq_true_iff _ _).mp hij
      simp only [List.foldl_cons, lhsDeltaL1Aux, withNat_eq]
      apply ih _ _ hts (hasTotDeg4_add hd (hasTotDeg4_deltaTermMvP _ _ _ hij' i le_rfl))
      refine (l1Norm4_add_le _ _).trans (Nat.add_le_add hl ?_)
      have h1 := l1Norm4_deltaTermMvP (Int.ofNat (2 * lhsScale) * c) hr i j i
      rw [chooseNat_sum_eq, Int.natAbs_mul] at h1
      simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, nat_shiftLeft_eq', one_mul, pow_add] at h1 ⊢
      calc l1Norm4 (deltaTermMvP rNum (↑rDen) (↑(2 * lhsScale) * c) i j i)
          ≤ 2 * lhsScale * c.natAbs * rDen * 2 ^ i * 2 ^ j := h1
        _ = 2 * lhsScale * rDen * c.natAbs * (2 ^ i * 2 ^ j) := by ring
  exact hgen pTerms 0 0 hdeg (hasTotDeg4_zero D) (by simp [l1Norm4_zero])

private theorem deltaTermMvQ_eval_real (rNum rDen c2 : Int) (i j p : Nat) (x y H K : ℝ) :
    ∀ q : Nat,
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (deltaTermMvQ rNum rDen c2 i j p q) =
      (c2 : ℝ) * ∑ k ∈ Finset.range (q + 1),
        if p = 0 ∧ k = 0 then 0
        else if p % 2 = 0 ∧ k % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j k : ℝ) * x ^ (i - p) * y ^ (j - k) * H ^ p * K ^ k
        else if p % 2 = 1 ∧ k % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i p : ℝ) * (Nat.choose j k : ℝ) * x ^ (i - p) * y ^ (j - k) * H ^ p * K ^ k
        else 0
  | 0 => by
    unfold deltaTermMvQ
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_zero, pow_zero, Nat.zero_mod, and_true]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · have hp_pos : Nat.blt 0 p = true := (blt_eq_true_iff _ _).mpr (Nat.pos_of_ne_zero hp0)
      by_cases hpe : p % 2 = 0
      · have hpe' : Nat.beq (Nat.mod p 2) 0 = true := by rw [nat_mod_eq', beq_eq_true_iff]; exact hpe
        rw [if_pos (by simp [hpe', hp_pos]), if_neg (by omega), if_pos hpe]
        simp only [map_mul, aeval_real_C, aeval_real_mon4Mv, evalMon4,
          Int.ofNat_eq_natCast, Int.cast_natCast,
          chooseNat_eq_choose, pow_zero, mul_one]
        ring
      · have hpe' : Nat.beq (Nat.mod p 2) 0 = false := by rw [nat_mod_eq', beq_eq_false_iff]; exact hpe
        rw [if_neg (by simp [hpe']), if_neg (by omega), if_neg hpe, if_neg (by omega)]
        simp
  | q + 1 => by
    unfold deltaTermMvQ
    dsimp only
    rw [Finset.sum_range_succ, mul_add, ← deltaTermMvQ_eval_real rNum rDen c2 i j p x y H K q]
    have hq_ne : q + 1 ≠ 0 := Nat.succ_ne_zero q
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one (q + 1) with hq | hq
    · have h1 : Nat.beq (Nat.mod p 2) 1 = false := by rw [nat_mod_eq', beq_eq_false_iff]; omega
      have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by rw [nat_mod_eq', beq_eq_false_iff]; omega
      rw [if_pos (by simp [h1, h2]), if_neg (by omega), if_pos ⟨hp, hq⟩]
      simp only [map_add, map_mul, aeval_real_C, aeval_real_mon4Mv, evalMon4,
        Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, chooseNat_eq_choose]
      ring
    · have h1 : Nat.beq (Nat.mod p 2) 1 = false := by rw [nat_mod_eq', beq_eq_false_iff]; omega
      have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = true := by rw [nat_mod_eq', beq_eq_true_iff]; exact hq
      rw [if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2]),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]
    · have h1 : Nat.beq (Nat.mod p 2) 1 = true := by rw [nat_mod_eq', beq_eq_true_iff]; exact hp
      have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = false := by rw [nat_mod_eq', beq_eq_false_iff]; omega
      rw [if_neg (by simp [h1, h2]), if_neg (by simp [h1, h2]),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), mul_zero, add_zero]
    · have h1 : Nat.beq (Nat.mod p 2) 1 = true := by rw [nat_mod_eq', beq_eq_true_iff]; exact hp
      have h2 : Nat.beq (Nat.mod (q + 1) 2) 1 = true := by rw [nat_mod_eq', beq_eq_true_iff]; exact hq
      rw [if_neg (by simp [h1, h2]), if_pos (by simp [h1, h2]),
          if_neg (by omega), if_neg (by omega), if_pos ⟨hp, hq⟩]
      simp only [map_add, map_mul, aeval_real_C, aeval_real_mon4Mv, evalMon4,
        Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, chooseNat_eq_choose]
      ring

private theorem deltaTermMvP_eval_real (rNum rDen c2 : Int) (i j : Nat) (x y H K : ℝ) :
    ∀ p : Nat,
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (deltaTermMvP rNum rDen c2 i j p) =
      (c2 : ℝ) * ∑ u ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (j + 1),
        if u = 0 ∧ k = 0 then 0
        else if u % 2 = 0 ∧ k % 2 = 0 then
          (rDen : ℝ) * (Nat.choose i u : ℝ) * (Nat.choose j k : ℝ) * x ^ (i - u) * y ^ (j - k) * H ^ u * K ^ k
        else if u % 2 = 1 ∧ k % 2 = 1 then
          (rNum : ℝ) * (Nat.choose i u : ℝ) * (Nat.choose j k : ℝ) * x ^ (i - u) * y ^ (j - k) * H ^ u * K ^ k
        else 0
  | 0 => by
    simpa [deltaTermMvP, Finset.sum_range_one] using deltaTermMvQ_eval_real rNum rDen c2 i j 0 x y H K j
  | p + 1 => by
    unfold deltaTermMvP
    rw [map_add, deltaTermMvP_eval_real rNum rDen c2 i j x y H K p,
        deltaTermMvQ_eval_real, Finset.sum_range_succ (n := p + 1), mul_add]

private theorem lhsDeltaMv_eval_real (rNum : Int) {rDen lhsScale : Nat} (hrDen : (rDen : ℝ) ≠ 0)
    (pTerms : List (Nat × Nat × Int)) (x y H K : ℝ) :
    MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) (lhsDeltaMv rNum rDen lhsScale pTerms) =
      2 * (lhsScale : ℝ) * (rDen : ℝ) *
        (((1 + (rNum : ℝ) / (rDen : ℝ)) / 4) *
          (evalPolyXY pTerms (x + H) (y + K) + evalPolyXY pTerms (x - H) (y - K)) +
         ((1 - (rNum : ℝ) / (rDen : ℝ)) / 4) *
          (evalPolyXY pTerms (x + H) (y - K) + evalPolyXY pTerms (x - H) (y + K)) -
         evalPolyXY pTerms x y) := by
  have hmon : ∀ (i j : Nat) (c : Int),
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ)
        (deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) =
      2 * (lhsScale : ℝ) * (rDen : ℝ) * (c : ℝ) *
        (((1 + (rNum : ℝ) / (rDen : ℝ)) / 4) * ((x + H) ^ i * (y + K) ^ j + (x - H) ^ i * (y - K) ^ j) +
         ((1 - (rNum : ℝ) / (rDen : ℝ)) / 4) * ((x + H) ^ i * (y - K) ^ j + (x - H) ^ i * (y + K) ^ j) -
         x ^ i * y ^ j) := by
    intro i j c
    rw [deltaTermMvP_eval_real]
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hbin := monomial_twoPtOp_binomial (rNum : ℝ) (rDen : ℝ) i j x y H K
    rw [← hbin]
    field_simp [hrDen]
    ring
  unfold lhsDeltaMv
  have hgen : ∀ (ps : List (Nat × Nat × Int)) (acc : MvPolynomial (Fin 4) ℤ),
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ)
        (ps.foldl (fun a (i, j, c) => a + deltaTermMvP rNum (Int.ofNat rDen) (Int.ofNat (2 * lhsScale) * c) i j i) acc) =
      MvPolynomial.aeval (![x, y, H, K] : Fin 4 → ℝ) acc +
      2 * (lhsScale : ℝ) * (rDen : ℝ) *
        (((1 + (rNum : ℝ) / (rDen : ℝ)) / 4) *
          (evalPolyXY ps (x + H) (y + K) + evalPolyXY ps (x - H) (y - K)) +
         ((1 - (rNum : ℝ) / (rDen : ℝ)) / 4) *
          (evalPolyXY ps (x + H) (y - K) + evalPolyXY ps (x - H) (y + K)) -
         evalPolyXY ps x y) := by
    intro ps
    induction ps with
    | nil => intro acc; simp [evalPolyXY]
    | cons t ts ih =>
      intro acc; rcases t with ⟨i, j, c⟩
      simp only [List.foldl_cons]
      rw [ih, map_add, hmon i j c]
      have hcons : ∀ u v : ℝ, evalPolyXY ((i, j, c) :: ts) u v = (c : ℝ) * u ^ i * v ^ j + evalPolyXY ts u v := by
        intro u v; unfold evalPolyXY; simp only [List.foldl_cons, zero_add]; rw [foldl_add_shift]
      rw [hcons (x + H) (y + K), hcons (x - H) (y - K), hcons (x + H) (y - K),
          hcons (x - H) (y + K), hcons x y]
      ring
  simpa using hgen pTerms 0

/-- Formal sum of all blocks in a `PolySOSCertKron`. -/
noncomputable def blocksMv : List PolySOSBlockKron → MvPolynomial (Fin 4) ℤ
  | [] => 0
  | blk :: rest => blockMv blk + blocksMv rest

private theorem checkAndEvalBlocksKron_sound (D B : Nat) (blks : List PolySOSBlockKron)
    (accVal : Int) (accMaj : Nat)
    (hok : (checkAndEvalBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) blks accVal accMaj).2.2 = true) :
    (checkAndEvalBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) blks accVal accMaj).1 =
      accVal + MvPolynomial.aeval (kronPt4 D B) (blocksMv blks) ∧
    l1Norm4 (blocksMv blks) + accMaj ≤
      (checkAndEvalBlocksKron D B (D + 1) ((D + 1) * (D + 1)) (((D + 1) * (D + 1)) * (D + 1)) blks accVal accMaj).2.1 ∧
    HasTotDeg4 D (blocksMv blks) ∧
    ∀ a b h k : ℝ, a + h ∈ Icc (0 : ℝ) 1 → a - h ∈ Icc (0 : ℝ) 1 →
      b + k ∈ Icc (0 : ℝ) 1 → b - k ∈ Icc (0 : ℝ) 1 →
      0 ≤ MvPolynomial.aeval (![2 * a - 1, 2 * b - 1, 2 * h, 2 * k] : Fin 4 → ℝ) (blocksMv blks) := by
  induction blks generalizing accVal accMaj with
  | nil =>
    refine ⟨by simp [checkAndEvalBlocksKron, blocksMv],
            by simp [checkAndEvalBlocksKron, blocksMv, l1Norm4_zero],
            hasTotDeg4_zero D, fun _ _ _ _ _ _ _ _ => by simp [blocksMv]⟩
  | cons blk rest ih =>
    unfold checkAndEvalBlocksKron at hok ⊢
    dsimp only at hok ⊢
    split_ifs at hok with hbad
    have hblk : checkBlockStructKron D blk (expandLin4Prod blk.mult) = true := by
      cases h0 : checkBlockStructKron D blk (expandLin4Prod blk.mult) <;> simp_all
    rw [if_neg (by simp [hblk])]
    simp only [withInt_eq, withNat_eq] at hok ⊢
    obtain ⟨heval_r, hmaj_r, hdeg_r, hnn_r⟩ := ih _ _ hok
    obtain ⟨hdeg_b, hmaj_b, hnn_b⟩ := blockMv_props blk hblk
    refine ⟨?_, ?_, hasTotDeg4_add hdeg_b hdeg_r, ?_⟩
    · rw [heval_r, evalBlockKron_eq D B blk hblk, blocksMv, map_add, int_add_eq']; ring
    · rw [blocksMv]
      have hl1 := l1Norm4_add_le (blockMv blk) (blocksMv rest)
      omega
    · intro a b h k ha1 ha2 hb1 hb2
      rw [blocksMv, map_add]
      exact add_nonneg (hnn_b a b h k ha1 ha2 hb1 hb2) (hnn_r a b h k ha1 ha2 hb1 hb2)

/-- The continuous 2-point subsolution `Φ(a, b) = max (P(a, b)) (max 0 (a + b - 1))`
associated with a `PolySOSCertKron`. -/
noncomputable def polyPhiKron (cert : PolySOSCertKron) (a b : ℝ) : ℝ :=
  max (evalPolyAB cert.pTerms cert.pDen a b) (max 0 (a + b - 1))

/-- **Main Fast Kronecker 4D Polynomial SOS Soundness (`twoPointValid_of_polySOSKron`):**
If `checkPolySOSCertKron cert = true` (evaluated via `decide +kernel` at GMP speed), then
`polyPhiKron cert` satisfies `TwoPointValid (cert.rNum / cert.rDen)`. -/
theorem twoPointValid_of_polySOSKron {cert : PolySOSCertKron}
    (hcert : checkPolySOSCertKron cert = true) :
    TwoPointValid ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (polyPhiKron cert) := by
  unfold checkPolySOSCertKron at hcert
  dsimp only at hcert
  split_ifs at hcert with hpar hblks hmaj
  have hokP : (band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkPolyCorners cert.pDen cert.pTerms)))))))) = true := by
    cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
  obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum0, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hrNum1, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hlhsScale, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hptDeg, hcorn⟩ := (band_eq_true_iff _ _).mp hokP
  have hokBlks : (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
      ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
      cert.blocks 0 0).2.2 = true := by
    cases h0 : (checkAndEvalBlocksKron cert.deg cert.bits _ _ _ cert.blocks 0 0).2.2 <;> simp_all
  have hmaj_lt : lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
      (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
        ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
        cert.blocks 0 0).2.1 < 2 ^ cert.bits := by
    have h1 : lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
        (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
          ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
          cert.blocks 0 0).2.1 < Nat.shiftLeft 1 cert.bits := by
      have hblt : Nat.blt (lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
          (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
            ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
            cert.blocks 0 0).2.1) (Nat.shiftLeft 1 cert.bits) = true := by
        cases h0 : Nat.blt (lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0 +
            (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
              ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
              cert.blocks 0 0).2.1) (Nat.shiftLeft 1 cert.bits)
        · exfalso; rw [h0] at hmaj; exact hmaj rfl
        · rfl
      exact (blt_eq_true_iff _ _).mp hblt
    rw [nat_shiftLeft_eq', one_mul] at h1
    exact h1
  have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hlhs_pos : (0 : ℝ) < (cert.lhsScale : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hlhsScale
  have hrNum_nnR : (0 : ℝ) ≤ (cert.rNum : ℝ) := intNonneg_sound hrNum0
  have hrNum_leR : (cert.rNum : ℝ) ≤ (cert.rDen : ℝ) := by simpa using intLe_sound hrNum1
  have hrNum_nn : (0 : ℤ) ≤ cert.rNum := by exact_mod_cast hrNum_nnR
  have hrNum_le : cert.rNum ≤ (cert.rDen : ℤ) := by exact_mod_cast hrNum_leR
  have hr_natAbs : cert.rNum.natAbs ≤ cert.rDen := by omega
  have hr_abs : |(cert.rNum : ℝ) / (cert.rDen : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [div_nonneg hrNum_nnR hrDen_pos.le]
    · exact (div_le_one hrDen_pos).mpr hrNum_leR
  obtain ⟨hlhs_deg, hlhs_l1⟩ := lhsDeltaMv_deg_and_l1 (lhsScale := cert.lhsScale) hr_natAbs hptDeg
  obtain ⟨hrhs_eval, hrhs_l1, hrhs_deg, hrhs_nn⟩ := checkAndEvalBlocksKron_sound cert.deg cert.bits cert.blocks 0 0 hokBlks
  have heq_kron : MvPolynomial.aeval (kronPt4 cert.deg cert.bits)
      (lhsDeltaMv cert.rNum cert.rDen cert.lhsScale cert.pTerms - blocksMv cert.blocks) = 0 := by
    rw [map_sub, ← evalLhsDeltaKron_eq]
    have h1 : evalLhsDeltaKron cert.bits (cert.deg + 1) ((cert.deg + 1) * (cert.deg + 1))
        (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
        cert.rNum cert.rDen cert.lhsScale cert.pTerms =
        (checkAndEvalBlocksKron cert.deg cert.bits (cert.deg + 1)
          ((cert.deg + 1) * (cert.deg + 1)) (((cert.deg + 1) * (cert.deg + 1)) * (cert.deg + 1))
          cert.blocks 0 0).1 := intEq_sound hcert
    rw [h1, hrhs_eval, zero_add, sub_self]
  have hpoly_eq : lhsDeltaMv cert.rNum cert.rDen cert.lhsScale cert.pTerms = blocksMv cert.blocks := by
    apply sub_eq_zero.mp
    refine mvPoly4_eq_zero_of_kron_zero
      (hasCoordDeg4_of_tot (hasTotDeg4_sub hlhs_deg hrhs_deg)) ?_ heq_kron
    have := l1Norm4_sub_le (lhsDeltaMv cert.rNum cert.rDen cert.lhsScale cert.pTerms) (blocksMv cert.blocks)
    omega
  unfold checkPolyCorners at hcorn
  obtain ⟨hc00, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc01, hcorn⟩ := (band_eq_true_iff _ _).mp hcorn
  obtain ⟨hc10, hc11⟩ := (band_eq_true_iff _ _).mp hcorn
  have hP00 : evalPolyAB cert.pTerms cert.pDen 0 0 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc00; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP01 : evalPolyAB cert.pTerms cert.pDen 0 1 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc01; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP10 : evalPolyAB cert.pTerms cert.pDen 1 0 ≤ 0 := by
    unfold evalPolyAB
    refine div_nonpos_of_nonpos_of_nonneg ?_ hpDen_pos.le
    have := intLe_sound hc10; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  have hP11 : evalPolyAB cert.pTerms cert.pDen 1 1 ≤ 1 := by
    unfold evalPolyAB
    rw [div_le_one hpDen_pos]
    have := intLe_sound hc11; rw [evalCornerPoly_eq] at this; norm_num at this ⊢; exact this
  obtain ⟨M, hM, hbdXY⟩ := evalPolyXY_bounded cert.pTerms
  refine twoPointValid_of_twoPtOp_and_corners hr_abs (M := M / (cert.pDen : ℝ))
    (div_nonneg hM hpDen_pos.le) ?_ ?_ hP00 hP01 hP10 hP11
  · intro a ha b hb
    unfold evalPolyAB
    rw [abs_div, abs_of_pos hpDen_pos]
    exact div_le_div_of_nonneg_right
      (hbdXY (2 * a - 1) ⟨by linarith [ha.1], by linarith [ha.2]⟩
             (2 * b - 1) ⟨by linarith [hb.1], by linarith [hb.2]⟩) hpDen_pos.le
  · intro a b h k hahp hahm hbkp hbkm
    have hnn := hrhs_nn a b h k hahp hahm hbkp hbkm
    rw [← hpoly_eq, lhsDeltaMv_eval_real cert.rNum hrDen_pos.ne'] at hnn
    have hscale_pos : (0 : ℝ) < 2 * (cert.lhsScale : ℝ) * (cert.rDen : ℝ) * (cert.pDen : ℝ) := by
      positivity
    have h2pt : 2 * (cert.lhsScale : ℝ) * (cert.rDen : ℝ) * (cert.pDen : ℝ) *
        twoPtOp ((cert.rNum : ℝ) / (cert.rDen : ℝ)) (evalPolyAB cert.pTerms cert.pDen) a b h k =
        2 * (cert.lhsScale : ℝ) * (cert.rDen : ℝ) *
          (((1 + (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
            (evalPolyXY cert.pTerms ((2 * a - 1) + 2 * h) ((2 * b - 1) + 2 * k) +
             evalPolyXY cert.pTerms ((2 * a - 1) - 2 * h) ((2 * b - 1) - 2 * k)) +
           ((1 - (cert.rNum : ℝ) / (cert.rDen : ℝ)) / 4) *
            (evalPolyXY cert.pTerms ((2 * a - 1) + 2 * h) ((2 * b - 1) - 2 * k) +
             evalPolyXY cert.pTerms ((2 * a - 1) - 2 * h) ((2 * b - 1) + 2 * k)) -
           evalPolyXY cert.pTerms (2 * a - 1) (2 * b - 1)) := by
      unfold twoPtOp evalPolyAB
      have e1 : 2 * (a + h) - 1 = (2 * a - 1) + 2 * h := by ring
      have e2 : 2 * (a - h) - 1 = (2 * a - 1) - 2 * h := by ring
      have e3 : 2 * (b + k) - 1 = (2 * b - 1) + 2 * k := by ring
      have e4 : 2 * (b - k) - 1 = (2 * b - 1) - 2 * k := by ring
      rw [e1, e2, e3, e4]
      field_simp [hpDen_pos.ne']
    exact nonneg_of_mul_nonneg_right (by rw [h2pt]; exact hnn) hscale_pos

/-- **1D Legendre-Dual Upper Bound Soundness for `PolySOSCertKron` (`U_Phi_le_of_polyU1DKron`):** -/
theorem U_Phi_le_of_polyU1DKron {cert : PolySOSCertKron} {u : PolyU1DCert}
    (_hcert : checkPolySOSCertKron cert = true) (hu : checkPolyU1DKron cert u = true) :
    U_Phi (polyPhiKron cert) ((u.tauNum : ℝ) / (u.tauDen : ℝ)) ((u.muNum : ℝ) / (u.muDen : ℝ)) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  let dummy : PolySOSCert := ⟨0, cert.rNum, cert.rDen, cert.pDen, cert.lhsScale, cert.pTerms, []⟩
  have hu' : checkPolyU1D dummy u = true := hu
  unfold checkPolyU1D at hu'
  dsimp only [dummy] at hu'
  split_ifs at hu' with hpar hslice
  have hokP : (band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen) (Nat.blt 0 u.deg))))) = true := by
    cases h : band (Nat.blt 0 cert.pDen) _ <;> simp_all
  have hslice_ok : (polySliceY u.muNum u.muDen u.deg cert.pTerms).2 = true := by
    cases h : (polySliceY u.muNum u.muDen u.deg cert.pTerms).2 <;> simp_all
  obtain ⟨hpDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨hmuDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨htauDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
  obtain ⟨huDen, _⟩ := (band_eq_true_iff _ _).mp hokP
  have hpDen_pos : (0 : ℝ) < (cert.pDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hpDen
  have hmuDen_pos : (0 : ℝ) < (u.muDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hmuDen
  have htauDen_pos : (0 : ℝ) < (u.tauDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp htauDen
  have huDen_pos : (0 : ℝ) < (u.uDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp huDen
  unfold U_Phi
  refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  unfold lorenzObj
  have hnonneg := checkPolyNonneg01_sound hu' α hα
  rw [evalPoly1_polyAdd, evalPoly1_polyScale,
    evalPoly1_polySubAffine (hden := by norm_num)] at hnonneg
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_pow, one_mul, div_one] at hnonneg
  have hslice_ev := (polySliceY_sound u.muNum u.muDen u.deg (hmu := hmuDen_pos.ne')
    cert.pTerms (-1 + 2 * α) hslice_ok).2
  rw [hslice_ev] at hnonneg
  simp only [evalPoly1, withInt_eq, id, mul_zero, add_zero, Int.cast_mul, Int.cast_neg,
    Int.cast_sub, intPow_cast] at hnonneg
  have hS_pos : (0 : ℝ) < (u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ) := by
    positivity
  have hP_le : (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α -
      evalPolyAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
    unfold evalPolyAB
    have hx : 2 * (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) - 1 = 1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ)) := by ring
    have hy : 2 * α - 1 = -1 + 2 * α := by ring
    rw [hx, hy]
    have hdiff : ((u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α) / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α) *
        ((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uDen : ℝ)) =
        (u.tauDen : ℝ) * (u.uDen : ℝ) *
          ((u.muDen : ℝ) ^ u.deg *
            evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α)) +
        ((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * (u.tauDen : ℝ) * (u.uNum : ℝ) +
          α * -((u.muDen : ℝ) ^ u.deg * (cert.pDen : ℝ) * ((u.tauDen : ℝ) - (u.tauNum : ℝ)) *
            (u.uDen : ℝ))) := by
      field_simp [hpDen_pos.ne', htauDen_pos.ne', huDen_pos.ne']; ring
    have h0 : 0 ≤ (u.uNum : ℝ) / (u.uDen : ℝ) +
        evalPolyXY cert.pTerms (1 - 2 * ((u.muNum : ℝ) / (u.muDen : ℝ))) (-1 + 2 * α) / (cert.pDen : ℝ) -
        (1 - (u.tauNum : ℝ) / (u.tauDen : ℝ)) * α :=
      nonneg_of_mul_nonneg_left (by rw [hdiff]; exact hnonneg) hS_pos
    linarith
  have hΦ_ge : evalPolyAB cert.pTerms cert.pDen (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α ≤
      polyPhiKron cert (1 - (u.muNum : ℝ) / (u.muDen : ℝ)) α := le_max_left _ _
  linarith

/-- **Direct 1-Function Lorenz Bound from Fast Kronecker `PolySOSCertKron` + `PolyU1D`:** -/
theorem lorenz_one_func_of_polySOSKron {ι : Type*} [Fintype ι] [DecidableEq ι]
    {cert : PolySOSCertKron} {u : PolyU1DCert}
    (hcert : checkPolySOSCertKron cert = true) (hu : checkPolyU1DKron cert u = true)
    {r' : ℝ} (hr'0 : 0 ≤ r') (hrr : r' ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    (hEh : QStab.E h ≤ (u.muNum : ℝ) / (u.muDen : ℝ))
    (hmu1 : (u.muNum : ℝ) / (u.muDen : ℝ) ≤ 1) :
    QStab.E (fun x => max (QStab.T r' h x - (u.tauNum : ℝ) / (u.tauDen : ℝ)) 0) ≤
      (u.uNum : ℝ) / (u.uDen : ℝ) := by
  have hvalid := twoPointValid_of_polySOSKron hcert
  have hr1 : (cert.rNum : ℝ) / (cert.rDen : ℝ) ≤ 1 := by
    unfold checkPolySOSCertKron at hcert
    dsimp only at hcert
    split_ifs at hcert with hpar hblks hmaj
    have hokP : (band (Nat.blt 0 cert.rDen)
        (band (intNonneg cert.rNum)
          (band (intLe cert.rNum (Int.ofNat cert.rDen))
            (band (Nat.blt 0 cert.pDen)
              (band (Nat.blt 0 cert.lhsScale)
                (band (Nat.blt 0 cert.bits)
                  (band (allPTermsDegOk cert.deg cert.pTerms)
                    (checkPolyCorners cert.pDen cert.pTerms)))))))) = true := by
      cases h0 : band (Nat.blt 0 cert.rDen) _ <;> simp_all
    obtain ⟨hrDen, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨_, hokP⟩ := (band_eq_true_iff _ _).mp hokP
    obtain ⟨hrNum1, _⟩ := (band_eq_true_iff _ _).mp hokP
    have hrDen_pos : (0 : ℝ) < (cert.rDen : ℝ) := by exact_mod_cast (blt_eq_true_iff _ _).mp hrDen
    exact (div_le_one hrDen_pos).mpr (by simpa using intLe_sound hrNum1)
  exact (lorenz_one_func_box hr'0 hrr hr1 hvalid hh hEh hmu1 _).trans
    (U_Phi_le_of_polyU1DKron hcert hu)

end Kron4Uniqueness

end YuQ9.Ell


