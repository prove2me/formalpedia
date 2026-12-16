-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:35:37.912644+00:00
-- url     : https://prove2.me/submissions/d848b400-c692-4ddb-b0b1-8d154083b85a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.JordanChevalley
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_8d.hex_bb.Def_HoffmanBasis
import Definitions.hex_88.hex_30.Def_OAIQ841OZ008
import Definitions.hex_01.hex_87.Def_OAIQ841OZ010
import Theorems.hex_25.hex_87.Thm_OAI_NumberTheory_Transcendence_Curves_CoverReadyQual_assembled_s841
import Theorems.hex_56.hex_13.Thm_OAI_NumberTheory_Transcendence_Curves_CurveTopo_assembled_s841
import Theorems.hex_c8.hex_2c.Thm_OAI_NumberTheory_Transcendence_Curves_Perfect_assembled_s841
import Theorems.hex_e2.hex_b4.Thm_OAI_NumberTheory_Transcendence_Curves_ProGalois_assembled_s841
import Theorems.hex_6f.hex_04.Thm_OAI_NumberTheory_Transcendence_Drive_Closure_assembled_s841
import Theorems.hex_a1.hex_ed.Thm_OAI_NumberTheory_Transcendence_LoopD_DQual_assembled_s841
import Theorems.hex_89.hex_2f.Thm_OAI_NumberTheory_Transcendence_MixedTate_Hoffman_ActorAssembly_assemblyStep_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Integrals_Shuffle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word shuffles

Two words shuffle to a list of words (retaining multiplicities). A functional
respects shuffles if its value on these lists, extended by summation, is the
product of its values. Used for iterated integrals and multiple zeta values.
-/

section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β M N R : Type*}

variable {u v w : List α}

theorem length_of_mem_shuffles (h : w ∈ shuffles u v) :
    w.length = u.length + v.length := by
  rw [(perm_of_mem_shuffles h).length_eq, List.length_append]

/-! ## Shuffle sums -/

end OAI.NumberTheory.Transcendence.Curves
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_PathTopology
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paths on complex manifolds

* Path induction principles, including a relative variant with endpoints
  in a dense set
* Disk bases, local path connectedness
* Removing countably many points (+ dimension) doesn't affect connectivity,
  gives surjection of path classes
-/

section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient

section Path

open scoped unitInterval

variable {X Y : Type*} [TopologicalSpace Y]

private theorem small_subpath {x y : Y} (p : Path x y) (t : I) {s : Set Y} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : I × I in 𝓝 (t,t), range (p.subpath z.1 z.2) ⊆ s := by
  have hc : Continuous (fun z : (I × I) × I => p.subpath z.1.1 z.1.2 z.2) :=
    p.subpath_continuous_family.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h : ∀ᶠ z : I × I in 𝓝 (t,t), ∀ u ∈ (univ : Set I), p.subpath z.1 z.2 u ∈ s :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (hc.tendsto ((t,t),u)).eventually (by simpa [Path.subpath_self] using hs)
  simpa only [mem_univ, forall_const, range_subset_iff] using h

/-- Path classes are generated by arbitrarily small paths. -/
theorem path_induction (P : ∀ x y : Y, πpath x y → Prop)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ))
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∀ y z (p : Path y z), range p ⊆ s → P y z (.mk p)) :
    ∀ x y γ, P x y γ := by
  rintro x y ⟨p⟩
  let R (a b) := P _ _ (.mk (p.subpath a b))
  have tr (a b c) : R a b → R b c → R a c := by
    intro h h'
    have := trans _ _ _ _ _ h h'
    rwa [← mk_trans, eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩] at this
  have near (t) : ∀ᶠ z in 𝓝 t, R t z ∧ R z t := by
    obtain ⟨s,hs,h⟩ := loc (p t)
    have h₀ := small_subpath p t hs
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h₀,
      (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h₀] with z h₁ h₂
    exact ⟨h _ _ _ h₁,h _ _ _ h₂⟩
  have lc : IsLocallyConstant (R 0) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (near t).mono fun z hz =>
      propext ⟨fun h => tr _ _ _ h hz.2, fun h => tr _ _ _ h hz.1⟩
  have h : R 0 1 := (lc.apply_eq_of_preconnectedSpace 0 1).mp (near 0).self_of_nhds.1
  simp only [R, Path.subpath_zero_one] at h
  have step : ∀ {a b} (hx : a = x) (hy : b = y),
      P a b (.mk (p.cast hx hy)) → P x y (.mk p) := by
    rintro _ _ rfl rfl; exact id
  exact step _ _ h

/-- Paths in a simply connected subset have the same class. -/
theorem path_class_eq {s : Set Y} (hs : IsSimplyConnected s)
    {x y : Y} {p q : Path x y} (hp : range p ⊆ s) (hq : range q ⊆ s) :
    mk p = mk q := by
  have := hs.simplyConnectedSpace
  lift x to s using hp p.source_mem_range
  lift y to s using hp p.target_mem_range
  let lift (r : Path (x : Y) (y : Y)) (hr : range r ⊆ s) : Path x y :=
    ⟨⟨fun t => ⟨r t,hr (mem_range_self _)⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  exact eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨_,continuous_subtype_val⟩)

end Path
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsBasis
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}

namespace Series

/-! ## Filtration by word length -/

namespace OrderGE

variable {f g : Series R α b}

theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]

theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]

theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl

variable [Semiring R]

theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)

theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg

theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]

end OrderGE

section
variable [Semiring R]

theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]

end

/-! ## Splitting off a first letter -/

section
variable [CommSemiring R]

theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]

end

/-! ## Automatic continuity and extensionality -/

section
variable [CommSemiring R] [CommSemiring S] [Finite α]

theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))

variable [Algebra R S]

theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx

end

/-! ## Substitution -/

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]

end

/-! ## Units -/

end Series

end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_TopPath
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path transport for local systems

Local systems on a topological space are the sheaves whose total spaces are coverings.
Thus we have `Sheets.IsLocal.tr`, transport along paths, using the actual
monodromy of the covering. Also the map to finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open TopologicalSpace Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : X → Type*} {B : X → Type*} {a : TopSheets A} {b : TopSheets B}

namespace Sheets

namespace IsLocal

open scoped unitInterval

variable {x y z : X}

theorem tr_good (ha : a.IsLocal) {U : Opens X} {s : (TopSite X).Fam A U} (hs : a.Good s)
    (g : Path x y) (hg : ∀ t, g t ∈ U) (hx hy) : ha.tr (.mk g) (s x hx) = s y hy := by
  exact ha.tr_iff.mpr ⟨_, hs.continuous_graph.comp (g.continuous.subtype_mk hg), fun _ => rfl,
    congrArg (a.graph s) (show (⟨g 0, hg 0⟩ : U) = ⟨x, hx.down⟩ from Subtype.ext g.source),
    congrArg (a.graph s) (show (⟨g 1, hg 1⟩ : U) = ⟨y, hy.down⟩ from Subtype.ext g.target)⟩

end IsLocal

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TopRealize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasSMulOStalkEtOSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunPairingForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing path actions on good spaces

* `FrameAtlas` constructs local systems by frames with compatible transitions.
  Also useful as a way to construct path actions (e.g., freely assigning
  transitions on overlap bands for a bipartite nerve).
* For strongly locally contractible spaces, all path actions are realized
  by covering spaces and sheaves.
* The path groupoid of the site of a space. Image of ordinary paths dense
  (locally path connected), and identification with profinite completed paths
  (strongly locally contractible).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function Set

namespace Curves

universe u

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {F : X → Type u} {F' : X → Type*}

namespace FrameAtlas

variable {I : Type*} (A : FrameAtlas F I)

theorem act_val (i : I) (p : Path x y) (hp : range p ⊆ A.patch i) (v : A.label i) :
    A.action.act (.mk p) (A.val i x (hp p.source_mem_range) v) =
      A.val i y (hp p.target_mem_range) v :=
  A.isLocal.tr_good ((A.frame i).good v) p (fun _ => hp (mem_range_self _))
    ⟨hp p.source_mem_range⟩ ⟨hp p.target_mem_range⟩

end FrameAtlas

/-! ## Profinite paths -/

end Curves

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Graph
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.add_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.eval_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.mk_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.pull_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.refl _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.smul_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.sub_apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.trans _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equivLoopChar_symm_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path coordinates from a bipartite decomposition

Suppose a space is covered by two opens U, V, each made up of
contractible patches, and likewise for the overlap. We use
a spanning tree of the resulting graph; paths carry words in the
remaining edges. A positive crossing goes **from U to V**.

Construction via monodromy: glue two frames using edge labels.
* Generation (surjectivity) by connectedness of the tree.
* Faithfulness (injectivity): every monodromy factors through ours,
  because we can trivialize on each patch and renormalize along the tree
  (possible by acyclicity).
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves
namespace Bipartite

variable {X A B : Type} [TopologicalSpace X]

namespace Parts

variable {U : Set X} (P : Parts U A)

include P in
theorem isOpen : IsOpen U := P.union ▸ isOpen_iUnion P.open_part

lemma contains {s : Set X} (hs : IsPreconnected s) (sub : s ⊆ U)
    {x i} (hx : x ∈ s) (hi : x ∈ P.part i) : s ⊆ P.part i := by
  have := Subtype.preconnectedSpace hs
  have h : IsLocallyConstant (fun y : s => P.idx (sub y.property)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    filter_upwards [continuous_subtype_val.continuousAt
      ((P.open_part _).mem_nhds (P.idx_mem (sub y.property)))] with z hz
    exact P.unique (P.idx_mem _) hz
  intro y hy
  rw [← P.unique (P.idx_mem (sub hx)) hi,
    show P.idx (sub hx) = P.idx (sub hy) from h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩]
  exact P.idx_mem _

lemma piece_apply {G : Type} (f : A → X → G) (g : X → G) {x i} (hx : x ∈ P.part i) :
    P.piece f g x = f i x := by
  rw [piece, dite_eq_left (P.sub i hx), P.unique (P.idx_mem (P.sub i hx)) hx]

end Parts

variable {G : Type} [Group G]

namespace Trace

variable (t : Trace X G)

lemma refl (x : X) : t.val (.refl x) = 1 := by
  have := t.mul (.refl x) (.refl x)
  simpa using this.symm

lemma exists_flat {U : Set X} (hu : IsSimplyConnected U) : ∃ c, t.Flat U c := by
  classical
  obtain ⟨o, ho⟩ := hu.isPathConnected.nonempty
  choose p hp using fun x => hu.isPathConnected.joinedIn _ ho x
  refine ⟨fun x => if hx : x ∈ U then t.val (.mk (p x hx)) else 1, ?_⟩
  intro x y q hq
  dsimp only
  rw [dite_eq_left (hq q.source_mem_range), dite_eq_left (hq q.target_mem_range), ← mul,
    ← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (path_class_eq hu
    (by rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr (hp _ _)) hq)
    (range_subset_iff.mpr (hp _ _)))

lemma exists_faithful [PathConnectedSpace X] (o : X) :
    ∃ t : Trace X (FundamentalGroup X o), ∀ x y, Injective (t.val (x := x) (y := y)) := by
  let p x : πpath o x := .mk (PathConnectedSpace.somePath o x)
  refine ⟨⟨fun {x y} q => ((p x).trans q).trans (p y).symm, ?_⟩, ?_⟩
  · intro x y z a b
    change _ = Path.Homotopic.Quotient.trans _ _
    simp [Path.Homotopic.Quotient.trans_assoc]
  · intro x y a b h
    have := congrArg (fun g => ((p x).symm.trans g).trans (p y)) h
    simpa [Path.Homotopic.Quotient.trans_assoc] using this

lemma from_frames {U V : Set X} (ou : IsOpen U) (ov : IsOpen V) (cover : ∀ x, x ∈ U ∨ x ∈ V)
    (w : X → G) (hw : ∀ x ∈ U ∩ V, ∀ᶠ y in 𝓝 x, w y = w x) :
    ∃ t : Trace X G, t.Flat U (fun _ => 1) ∧ t.Flat V w := by
  let h : Bool → X → G := fun b => if b then w else fun _ => 1
  let a : FrameAtlas (fun _ : X => G) Bool :=
    { patch := fun b => if b then V else U
      isOpen := fun | true => ov | false => ou
      covers := fun x => (cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
      label := fun _ => G
      val := fun b x _ => Equiv.mulLeft (h b x)
      compat := by
        intro i j r s x m n e
        by_cases eq : i = j
        · subst j
          cases (Equiv.mulLeft _).injective e
          exact Filter.Eventually.of_forall fun _ _ _ => rfl
        have hx : x ∈ U ∩ V := by cases i <;> cases j <;> grind
        filter_upwards [hw x hx] with y hy _ _
        have g (b) : h b y = h b x := by cases b <;> simp [h, hy]
        rw [g, g]
        exact e }
  have loc (i) {x y} (p : Path x y) (hp : range p ⊆ a.patch i) (r) :
      a.action.act (.mk p) (h i x * r) = h i y * r :=
    a.act_val i p hp r
  have right : ∀ x y (p : πpath x y) (r s),
      a.action.act p r * s = a.action.act p (r*s) := by
    apply path_induction
    · intro x y z p q hp hq r s
      rw [PathAction.act_trans, hq, hp, PathAction.act_trans]
    · intro x
      obtain ⟨i, hi⟩ := a.covers x
      refine ⟨_, (a.isOpen i).mem_nhds hi, fun y z p hp r s => ?_⟩
      rw [← mul_inv_cancel_left (h i y) r, loc i p hp, mul_assoc (h i y), loc i p hp, mul_assoc]
  let t : Trace X G := ⟨fun p => a.action.act p 1,
    fun p q => by rw [PathAction.act_trans, right, one_mul]⟩
  have flat (i) : t.Flat (a.patch i) (h i) := by
    intro x y p hp
    change a.action.act _ 1 * _ = _
    rw [right, one_mul]
    simpa only [mul_one] using loc i p hp 1
  exact ⟨t, flat false, flat true⟩

end Trace

namespace Split

variable {U V : Set X} {E : Type} (D : Split U V A B E)

lemma open_patch (i) : IsOpen (D.patch i) := by
  cases i
  · exact D.left.open_part _
  · exact D.right.open_part _

lemma patch_sc (i) : IsSimplyConnected (D.patch i) := by
  have : ContractibleSpace (D.patch i) := by
    cases i
    · exact D.left.contractible _
    · exact D.right.contractible _
  exact inferInstanceAs (SimplyConnectedSpace _)

lemma band_left (e) : D.band.part e ⊆ D.patch (D.l e) :=
  D.left.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).1) (D.point e).property (D.left.idx_mem _)

lemma band_right (e) : D.band.part e ⊆ D.patch (D.r e) :=
  D.right.contains (D.band.path e).isConnected.isPreconnected
    (fun _ h => (D.band.sub e h).2) (D.point e).property (D.right.idx_mem _)

lemma agree {x : X} {Z : Type} {f : A ⊕ B → Z}
    (hf : ∀ e, x ∈ D.band.part e → f (D.l e) = f (D.r e))
    {i j} (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    f i = f j := by
  have lr {a b} (ha : x ∈ D.left.part a) (hb : x ∈ D.right.part b) :
      f (.inl a) = f (.inr b) := by
    obtain ⟨e, he⟩ := D.band.exists_mem ⟨D.left.sub _ ha, D.right.sub _ hb⟩
    rw [D.left.unique ha (D.band_left e he), D.right.unique hb (D.band_right e he)]
    exact hf e he
  cases i <;> cases j
  · rw [D.left.unique hi hj]
  · exact lr hi hj
  · exact (lr hj hi).symm
  · rw [D.right.unique hi hj]

lemma vertex_mem (x) : x ∈ D.patch (D.vertex x) := (D.covers_patch x).choose_spec

lemma exists_frames (t : Trace X G) : ∃ s f, D.Frames t s f := by
  choose f hf using fun i => t.exists_flat (D.patch_sc i)
  refine ⟨fun e => (f (D.r e) (D.point e))⁻¹ * f (D.l e) (D.point e), f, hf, ?_⟩
  intro e x hx
  obtain ⟨p, hp⟩ := (D.band.path e).joinedIn _ (D.point e).property _ hx
  rw [← hf _ p (range_subset_iff.mpr fun z => D.band_left e (hp z)),
    ← hf _ p (range_subset_iff.mpr fun z => D.band_right e (hp z)),
    mul_assoc, mul_inv_cancel_left]

variable {T : Set E}

lemma normalized_frames (tree : Tree D.l D.r T) (t : Trace X G) :
    ∃ s f, D.Frames t s f ∧ ∀ e ∈ T, s e = 1 := by
  obtain ⟨s, f, h⟩ := D.exists_frames t
  obtain ⟨g, hg⟩ := tree.sync (fun e => Equiv.mulLeft (s e))
  refine ⟨fun e => (g (D.r e))⁻¹ * (s e * g (D.l e)), fun i x => f i x * g i,
    ⟨?_, ?_⟩, ?_⟩
  · intro i x y p hp
    dsimp only; rw [← mul_assoc, h.flat i p hp]
  · intro e x hx
    rw [mul_assoc, mul_inv_cancel_left, ← mul_assoc, h.transition e hx]
  · intro e he
    dsimp only
    rw [show s e * g (D.l e) = g (D.r e) from hg e he, inv_mul_cancel]

lemma rightFrame_apply (s : E → G) {x e} (hx : x ∈ D.band.part e) :
    D.rightFrame s x = (s e)⁻¹ :=
  D.band.piece_apply _ _ hx

lemma trace_of_label (s : E → G) :
    ∃ t : Trace X G,
      t.Flat U (fun _ => 1) ∧ t.Flat V (D.rightFrame s) ∧ ∃ f, D.Frames t s f := by
  obtain ⟨t, tu, tv⟩ := Trace.from_frames D.left.isOpen D.right.isOpen D.cover (D.rightFrame s) (by
    intro x hx
    obtain ⟨e, he⟩ := D.band.exists_mem hx
    filter_upwards [(D.band.open_part e).mem_nhds he] with y hy
    rw [D.rightFrame_apply s hy, D.rightFrame_apply s he])
  refine ⟨t, tu, tv, Sum.elim (fun _ _ => 1) (fun _ => D.rightFrame s), ?_, ?_⟩
  · rintro (a|b) x y p hp
    · exact tu p (hp.trans (D.left.sub _))
    · exact tv p (hp.trans (D.right.sub _))
  · intro e x hx
    change D.rightFrame s x * s e = 1
    rw [D.rightFrame_apply s hx, inv_mul_cancel]

variable {D} {t : Trace X G} {s : E → G} {f : A ⊕ B → X → G}

lemma Frames.surj (h : D.Frames t s f) (tree : Tree D.l D.r T) (ht : ∀ e ∈ T, s e = 1)
    (gen : Subgroup.closure (range s) = ⊤)
    (x y : X) : Surjective (t.val (x := x) (y := y)) := by
  let P i z g := ∃ p : πpath x z, t.val p = f i z * g
  let V i g := ∀ z ∈ D.patch i, P i z g
  have step {i z g} (hz : z ∈ D.patch i) : V i g ↔ P i z g := by
    refine ⟨fun hv => hv z hz, ?_⟩
    rintro ⟨p, hp⟩ z' hz'
    obtain ⟨q, hq⟩ := (D.patch_sc i).isPathConnected.joinedIn _ hz _ hz'
    refine ⟨p.trans (.mk q), ?_⟩
    rw [t.mul, hp, ← mul_assoc, h.flat i q (range_subset_iff.mpr hq)]
  have edge e g : V (D.l e) g ↔ V (D.r e) (s e * g) := by
    rw [step (D.band_left _ (D.point e).property), step (D.band_right _ (D.point e).property)]
    unfold P
    rw [← mul_assoc, h.transition e (D.point e).property]
  have same i j g : V i g ↔ V j g := by
    have a := tree.joins (fun i => V i g) (fun e he => by
      simpa [ht e he] using edge e g)
    exact ⟨a i trivial j trivial, a j trivial i trivial⟩
  obtain ⟨i, hi⟩ := D.covers_patch x
  obtain ⟨j, hj⟩ := D.covers_patch y
  have trans (a : G) : ∀ g, V i g ↔ V i (a * g) := by
    have ma : a ∈ Subgroup.closure (range s) := gen ▸ Subgroup.mem_top _
    induction ma using Subgroup.closure_induction with
    | mem _ m =>
      obtain ⟨e, rfl⟩ := m
      exact fun g => (same i _ _).trans ((edge e g).trans (same _ i _))
    | one => simp
    | mul a b _ _ ha hb => intro g; rw [mul_assoc, ← ha, ← hb]
    | inv a _ ha => intro g; simpa using (ha (a⁻¹ * g)).symm
  have full (g) : V j g := by
    rw [same j i, trans ((f i x)⁻¹ * g⁻¹), inv_mul_cancel_right, step hi]
    exact ⟨.refl x, by rw [t.refl, mul_inv_cancel]⟩
  intro a
  obtain ⟨p, hp⟩ := full ((f j y)⁻¹ * a) y hj
  exact ⟨p, hp.trans (mul_inv_cancel_left _ _)⟩

lemma Frames.factor (h : D.Frames t s f)
    {H : Type} [Group H] {t' : Trace X H} {f' : A ⊕ B → X → H} {s' : E → H}
    (h' : D.Frames t' s' f')
    (φ : G →* H) (he : ∀ e, φ (s e) = s' e) :
    ∃ g : X → H, ∀ x y (p : πpath x y), t'.val p * g x = g y * φ (t.val p) := by
  let c i x := f' i x * (φ (f i x))⁻¹
  let g x := c (D.vertex x) x
  have hg {i x} (hx : x ∈ D.patch i) : g x = c i x := by
    refine D.agree (f := fun j => c j x) ?_ (D.vertex_mem x) hx
    intro e he'
    unfold c
    rw [← h.transition e he', ← h'.transition e he', map_mul, he,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  refine ⟨g, path_induction _ ?_ ?_⟩
  · intro x y z p q hp hq
    rw [t'.mul, t.mul, map_mul, mul_assoc, hp, ← mul_assoc, hq, mul_assoc]
  · intro x
    obtain ⟨i, hi⟩ := D.covers_patch x
    refine ⟨_, (D.open_patch i).mem_nhds hi, fun w y p hp => ?_⟩
    rw [hg (hp p.source_mem_range), hg (hp p.target_mem_range)]
    unfold c
    rw [← mul_assoc, h'.flat i p hp, ← h.flat i p hp, map_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_right]

variable {α : Type}

lemma tree_basis (tree : Tree D.l D.r T) (lab : ↥(Tᶜ) ≃ α) :
    ∃ b : PathBasis X α,
      (∀ {x y} (p : Path x y), range p ⊆ U → b.equiv (.mk p) = 1) ∧
      (∀ {e e' x y} (p : Path x y), range p ⊆ V →
        x ∈ D.band.part e → y ∈ D.band.part e' →
        b.equiv (.mk p) = (canonical lab e')⁻¹ * canonical lab e) := by
  obtain ⟨t, tu, tv, f, h⟩ := D.trace_of_label (canonical lab)
  have surj := h.surj tree (fun e m => by simp [canonical, m]) ?_
  swap
  · rw [eq_top_iff, ← FreeGroup.closure_range_of]
    apply Subgroup.closure_mono
    rintro _ ⟨a, rfl⟩
    obtain ⟨⟨e, m⟩, rfl⟩ := lab.surjective a
    exact ⟨e, dite_eq_left m⟩
  have inj (x y : X) : Injective (t.val (x := x) (y := y)) := by
    have : PathConnectedSpace X := by
      refine ⟨⟨x⟩, fun a b => ?_⟩
      obtain ⟨⟨p⟩, -⟩ := surj a b 1
      exact ⟨p⟩
    obtain ⟨t', hi⟩ := Trace.exists_faithful x
    obtain ⟨s', f', h', k⟩ := D.normalized_frames tree t'
    obtain ⟨g, hg⟩ := h.factor h' (FreeGroup.lift fun a => s' (lab.symm a).val) (by
      intro e
      by_cases m : e ∈ T <;> simp [canonical, m]
      exact (k e m).symm)
    intro p q e
    apply hi
    apply mul_right_cancel (b := g x)
    rw [hg, hg, e]
  refine ⟨⟨Equiv.ofBijective t.val ⟨inj _ _, surj _ _⟩, fun p q => t.mul p q⟩,
    fun p hp => (mul_one _).symm.trans (tu p hp), ?_⟩
  intro e e' x y p hp hx hy
  have v := tv p hp
  rw [D.rightFrame_apply _ hx, D.rightFrame_apply _ hy] at v
  exact (mul_inv_eq_iff_eq_mul.mp v)

end Split
end Bipartite
end OAI.NumberTheory.Transcendence.Curves
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_Cuts
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.monodromy_trans _root_.OAI.NumberTheory.Transcendence.Curves.Cover.proMonodromy_of _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.Carrier.rebase_loop _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.mem_words_zero _root_.OAI.NumberTheory.Transcendence.Curves.Kernel.rebase_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.equiv_wordPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_cast _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPull_app _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.wordPath_nil _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.iteratedIntegral_cast _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A slit partition of the punctured complex plane

Applied to finite étale covers of punctured lines and to finite projections of
smooth curves. The ramified variant uses whole vertical strips as the second
open of the bipartite splitting. Explicit positive generators in the base case.
-/

section
noncomputable section
open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Curves.Bipartite

variable {α : Type}

namespace Cuts

variable {p : α → ℂ}

lemma exists_cuts [Finite α] (h : Injective p) : Nonempty (Cuts p) := by
  let bad : α × α → ℝ := fun (i, j) => (p i - p j).re / (p i - p j).im
  obtain ⟨r, hr⟩ := (finite_range bad).exists_notMem
  let c : ℂ := ⟨1, r⟩
  have hc (i j : α) (ne : i ≠ j) : (c*p i).re ≠ (c*p j).re := by
    intro he
    have : (c*(p i - p j)).re = 0 := by rw [mul_sub, Complex.sub_re, he, sub_self]
    rw [Complex.mul_re, show c.re = 1 from rfl, show c.im = r from rfl, one_mul,
      sub_eq_zero] at this
    have hi : (p i - p j).im ≠ 0 := by
      intro e
      rw [e, mul_zero] at this
      exact ne (h (sub_eq_zero.mp (Complex.ext this e)))
    exact hr ⟨(i, j), (div_eq_iff hi).mpr this⟩
  have : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2*d ≤ dist (c*p i).re (c*p j).re := by
    simp only [Filter.eventually_all]
    intro i j ne
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (dist_pos.mpr (hc i j ne))))] with d hd
    linarith
  obtain ⟨d, hd, se⟩ := (Filter.Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin) this).exists
  refine ⟨c, ?_, d, hd, se⟩
  exact fun e => one_ne_zero (show (1 : ℝ) = 0 from congrArg Complex.re e)

end Cuts

namespace Cuts

variable {p : α → ℂ} (C : Cuts p)

lemma tree [Finite α] : Tree C.split.l C.split.r treeSet := by
  have el : C.split.l = fun _ => .inl () := rfl
  have er : C.split.r = fun e => .inr e.1 := by
    funext e
    rw [Split.r]
    apply congrArg
    apply C.split.right.unique (C.split.right.idx_mem _)
    exact (C.split.point e).property.1
  rw [el, er]
  constructor
  · intro P h
    have h' : ∀ a, P (.inl ()) ↔ P a
      | .inl _ => Iff.rfl
      | .inr i => h (i, false) rfl
    intro a _ b _
    exact ((h' a).symm.trans (h' b)).mp
  · intro G inst f
    obtain ⟨g⟩ := inst
    refine ⟨Sum.elim (fun _ => g) (fun i => f (i, false) g), ?_⟩
    rintro ⟨i, b⟩ (rfl : b = false)
    rfl

open unitInterval

private lemma upper_arc {x : ℝ} (hx : Real.pi/2<x) (hk : x<2*Real.pi+Real.pi/2)
    (h : Real.cos x = 0) : Real.sin x < 0 := by
  rcases lt_trichotomy x (Real.pi + Real.pi/2) with l|rfl|g
  · exact ((Real.cos_neg_of_pi_div_two_lt_of_lt hx l).ne h).elim
  · simp [Real.sin_add]
  · have : 0 < Real.cos (x-2*Real.pi) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp [h] at this

lemma circle (i : α) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℂ) (y : ↥(range p)ᶜ) (q : Path y y) (a : I),
      u ≠ 0 ∧ ‖u‖ < ε ∧
      (∀ t, (q t : ℂ) = p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))) ∧
      (q 0 : ℂ) ∈ C.lip i true ∧ (q a : ℂ) ∈ C.lip i false ∧
      (∀ t ≤ a, (q t : ℂ) ∈ C.spikes) ∧
      (∀ t, a ≤ t → (q t : ℂ) ∈ C.slit) := by
  have hc := norm_pos_iff.mpr C.c_ne
  obtain ⟨r, hr, h⟩ := exists_between (lt_min C.pos (mul_pos hε hc))
  let θ (t : I) := Real.pi/4 + 2*Real.pi*t.val
  let e (x : ℝ) := Complex.exp (x * Complex.I)
  let u := (r/C.c : ℂ) * e (Real.pi/4)
  let z (t : I) := p i + u * Complex.exp (2*Real.pi*Complex.I*(t : ℝ))
  have zz (t) : C.c * z t = C.c * p i + r * e (θ t) := by
    unfold z u θ e
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    field_simp [C.c_ne]
  have x (t) : C.X (z t) = C.X (p i) + r*Real.cos (θ t) := by
    change (C.c * z t).re = (C.c * p i).re + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_re]
  have y (t) : C.Y (z t) = C.Y (p i) + r*Real.sin (θ t) := by
    change (C.c * z t).im = (C.c * p i).im + _
    rw [zz]
    simp [e, Complex.exp_ofReal_mul_I_im]
  have hs (t) : z t ∈ C.strip i := by
    rw [strip, mem_preimage, Metric.mem_ball, x, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)).trans_lt (lt_min_iff.mp h).1
  let a : I := ⟨1/4, by constructor <;> norm_num⟩
  have ta : θ a = 3*Real.pi/4 := by simp [θ, a] <;> ring
  have t0 : θ 0 = Real.pi/4 := by simp [θ]
  have inc : Monotone θ := fun _ _ h => by unfold θ; gcongr
  have hp := Real.pi_pos
  have sp (t) (ht : t ≤ a) : z t ∈ C.spike i := by
    refine ⟨hs _, show _ < C.Y _ from ?_⟩
    rw [y, lt_add_iff_pos_right]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [inc (show 0 ≤ t from nonneg t)]) (by linarith [inc ht]))
  have spikes (t) (ht : t ≤ a) : z t ∈ C.spikes := mem_iUnion.mpr ⟨_, sp t ht⟩
  have slit (t) (ht : a ≤ t) : z t ∈ C.slit := by
    refine C.strip_slit (hs _) ?_
    rw [x, y, add_eq_left, mul_eq_zero, or_iff_right hr.ne', add_lt_iff_neg_left]
    intro hx
    apply mul_neg_of_pos_of_neg hr
    refine upper_arc (by linarith [inc ht]) ((inc (show t ≤ 1 from le_one t)).trans_lt ?_) hx
    simp [θ]
    linarith
  have m (t) : z t ∈ (range p)ᶜ := (le_total t a).elim
    (fun ht => C.spikes_sub (spikes t ht)) (fun ht => C.slit_sub (slit t ht))
  have n : ‖u‖ = r / ‖C.c‖ := by
    unfold u e
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
    simp [abs_of_pos hr]
  refine ⟨u, ⟨_, m 0⟩,
    ⟨⟨fun t => ⟨_, m t⟩, by unfold z; fun_prop⟩, rfl, Subtype.ext (show z 1 = z 0 by simp [z])⟩,
    a, norm_pos_iff.mp (n.symm ▸ div_pos hr hc), ?_, fun _ => rfl,
    ⟨sp 0 (nonneg a), show C.X (p i) < C.X (z 0) from ?_⟩,
    ⟨sp a le_rfl, show C.X (z a) < C.X (p i) from ?_⟩,
    spikes, slit⟩
  · rw [n, div_lt_iff₀ hc]
    exact (lt_min_iff.mp h).2
  · rw [x, t0, lt_add_iff_pos_right]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [x, ta, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg hr (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith))

open Path.Homotopic.Quotient

lemma subdivide {Z : Type} [TopologicalSpace Z] (b : PathBasis Z α)
    {x y : Z} (q : Path x y) (a : I) :
    b.equiv (.mk q) = b.equiv (.mk (q.subpath a 1)) * b.equiv (.mk (q.subpath 0 a)) := by
  rw [← b.equiv_trans, ← mk_trans,
    eq.mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩, Path.subpath_zero_one]
  exact (b.equiv_cast ..).symm

include C in
lemma positive [Finite α] :
    ∃ b : PathBasis ↥(range p)ᶜ α, ∀ x i, PositiveAround (p i) (b.gen x i) := by
  obtain ⟨b, hb₁, hb₂⟩ := Split.tree_basis C.tree lab
  refine ⟨b, fun x i ε hε => ?_⟩
  obtain ⟨u, y, q, a, ne, lt, e, r, l, h, g⟩ := C.circle i hε
  refine ⟨u, y, b.refPath x y, q, ne, lt, e, b.equiv.injective ?_⟩
  rw [b.equiv_gen, b.equiv_trans, b.equiv_symm, b.equiv_trans, b.equiv_refPath,
    inv_one, one_mul, mul_one, subdivide b q a, hb₁, one_mul,
    hb₂ (e:=(i, true)) (e':=(i, false)) _ _ r l]
  · simp [Split.canonical, treeSet]
    rfl
  · rw [Path.range_subpath_of_le _ _ _ (nonneg a)]
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht.2
  · rw [Path.range_subpath_of_le _ _ _ (le_one a)]
    rintro _ ⟨t, ht, rfl⟩
    exact g t ht.1

end Cuts

variable {X : Type} [TopologicalSpace X] {f : X → ℂ}

theorem assemblyStepFreeLine : FreeLine := by
  constructor
  intro α _ s p hs
  subst s
  obtain ⟨C⟩ := Cuts.exists_cuts p.injective
  exact C.positive

end OAI.NumberTheory.Transcendence.Curves.Bipartite
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Curves_Paths_TWordsExp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Antipode and exponential/logarithm

The antipode used here is the one with letters *primitive*: signed reversal
of words. The exp function applies to series with augmentation zero, log
to those with augmentation one. We extend each to all series by adjusting
the constant term first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α β R S : Type*} {b c : Bound} {m n : ℕ}
variable [CommRing R] [CommRing S]

/-! ## Antipode -/

/-! ## Single-variable series in a series -/

/-! ## Exponential and logarithm -/

variable [Algebra ℚ R] [Algebra ℚ S]

theorem exp_nsmul (n : ℕ) (f : Series R α b) :
    exp (n • f) = exp f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, exp_add ((Commute.refl f).smul_left _), ih, pow_succ]

end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Fields_Core
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

section

variable (K s)

theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]

@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]

@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]

@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]

end

/-! ## Change of base -/

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

end

/-! ## Algebraic closure -/

theorem _root_.IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))

/-! ## Finitary character -/

/-! ## Relative transcendence degree -/

open AlgebraicIndependent

variable {I : Type u} {a : I → E}

theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure

theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]

theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h

theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))

@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)

@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)

theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))

/-! ## Independence criteria and bases -/

theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩

theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb

theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩

theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩

/-! ## Changing generators -/

theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)

/-- The replacement may mix variables in any growing finite blocks. -/
theorem _root_.AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)

theorem _root_.AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩

end IntermediateField
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogCoeff
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instCompleteSpaceCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary three-letter polylogarithm, via series

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719. We will only need
confluence for certain words and give a direct proof with series.

Our polylogarithms are functions of a parameter t, with the three
letters corresponding to poles at 0, 1 and 1/t (the third letter
comes in many colors for combinatorial purposes). We use the power
series in the **endpoint** variable; here we give definitions,
bounds and continuity, including the asymptotic needed when the last
two poles merge. The differential formula comes later.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-! ## Index encoding -/

variable {s : List ℕ}

theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]

theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]

@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]

theorem code_length (hs : ∀ k ∈ s, 0 < k) : (code s).length = s.sum := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append, code_singleton]
    simp [or_imp, forall_and] at hs
    simp
    rw [ih hs.1]
    omega

theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp

theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp

namespace Confluence

/-! ## Alphabet -/

open Letter

variable {w : W} {a : Letter} {v : List Bool}

theorem endOK_cons :
    EndOK (a :: w) ↔ EndOK w ∧ (w = [] → a ≠ X) := by
  cases w <;> simp [EndOK]

theorem legal_cons :
    Legal (a :: w) ↔ EndOK (a :: w) ∧ a ≠ Y := by
  exact ⟨fun h => ⟨h.ok, by simpa using h.first⟩,
    fun h => ⟨h.1, by simpa using h.2⟩⟩

theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]

theorem endOK_merge : (w.map merge).getLast? ≠ some false ↔ EndOK w := by
  simp [EndOK, Option.map_eq_some_iff]

/-! ## Coefficients -/

open Finset

theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact ite_eq_right ha

theorem differentiable_f (w : W) (n : ℕ) :
    Differentiable ℝ (fun t => f t w n) := by
  induction w generalizing n with
  | nil => exact differentiable_const _
  | cons a w ih =>
    by_cases ha : a = X
    · subst a; exact (ih n).div_const _
    simp_rw [f_cons ha]
    refine .div_const (.neg (.fun_sum (fun m _ => .mul (.pow ?_ _) (ih m)))) _
    unfold r
    by_cases a = Y <;> simp [*]

/-! ## Bounds -/

variable {t : ℝ} {n : ℕ}

theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity

theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp

theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp <;> positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp

open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)

private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))

theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]

theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)

/-! ## Convergence -/

open Filter Topology

theorem tendsto_major (d : ℕ) : Tendsto (major d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]

theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)

variable {A : ℝ}

theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using ite_eq_right hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [ite_eq_right hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n

theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)

theorem Legal.uniform (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun k t => ∑ n ∈ range k, f t w n) (G w)
      atTop (Set.Icc 0 A) := by
  obtain ⟨_, hu, h⟩ := hw.majorized hA
  exact tendstoUniformlyOn_tsum_nat hu h

theorem Legal.decay (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun n t => n * f t w n) (fun _ => 0)
      atTop (Set.Icc 0 A) := by
  obtain ⟨C, h⟩ := hw.bound hA
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_major w.length).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε))] with n hn t ht
  rw [dist_zero_left, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
  exact (h t ht n).trans_lt hn

theorem Legal.continuousOn (hw : Legal w) (hA : Usable w A) :
    ContinuousOn (G w) (Set.Icc 0 A) := by
  refine (hw.uniform hA).continuousOn (Eventually.frequently
    (Eventually.of_forall fun k => Continuous.continuousOn ?_))
  exact continuous_finsetSum _ (fun n _ => (differentiable_f w n).continuous)

theorem Legal.at_zero (hw : Legal w) :
    Tendsto (G w) (𝓝[>] 0) (𝓝 (G w 0)) := by
  exact (hw.continuousOn (A := 1/2) (.inl (by constructor <;> norm_num))
    0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))

theorem Legal.at_one (hw : Legal w) (h : w.head?.getD X = X) :
    Tendsto (G w) (𝓝[<] 1) (𝓝 (G w 1)) := by
  exact (hw.continuousOn (.inr ⟨rfl, h⟩) 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)

/-! ## Merger at 1 -/

theorem merged_X (w : W) : merged (X :: w) = X :: merged w := rfl
theorem merged_cons (ha : a ≠ X) (w : W) :
    merged (a :: w) = Z 0 :: merged w := by cases a <;> first | rfl | contradiction

theorem Legal.merged (hw : Legal w) : Legal (merged w) :=
  legal_aux (endOK_merge.mpr hw.ok)

theorem f_diff_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * (1 - t^n) := by
  have h (k : ℕ) : 0 ≤ 1 - t^k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    by_cases ha : a = X
    · subst a
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      exact le_trans (div_nat_le (abs_nonneg _) n) <| (ih n).trans
        (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
    rw [merged_cons ha, f_cons ha, f_cons (by simp), ← sub_div, neg_sub_neg, ← neg_sub,
        ← sum_sub_distrib, show r (Z 0) t = t by rfl]
    refine avg_bound (h n) fun m hm => ?_
    have ⟨h₁,h₂⟩ := r_mem ht a
    calc
      _ ≤ |r a t ^ (n-m) * f t w m - t ^ (n-m) * f t w m| +
          |t ^ (n-m) * f t w m - t ^ (n-m) * f t (merged w) m| := abs_sub_le ..
      _ ≤ (1 - t ^ (n-m)) * major w.length m + t ^ (n-m) * (major w.length m * (1-t^m)) := by
        have hpow := pow_nonneg ht.1 (n-m)
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h₁ _)), abs_of_nonneg hpow]
        gcongr
        · exact h _
        · exact pow_le_one₀ (ht.1.trans h₁) h₂
        · exact abs_f_le ht w m
        · exact ih m
      _ = _ := by
        have : t^(n-m) * t^m = t^n := by rw [← pow_add, Nat.sub_add_cancel hm.le]
        rw [← this]; ring

private theorem geom_aux (ht : t ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ n) :
    t^(n-m) * ((1-t^m)/m) ≤ (1-t^n)/n := by
  rcases m.eq_zero_or_pos with rfl|h
  · simp
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  have bound (k : ℕ) : 1 - t^k ≤ k*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      nlinarith [ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := k))]
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih =>
    have hn := lt_of_lt_of_le h hm
    rw [Nat.succ_sub hm, pow_succ', mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih ht.1).trans
    rw [← mul_div_assoc, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [bound n, ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := n))]

theorem Safe.f_diff_le_div (hw : Safe w) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * ((1 - t^n) / n) := by
  have h (m : ℕ) : 0 ≤ (1-t^m) / m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    cases a with
    | Y => exact False.elim hw
    | X =>
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      apply le_trans _ (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (f_diff_le ht w n) (by positivity)
    | Z i =>
      rw [merged_cons (by simp), f_cons (by simp), f_cons (by simp), ← sub_div,
          neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
      refine avg_bound (h n) fun m hm => ?_
      simp only [r, reduceCtorEq, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_left (ih hw m) (pow_nonneg ht.1 _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (geom_aux ht hm.le) (major_pos ..).le

theorem f_one_merged (w : W) (n : ℕ) : f 1 (merged w) n = f 1 w n := by
  symm; simpa [sub_eq_zero] using f_diff_le (t := 1) ⟨zero_le_one, le_rfl⟩ w n

theorem Safe.merger (h : Safe w) (hw : Legal w) :
    Tendsto (fun t => G w t - G (merged w) t) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn (fun t => ∑' n, (f t w n - f t (merged w) n)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n => ((differentiable_f w n).continuous.sub
      (differentiable_f (merged w) n).continuous).continuousOn)
      (summable_major w.length) ?_
    intro n t ht
    exact (h.f_diff_le_div ht n).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (major_pos ..).le
        (sub_le_self _ (pow_nonneg ht.1 _))) (by positivity))
  have hlim := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  simp only [ContinuousWithinAt, f_one_merged, sub_self, tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (hw.summable (.inl ht)).tsum_sub (hw.merged.summable (.inl ht))

theorem IsPure.f_invariant (hp : IsPure w) (t : ℝ) (n : ℕ) : f t w n = f 1 w n := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    have hp' : IsPure w := fun i hi => hp i (by simp [hi])
    cases a with
    | X => simp [ih hp']
    | Y => simp [f_cons, r, ih hp']
    | Z i => exact (hp i (by simp)).elim

theorem f_at_zero (hp : ¬ IsPure w) (n : ℕ) : f 0 w n = 0 := by
  unfold IsPure at hp
  obtain ⟨i,hi⟩ := not_forall_not.mp hp
  clear hp
  induction w generalizing n with
  | nil => simp at hi
  | cons a w ih =>
    cases a with
    | X => simp at hi; simp [ih _ hi]
    | Y => simp at hi; simp [f_cons, ih _ hi]
    | Z j =>
      rw [f_cons (by simp), sum_eq_zero]
      · simp
      · intro m hm
        have h := mem_range.mp hm
        simp [r, zero_pow (show n-m ≠ 0 by omega)]

theorem G_at_zero (hp : ¬ IsPure w) : G w 0 = 0 := by simp [G, f_at_zero hp]

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Deletion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deletion operators

Preparations for the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we set up the algebraic differential operators for words, which
delete one letter at a time with a coefficient depending on the two
neighbors. We check their commutation laws locally (via an expansion
at the first two letters useful also later for the doubling argument).
We define the kernel condition: after applying any sequence of certain
deletions and projecting away all auxiliary letters, coefficients are
even. We'll show the kernel condition is stable under more operators,
corresponding roughly to Lemma 12 of Hirose's paper. We show it is stable
under doubling on legal words as well.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence
open Letter

variable {P Q : Poly} {w : W} {a b l : Letter}

namespace On

variable {p q : W → Prop}

theorem mono (hp : On p P) (h : ∀ w, p w → q w) : On q P :=
  fun _ hw => h _ (hp hw)

theorem and (hp : On p P) (hq : On q P) : On (fun w => p w ∧ q w) P :=
  fun _ hw => ⟨hp hw, hq hw⟩

theorem zero : On p 0 := fun _ hw => (hw rfl).elim

theorem single (hw : p w) : On p (word w) := by
  intro v hv
  simp at hv
  exact hv ▸ hw

theorem add (hp : On p P) (hq : On p Q) : On p (P + Q) := by
  intro w hw
  by_cases h : P w = 0
  · exact hq (by simpa [h] using hw)
  · exact hp h

theorem neg (hp : On p P) : On p (-P) :=
  fun _ hw => hp (by simpa using hw)

theorem sub (hp : On p P) (hq : On p Q) : On p (P - Q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

theorem smul (hp : On p P) (k : ℤ) : On p (k • P) :=
  fun _ hw => hp (fun h => hw (by simp [h]))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem map (h : On p P) {f : Poly →+ Poly} (hf : ∀ w, p w → On q (f (word w))) :
    On q (f P) := by
  refine h.induct ?_ hf ?_ ?_
  · rw [map_zero]; exact zero
  · exact fun _ _ hp hq => by rw [map_add]; exact hp.add hq
  · exact fun _ hp => by rw [map_neg]; exact hp.neg

end On

/-! ## Deletion -/

variable {p q : Weight}

theorem del_cons (p : Weight) (l a : Letter) (w : W) :
    del p l (word (a :: w)) =
      cons a (del p a (word w)) + (p a l - p a (head w)) • word w := by
  simp only [del, extend_word]
  rfl

theorem del_add (p q : Weight) (l : Letter) (P : Poly) :
    del (p + q) l P = del p l P + del q l P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | neg _ hp => rw [map_neg, map_neg, map_neg, hp, neg_add]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      rw [del_cons, del_cons, del_cons, ih, map_add]
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_smul, add_add_add_comm]

theorem on_del (p : Weight) (l : Letter) (w : W) :
    On (Cut p l w) (del p l (word w)) := by
  induction w generalizing l with
  | nil => rw [del_nil]; exact .zero
  | cons a w ih =>
    rw [del_cons]
    refine On.add ((ih a).map ?_) ?_
    · rintro _ ⟨u,b,v,rfl,rfl,h⟩
      rw [cons_word]
      exact .single ⟨a :: u, b, v, rfl, rfl, by simpa⟩
    · by_cases h : p a l = p a (head w)
      · rw [h, sub_self, zero_smul]; exact .zero
      · exact On.smul (.single ⟨[], a, w, rfl, rfl, h⟩) _

namespace Cut

variable {w' : W}

theorem sublist (h : Cut p l w w') : List.Sublist w' w := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  exact (List.Sublist.refl u).append (List.sublist_cons_of_sublist a (List.Sublist.refl v))

theorem length (h : Cut p l w w') : w.length = w'.length + 1 := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  simp; omega

theorem head_ok (h : Cut p l w w') (hw : w.head? ≠ some l) :
    w'.head? ≠ some l := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases u with
  | nil =>
    simp at h ⊢
    intro hv
    simp [head,hv] at h
  | cons => simpa using hw

theorem end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK w' := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil]
    intro hu
    simp [prev,hu] at h
  | cons => simpa [EndOK] using hw

theorem cons_end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK (l :: w') := by
  refine endOK_cons.mpr ⟨h.end_ok hw, ?_⟩
  rintro rfl rfl
  obtain ⟨u,a,v,_,he,h⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  simp at h

theorem legal (h : Cut p Y w w') (hw : Legal w) :
    Legal w' := ⟨h.end_ok hw.ok, h.head_ok hw.first⟩

end Cut

/-! ## Pure projection -/

theorem IsPure.proj_eq (hp : IsPure w) : proj (word w) = word w := by
  rw [proj, extend_word, ite_eq_left hp]

theorem proj_eq_zero (hp : ¬ IsPure w) : proj (word w) = 0 := by
  rw [proj, extend_word, ite_eq_right hp]

theorem On.proj_zero (h : On (fun w => ¬ IsPure w) P) : proj P = 0 := by
  refine h.induct (map_zero _) (fun w hw => proj_eq_zero hw) ?_ ?_
  · intro _ _ hp hq; rw [map_add,hp,hq,zero_add]
  · intro _ hp; rw [map_neg,hp,neg_zero]

theorem IsPure.base (hp : IsPure w) (ha : a ∈ w) : Base a := by
  cases a
  · left; rfl
  · right; rfl
  · exact False.elim (hp _ ha)

/-- Projection vanishes when comparing neighbors X and Y gives no change. -/
theorem proj_del_zero (hp : ∀ a, p a X = p a Y) (P : Poly) :
    proj (del p Y P) = 0 := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | word w =>
    refine ((on_del p Y w).mono ?_).proj_zero
    rintro _ ⟨u, a, v, -, rfl, h⟩ hpure
    have hb : Base (prev Y u) := by
      rw [prev]
      cases h : u.getLast? with
      | none => right; rfl
      | some => exact hpure.base (List.mem_append_left v (List.mem_of_getLast? h))
    have hb' : Base (head v) := by
      cases v
      · left; rfl
      · exact hpure.base (by simp)
    apply h
    rcases hb with e|e <;> rcases hb' with e'|e' <;> simp [e, e', hp]

private theorem diag_aux (hp : ∀ a b, a ≠ b → p a b = 0)
    (hw : EndOK (a :: w)) (l : Letter) :
    del p l (word (a :: w)) = (p a l) • word w := by
  induction w generalizing a l with
  | nil =>
    have h := (endOK_cons.mp hw).2 rfl
    simp [del_cons, hp a X h]
  | cons b w ih =>
    rw [del_cons, ih (endOK_cons.mp hw).1, map_zsmul, cons_word, head_cons]
    by_cases h : a = b
    · subst b
      rw [← add_smul]
      congr 1
      abel
    · rw [hp _ _ h, hp _ _ (Ne.symm h), zero_smul, zero_add, sub_zero]

/-- The diagonal of the kernel doesn't matter on legal words. -/
theorem On.del_congr (h : On Legal P) (hp : ∀ a b, a ≠ b → p a b = q a b) :
    del p Y P = del q Y P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    cases w with
    | nil => simp
    | cons a w =>
      have hdiag : ∀ a b, a ≠ b → (p - q) a b = 0 :=
        fun a b hab => sub_eq_zero.mpr (hp a b hab)
      conv_lhs => rw [← sub_add_cancel p q, del_add]
      rw [diag_aux hdiag hw.ok, hdiag a Y (legal_cons.mp hw).2, zero_smul, zero_add]
  · intro _ _ h g; rw [map_add,map_add,h,g]
  · intro _ h; rw [map_neg,map_neg,h]

theorem pair_comm (a b : Letter) : pair a b = pair b a := by
  funext i j
  simp [pair, or_comm]

theorem D_comm (a b : Letter) : D a b = D b a := by unfold D; rw [pair_comm]

theorem On.proj_YX (h : On Legal P) : proj (D Y X P) = 0 := by
  let p : Weight := fun a b => if (a = X ∨ a = Y) ∧ (b = X ∨ b = Y) then 1 else 0
  rw [D, h.del_congr (q := p)]
  · exact proj_del_zero (by simp [p]) P
  · intro a b ne
    cases a <;> cases b <;> first | rfl | contradiction

theorem On.del_legal (h : On Legal P) (p : Weight) : On Legal (del p Y P) :=
  h.map fun w hw => (on_del p Y w).mono (fun _ hc => hc.legal hw)

/-! ## Local second derivative and commutation -/

theorem del_cons_cons (p : Weight) (l a b : Letter) (P : Poly) :
    del p l (cons a (cons b P)) =
      cons a (del p a (cons b P)) + (p a l - p a b) • cons b P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, h, g, smul_add]; rw [add_add_add_comm]
  | neg _ h => simp only [map_neg, h, smul_neg, neg_add]
  | word w => rw [cons_word, cons_word, del_cons, head_cons]

theorem del_del_cons (p q : Weight) (l a b : Letter) (w : W) :
    del p l (del q l (word (a :: b :: w))) =
      cons a (del p a (del q a (word (b :: w)))) +
        (p a l - p a b) • del q a (word (b :: w)) +
        (q a l - q a b) • del p a (word (b :: w)) +
        (corner p q l a b + corner q p (head w) a b) • word w := by
  rw [del_cons, del_cons, map_add, map_add, map_zsmul]
  simp only [map_add, map_zsmul, cons_word, del_cons_cons, head_cons, del_cons, corner]
  module

theorem del_commute (h : ∀ l a b, corner p q l a b = corner q p l a b)
    (l : Letter) (P : Poly) :
    del p l (del q l P) = del q l (del p l P) := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | neg _ hp => simp only [map_neg, hp]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      cases w with
      | nil => simp [del_cons]
      | cons b w =>
        rw [del_del_cons, del_del_cons, ih, h l, h (head w)]
        abel

theorem pair_symm (a b i j : Letter) : pair a b i j = pair a b j i := by
  simp [pair, and_comm, or_comm]

private theorem pair_corner_aux {i j : Letter}
    (hs : ∀ x y, q x y = q y x)
    (h : ∀ k, k ≠ i → k ≠ j → q k i = q k j)
    (l a b : Letter) :
    corner (pair i j) q l a b = corner q (pair i j) l a b := by
  unfold corner
  by_cases e : a = b
  · subst b; exact mul_comm ..
  by_cases e' : a = l
  · subst l; simp
  by_cases e'' : b = l
  · subst l; simp
  rw [hs b a, pair_symm _ _ b a]
  have kill (k x y : Letter) (kx : k ≠ x) (ky : k ≠ y) :
      pair i j x y * (q k y - q k x) = 0 := by
    unfold pair
    split
    · next he =>
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [h _ kx ky, sub_self, mul_zero]
        · rw [h _ ky kx, sub_self, mul_zero]
    · rw [zero_mul]
  have h₁ := kill a b l e e'
  have h₂ := kill b a l (Ne.symm e) e''
  have h₃ := kill l a b (Ne.symm e') (Ne.symm e'')
  rw [hs b a] at h₂
  rw [hs l b, hs l a] at h₃
  linear_combination h₁ - h₂ + h₃

theorem D_triangle (i j k : Letter) (P : Poly) :
    D i j (D k i P + D k j P) = D k i (D i j P) + D k j (D i j P) := by
  unfold D
  rw [← del_add, ← del_add]
  apply del_commute
  refine pair_corner_aux (fun a b => ?_) (fun l h₁ h₂ => ?_)
  · simp only [Pi.add_apply]
    rw [pair_symm _ _ a b, pair_symm _ _ a b]
  · by_cases i = j
    · subst j; rfl
    · rename_i h
      simp [pair, h, Ne.symm h, h₁, h₂]

theorem D_disjoint {i j k l : Letter} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (P : Poly) :
    D i j (D k l P) = D k l (D i j P) := by
  apply del_commute
  refine pair_corner_aux (pair_symm _ _) ?_
  simp [pair, ik, il, jk, jl]

/-! ## Kernel

Fix an axis label (X or Y in applications). The kernel imposes that the
projection is even, and likewise after any succession of deletions using
pairs through the axis. -/

variable {n : ℕ}

theorem level_succ :
    P ∈ level a (n+1) ↔ Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ level a n := by
  rw [level]; rfl

theorem level_zero : P ∈ level a 0 := by rw [level]; trivial

theorem mem_kernel : P ∈ kernel a ↔ ∀ n, P ∈ level a n :=
  AddSubgroup.mem_iInf

theorem kernel_proj (h : P ∈ kernel a) : Even (proj P) :=
  (level_succ.mp (mem_kernel.mp h 1)).1

theorem kernel_D (h : P ∈ kernel a) (hne : b ≠ a) : D a b P ∈ kernel a :=
  mem_kernel.mpr fun n => (level_succ.mp (mem_kernel.mp h (n+1))).2 b hne

theorem kernel_intro (hp : Even (proj P)) (h : ∀ b, b ≠ a → D a b P ∈ kernel a) :
    P ∈ kernel a := by
  refine mem_kernel.mpr ?_
  rintro (_|n)
  · exact level_zero
  · exact level_succ.mpr ⟨hp, fun b ne => mem_kernel.mp (h b ne) n⟩

theorem level_of_even (hp : Even P) : P ∈ level a n := by
  induction n generalizing P with
  | zero => exact level_zero
  | succ n ih => exact level_succ.mpr ⟨hp.map _, fun b _ => ih (hp.map _)⟩

private theorem kernel_overlap {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (h : P ∈ kernel a) (ih : D i j (D a i P) ∈ level a n) :
    D a i (D i j P) ∈ level a n := by
  have he := D_triangle a i j P
  rw [D_comm j a, D_comm j i, map_add] at he
  rw [eq_sub_of_add_eq' he]
  exact (level a n).sub_mem ((level a n).add_mem
    (mem_kernel.mp (kernel_D (kernel_D h hi) hj) n) ih)
    (mem_kernel.mp (kernel_D (kernel_D h hj) hi) n)

private theorem kernel_other {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (hp : ∀ P, P ∈ kernel a → Even (proj (D i j P))) (h : P ∈ kernel a) :
    D i j P ∈ kernel a := by
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨hp P h, fun k hk => ?_⟩
    have hind := ih (kernel_D h hk)
    by_cases hki : k = i
    · subst k; exact kernel_overlap hi hj h hind
    by_cases hkj : k = j
    · subst k
      rw [D_comm i j] at hind ⊢
      exact kernel_overlap hj hi h hind
    rw [D_disjoint hi.symm hj.symm hki hkj]
    exact hind

private theorem kernel_exchange (hab : a = X ∧ b = Y ∨ a = Y ∧ b = X) :
    kernel a ≤ kernel b := by
  have hb : b ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have aux (i : ℕ) (P) (h : P ∈ kernel a) : D b (Z i) P ∈ kernel a := by
    have hi : Z i ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine kernel_other hb hi ?_ h
    intro Q hQ
    have e : proj (D b (Z i) Q) + proj (D a (Z i) Q) = 0 := by
      rw [← map_add, D, D, ← del_add]
      exact proj_del_zero (fun c => by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pair]) Q
    rw [eq_neg_of_add_eq_zero_left e]
    exact (kernel_proj (kernel_D hQ hi)).neg
  intro P h
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨kernel_proj h, fun k hk => ih ?_⟩
    by_cases e : k = a
    · rw [e, D_comm]
      exact kernel_D h hb
    have : ∃ i, k = Z i := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases k <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := this
    exact aux i P h

theorem kernel_eq : kernel X = kernel Y :=
  le_antisymm (kernel_exchange (.inl ⟨rfl,rfl⟩)) (kernel_exchange (.inr ⟨rfl,rfl⟩))

/-! ## Doubling

Insert X before each letter. We verify that the kernel test survives
doubling (on legal inputs). The local congruence is Hirose's Lemma 10
[cf. (4.2)], here derived by a corner computation.
-/

theorem Legal.twice_legal (h : Legal w) : Legal (twice w) := by
  refine ⟨?_, by cases w <;> simp [twice]⟩
  suffices EndOK (twice w) ↔ EndOK w from this.mpr h.ok
  clear h
  induction w with
  | nil => rfl
  | cons => simp [twice, endOK_cons, *]

theorem On.double_legal (h : On Legal P) : On Legal (doubleOp P) :=
  h.map fun w hw => by rw [double_word]; exact .single hw.twice_legal

theorem double_cons (a : Letter) (P : Poly) :
    doubleOp (cons a P) = cons X (cons a (doubleOp P)) := by
  induction P using poly_induction <;> simp [*, twice]

theorem double_proj (P : Poly) :
    proj (doubleOp P) = doubleOp (proj P) := by
  induction P using poly_induction with
  | word w =>
    by_cases h : IsPure w
    · rw [double_word, h.proj_eq, double_word]; exact ((twice_pure w).mpr h).proj_eq
    · rw [double_word, proj_eq_zero h, map_zero]
      exact proj_eq_zero (by simpa using h)
  | _ => simp [*]

private theorem del_twice_zero (i : ℕ) (l : Letter) (w : W) :
    del (pair Y (Z i)) l (word (twice w)) = 0 := by
  induction w generalizing l with
  | nil => exact del_nil ..
  | cons a w ih =>
    rw [twice, del_cons, del_cons, ih, head_twice, sub_self]
    simp [pair]

theorem D_double_zero (i : ℕ) (P : Poly) :
    D Y (Z i) (doubleOp P) = 0 := by
  induction P using poly_induction with
  | word w => rw [double_word]; exact del_twice_zero ..
  | _ => simp [*]

private theorem cons_inner (p q : Weight) (a : Letter) (w : W) :
    cons X (del p X (del q X (word (a :: twice w)))) =
      cons X (cons a (del p a (del q a (word (twice w))))) +
        corner p q (head w) X a • word (twice w) := by
  cases w with
  | nil =>
    simp [twice, del_cons, corner]
  | cons b w =>
    rw [twice, del_del_cons]
    simp [corner, mul_comm]

private theorem corner_adjusted (i : Letter) (l a : Letter) :
    corner (pair Y i) (pair Y X) l X a =
      (if a = Y then adjusted i a X - adjusted i a l
        else adjusted i a l - adjusted i a X) := by
  by_cases ha : a = Y <;> by_cases hl : l = Y <;>
    simp [corner, ha, hl, adjusted, pair]

private theorem even_cross {i : Letter} (hi : i ≠ Y) (l a : Letter) (w : W) :
    Even ((pair Y i X l - pair Y i X a) • del (pair Y X) X (word (a :: twice w)) +
      (pair Y X X l - pair Y X X a) • del (pair Y i) X (word (a :: twice w))) := by
  cases i with
  | Y => contradiction
  | X => exact ⟨_, rfl⟩
  | Z i =>
    rw [del_cons (pair Y (Z i)), del_twice_zero, head_twice, sub_self]
    simp [pair]

private theorem even_corner (i l a b : Letter) :
    Even (corner (pair Y i) (pair Y X) l X a +
      corner (pair Y i) (pair Y X) b X a -
      (adjusted i a l - adjusted i a b)) := by
  rw [corner_adjusted, corner_adjusted]
  split
  · exact ⟨adjusted i a X - adjusted i a l, by ring⟩
  · exact ⟨adjusted i a b - adjusted i a X, by ring⟩

private theorem double_seq {i : Letter} (hi : i ≠ Y) (l : Letter) (w : W) :
    Even (del (pair Y i) l (del (pair Y X) l (word (twice w))) -
      doubleOp (del (adjusted i) l (word w))) := by
  induction w generalizing l with
  | nil => simp [twice]
  | cons a w ih =>
    rw [twice, del_del_cons, cons_inner, head_twice]
    rw [del_cons (adjusted i), map_add, double_cons, map_zsmul, double_word,
      show corner (pair Y X) (pair Y i) X X a = 0 by simp [corner], add_zero]
    have hsmul {k : ℤ} (hk : Even k) : Even (k • word (twice w)) := by
      obtain ⟨_, rfl⟩ := hk
      exact ⟨_, add_smul ..⟩
    have even_of {A B : Poly} (h : Even B) (he : A = B) : Even A := he.symm ▸ h
    refine even_of (((((ih a).map (cons a)).map (cons X)).add (even_cross hi l a w)).add
      (hsmul (even_corner i l a (head w)))) ?_
    simp only [map_sub, sub_smul, add_smul]
    abel

theorem On.double_twice {i : Letter} (hi : i ≠ Y) (h : On Legal P) :
    Even (D Y i (D Y X (doubleOp P)) - doubleOp (D Y i P)) := by
  have hc : D Y i P = del (adjusted i) Y P :=
    h.del_congr (by
      intro a b hab
      have h' : ¬ (a = Y ∧ b = Y) := fun he => hab (he.1.trans he.2.symm)
      rw [adjusted, ite_eq_right h'])
  rw [hc]
  clear hc h
  induction P using poly_induction with
  | zero => simp
  | word w => rw [double_word]; exact double_seq hi Y w
  | add _ _ h g =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact h.add g
  | neg _ h =>
    simp only [map_neg, neg_sub_neg]
    simpa only [neg_sub] using h.neg

/-- Doubling preserves the kernel (on legal polynomials). -/
theorem kernel_double (h : On Legal P) (hk : P ∈ kernel Y) :
    doubleOp P ∈ kernel Y := by
  refine mem_kernel.mpr fun n => ?_
  suffices doubleOp P ∈ level Y n ∧ D Y X (doubleOp P) ∈ level Y n from this.1
  induction n generalizing P with
  | zero => exact ⟨level_zero, level_zero⟩
  | succ n ih =>
    constructor
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [double_proj]; exact (kernel_proj hk).map _
      · cases i with
        | Y => contradiction
        | X => exact (ih h hk).2
        | Z i => rw [D_double_zero]; exact (level Y n).zero_mem
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [h.double_legal.proj_YX]; exact Even.zero
      · rw [← sub_add_cancel (D Y i (D Y X (doubleOp P))) (doubleOp (D Y i P))]
        exact (level Y n).add_mem (level_of_even (h.double_twice hi))
          (ih (h.del_legal _) (kernel_D hk hi)).1

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.cons_iff _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.reverse_iff _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Gap.singleton
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Combinatorial part of the confluence reduction

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.
We streamline some of the induction and keep track of an extra
safety property so as to require only a simple case of analytic
confluence.

* Under the kernel congruence, words without Y can be replaced
  with polynomials without X.
* After doubling, this means inputs with all block lengths even
  reduce to combinations of alternating words.
* To treat an odd block, we need to delete a letter. This works
  up to an error term pushing the odd block further along. The
  colors of Z let us do it locally. An invariant ensures that
  even through these deletions, any Y is preceded (somewhere)
  by X; this crucial property ('safety') will be needed for
  merger.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}

/-! ## Finite alphabets -/

theorem finite_alphabet (P : Poly) :
    ∃ s, X ∈ s ∧ Y ∈ s ∧ On (Uses s) P := by
  refine ⟨insert X (insert Y (P.support.biUnion List.toFinset)), by simp, by simp, ?_⟩
  intro w hw a ha
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact .inr (.inr ⟨w,Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr ha⟩)

theorem del_congr_word {S : Letter → Prop} {p q : Weight} (hx : S X)
    (hp : ∀ a b, S a → S b → p a b = q a b)
    {l : Letter} (hl : S l) (hw : ∀ a ∈ w, S a) :
    del p l (word w) = del q l (word w) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [del_cons, del_cons, ih ha (fun _ hb => hw _ (List.mem_cons_of_mem a hb)),
      hp _ _ ha hl, hp _ _ ha]
    cases w
    · exact hx
    · exact hw _ (by simp)

theorem On.del_congr_alphabet {s : Finset Letter} {p q : Weight}
    (h : On (Uses s) P) (hx : X ∈ s) (hy : Y ∈ s)
    (hp : ∀ a b, a ∈ s → b ∈ s → p a b = q a b) :
    del p Y P = del q Y P :=
  h.induct (by simp) (fun _ => del_congr_word hx hp hy)
    (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ h => by rw [map_neg,map_neg,h])

theorem del_zero (l : Letter) (P : Poly) : del 0 l P = 0 := by
  simpa using del_add 0 0 l P

theorem On.D_zero {s : Finset Letter} (h : On (Uses s) P)
    (hx : X ∈ s) (hy : Y ∈ s) (hb : b ∉ s) (a : Letter) :
    D a b P = 0 := by
  rw [D, h.del_congr_alphabet hx hy (q := 0), del_zero]
  intro i j hi hj
  simp [pair, show i ≠ b from fun e => hb (e ▸ hi), show j ≠ b from fun e => hb (e ▸ hj)]

theorem del_missing {p : Weight} (hp : ∀ i j, i ≠ b → j ≠ b → p i j = 0)
    (hx : X ≠ b) (hw : b ∉ a :: w) (l : Letter) :
    del p l (word (a :: w)) = p a l • word w := by
  simp only [List.mem_cons, not_or] at hw
  rw [del_cons, del_congr_word (q := 0) hx hp (Ne.symm hw.1)
    (fun _ hi e => hw.2 (e ▸ hi)), del_zero, hp _ (head w) (Ne.symm hw.1)]
  · simp
  · cases w
    · exact hx
    · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))

/-! ## Axis change -/

theorem Cut.face {p : Weight} {v : W} (h : Cut p Y w v) (hw : Face a (n+1) w) :
    Face a n v :=
  ⟨h.legal hw.legal, Nat.succ.inj (h.length.symm.trans hw.len),
    fun hm => hw.avoid (h.sublist.subset hm)⟩

theorem On.face_X_proj (h : On (Face X (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  rintro (_ | ⟨a,w⟩) hw hp
  · simpa using hw.len
  · rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
    · exact hw.avoid (by simp)
    · exact hw.legal.first rfl

theorem On.face_Y_proj (h : On (Face Y (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  intro w hw hp
  cases w using List.reverseRecOn with
  | nil => simpa using hw.len
  | append_singleton w a =>
    rcases hp.base (a := a) (by simp) with rfl|rfl
    · exact hw.legal.ok (by simp)
    · exact hw.avoid (by simp)

theorem On.antid_face (h : On (Face X (n+1)) P) (ha : a ≠ X) :
    On (Face X (n+2)) (antid a P) := by
  refine h.map fun w hw => ?_
  rw [antid_word]
  refine On.neg (.single ⟨⟨by simpa [EndOK], ?_⟩, by simp [hw.len],
    by simp [hw.avoid, ha.symm]⟩)
  rw [List.head?_append_of_ne_nil]
  swap; · exact fun e => by simpa [e] using hw.len
  exact hw.legal.first

private theorem del_end (hw : X ∉ w) (ha : a ≠ X) {l : Letter} (hl : l ≠ X)
    (b : Letter) :
    del (pair X b) l (word (w ++ [a])) = if a = b then -word w else 0 := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append, del_cons]
    by_cases h : a = b
    · subst b; simp [pair, hl, ha]
    · simp [pair, ha, h]
  | cons c w ih =>
    simp at hw
    have hc : c ≠ X := Ne.symm hw.1
    have hn : head (w ++ [a]) ≠ X := by
      cases w
      · exact ha
      · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
    rw [List.cons_append, del_cons, ih hw.2 hc]
    split <;> simp [pair, hc, hl, hn]

theorem On.D_antid (h : On (Face X n) P) (ha : a ≠ X) (b : Letter) :
    D X b (antid a P) = if a = b then P else 0 := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    rw [antid_word,map_neg,D,del_end hw.avoid ha (by simp)]
    split <;> simp
  · intro _ _ h g; rw [map_add,map_add,h,g]; split <;> simp
  · intro _ h; rw [map_neg,map_neg,h]; split <;> simp

/-- Words without Y can be replaced simultaneously. -/
theorem On.replace (h : On (Face Y n) P) :
    ∃ Q, On (Face X n) Q ∧ P - Q ∈ kernel X := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
    simp [List.length_eq_zero_iff.mp hw.len]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw.len
      simpa [EndOK,eq_comm] using hw.legal.ok
    | succ n =>
      choose Q hQ hK using fun a =>
        ih (P := D X a P) (h.map fun w hw => (on_del _ _ w).mono fun _ hc => hc.face hw)
      obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
      have hout := On.sum fun a (ha : a ∈ s.erase X) => (hQ a).antid_face (Finset.mem_erase.mp ha).1
      refine ⟨_, hout, kernel_intro ?_ ?_⟩
      · rw [map_sub,h.face_Y_proj,hout.face_X_proj,sub_zero]
        exact Even.zero
      intro b hb
      rw [map_sub,map_sum,Finset.sum_congr rfl
        (fun a ha => (hQ a).D_antid (Finset.mem_erase.mp ha).1 b), Finset.sum_ite_eq']
      by_cases hbs : b ∈ s
      · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hb,hbs⟩)]
        exact hK b
      · simp [hbs, hs.D_zero hx hy hbs]

end Confluence

namespace Confluence

open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}

/-! ## Safety -/

theorem Guard.mono (h : Guard i w) (hij : i ≤ j) : Guard j w := by
  intro u v e
  refine lt_of_le_of_lt (List.countP_mono_left ?_) (h u v e)
  rintro (_|_|k) _ <;> simp [live]
  omega

theorem Guard.safe (h : Guard i w) : Safe w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | X => trivial
    | Y => simpa using h [] w rfl
    | Z j =>
      apply ih
      rintro u v rfl
      have hh := h (Z j :: u) v rfl
      rw [List.countP_cons, List.count_cons_of_ne (by simp)] at hh
      omega

private theorem live_drop (i : ℕ) (w : W) :
    w.countP (live i) = w.countP (live (i+1)) + w.count (Z i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    cases a <;> simp [live]
    split_ifs <;> omega

theorem Cut.guard (hc : Cut (pair X (Z i)) Y w v) (hw : Guard i w) :
    Guard (i+1) v := by
  obtain ⟨x,a,y,rfl,rfl,h⟩ := hc
  intro u z he
  by_cases hin : ∃ t : W, u = x ++ t
  · obtain ⟨t,rfl⟩ := hin
    rw [List.append_assoc,List.append_cancel_left_eq] at he
    subst y
    have hb := hw (x ++ a :: t) z (by simp)
    rw [live_drop] at hb
    have zm : Z i ∈ x ++ a :: t := by
      by_contra hn
      simp at hn
      have hl : prev Y x ≠ Z i := by
        unfold prev
        cases e : x.getLast? with
        | none => simp
        | some => exact fun ee => hn.1 (ee ▸ List.mem_of_getLast? e)
      have hr : head (t ++ Y :: z) ≠ Z i := by
        cases t <;> simp at hn ⊢
        exact Ne.symm hn.2.2.1
      simp [pair,Ne.symm hn.2.1,hl,hr] at h
    have zp := List.count_pos_iff.mpr zm
    simp only [List.countP_append, List.count_append, List.countP_cons, List.count_cons] at hb zp ⊢
    have : (if a == X then 1 else 0) ≤ 1 := by split <;> decide
    omega
  · obtain ⟨t,rfl,he'⟩ := (List.append_eq_append_iff.mp he).resolve_left (by
      rintro ⟨t,ht,-⟩; exact hin ⟨t,ht⟩)
    cases t with
    | nil => exact (hin ⟨[], by simp⟩).elim
    | cons b t =>
      cases he'
      exact hw.mono (Nat.le_succ i) u (t ++ a :: y) (by simp)

theorem guard_twice (w : W) (i : ℕ) : Guard i (twice w) := by
  induction w with
  | nil =>
    intro u v h
    simp [twice] at h
  | cons a w ih =>
    rintro (_|⟨b,(_|⟨c,u⟩)⟩) v h
    · cases h
    · cases h; simp [live]
    obtain ⟨rfl,rfl,e⟩ : X = b ∧ a = c ∧ twice w = u ++ Y :: v := by simpa [twice] using h
    have := ih _ _ e
    rw [List.countP_cons,List.countP_cons,List.count_cons_self,List.count_cons]
    rw [show live i X = false from rfl, ite_eq_right (by decide : ¬false = true)]
    split <;> omega

/-! ## Shape of output -/

theorem Cut.gap {p : Weight} (h : Cut p Y w v) (hw : Gap X w) :
    Gap X v := by
  obtain ⟨u,a,t,rfl,rfl,h⟩ := h
  obtain ⟨hu,ht,-⟩ := List.isChain_append.mp hw
  refine hu.append (List.isChain_cons.mp ht).2 ?_
  rintro _ hx _ hy rfl rfl
  simp [prev,head,show _ = _ from hx,show _ = _ from hy] at h

variable {k : ℕ}

theorem Cut.good (hc : Cut (pair X (Z i)) Y w v) (hw : Good i (n+1) k w) :
    Good (i+1) n (k+1) v := by
  refine ⟨Nat.succ.inj (hc.length.symm.trans hw.len), ?_, hc.legal hw.legal,
    hc.gap hw.gap, hc.guard hw.guard⟩
  obtain ⟨u,a,t,rfl,rfl,-⟩ := hc
  have := hw.excess
  simp only [List.count_append,List.count_cons] at this ⊢
  split at this <;> omega

theorem Face.good_twice (h : Face X n w) (i : ℕ) :
    Good i (2*n) 0 (twice w) := by
  refine ⟨by simp [h.len], ?_, h.legal.twice_legal, ?_, guard_twice w i⟩
  · rw [← h.len, add_zero]
    clear h
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [twice,List.count_cons_self,List.count_cons,List.length_cons]
      omega
  · have ha := h.avoid
    clear h
    induction w with
    | nil => exact List.isChain_nil
    | cons a w ih =>
      simp at ha
      rw [twice, Gap, List.isChain_cons, List.isChain_cons]
      exact ⟨by simpa using Ne.symm ha.1, fun _ _ h => (ha.1 h.symm).elim, ih ha.2⟩

namespace Red

theorem zero : Red i n k 0 := ⟨0,.zero,by simp⟩

theorem sub (h : Red i n k P) (g : Red i n k Q) : Red i n k (P - Q) := by
  obtain ⟨P',hp,h⟩ := h
  obtain ⟨Q',hq,g⟩ := g
  refine ⟨_,hp.sub hq,?_⟩
  rw [sub_sub_sub_comm]
  exact (kernel X).sub_mem h g

theorem mono {m k' : ℕ} (h : Red i n k P) (hi : i ≤ j) (hn : n = m) (hk : k ≤ k') :
    Red j m k' P := by
  obtain ⟨P',hp,h⟩ := h
  subst m
  exact ⟨P', hp.mono (fun w hw =>
    ⟨hw.len, hw.excess.trans (Nat.add_le_add_left hk _), hw.legal, hw.gap, hw.guard.mono hi⟩), h⟩

theorem cut (h : Red i (n+1) k P) : Red (i+1) n (k+1) (D X (Z i) P) := by
  obtain ⟨P',hp,h⟩ := h
  exact ⟨D X (Z i) P', hp.map (fun w hw => (on_del _ _ w).mono fun _ hc => hc.good hw),
    by rw [← map_sub]; exact kernel_D h (by simp)⟩

end Red

theorem Face.red_twice (h : Face Y n w) (i : ℕ) :
    Red i (2*n) 0 (word (twice w)) := by
  obtain ⟨P,hP,hK⟩ := (On.single h).replace
  refine ⟨doubleOp P,hP.map ?_,?_⟩
  · intro v hv; rw [double_word]; exact .single (hv.good_twice i)
  · rw [kernel_eq, ← double_word, ← map_sub]
    rw [kernel_eq] at hK
    exact kernel_double ((On.single h.legal).sub (hP.mono fun _ hv => hv.legal)) hK

/-! ## Odd-block step -/

private theorem cut_local (hw : Z i ∉ w) :
    cons X (del (pair X (Z i)) X (word (Z i :: w))) = correction i [] w := by
  rw [del_cons]
  cases w with
  | nil => simp [correction]
  | cons a w =>
    rw [del_missing (b := Z i) _ (by simp) hw]
    · by_cases ha : a = X
      · subst a; simp [pair,correction]
      · simp [pair,ha,correction]
    · intro j k hj hk; simp [pair,hj,hk]

private theorem cut_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    {l : Letter} (hl : l ≠ Z i) :
    del (pair X (Z i)) l (word (u ++ X :: Z i :: w)) =
      correction i u w - word (u ++ Z i :: w) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append, del_cons, cut_local hw]
    simp [pair, hl, sub_eq_add_neg]
  | cons a u ih =>
    simp at hu
    have ha : a ≠ Z i := Ne.symm hu.1
    rw [List.cons_append, del_cons, ih hu.2 ha]
    have hh : head (u ++ X :: Z i :: w) ≠ Z i := by
      cases u
      · simp
      · simp at hu
        exact Ne.symm hu.2.1
    simp [pair,hl,ha,hh]
    cases w <;> simp [correction]

theorem red_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    (h : Red i (n+1) k (word (u ++ X :: Z i :: w)))
    (hc : Red (i+1) n (k+1) (correction i u w)) :
    Red (i+1) n (k+1) (word (u ++ Z i :: w)) := by
  have cut := h.cut
  rw [D,cut_raise hu hw (by simp)] at cut
  simpa using hc.sub cut

/-! ## Coding -/

theorem odds_cons (k : ℕ) (s : List ℕ) :
    odds (k :: s) = k % 2 + odds s := rfl

variable {s : List ℕ}

theorem map_colored (s : List ℕ) : (colored s).map merge = code s.reverse := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp [colored, block, ih, code_append, code_singleton, merge]

theorem colored_legal (s : List ℕ) : Legal (colored s) ∧ Safe (colored s) := by
  have hy : Y ∉ colored s := by induction s <;> simp [colored,block, *]
  have hg : Guard 0 (colored s) := by
    intro u v he
    simp [he] at hy
  refine ⟨⟨endOK_merge.mp ?_, fun h => hy (List.mem_of_mem_head? h)⟩, hg.safe⟩
  rw [map_colored]
  exact code_end _

theorem colored_avoid (hi : s.length ≤ i) : Z i ∉ colored s := by
  induction s with
  | nil => simp [colored]
  | cons k s ih =>
    have ht : s.length < i := hi
    simp [colored,block,ht.ne',ih ht.le]

theorem twice_append (v w : W) : twice (v ++ w) = twice v ++ twice w := by
  induction v <;> simp [twice, *]

theorem twice_block (i k : ℕ) : twice (block i k) = block i (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block i (k+1) = X :: block i k from rfl, twice, ih,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl

theorem Start.nil (i : ℕ) : Start i [] :=
  ⟨⟨[],rfl,legal_nil,rfl,by simp⟩, by simp⟩

theorem Start.more (h : Start i w) (hj : j ≤ i) (hk : (k+1)%2 = 0) :
    Start j (w ++ block j k) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := h.base
    have hy : Y ∉ v ++ block j (k/2) := by simp [block,hv.avoid]
    exact ⟨_,by rw [twice_append,twice_block,show 2*(k/2)+1 = k by omega],
      ⟨by simp [EndOK,block],fun e => hy (List.mem_of_mem_head? e)⟩,rfl,hy⟩
  · intro l hl; simp [h.avoid l (hl.trans_le hj),block,hl.ne]

/-! ## Reduction -/

/-- Induct on the number of unprocessed blocks. -/
theorem Start.reduce (h : Start s.length w) (hs : ∀ k ∈ s, 0 < k) :
    Red s.length (w.length + s.sum) (odds s) (word (w ++ colored s)) := by
  induction s using (measure List.length).wf.induction generalizing w with
  | h s ih =>
    cases s with
    | nil =>
      obtain ⟨v,rfl,hv⟩ := h.base
      simpa [colored] using hv.red_twice 0
    | cons k s =>
      simp +contextual at hs
      obtain ⟨hk,hs⟩ := hs
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [List.length_cons] at h ⊢
      rw [odds_cons,List.sum_cons,colored,Nat.succ_sub_one]
      have absorb (l : ℕ) (hl : (l+1)%2=0)
          (t : List ℕ) (lt : t.length ≤ s.length) (ht : ∀ k ∈ t, 0 < k) :
          Red t.length (w.length + (l+1+t.sum)) (odds t)
            (word ((w ++ List.replicate l X) ++ Z t.length :: colored t)) := by
        simpa [block,Nat.add_assoc] using ih t (Nat.lt_succ_of_le lt)
          (h.more (lt.trans (Nat.le_succ _)) hl) ht
      rw [block,List.append_assoc, ← List.append_assoc w]
      by_cases he : (k+1)%2=0
      · exact (absorb k he s le_rfl hs).mono (by omega) rfl (by omega)
      have he' : (k+1+1)%2=0 := by omega
      specialize absorb _ he'
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] at absorb
      rw [show _ % 2 + odds s = odds s + 1 by omega]
      refine red_raise ?_ (colored_avoid le_rfl) ?_ ?_
      · simp [h.avoid s.length (by omega)]
      · rw [List.append_assoc]
        exact (absorb s le_rfl hs).mono le_rfl (by omega) le_rfl
      cases s with
      | nil => exact Red.zero
      | cons l s =>
        simp at hs
        rw [List.sum_cons,List.length_cons,odds_cons]
        match l with
        | 0 => omega
        | 1 =>
          simp [colored,block,correction]
          exact (absorb s (by simp) hs.2).mono (by omega) (by omega) (by omega)
        | m+2 =>
          rw [colored,show block s.length (m+2-1) = X :: block s.length m by rfl]
          simp [correction]
          exact (absorb ((m+1) :: s) le_rfl (by simpa using hs.2)).mono (by simp)
            (by rw [List.sum_cons]; omega) (by rw [odds_cons]; omega)

/-- Combinatorial reduction for any (positively indexed) word. -/
theorem reduction (hs : ∀ k ∈ s, 0 < k) :
    ∃ w : W, w.map merge = code s ∧ w.length = s.sum ∧ Legal w ∧ Safe w ∧
      ∃ P, On (Good s.length s.sum (odds s)) P ∧ word w - P ∈ kernel Y := by
  have hm : (colored s.reverse).map merge = code s := by simp [map_colored]
  refine ⟨_, hm, ?_, (colored_legal _).1, (colored_legal _).2, ?_⟩
  · simpa [code_length hs] using congrArg List.length hm
  rw [← kernel_eq]
  simpa [Red] using (Start.nil _).reduce (s := s.reverse) (by simpa using hs)

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_PolylogDeriv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivative of the auxiliary polylogarithms

For the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.

We prove the differential equation for G in terms of deletion
operators. To keep the analytic prerequisites light, we work
directly with the expansion f in the endpoint variable, say z:
it has a simple recursion under (z-p)∂_z, where p is the pole
associated to the leading letter.

With a correction for the moving endpoint pole (an arbitrary
left boundary label in the recursion), the error in the desired
equation satisfies the same recursion and zero initial data.
Then we take left boundary pole 1, sum the expansion at z=1,
and the correction vanishes in the sum.

We also identify this solution with the KZ path functions in
an appropriate special case.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace Confluence

open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}

/-! ## Pole and velocity -/

theorem pole_deriv (ht : t ≠ 0) (a : Letter) :
    HasDerivAt (fun s => pole s a) (vel t a) t := by
  cases a
  · exact hasDerivAt_const ..
  · exact hasDerivAt_const ..
  · simpa [pole,vel] using hasDerivAt_inv ht

theorem pole_r (ht : t ≠ 0) (ha : a ≠ X) :
    pole t a * r a t = 1 := by cases a <;> simp_all [pole,r]

theorem ld_symm (t : ℝ) (a b : Letter) : ld t a b = ld t b a := by
  cases a <;> cases b <;> rfl

theorem ld_mul (ht : t ∈ Set.Ioo 0 1) (a b : Letter) :
    ld t a b * (pole t a - pole t b) = vel t a - vel t b := by
  have hn := ht.1.ne'
  have hn' := sub_ne_zero.mpr ht.2.ne
  cases a <;> cases b <;> simp [ld,wx,pair,wy,pole,vel] <;> field_simp <;> ring

theorem ld_continuous (a b : Letter) :
    ContinuousOn (fun t => ld t a b) (Set.Ioo 0 1) := by
  have hinv := continuousOn_id.inv₀ (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) => ht.1.ne')
  exact ((hinv.mul continuousOn_const).add
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ ht => sub_ne_zero.mpr ht.2.ne)).mul continuousOn_const)).sub hinv

/-! ## Series recursion -/

theorem step_apply (p : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    step p g n = n * g n - p * dz g n := rfl

theorem step_eq_zero {p : ℝ} {g : ℕ → ℝ} (hz : g 0 = 0) (h : step p g = 0) :
    g = 0 := by
  ext n
  change g n = 0
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases hp : p = 0
    · simpa [hp,step_apply,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h (n+1)
    · simpa [step_apply,ih,hp,dz,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h n

theorem step_dz (p : ℝ) (g : ℕ → ℝ) :
    step p (dz g) = dz (step p g) - dz g := by
  ext; simp [step_apply,dz] <;> ring

theorem step_swap (p q : ℝ) (g : ℕ → ℝ) :
    step p g = step q g + (q-p) • dz g := by
  ext; simp [step_apply] <;> ring

theorem dz_nil (t : ℝ) : dz (f t []) = 0 := by ext; simp [dz]

theorem step_nil (p t : ℝ) : step p (f t []) = 0 := by
  ext n; cases n <;> simp [step_apply,dz_nil]

theorem f_mul (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    n * f t (a :: w) n = -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [f_cons ha,mul_div_cancel₀ _ (by positivity)]

theorem step_f (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (f t (a :: w)) = f t w := by
  ext n
  rw [step_apply]
  by_cases ha : a = X
  · subst a
    have hw' : w ≠ [] := fun e => (endOK_cons.mp hw).2 e rfl
    rw [pole,zero_mul,sub_zero,f_X]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hw']
    · rw [mul_div_cancel₀ _ (by positivity)]
  rw [f_mul ha, dz, ← Nat.cast_succ, f_mul ha, mul_neg, mul_sum, sum_range_succ,
    show n.succ-n = 1 by omega, pow_one, ← mul_assoc, pole_r ht ha, one_mul]
  have hm (m : ℕ) (hm : m ∈ range n) :
      pole t a * (r a t ^ (n.succ-m) * f t w m) = r a t ^ (n-m) * f t w m := by
    rw [Nat.succ_sub (mem_range.mp hm).le,pow_succ',mul_assoc,← mul_assoc (pole t a),
      pole_r ht ha, one_mul]
  rw [sum_congr rfl hm]
  abel

theorem ft_has (t : ℝ) (w : W) (n : ℕ) :
    HasDerivAt (fun s => f s w n) (ft t w n) t :=
  ((differentiable_f w n) t).hasDerivAt

theorem ft_nil (t : ℝ) : ft t [] = 0 := by ext; simp [ft]

theorem ft_zero (t : ℝ) (w : W) : ft t w 0 = 0 := by simp [ft]

theorem step_ft (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (ft t (a :: w)) =
      ft t w + vel t a • dz (f t (a :: w)) := by
  ext n
  have h := ((ft_has t (a :: w) n).const_mul (n : ℝ)).sub
    ((pole_deriv ht a).mul ((ft_has t (a :: w) (n+1)).const_mul (n+1 : ℝ)))
  have e := (ft_has t w n).unique (h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds ht] with s hs using congrFun (step_f hs hw).symm n))
  simp [step_apply,e,dz]
  ring

/-! ## Differential formula -/

theorem step_extended (ht : t ≠ 0) (h : On (fun v => EndOK (a :: v)) P) :
    step (pole t a) (extend (f t) (cons a P)) = extend (f t) P := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw; rw [cons_word,extend_word,extend_word,step_f ht hw]
  · intro _ _ h g; simp only [map_add,h,g]
  · intro _ h; simp only [map_neg,h]

theorem step_del (ht : t ≠ 0) (hw : EndOK w) (a : Letter) (p : Weight) :
    step (pole t a) (extend (f t) (cons a (del p a (word w)))) =
      extend (f t) (del p a (word w)) :=
  step_extended ht ((on_del p a w).mono fun _ hc => hc.cons_end_ok hw)

theorem del_X_zero (p : Weight) (t : ℝ) (w : W) :
    extend (f t) (del p X (word w)) 0 = 0 := by
  refine (on_del p X w).induct (by simp) ?_ ?_ ?_
  · rintro _ ⟨u,a,v,-,rfl,h⟩
    rw [extend_word,f_zero,ite_eq_right]
    intro e; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e; exact h rfl
  · intro _ _ h g; simp [h,g]
  · intro _ h; simp [h]

theorem err_cons (ht : t ∈ Set.Ioo 0 1) (hw : EndOK (a :: w)) (l : Letter) :
    err t l (a :: w) =
      ft t (a :: w) + ld t a (head w) • f t w + vel t a • dz (f t (a :: w))
      - t⁻¹ • extend (f t) (cons a (del wx a (word w)))
      - (t-1)⁻¹ • extend (f t) (cons a (del wy a (word w))) := by
  rw [err,step_swap _ (pole t a),step_f ht.1.ne' hw,head_cons,ld_symm t l,
    smul_add,smul_smul,ld_mul ht,del_cons,del_cons]
  simp only [map_add,map_zsmul,extend_word]
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  unfold ld
  simp only [Int.cast_sub]
  module

theorem err_zero (ht : t ∈ Set.Ioo 0 1) (hw : EndOK w) (l : Letter) :
    err t l w = 0 := by
  induction w generalizing l with
  | nil => simp [err,ft_nil,step_nil,dz_nil]
  | cons a w ih =>
    refine step_eq_zero (p := pole t a) ?_ ?_
    · rw [err_cons ht hw,← err_cons ht hw X]
      simp [err,vel,pole,step_apply,ft_zero,del_X_zero]
    · have hw' := (endOK_cons.mp hw).1
      have hn := ht.1.ne'
      rw [err_cons ht hw]
      simp only [map_add,map_sub,map_smul,step_ft hn hw,step_dz,step_f hn hw,
        step_del hn hw']
      rw [← ih hw' a,err,smul_sub]
      abel

/-! ## Sum the series -/

theorem ps_step (g : ℕ → ℝ) (k : ℕ) :
    ps k (step 1 g) = -(k * g k) := by
  change (∑ n ∈ range k, step 1 g n) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,step_apply,dz,Nat.cast_succ]
    ring

theorem ps_has (hw : EndOK w) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    HasDerivAt (fun s => ps k (f s w))
      (t⁻¹ * ps k (extend (f t) (del wx Y (word w)))
       + (t-1)⁻¹ * ps k (extend (f t) (del wy Y (word w)))
       + ld t Y (head w) * (k * f t w k)) t := by
  have h : HasDerivAt (fun s => ps k (f s w)) (ps k (ft t w)) t :=
    HasDerivAt.fun_sum (fun n (_ : n ∈ range k) => ft_has t w n)
  have e := congrArg (ps k) (err_zero ht hw Y)
  simp [err,vel,pole,ps_step] at e
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  linear_combination -e

private theorem joint {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s)
    (hc : ContinuousOn g s) (hs : s ∈ 𝓝 t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine ((hc.continuousAt hs).tendsto.comp tendsto_snd).congr_uniformity ?_
  intro U hU
  exact prod_mono le_rfl (le_principal_iff.mpr hs) (h.tendstoUniformlyOnFilter U hU)

theorem On.ps_joint (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P))
      (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t)) := by
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    simp only [extend_word]
    obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    exact joint (hw.uniform hu) (hw.continuousOn hu) (Icc_mem_nhds ht.1 lt)
  · intro _ _ h g; simp only [map_add,Pi.add_apply]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply]; exact h.neg

private theorem joint_deriv {F F' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (F k) (F' k s) s)
    (hg : ∀ᶠ s in 𝓝 t, Tendsto (fun k => F k s) atTop (𝓝 (g s)))
    (hd : Tendsto (fun p : ℕ × ℝ => F' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 d)) :
    HasDerivAt g d t := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := F') (g' := fun _ => d) ?_ ?_ hg
  · have hh : Tendsto (fun p : ℕ × ℝ => (d,F' p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (uniformity ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
          simpa using (tendsto_const_nhds (x := d)).dist hd)
    exact fun _ hU => hh hU
  · filter_upwards [tendsto_snd.eventually h] with p hp using hp p.1

theorem Legal.deriv (hw : Legal w) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (G w)
      (t⁻¹ * extend G (del wx Y (word w)) t +
       (t-1)⁻¹ * extend G (del wy Y (word w)) t) t := by
  refine joint_deriv ((isOpen_Ioo.eventually_mem ht).mono (fun s hs => ps_has hw.ok hs)) ?_ ?_
  · filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs using
      (hw.summable (.inl ⟨hs.1.le,hs.2⟩)).hasSum.tendsto_sum_nat
  · obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    have hd := joint (hw.decay hu) continuousOn_const (Icc_mem_nhds ht.1 lt)
    have hc := (ld_continuous Y (head w)).continuousAt (isOpen_Ioo.mem_nhds ht)
    have sx := ((On.single hw).del_legal wx).ps_joint ht
    have sy := ((On.single hw).del_legal wy).ps_joint ht
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_snd.inv₀ ht.1.ne').mul sx).add
        (((tendsto_snd.sub_const 1).inv₀ (sub_ne_zero.mpr ht.2.ne)).mul sy)).add
        ((hc.tendsto.comp tendsto_snd).mul hd)

theorem On.deriv (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (extend G P)
      (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t := by
  refine h.induct ?_ ?_ ?_ ?_
  · simp
  · intro w hw; rw [extend_word]; exact hw.deriv ht
  · intro _ _ h g; simp only [map_add,Pi.add_apply,mul_add]
    rw [add_add_add_comm]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply,mul_neg,← neg_add]; exact h.neg

/-! ## Kernel -/

theorem del_sum {ι : Type*} (s : Finset ι) (p : ι → Weight) (l : Letter) (P : Poly) :
    del (∑ i ∈ s, p i) l P = ∑ i ∈ s, del (p i) l P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [del_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,del_add,ih]

private theorem wy_eq (s : Finset Letter) (a b : Letter) (ha : a ∈ s) (hb : b ∈ s) :
    wy a b = (∑ i ∈ (s.erase X).erase Y, pair Y i) a b := by
  simp only [Finset.sum_apply]
  cases a <;> cases b <;> simp [wy,pair,ha,hb]

theorem kernel_wx (h : P ∈ kernel Y) : del wx Y P ∈ kernel Y :=
  kernel_D h (by simp)

theorem kernel_wy (h : P ∈ kernel Y) : del wy Y P ∈ kernel Y := by
  obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
  rw [hs.del_congr_alphabet hx hy (wy_eq s),del_sum]
  exact (kernel Y).sum_mem fun _ hi => kernel_D h (mem_erase.mp hi).1

end Confluence

/-! ## Identification with KZ functions -/

open OAI.NumberTheory.Transcendence.Curves Filter Topology

namespace RegAt

open Polynomial
variable {f g : ℝ → ℂ} {x y : ℂ}

theorem add (h : RegAt f x) (h' : RegAt g y) :
    RegAt (f + g) (x + y) := by
  obtain ⟨p,hx,h⟩ := h
  obtain ⟨q,hy,h'⟩ := h'
  exact ⟨p+q,by simp [hx,hy],by simpa only [Pi.add_apply,eval_add,add_sub_add_comm,add_zero]
    using (h.add h')⟩

theorem const_mul (h : RegAt f x) (c : ℂ) :
    RegAt (fun t => c * f t) (c*x) := by
  obtain ⟨p,hx,h⟩ := h
  exact ⟨C c * p,by simp [hx], by simpa [mul_sub] using h.const_mul c⟩

theorem neg (h : RegAt f x) : RegAt (-f) (-x) := by
  simpa [Pi.neg_def] using h.const_mul (-1)

theorem of_tendsto (h : Tendsto f (𝓝[<] 1) (𝓝 x)) : RegAt f x :=
  ⟨C x,by simp,by simpa using h.sub_const x⟩

theorem add_error (h : RegAt f x) (he : Tendsto (g - f) (𝓝[<] 1) (𝓝 0)) :
    RegAt g x := by simpa using (of_tendsto he).add h

theorem congr (h : RegAt f x) (he : Set.EqOn f g (Set.Ioo 0 1)) : RegAt g x := by
  apply h.add_error
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simp [he ht]

private theorem reg_zero_unique (h : RegAt 0 x) : x = 0 := by
  obtain ⟨p,hx,h⟩ := h
  let L (t : ℝ) : ℂ := Real.log (1-t)
  have hlim : Tendsto (fun t => p.eval (L t)) (𝓝[<] 1) (𝓝 0) := by simpa [L] using h.neg
  rcases le_or_gt p.degree 0 with hdeg|hdeg
  · rw [eq_C_of_degree_le_zero hdeg] at hx hlim
    simp at hx
    simp only [eval_C] at hlim
    exact hx.symm.trans (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have sub : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← sub_self (1:ℝ)]
        exact (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub 1
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
    have norm_top : Tendsto (fun t => ‖L t‖) (𝓝[<] 1) atTop := by
      simp only [L,Complex.norm_real,Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp sub)
    exact False.elim (hlim.norm.not_tendsto (disjoint_nhds_atTop _)
      (p.tendsto_norm_atTop hdeg norm_top))

theorem unique (h : RegAt f x) (h' : RegAt f y) : x = y :=
  sub_eq_zero.mp (reg_zero_unique (by simpa [sub_eq_add_neg] using h.add h'.neg))

end RegAt

theorem eq_path {f g : ℝ → ℂ} {x : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 x))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt f d t ∧ HasDerivAt g d t) :
    Set.EqOn f g (Set.Ioo 0 1) := by
  have hd (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (f-g) 0 t := by
    obtain ⟨d,hf,hg⟩ := h t ht
    simpa using hf.sub hg
  intro t ht
  suffices (f-g) t = x - x by simpa [sub_eq_zero] using this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.sub hg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs

open Confluence Letter

private theorem aux_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => (G ((b :: v).map aux) t : ℂ))
      ((G (v.map aux) t : ℂ) / (t - if b then 1 else 0)) t := by
  have hm : Y ∉ aux b :: v.map aux := by
    change Y ∉ (b :: v).map aux
    intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases a <;> cases e
  have hx : ∀ i j, i ≠ Y → j ≠ Y → wx i j = 0 :=
    fun i j hi hj => by simp [wx,pair,hi,hj]
  have hy : ∀ i j, i ≠ Y → j ≠ Y → wy i j = 0 := by
    intro i j hi hj
    cases i <;> cases j <;> first | rfl | contradiction
  have hd := (legal_aux hv).deriv ht
  rw [List.map_cons,del_missing hx (by simp) hm,del_missing hy (by simp) hm] at hd
  cases b <;> simpa [wx,pair,wy,aux,div_eq_mul_inv,mul_comm] using hd.ofReal_comp

variable {A : Words ℂ Bool} {F : List Bool → ℝ → ℂ} {v : List Bool}

theorem IsKZPath.aux_eq (h : IsKZPath A F) (hv : v.getLast? ≠ some false) :
    Set.EqOn (F v) (fun t => (G (v.map aux) t : ℂ)) (Set.Ioo 0 1) := by
  induction v with
  | nil => exact fun t ht => by simp [h.nil ht]
  | cons b v ih =>
    have he : (b :: v).getLast? = some true := by simpa [List.getLast?_cons] using hv
    have hp : ¬IsPure ((b :: v).map aux) :=
      fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
    apply eq_path (h.at_zero _ he)
    · simpa only [Complex.ofReal_zero,G_at_zero hp] using (legal_aux hv).at_zero.ofReal
    intro t ht
    have hv' : v.getLast? ≠ some false :=
      fun e => hv (by simp [List.getLast?_cons,e])
    exact ⟨_,h.deriv _ _ ht,by rw [ih hv' ht]; exact aux_deriv b v hv ht⟩

theorem IsKZ.reg_aux (h : IsKZ A) (hv : v.getLast? ≠ some false) :
    RegAt (fun t => (G (v.map aux) t : ℂ)) (A v) := by
  obtain ⟨F,hF⟩ := h.path
  exact (hF.regularize v).congr (hF.aux_eq hv)

theorem IsKZ.reg_safe (h : IsKZ A) {w : W} (hw : Legal w) (hs : Safe w) :
    RegAt (fun t => (G w t : ℂ)) (A (w.map merge)) := by
  apply (h.reg_aux (endOK_merge.mpr hw.ok)).add_error
  simpa [Pi.sub_def,merged] using (hs.merger hw).ofReal

theorem IsKZ.aux_value (h : IsKZ A) (hv : v.getLast? ≠ some false)
    (hh : v.head? ≠ some true) :
    A v = (G (v.map aux) 1 : ℂ) := by
  apply (h.reg_aux hv).unique
  exact RegAt.of_tendsto ((legal_aux hv).at_one (by
    rw [List.head?_map]
    cases e : v.head? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact (hh e).elim)).ofReal

theorem IsKZ.pure_value (h : IsKZ A) {w : W} (hw : Legal w) (hp : IsPure w) :
    A (w.map merge) = (G w 0 : ℂ) := by
  have hs : Safe w := by
    cases w with
    | nil => trivial
    | cons a w =>
      rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
      · trivial
      · exact (hw.first rfl).elim
  apply (h.reg_safe hw hs).unique
  have e (t : ℝ) : G w t = G w 0 := by
    exact tsum_congr fun n => (hp.f_invariant t n).trans (hp.f_invariant 0 n).symm
  exact RegAt.of_tendsto (tendsto_const_nhds.congr fun t => congrArg _ (e t).symm)

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.antid_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.cons_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.del_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.double_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.extend_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.head_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.len_block _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.length_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_cons _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.prev_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.twice_pure _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.word_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiple zeta series convergence

We check it using the coefficient bounds and at the same time relate the
three-letter series to actual MZVs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

namespace SeriesProof

open Finset Filter Topology
open Confluence Letter

variable {d : ℕ}

theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h

theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _

theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩

theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]

theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega

theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl

theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]

theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]

theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl

theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp

theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]

/-- A block of weight k gives cumulative summation with denominator exponent k. -/
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]

theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring

end SeriesProof

open SeriesProof Filter Topology Confluence

variable {s : List ℕ}

theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]

theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity

theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn

theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp

@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm

theorem Admissible.mzv_pos (hs : Admissible s) : 0 < mzv s :=
  hs.hasSum.summable.tsum_pos (fun m => (mzvTerm_pos _ m).le)
    ⟨fun i => i.val, fun _ _ h => h⟩ (mzvTerm_pos ..)

theorem mzv_singleton {k : ℕ} (hk : 2 ≤ k) :
    (mzv [k] : ℂ) = riemannZeta k := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
    rw [Complex.natCast_re]; exact_mod_cast hk), mzv, Complex.ofReal_tsum]
  let e : Tuple 1 ≃ ℕ :=
    { toFun := fun m => m.val 0
      invFun := fun n => ⟨fun _ => n, fun _ _ h => False.elim (h.ne (Subsingleton.elim ..))⟩
      left_inv := fun m => Subtype.ext (funext fun i => congrArg m.val (Subsingleton.elim ..))
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  simp [mzvTerm, e]

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Confluence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Confluence relation

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we deduce the needed relation from differential equations.
Namely, for a homogeneous legal kernel element supported on safe
words, the merged value belongs to twice the lattice of associator
coefficients of that weight. Indeed, by the merger bound, that
value is the regularized limit; meanwhile by recursion, the whole
function can be expressed as a combination of KZ path functions
with coefficients in twice the lattice.

We also record here the realization formula for actual multiple zeta
values.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.mzv (h : IsKZ A) {s : List ℕ} (hs : Admissible s) :
    A (code s) = (-1) ^ s.length * (mzv s : ℂ) := by
  rw [h.aux_value (code_end s) hs.code_head, hs.G_eq]
  push_cast
  rfl

/-! ## Spaces -/

variable {x y : ℂ} {m n : ℕ}

section
variable {R : Type*} [CommRing R] [Algebra R ℂ]

theorem coeff_mem {w : List Bool} (hw : w.length = n) :
    A w ∈ coeffSpace R A n := Submodule.subset_span ⟨w,hw,rfl⟩

theorem IsKZ.one_mem (h : IsKZ A) : 1 ∈ coeffSpace R A 0 := by
  rw [← h.nil]; exact coeff_mem rfl

theorem shuffleSum_mem (S : Submodule R ℂ) {f : List Bool → ℂ} {u v : List Bool}
    (hf : ∀ w ∈ shuffles u v, f w ∈ S) :
    shuffleSum f u v ∈ S := by
  apply list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact hf w hw

theorem IsKZ.mul_mem (h : IsKZ A) (hx : x ∈ coeffSpace R A m)
    (hy : y ∈ coeffSpace R A n) :
    x * y ∈ coeffSpace R A (m+n) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ coeffSpace R A (m+n))
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [← h.shuffle]
    exact shuffleSum_mem _ fun _ hw =>
      coeff_mem ((length_of_mem_shuffles hw).trans (congrArg₂ _ hu hv))
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

end

namespace Confluence

open Filter Topology Letter

theorem even_of_double (hx : x ∈ coeffSpace ℤ A n) : x + x ∈ evenSpace A n := by
  rw [← two_smul ℤ]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hx

theorem even_mul (h : IsKZ A) (hx : x ∈ evenSpace A m) (hy : y ∈ coeffSpace ℤ A n) :
    x*y ∈ evenSpace A (m+n) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz; rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h.mul_mem hz hy)
  · intro _ _ hf hg; rw [add_mul]; exact add_mem hf hg

/-! ## Specialization at 0 -/

variable {P : Poly} {p : W → Prop}

theorem On.merged_mem (h : On p P) (S : Submodule ℤ ℂ)
    (hw : ∀ w, p w → A (w.map merge) ∈ S) :
    mergedValue A P ∈ S :=
  h.induct (by simp) (fun w hp => by rw [merged_word]; exact hw w hp)
    (fun _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun _ hf => by rw [map_neg]; exact neg_mem hf)

theorem On.proj_on (h : On p P) : On p (proj P) :=
  h.map fun w hw => by
    by_cases hp : IsPure w
    · rw [hp.proj_eq]; exact .single hw
    · rw [proj_eq_zero hp]; exact .zero

theorem On.halve (h : On p (P + P)) : On p P := by
  intro w hw
  apply h
  rw [Finsupp.add_apply]
  omega

theorem On.initial_even (h : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) : initial A P ∈ evenSpace A n := by
  obtain ⟨Q,hQ⟩ := kernel_proj hk
  have hs := h.proj_on
  rw [hQ] at hs
  rw [initial,hQ,map_add]
  exact even_of_double (hs.halve.merged_mem _ fun w hw =>
    coeff_mem ((List.length_map ..).trans hw))

theorem On.initial_tendsto (h : On Legal P) (ha : IsKZ A) :
    Tendsto (polylog P) (𝓝[>] 0) (𝓝 (initial A P)) := by
  unfold initial polylog
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    by_cases hp : IsPure w
    · rw [hp.proj_eq,merged_word,ha.pure_value hw hp]
      simpa using hw.at_zero.ofReal
    · rw [proj_eq_zero hp]
      simpa [G_at_zero hp] using hw.at_zero.ofReal
  · intro _ _ hf hg; simpa using hf.add hg
  · intro _ hf; simpa using hf.neg

theorem On.initial_wx (h : On Legal P) : initial A (del wx Y P) = 0 := by
  change mergedValue A (proj (D Y X P)) = 0
  rw [h.proj_YX,map_zero]

theorem On.polylog_deriv (h : On Legal P) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (polylog P)
      (polylog (del wx Y P) t / t + polylog (del wy Y P) t / (t-1)) t := by
  unfold polylog
  simpa [div_eq_mul_inv,mul_comm] using (h.deriv ht).ofReal_comp

/-! ## Integrating -/

variable {F : List Bool → ℝ → ℂ}

namespace Expansion

variable {g : ℝ → ℂ}

theorem at_zero (h : Expansion A F n g) (hf : IsKZPath A F) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | @term c m w _ hw => simpa using (hf.at_zero w hw).const_mul c
  | add _ _ i j => simpa [Pi.add_def] using i.add j
  | congr _ he i => exact i.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he)

theorem reg (h : Expansion A F n g) (ha : IsKZ A) (hf : IsKZPath A F) :
    ∃ x ∈ evenSpace A n, RegAt g x := by
  induction h with
  | zero => exact ⟨0,zero_mem _,RegAt.of_tendsto tendsto_const_nhds⟩
  | @term c m w hc _ hn =>
    exact ⟨_,hn ▸ even_mul ha hc (coeff_mem rfl), (hf.regularize w).const_mul c⟩
  | add _ _ i j =>
    obtain ⟨_,hx,rx⟩ := i
    obtain ⟨_,hy,ry⟩ := j
    exact ⟨_,add_mem hx hy,rx.add ry⟩
  | congr _ he i =>
    obtain ⟨_,hx,rx⟩ := i
    exact ⟨_,hx,rx.congr he⟩

theorem integrate (h : Expansion A F n g) (hf : IsKZPath A F) (b : Bool) :
    ∃ f, Expansion A F (n+1) f ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t / (t - if b then 1 else 0)) t := by
  induction h with
  | zero => exact ⟨0,.zero,fun _ _ => by simp⟩
  | @term c m w hc hw hn =>
    refine ⟨_, .term (w := b :: w) hc (by simp [List.getLast?_cons,hw])
      (by simp [← hn,Nat.add_assoc]), fun t ht => ?_⟩
    rw [mul_div_assoc]; exact (hf.deriv b w ht).const_mul c
  | add _ _ i j =>
    obtain ⟨_,hx,dx⟩ := i
    obtain ⟨_,hy,dy⟩ := j
    exact ⟨_,hx.add hy,fun t ht => by rw [Pi.add_apply,add_div]; exact (dx t ht).add (dy t ht)⟩
  | congr _ he i =>
    obtain ⟨_,hx,dx⟩ := i
    exact ⟨_,hx,fun t ht => by rw [← he ht]; exact dx t ht⟩

end Expansion

theorem On.del_len {p : Weight} (h : On (fun w => w.length = n+1) P) :
    On (fun w => w.length = n) (del p Y P) :=
  h.map (fun w hw => (on_del _ _ w).mono fun _ hc => Nat.succ.inj (hc.length.symm.trans hw))

theorem polylog_expansion (ha : IsKZ A) (hf : IsKZPath A F)
    (hl : On Legal P) (hs : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) :
    Expansion A F n (fun t => polylog P t - initial A P) := by
  induction n generalizing P with
  | zero =>
    refine Expansion.zero.congr fun t _ => ?_
    simp only [Pi.zero_apply,eq_comm (a := (0:ℂ)),sub_eq_zero]
    unfold polylog initial
    refine hs.induct (by simp) ?_ ?_ ?_
    · intro w hw; obtain rfl := List.length_eq_zero_iff.mp hw
      rw [(show IsPure [] from fun _ => by simp).proj_eq]
      simp [ha.nil]
    · intro _ _ h g; simp [h,g]
    · intro _ h; simp [h]
  | succ n ih =>
    have hx := ih (hl.del_legal wx) hs.del_len (kernel_wx hk)
    have hy := ih (hl.del_legal wy) hs.del_len (kernel_wy hk)
    have hc : initial A (del wy Y P) ∈ evenSpace A n :=
      hs.del_len.initial_even (kernel_wy hk)
    obtain ⟨f,hf',df⟩ := hx.integrate hf false
    obtain ⟨g,hg,dg⟩ := hy.integrate hf true
    have he := (hf'.add hg).add (Expansion.term (w := [true]) hc rfl rfl)
    refine he.congr (eq_path (he.at_zero hf) ?_ ?_)
    · simpa using (hl.initial_tendsto ha).sub_const (initial A P)
    · intro t ht
      refine ⟨_, ?_, (hl.polylog_deriv t ht).sub_const _⟩
      convert ((df t ht).add (dg t ht)).add
        ((hf.deriv true [] ht).const_mul (initial A (del wy Y P))) using 1
      · rfl
      · simp only [hl.initial_wx, hf.nil ht, Bool.false_eq_true, ite_false, if_false, ite_true, if_true, sub_zero]
        rw [← mul_div_assoc, mul_one, add_assoc, ← add_div, sub_add_cancel]

theorem polylog_reg (ha : IsKZ A) (hl : On Legal P) (hs : On Safe P) :
    RegAt (polylog P) (mergedValue A P) := by
  unfold polylog
  refine (hl.and hs).induct ?_ ?_ ?_ ?_
  · apply RegAt.of_tendsto; simp
  · intro w hw; simpa using ha.reg_safe hw.1 hw.2
  · intro _ _ h g; simpa [Pi.add_def] using h.add g
  · intro _ h; simpa [Pi.neg_def] using h.neg

/-- Merging legal safe words in a kernel element gives a relation mod 2. -/
theorem confluence (ha : IsKZ A) (hl : On Legal P) (hsafe : On Safe P)
    (hs : On (fun w => w.length = n) P) (hk : P ∈ kernel Y) :
    mergedValue A P ∈ evenSpace A n := by
  obtain ⟨F,hf⟩ := ha.path
  obtain ⟨x,hx,rx⟩ := (polylog_expansion ha hf hl hs hk).reg ha hf
  have hr : RegAt (polylog P) (x + initial A P) := by
    simpa [Pi.add_def] using rx.add (RegAt.of_tendsto (tendsto_const_nhds (x := initial A P)))
  rw [(polylog_reg ha hl hsafe).unique hr]
  exact add_mem hx (hs.initial_even hk)

/-- Combine with the combinatorial reduction. -/
theorem code_reduction (ha : IsKZ A) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k)
    (S : Submodule ℤ ℂ) (he : evenSpace A s.sum ≤ S)
    (hg : ∀ w, Good s.length s.sum (odds s) w → A (w.map merge) ∈ S) :
    A (code s) ∈ S := by
  obtain ⟨w,hw,hn,hl,hsafe,P,hP,hk⟩ := reduction hs
  have h := he (confluence ha
    ((On.single hl).sub (hP.mono fun _ g => g.legal))
    ((On.single hsafe).sub (hP.mono fun _ g => g.guard.safe))
    ((On.single hn).sub (hP.mono fun _ g => g.len)) hk)
  rw [map_sub,merged_word,hw] at h
  exact (S.sub_mem_iff_left (hP.merged_mem S hg)).mp h

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lyndon
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.admissible_singleton _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.degLy_two _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.mzv_nil _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.not_several_oneThree _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.not_several_two
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lyndon factorization and the Hoffman weights

We need existence of descending factorization (to compare dimensions), not
uniqueness. Also we need a Lyndon-bracketing split respecting whether the
word has one or multiple threes. We give the resulting dimension
comparison in a reusable form: if the weight spaces defined by Hoffman
spans are multiplicative, and a family of numerical values indexed by
Lyndon words is algebraically independent up to a given weight, we
can express every Hoffman value up to that weight by a homogeneous
polynomial. With independence in all weights this also gives the
linear independence of the whole Hoffman family at once.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

variable {u v w : List Bool}

theorem digit_ge (b : Bool) : 2 ≤ digit b := by cases b <;> simp

theorem admissible_digits (w : List Bool) : Admissible (digits w) := by
  have ge : ∀ n ∈ digits w, 2 ≤ n := by
    intro n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact digit_ge _
  exact ⟨fun n hn => lt_of_lt_of_le (by decide) (ge n hn),
    fun n hn => ge n (List.mem_of_getLast? hn)⟩

theorem weight_formula (w : List Bool) :
    weight w = 2 * w.length + w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih] <;> omega

theorem length_le_weight (w : List Bool) : w.length ≤ weight w := by
  rw [weight_formula]; omega

theorem weight_ge_two (h : w ≠ []) : 2 ≤ weight w := by
  have := List.length_pos_iff.mpr h
  rw [weight_formula]; omega

theorem not_prefix_of_wt (hw : weight u = weight v) (hne : u ≠ v) :
    ¬ u <+: v := by
  rintro ⟨s,rfl⟩
  have : s = [] := by
    by_contra hn
    rw [weight_append] at hw
    exact absurd (weight_ge_two hn) (by omega)
  subst s; simp at hne

theorem lt_after_prefix (u : List Bool) :
    u ++ v < u ++ w ↔ v < w := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem lt_append_left_of_not_prefix (h : u < v) (hp : ¬ u <+: v) (w : List Bool) :
    u ++ w < v := by
  induction u generalizing v with
  | nil => simp at hp
  | cons a u ih =>
    cases v with
    | nil => exact (asymm (List.nil_lt_cons a u) h).elim
    | cons b v =>
      rw [List.cons_append, List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with h | ⟨rfl,h'⟩
      · left; exact h
      · right
        refine ⟨rfl, ih h' ?_⟩
        simpa using hp

theorem Lyndon.append_lt (hv : Lyndon v) (hu : u ≠ []) (h : u < v) :
    u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨s,rfl⟩ := hp
    have hs : s ≠ [] := by rintro rfl; simp at h
    rw [lt_after_prefix]
    refine hv.2 s hs ?_ (List.suffix_append _ _)
    simpa using hu
  exact lt_append_left_of_not_prefix h hp v

/-- A least nonempty suffix. -/
private theorem least_suffix (base : List Bool) (hb : base ≠ []) :
    ∃ v, v <:+ base ∧ Lyndon v ∧ ∀ u, u <:+ base → u ≠ [] → v ≤ u := by
  let S := base.tails.toFinset.erase []
  have mem (v) : v ∈ S ↔ v ≠ [] ∧ v <:+ base := by simp [S]
  let v := S.min' (by exact ⟨base, (mem _).mpr ⟨hb, List.suffix_refl _⟩⟩)
  have hv := (mem v).mp (Finset.min'_mem _ _)
  have least (u) (hs : u <:+ base) (hu : u ≠ []) : v ≤ u :=
    Finset.min'_le _ _ ((mem u).mpr ⟨hu, hs⟩)
  exact ⟨v, hv.2, ⟨hv.1, fun u hn hne hs =>
    lt_of_le_of_ne (least u (hs.trans hv.2) hn) hne.symm⟩, least⟩

theorem le_append (u v : List Bool) : u ≤ u ++ v := by
  cases v with
  | nil => simp
  | cons a v =>
    have := (lt_after_prefix u).mpr (List.nil_lt_cons a v)
    simpa using this.le

/-- Descending factorization, also tracking a lower bound on factors. -/
private theorem exists_desc_aux (w : List Bool) (t : List Bool)
    (ht : ∀ v, v <:+ w → v ≠ [] → t ≤ v) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ (∀ x ∈ ws, t ≤ x.1) ∧
      ws.flatMap Subtype.val = w := by
  by_cases hw : w = []
  · exact ⟨[], by simp [hw]⟩
  obtain ⟨v, hsv, hv, least⟩ := least_suffix w hw
  have tv := ht v hsv hv.1
  obtain ⟨p,hp⟩ := hsv
  have hleast (u) (hs : u <:+ p) (hu : u ≠ []) : v ≤ u := by
    by_contra! hl
    exact not_lt_of_ge
      (least (u ++ v) (by rw [← hp]; obtain ⟨a,rfl⟩ := hs; exact ⟨a,(List.append_assoc ..).symm⟩)
        (List.append_ne_nil_of_right_ne_nil _ hv.1))
      (hv.append_lt hu hl)
  have dec : p.length < w.length := by
    rw [← hp]
    simpa using List.length_pos_iff.mpr hv.1
  obtain ⟨ws, hsorted, lower, rfl⟩ := exists_desc_aux p v hleast
  refine ⟨ws ++ [⟨v,hv⟩], ?_, ?_, by simpa using hp⟩
  · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact lower a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tv.trans (lower x hx)
    obtain rfl := List.mem_singleton.mp hx
    exact tv
termination_by w.length

theorem exists_desc (w : List Bool) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ ws.flatMap Subtype.val = w := by
  obtain ⟨ws, hws, -, hflat⟩ := exists_desc_aux w [] (fun v _ _ => le_append [] v)
  exact ⟨ws, hws, hflat⟩

theorem Lyndon.starts_three (hw : Lyndon w) (hn : w ≠ [true]) :
    ∃ u, w = false :: u := by
  rcases w with _ | ⟨(_|_),u⟩
  · exact (hw.1 rfl).elim
  · exact ⟨_,rfl⟩
  have hu : u ≠ [] := by rintro rfl; exact hn rfl
  obtain ⟨v,b,rfl⟩ : ∃ (v : List Bool) (b : Bool), u = v ++ [b] := by
    exact ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  have h := hw.2 [b] (by simp) (by simp)
    (by exact ⟨true :: v,rfl⟩)
  rw [List.cons_lt_cons_iff] at h
  rcases h with h | ⟨_,h⟩
  · cases b <;> contradiction
  exact (not_lt_of_ge (le_append [] _) h).elim

/-- Split a multi-three Lyndon word, retaining a three on each side.
Use the least suffix of the tail as right factor. -/
theorem Lyndon.split (hw : Lyndon w) (h : 2 ≤ w.count false) :
    ∃ u v, w = u ++ v ∧ Lyndon u ∧ Lyndon v ∧ u ≠ [true] ∧ v ≠ [true] ∧
      u ++ v < v ++ u := by
  obtain ⟨s,rfl⟩ := hw.starts_three (by rintro rfl; simp at h)
  have fm : false ∈ s := List.count_pos_iff.mp (by simpa using h)
  obtain ⟨v,hvs,hv,least⟩ := least_suffix s (List.ne_nil_of_mem fm)
  have nev : v ≠ false :: s := fun he => by
    have := hvs.length_le
    simp [he] at this
  have hlt := hw.2 v hv.1 nev (hvs.trans (List.suffix_cons ..))
  have vt : v ≠ [true] := by
    rintro rfl
    obtain ⟨p,t,e⟩ := List.append_of_mem fm
    exact not_lt_of_ge (least (false :: t) ⟨p,e.symm⟩ (by simp))
      (List.cons_lt_cons_iff.mpr (.inl (by decide)))
  obtain ⟨r,rfl⟩ := hvs
  let u := false :: r
  refine ⟨u,v,rfl,?_,hv,by simp [u],vt,hlt.trans_le (le_append v u)⟩
  refine ⟨by simp [u], ?_⟩
  intro b bn bne hbs
  by_contra! bu
  have bv : b < v := lt_of_le_of_lt (bu.trans (le_append u v)) hlt
  have hbs' : b <:+ r := by
    rcases hbs with ⟨(_ | ⟨a,p⟩),hbs⟩
    · exact (bne hbs).elim
    exact ⟨p,(List.cons.inj hbs).2⟩
  have sf : b ++ v <:+ r ++ v := by
    obtain ⟨p,e⟩ := hbs'
    rw [← e]
    exact ⟨p,(List.append_assoc ..).symm⟩
  exact not_lt_of_ge (least _ sf (List.append_ne_nil_of_right_ne_nil _ hv.1))
    (hv.append_lt bn bv)

theorem singleThree_succ (k : ℕ) :
    singleThree (k+1) = singleThree k ++ [true] := by
  rw [singleThree, List.replicate_succ']
  rfl

@[simp] theorem singleThree_weight (k : ℕ) :
    weight (singleThree k) = 2 * k + 3 := by
  rw [weight_formula, singleThree_count, singleThree, List.length_cons, List.length_replicate]
  omega

theorem singleThree_injective : Function.Injective singleThree := by
  intro k l h
  simpa using congrArg weight h

theorem Lyndon.cases (hw : Lyndon w) :
    w = [true] ∨ (∃ k, w = singleThree k) ∨ 2 ≤ w.count false := by
  by_cases he : w = [true]
  · left; exact he
  right
  obtain ⟨t,rfl⟩ := hw.starts_three he
  by_cases fm : false ∈ t
  · right; simpa using List.count_pos_iff.mpr fm
  left
  refine ⟨t.length, ?_⟩
  rw [singleThree, List.cons.injEq]
  refine ⟨rfl, List.eq_replicate_length.mpr ?_⟩
  rintro (_|_) h
  · exact (fm h).elim
  · rfl

theorem weight_generatorLy (g : Option (ℕ ⊕ Multi)) :
    weight (generatorLy g).1 = generatorsWeight g := by
  rcases g with _ | (k | w)
  · rfl
  · exact singleThree_weight _
  · rfl

theorem oneThree_ne_two (k : ℕ) : oneThree k ≠ twoLetter := by
  simp [oneThree, singleThree, twoLetter]

theorem Multi.ne_two (w : Multi) : w.ly ≠ twoLetter := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, twoLetter] at ge

theorem Multi.ne_oneThree (w : Multi) (k : ℕ) : w.ly ≠ oneThree k := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, oneThree] at ge

theorem generatorLy_bijective : Function.Bijective generatorLy := by
  constructor
  · rintro (_ | (k | w)) (_ | (l | v)) h
    · rfl
    · exact (oneThree_ne_two l h.symm).elim
    · exact (v.ne_two h.symm).elim
    · exact (oneThree_ne_two k h).elim
    · have h' : singleThree k = singleThree l := congrArg Subtype.val h
      rw [singleThree_injective h']
    · exact (v.ne_oneThree k h.symm).elim
    · exact (w.ne_two h).elim
    · exact (w.ne_oneThree l h).elim
    · have h' : w.val = v.val := congrArg (fun l : Ly => l.val) h
      rw [Subtype.ext h']
  · rintro ⟨w,hw⟩
    rcases hw.cases with rfl | ⟨k,rfl⟩ | h
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl k), rfl⟩
    · exact ⟨some (.inr ⟨w,hw,h⟩), rfl⟩

theorem length_eq_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length = n}.Finite := by
  let := Fintype.ofFinite α
  rw [Set.finite_coe_iff.symm]
  exact (inferInstance : Finite (List.Vector α n))

theorem length_le_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length ≤ n}.Finite :=
  ((Set.finite_le_nat n).biUnion (fun i _ => length_eq_finite α i)).subset
    (fun l h => Set.mem_iUnion₂_of_mem (i := l.length) (j := h) rfl)

theorem weight_le_finite (n : ℕ) : {w | weight w ≤ n}.Finite :=
  (length_le_finite Bool n).subset (fun w h => (length_le_weight w).trans h)

instance instFiniteHWords (n : ℕ) : Finite (HWords n) :=
  Set.finite_coe_iff.mpr ((weight_le_finite n).subset
    (show {w | weight w = n} ⊆ _ from fun _ h => Eq.le h))

open PowerSeries in
theorem card_hwords (n : ℕ) :
    (Nat.card (HWords n) : ℚ) = coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) := by
  let S (n : ℕ) := {w | weight w = n}
  rw [show Nat.card (HWords n) = (S n).ncard from Nat.card_coe_set_eq ..]
  let P := ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹)
  change _ = coeff n P
  induction n using Nat.strong_induction_on with
  | h n ih =>
  have hp : (1 - X^2 - X^3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  replace hp := congrArg (coeff n) hp
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_one] at hp
  by_cases hn : n = 0
  · subst n
    have : S 0 = {[]} := by
      ext w; cases w with
      | nil => simp [S]
      | cons a w =>
        have := weight_ge_two (by simp : a :: w ≠ [])
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact iff_of_false (by omega) (by simp)
    rw [this, Set.ncard_singleton]
    simpa using hp.symm
  rw [ite_eq_right hn] at hp
  let T (b : Bool) := List.cons b '' {w | digit b + weight w = n}
  have tfin (b) : (T b).Finite :=
    (((weight_le_finite n).subset (show {w | digit b + weight w = n} ⊆ _ by
      simp only [Set.subset_def, Set.mem_ofPred_eq]
      omega))).image _
  have card (b) : ((T b).ncard : ℚ) =
      if digit b ≤ n then coeff (n - digit b) P else 0 := by
    rw [show (T b).ncard = {w | digit b + weight w = n}.ncard from
      Set.InjOn.ncard_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    split
    · rw [show {w | digit b + weight w = n} = S (n - digit b) from
        Set.ext (by simp only [S,Set.mem_ofPred_eq]; omega)]
      exact ih _ (by have := digit_ge b; omega)
    rw [show {w | digit b + weight w = n} = ∅ from Set.ext (by intro; simp; omega)]
    simp
  have union : S n = T true ∪ T false := by
    ext w
    rcases w with (_ | ⟨(_|_),w⟩) <;> simp [T, S, Ne.symm hn]
  have disj : Disjoint (T true) (T false) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w,_,rfl⟩ ⟨w',_,h⟩
    cases h
  rw [union, Set.ncard_union_eq disj (tfin _) (tfin _), Nat.cast_add, card, card,
      digit_true, digit_false]
  linear_combination -hp

section count

variable {I : Type*} {n : ℕ}

private theorem liftWords
    (π : I → Ly) (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x)
    (ws : List Ly) (hn : weight (ws.flatMap Subtype.val) ≤ n) :
    ∃ is : List I, is.map π = ws := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    rw [List.flatMap_cons, weight_append] at hn
    obtain ⟨i, rfl⟩ := hsurj w (by omega)
    obtain ⟨is,rfl⟩ := ih (by omega)
    exact ⟨i :: is, rfl⟩

/-- There are at least as many monomials in Lyndon-indexed variables as
Hoffman words of equal weight. Only variables up to that weight are needed. -/
theorem count_lower (d : I → ℕ)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    Nonempty (HWords n ↪ Exponents d n) := by
  classical
  have decomp (w : HWords n) : ∃ is : List I,
      (is.map π).Pairwise (· ≥ ·) ∧ (is.map π).flatMap Subtype.val = w.1 := by
    obtain ⟨ws, sorted, e⟩ := exists_desc w.1
    obtain ⟨is,rfl⟩ := liftWords π hsurj ws (by rw [e, w.2])
    exact ⟨is, sorted, e⟩
  choose dec sorted flat using decomp
  have degree (is : List I) :
      Finsupp.weight d (Multiset.toFinsupp is) =
        weight ((is.map π).flatMap Subtype.val) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [show (↑(i :: is) : Multiset I) = {i} + (is : Multiset I) by rfl,
        map_add, map_add, ih, List.map_cons, List.flatMap_cons, weight_append, hw]
      simp [Finsupp.weight_single]
  refine ⟨⟨fun w => ⟨Multiset.toFinsupp (dec w), by rw [degree, flat, w.2]⟩, ?_⟩⟩
  intro u v h
  have e : (dec u : Multiset I) = ↑(dec v) :=
    Multiset.toFinsupp.injective (congrArg Subtype.val h)
  have perm := (Multiset.coe_eq_coe.mp e).map π
  have map_eq := perm.eq_of_pairwise' (sorted u) (sorted v)
  exact Subtype.ext (by rw [← flat u, ← flat v, map_eq])

end count

section hilbert

variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]

theorem monomials_independent {g : I → ℂ} (hai : AlgebraicIndependent E g) :
    LinearIndependent E (monomial g) := by
  rw [show monomial g =
      (MvPolynomial.aeval (R:=E) g).toLinearMap ∘ (MvPolynomial.basisMonomials I E)
    by funext a; simp [monomial, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]]
  exact (MvPolynomial.basisMonomials I E).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr hai)

theorem mem_hoffSpan (w : List Bool) :
    hoffman w ∈ hoffSpan E (weight w) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨w,rfl⟩,rfl⟩)

variable {d : I → ℕ} {g : I → ℂ}

theorem HoffMul.monomial_mem (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i)) (a : I →₀ ℕ) :
    monomial g a ∈ hoffSpan E (Finsupp.weight d a) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa [monomial] using hm.one
  | add x y hx hy =>
      rw [map_add, monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
      exact hm.mul hx hy
  | single i n =>
      have he : g i ^ n ∈ hoffSpan E (n * d i) := by
        induction n with
        | zero => simpa using hm.one
        | succ n ih => simpa [pow_succ, Nat.succ_mul] using hm.mul ih (hg i)
      simpa [monomial, Finsupp.weight_single] using he

private theorem same_count {J : Type*} [Finite J] (x y : J → ℂ)
    (hle : Submodule.span E (Set.range x) ≤ Submodule.span E (Set.range y))
    (hli : LinearIndependent E x) :
    LinearIndependent E y ∧ Submodule.span E (Set.range x) = Submodule.span E (Set.range y) := by
  let := Fintype.ofFinite J
  let := Module.Finite.span_of_finite E (Set.finite_range y)
  have hj := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hy : LinearIndependent E y := linearIndependent_iff_card_le_finrank_span.mpr
    (hj.trans_le (Submodule.finrank_mono hle))
  have hy' := linearIndependent_iff_card_eq_finrank_span.mp hy
  exact ⟨hy, Submodule.eq_of_le_of_finrank_le hle (hy'.symm.trans hj).le⟩

/-- Equality in a given weight by counting. The hypothesis need not give
generators of weight any higher. -/
theorem span_monomials (hm : HoffMul E) (n : ℕ)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    hoffSpan E n = Submodule.span E
      (Set.range (fun a : Exponents d n => monomial g a.1)) := by
  obtain ⟨e⟩ := count_lower d π hw hsurj
  have mem (a : Exponents d n) : monomial g a.1 ∈ hoffSpan E n := by
    simpa only [a.2] using hm.monomial_mem hg a.1
  apply le_antisymm
  · have h := same_count (E := E)
      (fun w : HWords n => monomial g (e w).1)
      (fun w => hoffman w.1)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => mem (e w))))
      ((monomials_independent hai).comp _ (Subtype.val_injective.comp e.injective))
    rw [hoffSpan, ← h.2]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun w => ⟨e w,rfl⟩))
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)

/-- Linear independence via counting with all weights at once. -/
theorem hoffman_independent (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : Function.Surjective π) :
    LinearIndependent E hoffman := by
  let e (m) := Classical.choice (count_lower (n:=m) d π hw (fun x _ => hsurj x))
  let k (w) := (e (weight w) ⟨w, rfl⟩).1
  have kw (w) : Finsupp.weight d (k w) = weight w := (e _ ⟨w,rfl⟩).2
  have ke (w) (n) (h : weight w = n) : k w = (e n ⟨w,h⟩).1 := by subst n; rfl
  have kinj : Function.Injective k := by
    intro u v h
    have huv : weight u = weight v := by rw [← kw u, ← kw v, h]
    rw [ke u _ huv, ke v _ rfl] at h
    have : (⟨u,huv⟩ : HWords _) = ⟨v,rfl⟩ :=
      (e _).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  let S (n) := {w | weight w ≤ n}
  have hs : Monotone S := fun _ _ h _ hx => le_trans hx h
  rw [← linearIndepOn_univ_iff, show Set.univ = ⋃ n, S n by
    ext; simp [S]; exact ⟨_,le_rfl⟩]
  apply linearIndepOn_iUnion_of_directed hs.directed_le
  intro n
  let : Finite (S n) := Set.finite_coe_iff.mpr (weight_le_finite n)
  have mem (w : S n) : monomial g (k w.1) ∈
      Submodule.span E (Set.range (fun v : S n => hoffman v.1)) := by
    have := hm.monomial_mem hg (k w.1)
    rw [kw] at this
    refine Submodule.span_mono (Set.range_subset_iff.mpr ?_) this
    intro v
    exact ⟨⟨v.1, v.2.trans_le w.2⟩, rfl⟩
  exact (same_count _ _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))
    ((monomials_independent hai).comp _ (kinj.comp Subtype.val_injective))).1

theorem prod_span_mem {S T : Set ℂ} {U : Submodule E ℂ}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    {x y : ℂ} (hx : x ∈ Submodule.span E S) (hy : y ∈ Submodule.span E T) :
    x*y ∈ U := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem => exact h _ ‹_› _ ‹_›
  | zero_left | zero_right => simp
  | add_left => rw [add_mul]; exact U.add_mem ‹_› ‹_›
  | add_right => rw [mul_add]; exact U.add_mem ‹_› ‹_›
  | smul_left => rw [smul_mul_assoc]; exact U.smul_mem _ ‹_›
  | smul_right => rw [mul_smul_comm]; exact U.smul_mem _ ‹_›

theorem hoffman_mem_alg (w : List Bool) : hoffman w ∈ mzvAlgebra E :=
  Algebra.subset_adjoin (show hoffman w ∈
    {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z} from
    ⟨digits w, admissible_digits _, rfl⟩)

theorem mzv_mem_space (s : List ℕ) (hs : Admissible s) :
    (mzv s : ℂ) ∈ mzvSpace E s.sum :=
  Submodule.subset_span (by exact ⟨s,hs,rfl,rfl⟩)

theorem HoffSpans.algebra (hs : HoffSpans E) :
    (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) := by
  let B := Submodule.span E (Set.range hoffman)
  have sub (n : ℕ) : hoffSpan E n ≤ B :=
    Submodule.span_mono (Set.range_subset_iff.mpr (fun _ => Set.mem_range_self _))
  apply le_antisymm
  · intro z hz
    change z ∈ Algebra.adjoin E _ at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨s,had,rfl⟩ := hz
      exact sub s.sum ((hs.space _).le (mzv_mem_space _ had))
    | algebraMap c =>
      simpa [Algebra.smul_def] using B.smul_mem c (sub 0 hs.one)
    | add _ _ _ _ h k => exact B.add_mem h k
    | mul _ _ _ _ h k =>
      apply prod_span_mem _ h k
      rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
      exact sub _ (hs.mul (mem_hoffSpan w) (mem_hoffSpan v))
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro w
    exact hoffman_mem_alg w

theorem HoffSpans.basis (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    HoffmanBasisOver E := by
  have li := hoffman_independent hs.toHoffMul hs.gen hai generatorLy weight_generatorLy
    generatorLy_bijective.surjective
  refine ⟨li, hs.algebra, fun n => ?_⟩
  rw [hs.space]
  constructor
  · unfold hoffSpan
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w,h⟩, rfl⟩
      exact ⟨w,h,rfl⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨⟨w,h⟩,rfl⟩
  · let := Fintype.ofFinite (HWords n)
    have lin : LinearIndependent E (fun w : HWords n => hoffman w.1) :=
      li.comp _ Subtype.val_injective
    have dim : Module.finrank E (hoffSpan E n) = Fintype.card (HWords n) :=
      (linearIndependent_iff_card_eq_finrank_span.mp lin).symm
    rw [dim, ← Nat.card_eq_fintype_card]
    exact card_hwords n

end hilbert

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Spanning
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.OrderGE.zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_mul _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_pow _root_.OAI.NumberTheory.Transcendence.Curves.Series.antipode_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_subst _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_equivFun _root_.OAI.NumberTheory.Transcendence.Curves.Series.basis_repr _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_principal_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffEquivₗ_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.coeffₗ_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.constr_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_apply_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.exp_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.inverse_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.mem_principal _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_succ_iff _root_.OAI.NumberTheory.Transcendence.Curves.Series.orderGE_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_of_aug_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.pos_one _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_W _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_X _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.subst_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.tail_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_inverse _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.High.zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.aug_Δ _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.ia_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_delta _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.scale_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Δ_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spanning by Hoffman words

We finish the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.
The induction counts odd entries in an arbitrary positive index.
The excess condition and gap condition in our combinatorial
reduction ensure a strict improvement for all terms not yet
Hoffman (after an integral shuffle regularization and duality).

We also set up some convenient combinatorics for later use.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

/-- Sign changes cost nothing over the integers. -/
theorem sign_mem {R : Type*} [CommRing R] [Algebra R ℂ]
    {S : Submodule R ℂ} {z : ℂ} (n : ℕ) :
    (-1)^n * z ∈ S ↔ z ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih

/-! ## Words with gaps -/

namespace Gap
variable {α : Type*} {a b : α} {u v : List α}

theorem map_iff {β : Type*} {c : β} {f : α → β} (hf : ∀ x, f x = c ↔ x = a) :
    Gap c (v.map f) ↔ Gap a v := by
  simp [Gap,List.isChain_map,hf]

end Gap

variable {w v : List Bool}

theorem spaced_block (k : ℕ) (w : List Bool) :
    Spaced (List.replicate k false ++ true :: w) ↔ k ≠ 0 ∧ Spaced w := by
  have gap (k : ℕ) : Gap true (List.replicate k false ++ true :: w) ↔ Spaced w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,Gap.cons_iff,ih]; simp
  rw [Spaced,Gap.cons_iff,gap]
  cases k <;> simp [List.replicate_succ]

theorem spaced_code (s : List ℕ) :
    Spaced (code s) ↔ ∀ k ∈ s, 2 ≤ k := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append,code_singleton,List.append_assoc,List.singleton_append,spaced_block,ih]
    rw [show k - 1 ≠ 0 ↔ 2 ≤ k by omega]
    simp [and_comm, or_imp, forall_and]

theorem EndGap.dual_spaced (h : EndGap w) : Spaced (dual w) := by
  change Gap false _ at h
  replace h := (Gap.map_iff (f := Bool.not) (c := true) (by simp)).mpr
    (Gap.reverse_iff.mpr h)
  simpa [Spaced,dual] using h

theorem dual_end (h : w.head? ≠ some true) : (dual w).getLast? ≠ some false := by
  simpa [dual,Option.map_eq_some_iff]

theorem count_target {α : Type*} [DecidableEq α] (w : List α)
    {a : α} {f : α → Bool} {b : Bool} (hf : ∀ x, f x = b ↔ x = a) :
    (w.map f).count b = w.count a := by
  induction w <;> simp [List.count_cons, *]

@[simp] theorem dual_depth (w : List Bool) : (dual w).count true = w.count false := by
  rw [dual,count_target _ (a := false) (by simp),List.count_reverse]

private theorem run (b : Bool) (w : List Bool) :
    ∃ k v, w = List.replicate k b ++ v ∧ v.head? ≠ some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      obtain ⟨k,v,rfl,hv⟩ := ih
      exact ⟨k+1,v,rfl,hv⟩
    · exact ⟨0,_,rfl,by simpa⟩

theorem exists_code (h : w.getLast? ≠ some false) :
    ∃ s, (∀ k ∈ s, 0 < k) ∧ code s = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    obtain ⟨k,v,rfl,hv⟩ := run false w
    cases v with
    | nil =>
      cases k with
      | zero => exact ⟨[],by simp,rfl⟩
      | succ k => simp [List.replicate_succ'] at h
    | cons b v =>
      simp at hv
      subst b
      have lt : v.length < (List.replicate k false ++ true :: v).length := by simp; omega
      obtain ⟨s,hs,rfl⟩ := ih v lt (fun e => h (by simp [List.getLast?_cons,e]))
      exact ⟨s ++ [k+1],by simpa [or_imp,forall_and],by simp [code_append,code_singleton]⟩

/-! ## Integral regularization -/

theorem EndGap.insert_true {p : List Bool} (h : EndGap (p ++ v)) :
    EndGap (p ++ true :: v) := by
  rw [EndGap,List.append_assoc,Gap.append_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1, by simp⟩

private theorem endGap_shuffle {v w p : List Bool} {k : ℕ}
    (hw : w ∈ shuffles (List.replicate k true) v) (h : EndGap (p ++ v)) :
    EndGap (p ++ w) := by
  induction k generalizing v w p with
  | zero => simp at hw; rwa [hw]
  | succ k ih =>
    rw [List.replicate_succ] at hw
    induction v generalizing w p with
    | nil =>
      simp at hw; subst w
      exact (ih (by simp) h).insert_true
    | cons a v ih' =>
      rw [shuffles_cons_cons] at hw
      rcases List.mem_append.mp hw with h'|h'
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        exact (ih hz h).insert_true
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        simpa using ih' (p := p ++ [a]) hz (by simpa)

theorem endGap_prepend (k : ℕ) : EndGap (List.replicate k true ++ w) ↔ EndGap w := by
  induction k <;> simp [List.replicate_succ, *]

/-- Regularize leading Y's without introducing denominators; retain
any end-gap constraint. -/
theorem regularize (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ v : List Bool, v.head? ≠ some true →
      v.length = w.length → v.count false = w.count false →
      (EndGap w → EndGap v) → A v ∈ S) :
    A w ∈ S := by
  let r := fun k => List.replicate k true
  let P (v : List Bool) :=
    v.length = w.length ∧ v.count false = w.count false ∧ (EndGap w → EndGap v)
  suffices ∀ (k : ℕ) (v : List Bool), v.head? ≠ some true → P (r k ++ v) → A (r k ++ v) ∈ S by
    obtain ⟨k,v,e,hv⟩ := run true w
    rw [e]; exact this k v hv (by rw [← e]; exact ⟨rfl,rfl,id⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv hp
    by_cases hk : k = 0
    · subst k; exact hs v hv hp.1 hp.2.1 hp.2.2
    cases v with
    | nil => simp [r, ha.replicate true hk]
    | cons a v =>
      have aux (i : ℕ) (hi : i ≤ k) :
          shuffleSum (fun t => A (r i ++ t)) (r (k-i)) (a :: v) ∈ S := by
        induction i with
        | zero =>
          simp [r,ha.shuffle,ha.replicate true hk]
        | succ i hi' =>
          have hh := hi' (by omega)
          have hside : shuffleSum (fun t => A (r i ++ a :: t)) (r (k-i)) v ∈ S := by
            apply shuffleSum_mem
            intro t ht
            refine ih i hi (a :: t) hv ?_
            have hl := length_of_mem_shuffles ht
            have hc := (perm_of_mem_shuffles ht).count_eq false
            simp [P,r,List.count_cons,List.count_replicate,endGap_prepend] at hl hc hp ⊢
            exact ⟨by omega, by omega, fun h => endGap_shuffle (p := [a]) ht (hp.2.2 h)⟩
          have er : r (k-i) = true :: r (k-(i+1)) := by
            rw [show k-i=k-(i+1)+1 by omega]; rfl
          rw [er,shuffleSum_cons_cons] at hh
          rw [er] at hside
          rw [show r (i+1) = r i ++ [true] from List.replicate_succ']
          simp only [List.append_assoc,List.singleton_append]
          exact (S.add_mem_iff_left hside).mp hh
      simpa [r] using aux k le_rfl

theorem mem_of_codes (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ s : List ℕ, (∀ k ∈ s, 0 < k) →
      s.sum = w.length → s.length = w.count false →
      (EndGap w → ∀ k ∈ s, 2 ≤ k) → A (code s) ∈ S) :
    A w ∈ S := by
  refine regularize ha S w fun v hv hl hc hg => ?_
  obtain ⟨s,pos,e⟩ := exists_code (dual_end hv)
  rw [ha.duality,sign_mem,← e]
  apply hs s pos
  · rw [← code_length pos,e,dual_length,hl]
  · rw [← code_count_true,e,dual_depth,hc]
  · intro hw; rw [← spaced_code,e]; exact (hg hw).dual_spaced

/-! ## Hoffman words -/

@[simp] theorem symbol_length (w : List Bool) : (symbol w).length = weight w :=
  code_length (admissible_digits w).1

theorem symbol_append (w v : List Bool) : symbol (w ++ v) = symbol v ++ symbol w := by
  simp [symbol,code_append]

theorem symbol_spaced (w : List Bool) : Spaced (symbol w) := by
  rw [symbol,spaced_code]
  intro k hk
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
  exact digit_ge b

theorem IsKZ.symbol_value (ha : IsKZ A) (w : List Bool) :
    A (symbol w) = (-1)^w.length * hoffman w := by
  simpa [symbol,hoffman] using ha.mzv (admissible_digits w)

open Confluence

private theorem excess_test {s : List ℕ} (hs : ∀ k ∈ s, 2 ≤ k) :
    2 * s.length + odds s ≤ s.sum ∧
    (s.sum = 2 * s.length + odds s → ∃ w, digits w = s) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => ⟨[],rfl⟩⟩
  | cons k s ih =>
    simp at hs
    obtain ⟨hb,he⟩ := ih hs.2
    rw [List.length_cons,List.sum_cons,odds_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨w,rfl⟩ := he (by omega)
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl
    · exact ⟨true :: w,rfl⟩
    · exact ⟨false :: w,rfl⟩

private theorem good_gap {w : W} {i n k : ℕ} (h : Good i n k w) :
    EndGap (w.map merge) := by
  rw [EndGap,Gap.append_iff,Gap.map_iff merge_false]
  exact ⟨h.gap,Gap.singleton,fun e => (endOK_merge.mpr h.legal.ok e).elim⟩

/-- Hoffman spanning modulo twice the lattice. -/
theorem span_mod_two (ha : IsKZ A) (n : ℕ) (S : Submodule ℤ ℂ)
    (he : evenSpace A n ≤ S)
    (hsym : ∀ w, weight w = n → A (symbol w) ∈ S) :
    coeffSpace ℤ A n ≤ S := by
  suffices ∀ s : List ℕ, (∀ k ∈ s, 0 < k) → s.sum = n → A (code s) ∈ S by
    rw [coeffSpace,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    exact mem_of_codes ha S w fun s hs hn _ _ => this s hs (hn.trans hw)
  intro s
  induction s using (measure odds).wf.induction with
  | h s ih =>
    rintro hs rfl
    refine code_reduction ha hs S he fun w hw =>
      mem_of_codes ha S _ fun t ht htn htl hg => ?_
    rw [List.length_map,hw.len] at htn
    rw [count_target w merge_false] at htl
    by_cases lt : odds t < odds s
    · exact ih t lt ht htn
    have hx := hw.excess
    obtain ⟨hb,heq⟩ := excess_test (hg (good_gap hw))
    obtain ⟨v,rfl⟩ := heq (by omega)
    exact hsym v htn

variable (E : Type*) [Field E] [Algebra E ℂ]

theorem IsKZ.hoffman_mem (ha : IsKZ A) (w : List Bool) :
    hoffman w ∈ coeffSpace E A (weight w) := by
  rw [← sign_mem w.length, ← ha.symbol_value]
  exact coeff_mem (symbol_length _)

open scoped Pointwise in
theorem IsKZ.spanning (ha : IsKZ A) (n : ℕ) :
    coeffSpace E A n = hoffSpan E n := by
  apply le_antisymm
  · have fg : (coeffSpace ℤ A n).FG := Submodule.fg_span ((length_eq_finite Bool n).image _)
    let S := (hoffSpan E n).restrictScalars ℤ
    have h : coeffSpace ℤ A n ≤ S ⊔ evenSpace A n := by
      refine span_mod_two ha n _ le_sup_right (fun w hw => ?_)
      apply Submodule.mem_sup_left
      change A (symbol w) ∈ hoffSpan E n
      rw [ha.symbol_value,sign_mem,←hw]
      exact mem_hoffSpan _
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h
    have hr0 : (r:E) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      intro e
      apply_fun algebraMap E ℂ at e
      simp at e
      omega
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    apply ((hoffSpan E n).smul_mem_iff hr0).mp
    rw [Int.cast_smul_eq_zsmul]
    exact hr' ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_,coeff_mem hw,rfl⟩)
  · rw [hoffSpan,Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact ha.hoffman_mem E w

theorem IsKZ.space (ha : IsKZ A) (n : ℕ) :
    mzvSpace E n = hoffSpan E n := by
  apply le_antisymm
  · rw [mzvSpace, ← ha.spanning E, Submodule.span_le]
    rintro _ ⟨s,hs,rfl,rfl⟩
    exact (sign_mem s.length).mp (by
      rw [← ha.mzv hs]
      exact coeff_mem (code_length hs.1))
  · rw [hoffSpan, Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact mzv_mem_space _ (admissible_digits w)

/-! ## The generators -/

theorem degLy_ge (l : Ly) : 2 ≤ degLy l := weight_ge_two l.2.1

theorem modified_single {l : Ly} (h : ¬Several l) : modified l = code [degLy l] := ite_eq_right h

theorem modified_several {l : Ly} (h : Several l) : modified l = symbol l.1 := ite_eq_left h

theorem modified_length (l : Ly) : (modified l).length = degLy l := by
  have := degLy_ge l
  unfold modified
  split
  · exact symbol_length _
  · simp [code_singleton]; omega

theorem modified_two : modified twoLetter = [false,true] := by
  rw [modified_single not_several_two]; rfl

@[simp] theorem degLy_oneThree (k : ℕ) : degLy (oneThree k) = 2*k+3 := singleThree_weight k

theorem IsKZ.zeta_single (ha : IsKZ A) {k : ℕ} (hk : 2 ≤ k) :
    A (code [k]) = -riemannZeta k := by
  rw [ha.mzv (admissible_singleton.mpr hk), mzv_singleton hk]; simp

theorem IsKZ.digit_two (ha : IsKZ A) :
    A [false,true] = -((Real.pi : ℂ)^2 / 6) := by
  change A (code [2]) = _
  rw [ha.zeta_single le_rfl,Nat.cast_ofNat,riemannZeta_two]

theorem IsKZ.generator_eq (ha : IsKZ A) (i : Option (ℕ ⊕ Multi)) :
    ∃ c : ℤ, c ≠ 0 ∧ generators i = c • A (modified (generatorLy i)) := by
  match i with
  | none =>
    refine ⟨-6,by decide,?_⟩
    rw [generators,generatorLy,modified_two,ha.digit_two,zsmul_eq_mul]
    push_cast <;> ring
  | some (.inl k) =>
    refine ⟨-1,by decide,?_⟩
    rw [generators,genS,generatorLy,modified_single (not_several_oneThree k),
      ha.zeta_single (degLy_ge _),degLy_oneThree]
    push_cast
    simp
  | some (.inr w) =>
    have hs : Several w.ly := w.2.2
    refine ⟨(-1)^w.1.length, by simp, ?_⟩
    rw [generators,genS,generatorLy,modified_several hs,ha.symbol_value,
      zsmul_eq_mul,Multi.ly]
    push_cast
    rw [← mul_assoc,← mul_pow]; simp

theorem IsKZ.hoffSpans (ha : IsKZ A) : HoffSpans E where
  one := by rw [← ha.spanning E]; exact ha.one_mem
  mul := by
    intros
    rw [← ha.spanning E] at *
    exact ha.mul_mem ‹_› ‹_›
  space := ha.space E
  gen i := by
    obtain ⟨_,_,he⟩ := ha.generator_eq i
    rw [he, ← ha.spanning E]
    exact Submodule.smul_of_tower_mem _ _
      (coeff_mem ((modified_length _).trans (weight_generatorLy _)))

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.instFiniteHWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_one _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_symm_letter _root_.OAI.NumberTheory.Transcendence.Curves.GM.wordEquiv_zero _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_c _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.Z_one _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor.map_bracket _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence.merged_word
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filtered series estimates and the commutator calculus

We work with Δ(s) = h(s) − 1, also after change of coefficients
(particularly, reduction mod 2). At the end of this file we have the
filtration IA on the kernel of the character and its additive symbol
maps. We also prepare a technically stronger commutator estimate:
the action on generators may be particularly good for a filtration
where we discard some words. Then in this filtration we can not
only bound Δ of a commutator but compare it to the naive algebra
bracket. This will be useful in characteristic 2 after killing YY.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

variable {R : Type*} [CommRing R]

section filtration

variable {P : Probe} {f g : NC R}

namespace High

theorem mono (hf : High P n f) (hm : m ≤ n) : High P m f :=
  fun _ hw hl => hf _ hw (hl.trans_le hm)

theorem add (hf : High P n f) (hg : High P n g) : High P n (f+g) :=
  fun _ hw hl => by rw [Series.add_apply,hf _ hw hl,hg _ hw hl,add_zero]

theorem sub (hf : High P n f) (hg : High P n g) : High P n (f-g) :=
  fun _ hw hl => by rw [Series.sub_apply,hf _ hw hl,hg _ hw hl,sub_zero]

theorem mul (hf : High P m f) (hg : High P n g) : High P (m+n) (f*g) := by
  intro w hw hl
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨u,v⟩ huv => ?_
  obtain rfl := mem_splits.mp huv
  rw [P.rank_add] at hl
  obtain ⟨hu,hv⟩ := P.factor hw
  by_cases h : P.rank (u,v).1 < m
  · rw [hf _ hu h, zero_mul]
  rw [hg _ hv (by omega),mul_zero]

theorem left (hf : High P n f) (g) : High P n (g*f) :=
  (bot.mul hf).mono (by omega)

theorem right (hf : High P n f) (g) : High P n (f*g) := hf.mul bot

theorem cancel {g : NC R} (hg : aug g = 1) (h : High P n (g*f)) :
    High P n f := by
  simpa [← mul_assoc,Ring.inverse_mul_cancel _ (isUnit_of_aug_one hg)] using
    h.left (Ring.inverse g)

end High

theorem high_iff : High allWords n f ↔ f.OrderGE n :=
  ⟨fun h _ => h _ trivial, fun h _ _ => h _⟩

theorem sees_all : SeesLength allWords := rfl

theorem SeesLength.high (hp : SeesLength P) (h : f.OrderGE n) :
    High P n f := by intro w _; rw [hp]; exact h w

theorem aug_id : Aug (AlgHom.id R (NC R)) := fun _ => aug_X _

theorem Aug.eq {F : Change R} (h : Aug F) :
    F = Series.subst (fun i => F (X i)) h :=
  alg_ext_aug (fun i => (Series.subst_X (fun j => F (X j)) h i).symm) h

private theorem Aug.coeff {F : Change R} (h : Aug F) (f : NC R) (w : List Bool) :
    F f w = ∑ v : Word Bool w.length, f v • F (W v) w := by
  erw [h.eq, subst_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact congrArg (fun s : NC R => s w) (Series.subst_W (fun i => F (X i)) h v.val).symm

/-- Difference estimate for changes, by testing words. -/
theorem difference {F G : Change R} (hF : Aug F) (hG : Aug G) (b : ℕ)
    (hg : ∀ i, High P b (G (X i)))
    (h : ∀ i, High P (d+b) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n*b) (F f - G f) := by
  have ord (i) : High P b (F (X i)) := by
    simpa using ((h i).mono (by omega : b ≤ _)).add (hg i)
  have ordW (v : List Bool) : High P (v.length*b) (G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,W_cons,map_mul]
      exact (hg i).mul ih
  have step (v : List Bool) :
      High P (d+v.length*b) (F (W v) - G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,W_cons,map_mul,map_mul,show _ - _ =
        F (X i)*(F (W v)-G (W v)) + (F (X i)-G (X i))*G (W v) from ?_]
      · exact (((ord i).mul ih).mono (by omega)).add (((h i).mul (ordW v)).mono (by omega))
      noncomm_ring
  intro w hw hl
  rw [Series.sub_apply,hF.coeff,hG.coeff,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← smul_sub, ← Series.sub_apply]
  by_cases hv : v.val.length < n
  · rw [hf _ hv,zero_smul]
  rw [step _ _ hw (hl.trans_le (by gcongr; omega)),smul_zero]

theorem difference_length (hp : SeesLength P) {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P (d+1) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n) (F f - G f) := by
  simpa using difference hF hG 1 (fun i => hp.high (orderGE_one.mpr (hG i))) h hf

theorem difference_const {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P d (F (X i) - G (X i))) (f) :
    High P d (F f - G f) :=
  difference hF hG 0 (fun _ => High.bot) h (orderGE_zero f)

/-- Read off one more order. -/
theorem next (hf : f.OrderGE n) (h : ∀ w : List Bool, w.length = n → f w = 0) :
    f.OrderGE (n+1) := by
  intro w hw
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with hl|hl
  · exact hf w hl
  exact h w hl

theorem agree (h : (f-g).OrderGE n) {w : List Bool} (hw : w.length < n) :
    f w = g w := by simpa [sub_eq_zero] using h w hw

theorem extend_order (h : (f-g).OrderGE n) (hg : g.OrderGE n) :
    f.OrderGE n := by simpa using h.add hg

theorem extend_order' (h : (f-g).OrderGE n) (hf : f.OrderGE n) :
    g.OrderGE n := by simpa using hf.sub h

end filtration

section change

variable (ρ : ℤ_[2] →+* R)

theorem order_one (s) : (a.Δ ρ s).OrderGE 1 := orderGE_one.mpr (a.aug_Δ ..)

theorem map_h (s) : Series.map ρ (a.h s) = 1 + a.Δ ρ s := by simp [Δ]

theorem Δ_apply (s w) : a.Δ ρ s w = ρ (a.delta s w) := by
  rw [← map_delta, map_apply]

theorem augAct (s) : Aug (a.act ρ s) := by intro i; simp [act,a.aug_φ]

theorem map_φ (s f) : Series.map ρ (a.φ s f) = a.act ρ s (Series.map ρ f) := by
  have h : Aug (a.φ s) := by intro i; rw [a.aug_φ,aug_X]
  erw [h.eq,map_subst]; rfl

theorem cocycle (s t) :
    1 + a.Δ ρ (s*t) = (1 + a.Δ ρ s) * a.act ρ s (1 + a.Δ ρ t) := by
  simp only [← map_h,a.h_mul,map_mul,map_φ]

theorem extend_right (s t) :
    a.Δ ρ (s*t) - a.Δ ρ s = (1 + a.Δ ρ s) * a.act ρ s (a.Δ ρ t) := by
  have h := a.cocycle ρ s t
  rw [map_add,map_one,mul_add,mul_one,add_assoc,add_right_inj] at h
  rw [h]; abel

theorem act_c (i) : (1 + X i) * a.act ρ a.c (1 + X i) = 1 := by
  have h := congrArg (Series.map ρ) (a.φ_c i)
  rw [map_mul,map_φ,map_add,map_one,map_X] at h
  exact h

theorem inertia_one (h : a.χ s = 1) :
    a.Inertia ρ s (fun i => 1 + X i) := by
  obtain ⟨hx,hy⟩ := a.φ_ker h
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

theorem inertia_g : a.Inertia ρ a.g (fun i => (1 + X i)^5) := by
  obtain ⟨hx,hy⟩ := a.φ_g
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_pow,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

variable {a ρ} {P : Probe}

theorem conjugate {u p q v : NC R} (hu : aug u = 1)
    (eq : u * (1+v) = p * u)
    (hp : High P n (p-(1+q)))
    (hc : High P n (q*(u-1)-(u-1)*q)) :
    High P n (v-q) := by
  refine High.cancel hu ?_
  rw [show u*(v-q) = u*(1+v)-u-u*q from by noncomm_ring,eq,
    show p*u-u-u*q = (p-(1+q))*u + (q*(u-1)-(u-1)*q) from by noncomm_ring]
  exact (hp.right _).add hc

theorem Inertia.approx {p q : Bool → NC R} (h : a.Inertia ρ s p)
    (hp : ∀ i, High P n (p i - (1 + q i)))
    (hc : High P n (q true * a.Δ ρ s - a.Δ ρ s * q true)) (i) :
    High P n (a.act ρ s (X i) - q i) := by
  cases i with
  | false => simpa [← h.1] using hp false
  | true =>
    have eq := h.2
    rw [map_add,map_one] at eq
    exact conjugate (by simp) eq (hp true) (by simpa)

theorem commY_high (hs : (a.Δ ρ s).OrderGE d) :
    High allWords (d+1) (X true * a.Δ ρ s - a.Δ ρ s * X true) := by
  rw [high_iff]
  refine OrderGE.sub ?_ (hs.mul (orderGE_X _))
  rw [Nat.add_comm]
  exact (orderGE_X _).mul hs

theorem near (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) :
    a.Near ρ s allWords d :=
  (a.inertia_one ρ h).approx (q := X) (by simp) (commY_high hs)

theorem Near.err (h : a.Near ρ s P d) (hp : SeesLength P) (ht : (a.Δ ρ t).OrderGE e) :
    High P (d+e) (a.Δ ρ (s*t) - a.Δ ρ s - a.Δ ρ t - a.Δ ρ s * a.Δ ρ t) := by
  have high : High P (d+e) (a.act ρ s (a.Δ ρ t) - a.Δ ρ t) :=
    difference_length hp (a.augAct ρ s) aug_id h ht
  rw [extend_right,sub_sub,← one_add_mul,← mul_sub]
  exact high.left _

theorem translate (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (ht : (a.Δ ρ t).OrderGE e) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+e) := by
  rw [sub_right_comm]
  exact extend_order (high_iff.mp ((near h hs).err sees_all ht)) (hs.mul ht)

theorem translate_top (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+1) :=
  translate h hs (a.order_one ρ t)

theorem translate_order (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t).OrderGE d :=
  extend_order ((translate_top h hs t).mono (by omega)) hs

theorem χ_div (h : a.χ s = a.χ t) : a.χ (s/t) = 1 := by
  rw [div_eq_mul_inv,map_mul,h,←map_mul,mul_inv_cancel,map_one]

theorem reflect (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ s - a.Δ ρ t).OrderGE d) :
    (a.Δ ρ (s/t)).OrderGE d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := translate_top (χ_div h) (ih (hd.mono (by omega))) t
    rw [div_mul_cancel] at hl
    exact extend_order' hl hd

theorem reflect_top (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ (s/t)).OrderGE d) :
    (a.Δ ρ s - a.Δ ρ t - a.Δ ρ (s/t)).OrderGE (d+1) := by
  simpa using translate_top (χ_div h) hd t

theorem χ_swap (a : Actor A Γ) (s t) : a.χ (s*t) = a.χ (t*s) := by
  simp [mul_comm]

end change

section commutator

@[simp] theorem χ_comm (s t) : a.χ (comm s t) = 1 := χ_div (a.χ_swap s t)

variable {a} {ρ : ℤ_[2] →+* R}

theorem swap_est {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e) {k : ℕ}
    (ns : a.Near ρ s P (d+k)) (nt : a.Near ρ t P (e+k)) :
    High P (d+e+k)
      (a.Δ ρ (s*t) - a.Δ ρ (t*s) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := ns.err hp ht
  have h' := nt.err hp hs
  rw [show d+k+e=d+e+k by omega] at h
  rw [show e+k+d=d+e+k by omega] at h'
  convert h.sub h' using 1 <;> first | (with_reducible_and_instances rfl) | (abel)

theorem comm_order
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (ns : a.Near ρ s allWords d) (nt : a.Near ρ t allWords e) :
    (a.Δ ρ (comm s t)).OrderGE (d+e) := by
  apply reflect (a.χ_swap ..)
  apply extend_order (high_iff.mp (swap_est sees_all hs ht (k:=0) ns nt))
  exact (hs.mul ht).sub ((ht.mul hs).mono (by omega))

theorem comm_approx {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (hc : (a.Δ ρ (comm s t)).OrderGE (d+e))
    (ns : a.Near ρ s P (d+1)) (nt : a.Near ρ t P (e+1)) :
    High P (d+e+1) (a.Δ ρ (comm s t) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := hp.high (reflect_top (a.χ_swap s t) hc)
  simpa [comm] using (swap_est hp hs ht ns nt).sub h

end commutator

theorem continuous_delta (w : List Bool) : Continuous (fun s => a.delta s w) := by
  simp only [delta,Δ,map_id,Series.sub_apply]
  exact (a.continuous_h w).sub continuous_const

theorem compact_ia (d) : IsCompact {s | a.IA d s} := by
  let := a.compact
  rw [show {s | a.IA d s} =
    {s | a.χ s = 1} ∩ ⋂ (w : List Bool) (_ : w.length < d), {s | a.delta s w = 0} from ?_]
  · exact ((isClosed_eq a.continuous_χ continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (a.continuous_delta w) continuous_const)).isCompact
  · ext
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.ker,h.ord⟩, fun h => ⟨h.1,h.2⟩⟩

namespace IA
variable {a}

theorem map (hs : a.IA d s) (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ s).OrderGE d := by
  rw [← map_delta]; exact hs.ord.map ρ

theorem mul (hs : a.IA d s) (ht : a.IA d t) : a.IA d (s*t) :=
  ⟨by simp [hs.ker,ht.ker], extend_order (translate_order hs.ker hs.ord t) ht.ord⟩

theorem pow (hs : a.IA d s) (k : ℕ) : a.IA d (s^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hs

theorem mul_apply (hs : a.IA d s) (t) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s*t) w = a.delta t w + a.delta s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply]
  exact agree (translate_top hs.ker hs.ord t) (by omega)

theorem pow_apply (hs : a.IA d s) (k : ℕ) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s^k) w = k * a.delta s w := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [pow_succ', hs.mul_apply _ hw, ih,Nat.cast_succ,add_mul,one_mul]

theorem comm_normal (hs : a.IA d s) (t) : a.IA d (comm s t) := by
  have h : (a.delta (t*s) - a.delta t).OrderGE d := by
    rw [extend_right]
    exact (hs.ord.alg _ (a.augAct _ t)).mul_left _
  exact ⟨a.χ_comm .., reflect (a.χ_swap ..) (by
    simpa using (translate_order hs.ker hs.ord t).sub h)⟩

theorem comm_add (hs : a.IA d s) (ht : a.IA e t) : a.IA (d+e) (comm s t) :=
  ⟨a.χ_comm .., comm_order hs.ord ht.ord (near hs.ker hs.ord) (near ht.ker ht.ord)⟩

end IA

section scale

theorem augScale (r : R) : Aug (scale r) := by intro; simp

theorem scale_W (r : R) (w : List Bool) :
    scale r (W w) = r ^ w.length • W w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [W_cons,map_mul,scale_X,ih,smul_mul_assoc,mul_smul_comm,List.length_cons,
      pow_succ',mul_smul]

theorem scale_apply (r : R) (f) (w : List Bool) :
    scale r f w = r ^ w.length * f w := by
  rw [(augScale r).coeff,Finset.sum_eq_single_of_mem (⟨w,le_refl _⟩ : Word _ w.length) (by simp)]
  · simp [scale_W,mul_comm]
  · intro v _ hv
    have : v.val ≠ w := fun h => hv (BWord.ext h)
    simp [scale_W,this]

theorem leading_scale {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f : NC R} (hf : f.OrderGE d) :
    (F f - scale r f).OrderGE (d+1) := by
  rw [← high_iff,Nat.add_comm]
  exact difference_length sees_all hF (augScale r) (fun i => by rw [scale_X,high_iff]; exact hx i) hf

theorem leading_apply {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f g : NC R} (hf : f.OrderGE d) (hg : aug g = 1)
    {w : List Bool} (hw : w.length ≤ d) :
    (g * F f) w = r ^ w.length * f w := by
  have high := ((orderGE_one.mpr (by simp [hg] : aug (g-1) = 0)).mul (hf.alg F hF))
  rw [sub_mul,one_mul] at high
  rw [agree high (by omega), agree (leading_scale hF r hx hf) (by omega),scale_apply]

theorem one_plus_power {f : NC R} (hf : f.OrderGE 1) (k : ℕ) :
    ((1 + f)^k - (1 + (k:R) • f)).OrderGE 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    convert! (ih.mul_right (1+f)).add ((hf.smul (k:R)).mul hf) using 1
    all_goals try with_reducible_and_instances rfl
    noncomm_ring

theorem act_g_leading (ρ : ℤ_[2] →+* R) (i) :
    (a.act ρ a.g (X i) - (5:R) • X i).OrderGE 2 := by
  rw [← high_iff]
  refine (a.inertia_g ρ).approx (q := fun i => (5:R) • X i) (fun j => ?_) ?_ i
  · rw [high_iff]; simpa using one_plus_power (R:=R) (orderGE_X j) 5
  · rw [smul_mul_assoc,mul_smul_comm,← smul_sub,high_iff]
    exact (high_iff.mp (commY_high (a.order_one ρ a.g))).smul _

/-- Weight separation step: a twisted commutator raises the IA level. -/
theorem IA.raise {a : Actor A Γ} (hs : a.IA d s) :
    a.IA (d+1) ((a.g*s) / (s^(5^d) * a.g)) := by
  let t := s^(5^d)
  have ht : a.IA d t := hs.pow _
  have h : a.χ (a.g*s) = a.χ (t*a.g) := by simp [hs.ker,ht.ker]
  refine ⟨χ_div h, reflect h ?_⟩
  intro w hw
  rw [Series.sub_apply,ht.mul_apply _ (by omega), ← sub_sub, ← Series.sub_apply,
    extend_right, leading_apply (a.augAct _ _) 5 (a.act_g_leading _) hs.ord (by simp) (by omega),
    hs.pow_apply (5^d) (by omega)]
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with h|h
  · simp [hs.ord w h]
  · simp [h]

end scale

end Actor

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Orbit
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Functions on the period orbit

The IA filtration gives translations in successive weights.
Orbit points satisfy all rational relations of the initial values.
Using this in weight ≤ 2 gives important seed information on the
cocycle. In depth one we obtain a more precise transformation law
for the displacements; we only need to know the law along certain
elements, for which we can explicitly calculate the transformed loop
generators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


theorem period_ne : period ≠ 0 := by simp [period,Real.pi_ne_zero]

theorem transfer_point (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ)
    (h : MvPolynomial.aeval (tuple A period) p = 0) :
    MvPolynomial.aeval (tuple (a.Z s) (a.ι (a.χ s) * period)) p = 0 := by
  rw [Z,← map_h]; exact a.transfer s p h

theorem transfer_zero {w : List Bool} (h : A w = 0) (s : Γ) : a.Z s w = 0 := by
  simpa [tuple] using a.transfer_point s (MvPolynomial.X (some w)) (by simpa [tuple])

@[simp] theorem Z_mul_c (s : Γ) : a.Z (s*a.c) = a.Z s := by
  rw [Z,cocycle]; simp [Z]

include a in
theorem aug_assoc : aug A = 1 := a.kz.nil

@[simp] theorem aug_Z (s) : aug (a.Z s) = 1 := by simp [Z,a.aug_assoc,a.aug_ψ]

theorem Z_diff (s t) :
    a.Z s - a.Z t = A * a.ψ (a.Δ a.ι s - a.Δ a.ι t) := by
  rw [Z,Z,←mul_sub,←map_sub]; simp

theorem Z_base (s) :
    a.Z s - A = A * a.ψ (a.Δ a.ι s) := by simpa using a.Z_diff s 1

theorem Z_extend (s t) :
    a.Z (s*t) - a.Z s = a.Z s * a.ψ (a.act a.ι s (a.Δ a.ι t)) := by
  rw [Z_diff,extend_right,map_mul,← mul_assoc,Z]

theorem augPsi : Aug a.ψ := by intro i; rw [a.aug_ψ,aug_X]

theorem ψ_leading (i : Bool) :
    (a.ψ (X i) - period • X i).OrderGE 2 := by
  rw [← high_iff]
  have hx : High allWords 2
      (exp (period • X i) - (1 + period • X i) : NC ℂ) := by
    rw [high_iff]
    refine next (by simp : OrderGE _ 1) ?_
    intro w hw
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw; simp
  cases i with
  | false => simpa [← a.ψ_X] using hx
  | true =>
    have eq := a.ψ_Y
    rw [map_add,map_one] at eq
    refine conjugate a.aug_assoc eq hx ?_
    have h : (A - 1).OrderGE 1 := by simp [a.aug_assoc]
    have hp : (period • X true : NC ℂ).OrderGE 1 := by simp
    rw [high_iff]
    exact (hp.mul h).sub (h.mul hp)

/-- First-order displacement on the orbit. -/
theorem displacement (hs : (a.delta s).OrderGE d) {w : List Bool} (hw : w.length ≤ d) :
    a.Z s w - A w = period ^ w.length * a.ι (a.delta s w) := by
  rw [← Series.sub_apply,Z_base,← map_delta,leading_apply a.augPsi period a.ψ_leading
    (hs.map _) a.aug_assoc hw,map_apply]

theorem delta_zero (hs : (a.delta s).OrderGE d)
    {w : List Bool} (hw : w.length ≤ d) (h : a.Z s w = A w) :
    a.delta s w = 0 := by
  have e := a.displacement hs hw
  rw [h,sub_self] at e
  apply a.injective; rw [map_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ period_ne)

theorem IA.translate_Z {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length ≤ d) :
    a.Z (s*t) w = a.Z t w + period ^ w.length * a.ι (a.delta s w) := by
  rw [add_comm,← sub_eq_iff_eq_add,← Series.sub_apply,Z_diff,
    leading_apply a.augPsi period a.ψ_leading (translate_order hs.ker (hs.map _) _)
      a.aug_assoc hw,
    agree (translate_top hs.ker (hs.map _) _) (by omega), Δ_apply]

theorem IA.fixed {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length < d) :
    a.Z (s*t) w = a.Z t w := by
  rw [hs.translate_Z t hw.le, hs.ord w hw]; simp

/-! ## First terms -/

theorem delta_two (s) : (a.delta s).OrderGE 2 := by
  refine next (a.order_one _ _) ?_
  intro w hw
  refine a.delta_zero (a.order_one _ _) hw.le ?_
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hw
  rw [a.transfer_zero (a.kz.letter i),a.kz.letter]

theorem bracket_order (R : Type*) [CommRing R] : (bracketXY R).OrderGE 2 :=
  (orderGE_W _).sub (orderGE_W _)

include a in
theorem first_value {w : List Bool} (hw : w.length = 2) :
    24 * A w = period^2 * bracketXY ℂ w := by
  have he : 24 * A [false,true] = period^2 := by
    rw [a.kz.digit_two,period,mul_pow,Complex.I_sq]; ring
  have hs := a.kz.shuffle [true] [false]
  rw [a.kz.letter,zero_mul,shuffleSum_cons_cons] at hs
  rcases w with _|⟨i,w⟩
  · simp at hw
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by simpa using hw)
  by_cases e : i = j
  · subst j
    have hz : A [i,i] = 0 := a.kz.replicate i (by decide : 2 ≠ 0)
    cases i <;> simp [bracketXY,hz]
  simp at hs
  cases i <;> cases j <;> simp_all [bracketXY]
  linear_combination 24 * hs - he

theorem Z_first (s : Γ) {w : List Bool} (hw : w.length = 2) :
    24 * a.Z s w = (a.ι (a.χ s) * period)^2 * bracketXY ℂ w := by
  have hb : algebraMap ℚ ℂ (bracketXY ℚ w) = bracketXY ℂ w := by
    rw [← map_apply,map_bracket]
  have h := a.transfer_point s
    (24 * MvPolynomial.X (some w) - MvPolynomial.X none ^2 * MvPolynomial.C (bracketXY ℚ w))
  simp only [map_sub,map_mul,map_ofNat,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    tuple,hb,sub_eq_zero] at h
  exact h (a.first_value hw)

theorem Z_xy (s : Γ) :
    a.Z s [false,true] = (a.ι (a.χ s) * period)^2/24 := by
  have h := a.Z_first s (w := [false,true]) rfl
  simp [bracketXY] at h
  linear_combination h/24

theorem ker_ia (h : a.χ s = 1) : a.IA 3 s := by
  refine ⟨h,next (a.delta_two s) (fun w hw => a.delta_zero (a.delta_two s) hw.le ?_)⟩
  apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
  rw [a.Z_first s hw,h,map_one,one_mul,a.first_value hw]

theorem delta_g :
    (a.delta a.g - bracketXY ℤ_[2]).OrderGE 3 := by
  refine next ((a.delta_two _).sub (bracket_order _)) ?_
  intro w hw
  rw [Series.sub_apply,sub_eq_zero]
  apply a.injective
  rw [← map_apply a.ι (bracketXY _),map_bracket]
  apply mul_left_cancel₀ (pow_ne_zero w.length period_ne)
  rw [← a.displacement (a.delta_two _) hw.le,hw]
  have h := a.Z_first a.g hw
  rw [a.χ_g,map_ofNat] at h
  linear_combination h/24 - a.first_value hw/24

theorem Δ_g {R : Type*} [CommRing R] (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ a.g - bracketXY R).OrderGE 3 := by
  simpa using a.delta_g.map ρ

/-! ## Depth one -/

theorem Z_depth (s) : High depth 1 (a.Z s - 1) := by
  intro w _ hw
  change w.count true < 1 at hw
  rw [Series.sub_apply]
  by_cases h : w = []
  · rw [h,← aug_apply,aug_Z]; simp
  have e : w = List.replicate w.length false := by
    rw [List.eq_replicate_length]
    rintro (_|_) hi
    · rfl
    · have := List.count_pos_iff.mpr hi; omega
  rw [a.transfer_zero (by rw [e,a.kz.replicate false (by simpa)])]
  simp [h]

section twist
variable {L : ℂ} {B C : NC ℂ} {F G : Change ℂ}

theorem expY_depth (L : ℂ) :
    High depth 1 (exp (L • X true) - 1 : NC ℂ) := by
  intro w _ hw
  change w.count true < 1 at hw
  by_cases h : w = []
  · rw [h,←aug_apply]; simp
  rw [Series.sub_apply,exp,univariate_smul_X_apply,ite_eq_right]
  · simp [h]
  · rintro ⟨e,_⟩
    apply_fun List.count true at e
    simp at e
    have := List.length_pos_iff.mpr h
    omega

theorem Twist.no_conjugation (h : Twist L B F) :
    High depth 2 (F (X true) - (exp (L • X true)-1)) := by
  have eq := h.y
  rw [map_add,map_one] at eq
  exact conjugate h.one eq (by simp) (((expY_depth L).mul h.dep).sub (h.dep.mul (expY_depth L)))

theorem Twist.diff (h : Twist L B F) (h' : Twist L C G) (f) :
    High depth 2 (F f - G f) := by
  refine difference_const h.augFn h'.augFn ?_ _
  rintro (_|_)
  · have e := h.x.trans h'.x.symm
    simp at e
    simp [e]
  · simpa using h.no_conjugation.sub h'.no_conjugation

theorem scale_exp (k : ℂ) (i) :
    scale k (exp (L • X i)) = exp ((k*L) • X i) := by
  rw [scale,subst_exp,map_smul,subst_X,← mul_smul,mul_comm]

theorem aug_scale (k : ℂ) (f) : aug (scale k f) = aug f :=
  aug_subst _ _ _

theorem Twist.scaled (h : Twist L B F) (k : ℂ) :
    Twist (k*L) (scale k B) ((scale k).comp F) where
  augFn i := by rw [AlgHom.comp_apply,aug_scale,h.augFn i]
  one := by rw [aug_scale,h.one]
  dep := by
    rw [← map_one (scale k),← map_sub]
    intro w hw hl
    rw [scale_apply,h.dep _ hw hl,mul_zero]
  x := by rw [AlgHom.comp_apply,h.x,scale_exp]
  y := by rw [AlgHom.comp_apply,← map_mul,h.y,map_mul,scale_exp]

end twist

theorem twistBase : Twist period A a.ψ where
  augFn := a.augPsi
  one := a.aug_assoc
  dep := by simpa using a.Z_depth 1
  x := a.ψ_X
  y := a.ψ_Y

theorem aug_comp (s) : Aug (a.ψ.comp (a.act a.ι s)) := by
  intro i; rw [AlgHom.comp_apply,a.aug_ψ,a.augAct]

theorem loop_pow (k : ℕ) (i) :
    (exp (period • X i) : NC ℂ)^k = exp (((k:ℂ)*period) • X i) := by
  rw [← exp_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem acts_nat {k : ℕ} (h : a.Inertia a.ι s (fun i => (1 + X i)^k)) :
    a.Acts s k where
  augFn := a.aug_comp s
  one := a.aug_Z s
  dep := a.Z_depth s
  x := by rw [AlgHom.comp_apply,h.1,map_pow,a.ψ_X,loop_pow]
  y := by
    have hs : SemiconjBy A (a.ψ (1 + X true)) (exp (period • X true)) := a.ψ_Y
    rw [AlgHom.comp_apply,Z,mul_assoc,←map_mul,h.2,map_mul,map_pow,←mul_assoc,
      hs.pow_right k,loop_pow,mul_assoc]

theorem acts_ker (h : a.χ s = 1) : a.Acts s 1 := by
  rw [← Nat.cast_one (R:=ℂ)]
  exact a.acts_nat (by simpa using a.inertia_one a.ι h)

theorem acts_g : a.Acts a.g 5 := by simpa using a.acts_nat (a.inertia_g a.ι)

theorem loop_inv (i) :
    (exp ((-1*period) • X i) : NC ℂ) * exp (period • X i) = 1 := by
  rw [neg_one_mul,neg_smul,← exp_add ((Commute.refl (period • X i : NC ℂ)).neg_left)]
  simp

theorem acts_c : a.Acts a.c (-1) where
  augFn := a.aug_comp a.c
  one := a.aug_Z a.c
  dep := a.Z_depth a.c
  x := by
    rw [AlgHom.comp_apply]
    symm
    refine left_inv_eq_right_inv (loop_inv false) ?_
    rw [←a.ψ_X,←map_mul,a.act_c,map_one]
  y := by
    rw [AlgHom.comp_apply,Z_c]
    have e : exp ((-1*period) • X true) * A * a.ψ (1 + X true) = A := by
      rw [mul_assoc,a.ψ_Y,← mul_assoc,loop_inv,one_mul]
    conv => lhs; lhs; rw [← e]
    rw [mul_assoc,← map_mul,a.act_c,map_one,mul_one]

variable {a}

theorem Acts.compare {k : ℂ} (h : a.Acts s k) (t : Γ) :
    High depth 2 (a.Z (s*t) - a.Z s - scale k (a.Z t - A)) := by
  have hz : High depth 1 (a.Z (s*t) - a.Z s) := by
    simpa using (a.Z_depth (s*t)).sub (a.Z_depth s)
  have hs := a.twistBase.scaled k
  have hg : High depth 1 (a.Z s - scale k A) := by
    simpa using h.dep.sub hs.dep
  rw [Z_extend] at hz ⊢
  rw [Z_base,map_mul]
  have hd := h.diff hs (a.Δ a.ι t)
  rw [AlgHom.comp_apply,AlgHom.comp_apply] at hd
  convert! (hg.mul (hz.cancel h.one)).add (hd.left (scale k A)) using 1
  all_goals try with_reducible_and_instances rfl
  rw [sub_mul,mul_sub]; abel

section displacement

variable {w : List Bool} (hw : w.count true = 1)
include hw

theorem Acts.move {k : ℂ} (h : a.Acts s k) (t : Γ) :
    a.move w (s*t) = a.move w s + k ^ w.length * a.move w t := by
  have e := h.compare t w trivial (show w.count true < 2 by omega)
  rw [Series.sub_apply,Series.sub_apply,scale_apply,Series.sub_apply] at e
  unfold Actor.move
  linear_combination e

theorem move_add (hs : a.χ s = 1) (t) :
    a.move w (s*t) = a.move w s + a.move w t := by
  rw [(a.acts_ker hs).move hw,one_pow,one_mul]

theorem move_div (h : a.χ s = a.χ t) :
    a.move w (s/t) = a.move w s - a.move w t := by
  rw [eq_sub_iff_add_eq, ← move_add hw (χ_div h), div_mul_cancel]

theorem move_pow (hs : a.χ s = 1) (k : ℕ) :
    a.move w (s^k) = k * a.move w s := by
  induction k with
  | zero => simp [move]
  | succ k ih =>
    rw [pow_succ',move_add hw hs,ih,Nat.cast_succ]; ring

theorem move_comm (hs : a.χ s = 1) (ht : a.χ t = 1) :
    a.move w (comm s t) = 0 := by
  rw [comm,move_div hw (a.χ_swap ..),move_add hw hs,move_add hw ht]; abel

/-- For odd weight, if the displacement is nontrivial it is already
nontrivial on the IA step of corresponding weight. First use c, then
repeatedly use g and the resonance-free weight shift. -/
theorem exists_move_ia (ho : Odd w.length) (h : ∃ s, a.move w s ≠ 0) :
    ∃ s, a.IA w.length s ∧ a.move w s ≠ 0 := by
  suffices ∀ d ≤ w.length, ∃ s, a.IA d s ∧ a.move w s ≠ 0 from this _ le_rfl
  intro d hd
  induction d with
  | zero =>
    obtain ⟨s,hs⟩ := h
    refine ⟨comm a.c s, ⟨a.χ_comm ..,orderGE_zero _⟩, ?_⟩
    have hc : a.move w a.c = 0 := by simp [move]
    have he : a.move w (s*a.c) = a.move w s := by simp [move]
    rw [comm,move_div hw (a.χ_swap ..),a.acts_c.move hw,hc,ho.neg_one_pow,he,
        zero_add,neg_one_mul,← neg_add',← two_mul]
    simp [hs]
  | succ d ih =>
    obtain ⟨s,hs,hne⟩ := ih (by omega)
    refine ⟨_,hs.raise,?_⟩
    have hk := hs.pow (5^d)
    have ne : (5:ℂ)^w.length - 5^d ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) hd).ne'
    rw [move_div hw (by rw [map_mul,map_mul,hs.ker,hk.ker,mul_one,one_mul]),
      a.acts_g.move hw,move_add hw hk.ker,move_pow hw hs.ker,
      Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_add_right_eq_sub,← sub_mul]
    exact mul_ne_zero ne hne

end displacement

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Lead
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Characteristic-two triangular test

This is a key combinatorial step of the independence proof. Working at
2 in the *Magnus* series, we track a leading word in the displacement
of a path. Commutation with Y modulo YY is part of the leading-symbol
test. This both kills the correction in the group commutator (so the
symbols simply undergo ordinary Lie bracket modulo YY) and forces
triangularity calculations onto the block alphabet.

Sources and approach are discussed in the Hoffman overview.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}


theorem sees_visible : SeesLength visible := rfl

local notation "X₀" => (X false : SF)
local notation "Y₀" => (X true : SF)

theorem self_add_f (f : SF) : f+f = 0 := by
  ext
  simp [CharTwo.add_self_eq_zero]

theorem neg_f (f : SF) : -f = f :=
  neg_eq_of_add_eq_zero_left (self_add_f f)

theorem sub_f (f g : SF) : f-g = f+g := by rw [sub_eq_add_neg,neg_f]

namespace Tri

variable {f g : SF} {u v w : List Bool}

theorem gap_symbol (u : List Bool) : visible.sees (symbol u) :=
  (Gap.cons_iff.mp (symbol_spaced u)).1

theorem adY_sub : adY (f-g) = adY f - adY g := by
  unfold adY; rw [mul_sub,sub_mul]; abel

theorem congr (hf : Tri f u) (hg : g.OrderGE (weight u))
    (he : High visible (weight u+1) (g-f)) :
    Tri g u := by
  have eq (v) (h : weight v = weight u) : g (symbol v) = f (symbol v) := by
    have l : visible.rank (symbol v) < weight u + 1 := by
      show (symbol v).length < weight u + 1
      simp [h]
    simpa [sub_eq_zero] using he _ (gap_symbol v) l
  refine ⟨hg,?_,(eq _ rfl).trans hf.pivot, fun hw lt => (eq _ hw).trans (hf.lower hw lt)⟩
  have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
  have h : High visible (weight u+1+1) (adY (g-f)) :=
    ((hy.mul he).mono (by omega)).sub (he.mul hy)
  rw [adY_sub] at h
  simpa using h.add hf.central

theorem congr_order (hf : Tri f u) (he : (g-f).OrderGE (weight u+1)) : Tri g u :=
  hf.congr (extend_order (he.mono (by omega)) hf.ord) (sees_visible.high he)

/-- Leading multiplication uses a strict weight split. -/
theorem split_coeff (hf : f.OrderGE m) (hg : g.OrderGE n)
    {p q : List Bool} (hm : p.length = m) (hn : q.length = n) :
    (f*g) (p ++ q) = f p * g q := by
  rw [Series.mul_apply _ _ Bound.top_allows,sum_splits]
  rw [Finset.sum_eq_single_of_mem p.length (by simp)]
  · simp
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hf _ (by rw [List.length_take]; omega),zero_mul]
    · -- also need i in range if n=0
      rename_i hi
      simp at hi
      rw [hg _ (by rw [List.length_drop,List.length_append]; omega),mul_zero]

/-- A prefix ending in X gives a zero in the leader. -/
theorem must_end (hf : Tri f u) {p : List Bool} (hl : p.length = weight u)
    (hp : Spaced p) (hn : f p ≠ 0) :
    p.getLast? ≠ some false := by
  intro he
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp he
  have h := hf.central (true :: (q ++ [false])) hp
    (show (true :: _).length < _ by rw [List.length_cons,hl]; omega)
  apply hn
  rw [adY, Series.sub_apply, X_mul_apply_cons _ _ _ Bound.top_allows,
    ← List.cons_append, split_coeff hf.ord (orderGE_X _)
      (by simpa using hl) (by simp)] at h
  simpa using h

theorem symbol_cons (b : Bool) (w : List Bool) :
    symbol (b :: w) = symbol w ++ symbol [b] := symbol_append [b] w

private theorem block_split {x y : List Bool} (b : Bool)
    (h : symbol [b] = x ++ y) (hx : x.getLast? = some true) : y = [] := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  rw [List.append_assoc,List.singleton_append] at h
  cases b
  · change [false,false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,_|⟨_,p⟩⟩⟩ <;> simp at h
    exact h.2.2
  · change [false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,p⟩⟩ <;> simp at h
    exact h.2

theorem split_symbol {x y : List Bool}
    (h : x ++ y = symbol w) (hx : x.getLast? ≠ some false) :
    ∃ r s, w = r ++ s ∧ x = symbol s ∧ y = symbol r := by
  induction w generalizing y with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,h⟩
  | cons b w ih =>
    rw [symbol_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨p,e,rfl⟩|⟨p,rfl,e⟩
    · obtain ⟨r,s,rfl,rfl,rfl⟩ := ih e.symm
      exact ⟨b :: r,s,rfl,rfl,(symbol_cons ..).symm⟩
    cases he : p.getLast? with
    | none =>
      simp at he; subst p
      exact ⟨[b],w,rfl,by simp,e.symm⟩
    | some c =>
      cases c
      · exact (hx (by simp [he])).elim
      · obtain rfl := block_split b e he
        exact ⟨[],_,rfl,by rw [symbol_cons]; simpa using h, rfl⟩

theorem lower_mul (hf : Tri f u) (hg : Tri g v)
    (hw : weight w = weight (v ++ u)) (lt : w < v ++ u) :
    (f*g) (symbol w) = 0 := by
  rw [weight_append] at hw
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨p,q⟩ hpq => ?_
  have e : p ++ q = symbol w := mem_splits.mp hpq
  have hl := congrArg List.length e
  rw [List.length_append,symbol_length] at hl
  by_cases h : f p = 0
  · rw [h,zero_mul]
  rcases lt_trichotomy p.length (weight u) with hm|hm|hm
  · exact (h (hf.ord _ hm)).elim
  · have hp : Spaced p := by
      have hg := symbol_spaced w
      rw [← e,Spaced,← List.cons_append] at hg
      exact hg.left
    obtain ⟨r,s,rfl,rfl,rfl⟩ := split_symbol e (hf.must_end hm hp h)
    simp only [symbol_length] at hm hl
    have hr : weight r = weight v := by omega
    rcases lt_trichotomy r v with lt'|rfl|gt
    · rw [hg.lower hr lt',mul_zero]
    · exact (h (hf.lower hm ((lt_after_prefix _).mp lt))).elim
    · exact ((lt.trans (lt_append_left_of_not_prefix gt
        (not_prefix_of_wt hr.symm gt.ne) u)).not_ge (le_append r s)).elim
  · rw [hg.ord q (by omega),mul_zero]

/-- Triangularity is stable under the ordinary associative product, in
the reverse order corresponding to our Hoffman-word encoding. -/
theorem mul (hf : Tri f u) (hg : Tri g v) : Tri (f*g) (v ++ u) where
  ord := by rw [weight_append,Nat.add_comm]; exact hf.ord.mul hg.ord
  central := by
    rw [show adY (f*g) = adY f * g + f * adY g by
      simp only [adY,mul_sub,sub_mul,mul_assoc]; abel, weight_append]
    exact ((hf.central.mul (sees_visible.high hg.ord)).mono (by omega)).add
      (((sees_visible.high hf.ord).mul hg.central).mono (by omega))
  pivot := by
    rw [symbol_append,split_coeff hf.ord hg.ord (symbol_length _) (symbol_length _),
      hf.pivot,hg.pivot,mul_one]
  lower := hf.lower_mul hg

theorem sub_left (hf : Tri f u) (hg : Tri g v) (lt : v < u) (hw : weight v = weight u) :
    Tri (f-g) v where
  ord := (hw.symm ▸ hf.ord : f.OrderGE (weight v)).sub hg.ord
  central := by
    rw [adY_sub]
    apply High.sub _ hg.central
    rw [hw]; exact hf.central
  pivot := by rw [sub_f,Series.add_apply,hf.lower hw lt,hg.pivot,zero_add]
  lower hw' lt' := by rw [Series.sub_apply,hf.lower (hw'.trans hw) (lt'.trans lt),
    hg.lower hw' lt',sub_zero]

theorem bracket (hf : Tri f u) (hg : Tri g v) (lt : u ++ v < v ++ u) :
    Tri (f*g - g*f) (u ++ v) :=
  (hf.mul hg).sub_left (hg.mul hf) lt (by simp [add_comm])

theorem invisible_yy (n : ℕ) : High visible n (Y₀ * Y₀) := by
  intro w h _
  have ne : [true,true] ≠ w := by
    rintro rfl
    exact (Gap.cons_iff.mp h).2 rfl rfl
  simp [X,ne]

theorem invisible_double (f : SF) (n : ℕ) : High visible n (adY (adY f)) := by
  rw [show adY (adY f) = Y₀ * Y₀ * f + f * (Y₀ * Y₀) by
    unfold adY
    simp only [sub_f,mul_add,add_mul,mul_assoc]
    rw [add_assoc, ← add_assoc (Y₀ * (f * Y₀)),self_add_f,zero_add]]
  exact ((invisible_yy n).right f).add ((invisible_yy n).left f)

theorem eq_singleton {b : Bool} (h : weight v = weight [b]) : v = [b] := by
  rcases v with _|⟨c,_|⟨b',v⟩⟩
  · cases b <;> simp at h
  · cases c <;> cases b <;> simp_all
  · have := digit_ge c
    have := digit_ge b'
    cases b <;> simp at h <;> omega

theorem basis (b : Bool) :
    Tri (adY (W (List.replicate (digit b - 1) false))) [b] where
  ord := by
    have h := orderGE_W (R:=F) (b:=.top) (List.replicate (digit b - 1) false)
    have y := orderGE_X (R:=F) (b:=.top) true
    rw [List.length_replicate] at h
    have := digit_ge b
    rw [weight_cons,weight_nil]
    exact ((y.mul h).mono (by omega)).sub ((h.mul y).mono (by omega))
  central := invisible_double _ _
  pivot := by
    rw [show symbol [b] = List.replicate (digit b - 1) false ++ [true] by cases b <;> rfl,
      adY, sub_f]
    cases b <;> simp [X,List.replicate_succ]
  lower hw lt := (lt.ne (eq_singleton hw)).elim

end Tri

theorem bracket_xy : bracketXY F = adY X₀ := by
  rw [bracketXY,adY,sub_f,sub_f,add_comm]
  simp [X]

theorem tri_g : Tri (a.shadow a.g) [true] := by
  have h : Tri (adY X₀) [true] := Tri.basis true
  rw [← bracket_xy] at h
  exact h.congr_order (a.Δ_g red)

section three

private theorem err_c_eq (i : Bool) :
    a.err_c i = X i * a.act red a.c (X i) := by
  have h := a.act_c red i
  rw [map_add,map_one,add_mul,one_mul,mul_add,mul_one,add_assoc,
      add_eq_left,← add_assoc] at h
  rw [err_c,sub_f,eq_neg_of_add_eq_zero_left h,neg_f]

private theorem err_order (i) : (a.err_c i).OrderGE 2 := by
  rw [err_c_eq]
  exact (orderGE_X _).mul (orderGE_one.mpr (a.augAct ..))

private theorem err_top (i) : (a.err_c i - X i * X i).OrderGE 3 := by
  rw [err_c_eq,← mul_sub]
  exact (orderGE_X _).mul (a.err_order i)

private theorem act_c_diff {f : SF} (h : f.OrderGE d) :
    (a.act red a.c f - f).OrderGE (1+d) := by
  rw [← high_iff]
  exact difference_length sees_all (a.augAct _ _) aug_id
    (fun i => high_iff.mpr (a.err_order i)) h

private theorem err_y : High visible 3 (a.err_c true) := by
  simpa using (sees_visible.high (a.err_top true)).add (Tri.invisible_yy 3)

private theorem act_c_bracket :
    Tri (a.act red a.c (bracketXY F) - bracketXY F) [false] := by
  have b : Tri (adY (X₀*X₀)) [false] := by
    rw [X,W_mul_W]
    exact Tri.basis false
  refine b.congr (a.act_c_diff (bracket_order _)) ?_
  let x := a.act red a.c X₀
  rw [bracket_xy,show _ - _ = (a.err_c true * x - x * a.err_c true)
    + adY (a.err_c false - X₀*X₀) from ?_]
  · have hx : High visible 1 x :=
      sees_visible.high (orderGE_one.mpr (a.augAct ..))
    have he := sees_visible.high (a.err_top false)
    have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
    exact ((a.err_y.mul hx).sub (hx.mul a.err_y)).add ((hy.mul he).sub (he.mul hy))
  · simp only [adY,x,err_c,map_sub,map_mul,mul_sub,sub_mul]; abel

theorem tri_three : Tri (a.shadow (comm a.c a.g)) [false] := by
  have h : Tri (a.shadow (a.c * a.g) - a.shadow (a.g * a.c)) [false] := by
    have e₁ := a.extend_right red a.c a.g
    have e₂ := a.extend_right red a.g a.c
    simp [sub_eq_zero] at e₁ e₂
    apply a.act_c_bracket.congr_order
    unfold shadow
    rw [e₁,e₂,sub_sub_sub_comm,← map_sub]
    exact a.act_c_diff (a.Δ_g red)
  apply h.congr_order
  simpa [comm] using (reflect_top (a.χ_swap ..) (reflect (a.χ_swap ..) h.ord)).neg

end three

section bracket

private theorem fifth (i : Bool) : ((1 + X i : SF)^5 - (1 + X i)).OrderGE 4 := by
  have frob (f : SF) : (1 + f)^2 = 1 + f^2 := by
    rw [sq,sq,add_mul,one_mul,mul_add,mul_one,add_assoc,
      ← add_assoc f,self_add_f,zero_add]
  rw [pow_succ,show 4=2*2 by rfl,pow_mul,frob,frob,add_mul,one_mul,add_sub_cancel_left,
    ← pow_mul]
  exact ((orderGE_X _).pow 4).mul_right _

variable {a} {u v : List Bool}

private theorem two_estimates (hs : Tri (a.shadow s) u)
    (hχ : a.χ s = 1 ∨ (s = a.g ∧ u = [true])) :
    a.Near red s allWords (weight u) ∧
      a.Near red s visible (weight u + 1) := by
  rcases hχ with h | ⟨rfl,rfl⟩
  · exact ⟨near h hs.ord, (a.inertia_one red h).approx (q:=X) (by simp) hs.central⟩
  · exact ⟨(a.inertia_g red).approx (q:=X)
      (fun i => high_iff.mpr ((fifth i).mono (by simp))) (commY_high hs.ord),
      (a.inertia_g red).approx (q:=X)
        (fun i => sees_visible.high (fifth i)) hs.central⟩

/-- The triangular test passes through commutators. -/
theorem triangular_comm
    (hs : Tri (a.shadow s) u) (ht : Tri (a.shadow t) v)
    (hχ : a.χ s = 1) (hτ : a.χ t = 1 ∨ (t = a.g ∧ v = [true]))
    (lt : u ++ v < v ++ u) :
    Tri (a.shadow (comm s t)) (u ++ v) := by
  obtain ⟨ns,ms⟩ := two_estimates hs (.inl hχ)
  obtain ⟨nt,mt⟩ := two_estimates ht hτ
  have hc := comm_order hs.ord ht.ord ns nt
  apply (hs.bracket ht lt).congr
  · rw [weight_append]; exact hc
  · rw [weight_append]; exact comm_approx sees_visible hs.ord ht.ord hc ms mt

theorem IA.square (hs : a.IA d s) :
    (a.shadow (s^2)).OrderGE (d+d) := by
  have h := translate hs.ker (hs.map red) (hs.map red)
  rw [sub_sub,self_add_f,sub_zero] at h
  rw [sq]
  exact h

theorem Tri.correct (hs : Tri (a.shadow s) u) (ht : a.IA d t) (h : weight u < d+d) :
    Tri (a.shadow (t^2 * s)) u :=
  hs.congr_order ((translate_order (ht.pow 2).ker ht.square s).mono (by omega))

end bracket

/-! ## Integral lifting

For the degree n IA layers, tests of triangularity imply full
surjectivity on designated coordinates. Smaller-degree lifting and
_detection_ (the condition that these coordinates on IA are complete
in each degree) in turn permit construction of the new tests. This is
the group-theoretic side of our induction.
-/

private theorem closed_full {I : Type*} [Finite I] [LinearOrder I]
    {S : Set (I → ℤ_[2])} (hc : IsClosed S)
    (hz : 0 ∈ S) (ha : ∀ x y, x ∈ S → y ∈ S → x+y ∈ S)
    (ht : ∀ i, ∃ v ∈ S, red (v i) = 1 ∧ ∀ j < i, red (v j) = 0)
    (x : I → ℤ_[2]) : x ∈ S := by
  have sm (v) (hv : v ∈ S) (r : ℤ_[2]) : r • v ∈ S := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp => exact hc.preimage (continuous_id.smul continuous_const)
    | ih n =>
      induction n with
      | zero => simpa
      | succ n ih => rw [Nat.cast_succ,add_smul,one_smul]; exact ha _ _ ih hv
  choose v hv diag lower using ht
  let := Fintype.ofFinite I
  let M : Matrix I I ℤ_[2] := Matrix.of (fun i j => v j i)
  have eq : red M.det = 1 := by
    rw [RingHom.map_det, Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => diag i
    · intro i j h; exact lower j i h
  have sur : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact ne_zero_of_eq_one eq
  obtain ⟨y,rfl⟩ := sur x
  rw [show M.mulVec y = ∑ i, y i • v i by
    ext; simp [Matrix.mulVec,M,dotProduct,mul_comm]]
  exact Finset.sum_induction _ _ ha hz (fun i _ => sm _ (hv i) _)

theorem ordinary_length (l : Ly) : (ordinary l).length = degLy l := symbol_length l.1

theorem z_length (hn : 1 ≤ n) : (code [n]).length = n := code_length (by simpa)

variable {a}

private theorem lift_cond (ht : a.Tests n) (hn : 3 ≤ n) (flat : Prop) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ (flat → a.Flat n s) ∧
      ∀ l, degLy l = n → (flat → Several l) → a.delta s (ordinary l) = x l := by
  let I := {l // degLy l = n ∧ (flat → Several l)}
  let f (s : Γ) (i : I) := a.delta s (ordinary i.1)
  let S := {s | a.IA n s} ∩ {s | flat → a.Flat n s}
  suffices (fun i => x i.1) ∈ f '' S by
    obtain ⟨s,⟨hi,hf⟩,e⟩ := this
    exact ⟨s,hi,hf,fun l hl hm => congrFun e ⟨l,hl,hm⟩⟩
  have : Finite I := Finite.of_injective (fun i => (⟨i.1.1,i.2.1⟩ : HWords n)) (by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : HWords n => w.1) h)))
  apply closed_full
  · have hf : Continuous f := continuous_pi fun _ => a.continuous_delta _
    refine (((a.compact_ia n).inter_right ?_).image hf).isClosed
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (a.continuous_delta _) continuous_const)
  · exact ⟨1,by simp [S,Flat,delta],by ext; simp [f,delta]⟩
  · rintro _ _ ⟨s,⟨hi,hf⟩,rfl⟩ ⟨t,⟨hj,hg⟩,rfl⟩
    change a.IA n t at hj
    refine ⟨t*s, ⟨hj.mul hi,?_⟩, ?_⟩
    · intro h
      rw [Flat,hj.mul_apply _ (z_length (by omega)).le,hf h,hg h,add_zero]
    · funext i
      exact hj.mul_apply s ((ordinary_length _).trans i.2.1).le
  · intro i
    obtain ⟨s,hi,hp,hf⟩ := ht i.1 i.2.1
    refine ⟨f s, ⟨s,⟨hi, fun h => hf (i.2.2 h)⟩,rfl⟩, ?_, fun j h => ?_⟩
    · dsimp [f]; rw [← Δ_apply]
      exact hp.pivot
    · dsimp [f]; rw [← Δ_apply]
      exact hp.lower (j.2.1.trans i.2.1.symm) h

theorem Tests.lift (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ ∀ l, degLy l = n → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn False x

theorem Tests.liftSeveral (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ a.Flat n s ∧
      ∀ l, degLy l = n → Several l → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn True x

/-- One correction step. -/
private theorem correct_step {u : List Bool}
    (ht : a.Tests d) (hd : a.Detection d)
    (h : 3 ≤ d) (hw : d < weight u) (hw' : weight u < d+d)
    (hex : ∃ s, a.IA d s ∧ Tri (a.shadow s) u) :
    ∃ s, a.IA (d+1) s ∧ Tri (a.shadow s) u := by
  obtain ⟨s,hs,hp⟩ := hex
  have ex (l : Ly) : ∃ x, degLy l = d → -a.delta s (ordinary l) = 2*x := by
    by_cases hl : degLy l = d
    · have dv : 2 ∣ -a.delta s (ordinary l) := by
        have e : red (-a.delta s (ordinary l)) = 0 := by
          rw [map_neg,←Δ_apply]
          have hz : a.shadow s (ordinary l) = 0 := hp.ord _ (by rwa [ordinary_length,hl])
          rw [show a.Δ red s = a.shadow s from rfl,hz,neg_zero]
        change _ ∈ RingHom.ker PadicInt.toZMod at e
        rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton,Nat.cast_ofNat] at e
      obtain ⟨x,e⟩ := dv
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose x hx using ex
  obtain ⟨t,it,eq⟩ := ht.lift h x
  refine ⟨_, hd _ ((it.pow 2).mul hs) ?_, hp.correct it hw'⟩
  intro l hl
  have hll := ((ordinary_length l).trans hl).le
  rw [(it.pow 2).mul_apply _ hll,it.pow_apply _ hll,eq l hl,Nat.cast_ofNat,
    ← hx _ hl,add_neg_cancel]

theorem ge_three {w : List Bool} (h : Lyndon w) (hne : w ≠ [true]) :
    3 ≤ weight w := by
  obtain ⟨_,rfl⟩ := h.starts_three hne
  simp

/-- Produce all tests of a given weight, assuming tests and detection
for previous weights. -/
theorem tests_step (hn : 3 ≤ n) (ih : ∀ d, 3 ≤ d → d < n → a.Tests d ∧ a.Detection d) :
    a.Tests n := by
  rintro ⟨w,hw⟩ h
  change weight w = n at h
  subst n
  rcases hw.cases with rfl | ⟨k,rfl⟩ | hm
  · simp at hn
  · suffices ∃ s, a.IA (weight (singleThree k)) s ∧ Tri (a.shadow s) (singleThree k) by
      obtain ⟨s,hi,hp⟩ := this
      exact ⟨s,hi,hp,fun h => (not_several_oneThree k h).elim⟩
    cases k with
    | zero => exact ⟨_, a.ker_ia (a.χ_comm ..), a.tri_three⟩
    | succ k =>
      let d := weight (singleThree k)
      have hd : 3 ≤ d := by simp [d]
      have he : weight (singleThree (k+1)) = d+1+1 := by simp [d]; omega
      obtain ⟨ht,hdet⟩ := ih d hd (by omega)
      obtain ⟨ht',hdet'⟩ := ih (d+1) (by omega) (by omega)
      rw [he]
      refine correct_step ht' hdet' (by omega) (by omega) (by omega)
        (correct_step ht hdet hd (by omega) (by omega) ?_)
      obtain ⟨s,hi,hp,-⟩ := ht (oneThree k) rfl
      rw [singleThree_succ]
      exact ⟨comm s a.g, hi.comm_normal _, triangular_comm hp a.tri_g hi.ker
        (.inr ⟨rfl,rfl⟩) (List.cons_lt_cons_iff.mpr (.inl (by decide)))⟩
  · obtain ⟨u,v,rfl,hu,hv,hun,hvn,lt⟩ := hw.split hm
    rw [weight_append] at hn ih ⊢
    have h1 := ge_three hu hun
    have h2 := ge_three hv hvn
    obtain ⟨s,hs,hp,-⟩ := (ih _ h1 (by omega)).1 ⟨u,hu⟩ rfl
    obtain ⟨t,ht,hq,-⟩ := (ih _ h2 (by omega)).1 ⟨v,hv⟩ rfl
    have hc := hs.comm_add ht
    refine ⟨_,hc,triangular_comm hp hq hs.ker (.inl ht.ker) lt,fun _ => ?_⟩
    exact a.delta_zero hc.ord (z_length (by omega)).le
      (sub_eq_zero.mp (move_comm (by simp [code_count_true]) hs.ker ht.ker))

end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_Hoffman_Independence
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.algebraIntegers _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompactSpaceSubtypeMemSubmonoidPrincipalOfT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instCompleteSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousAdd _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousConstSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousNeg _root_.OAI.NumberTheory.Transcendence.Curves.Series.instContinuousSMul _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalAddGroup _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalRing _root_.OAI.NumberTheory.Transcendence.Curves.Series.instIsTopologicalSemiring _root_.OAI.NumberTheory.Transcendence.Curves.Series.instT2Space _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instTotallyDisconnectedSpace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instUniformSpace _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_empty _root_.OAI.NumberTheory.Transcendence.Curves.GM.val_letter _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_lift _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_liftLoop _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_proPush _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_push _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.aug_transport _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.bettiLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_gen _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_nil _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refPath _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.betti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_changeBasis _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_self _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.changeBasis_symm _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.coe_proLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.comparison_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_act _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.glAction_proAct _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_X _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.liftLoop_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.lift_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.mapImage_bettiLabel _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.map_transportGL _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_mem _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proBetti_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_of _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proLabel_trans _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_one _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.proPush_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_id _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.push_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.transport_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_betti _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.trunc_proBetti _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_refl _root_.OAI.NumberTheory.Transcendence.Curves.PathSeries.app_symm _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_magnusImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.aug_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_magnusImage_inv _root_.OAI.NumberTheory.Transcendence.Curves.Series.coe_mapImage _root_.OAI.NumberTheory.Transcendence.Curves.Series.eval_expPoly _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_cons_cons _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_nil _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_pi_single _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_singleton _root_.OAI.NumberTheory.Transcendence.Curves.Series.letters_zero _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_mem _root_.OAI.NumberTheory.Transcendence.Curves.Series.magnus_of _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_labelGL _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.map_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_antipode _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_apply _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_const _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_exp _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_id _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_pos _root_.OAI.NumberTheory.Transcendence.Curves.Series.relabel_univariate _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_letters _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_magnus _root_.OAI.NumberTheory.Transcendence.Curves.Series.trunc_relabel _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.aug_hol _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.Anchor.hol_ordinary _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_coeff _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_residue _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.aug_scaled _root_.OAI.NumberTheory.Transcendence.Curves.Tangent.gauge_center _root_.OAI.NumberTheory.Transcendence.Curves.aug_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.holonomySeries_app _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_nil _root_.OAI.NumberTheory.Transcendence.Curves.holonomy_refl _root_.OAI.NumberTheory.Transcendence.Curves.pathMatrix_deg _root_.OAI.NumberTheory.Transcendence.Curves.trunc_holonomy _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.aug_send _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_replicate _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_twice _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.axis_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.circ_zero _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_id _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.runU_x _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.send_X _root_.OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic.x_letter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The independence induction

Here the triangular test, the arithmetic transfer, and the
Hoffman spanning argument meet.

At weight n:

* We first produce triangular test elements for Lyndon words,
  using the preceding weights (including detection to control
  the lift through the last two layers).
* Hence we have enough translations to prove independence of
  Lyndon coordinates through weight n.
* Hence by counting and spanning we have polynomial expressions
  in those coordinates. Transferring those rational identities gives
  detection at weight n, completing the induction.

Finally we repeat the independence step replacing Lyndon coordinates
in the single-three sector with ordinary zeta coordinates. We obtain
movement in depth one by using the polynomial expressions (to see
nonconstancy), complex conjugation, and a separation of weights.
Meanwhile the tests in the multiple-three sector can be lifted even
under the extra constraint of no depth-one movement at the weight
in question. This gives the requisite translations again.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves
namespace Actor

open MvPolynomial

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {I : Type*} {n : ℕ}

private theorem release [DecidableEq I] (p : MvPolynomial I ℚ) (x : I → ℂ) (i : I) (z : ℂ)
    (h : {t | aeval (Function.update x i t) p = z}.Infinite) :
    aeval x p = z := by
  let y := Function.update (fun j => Polynomial.C (x j)) i Polynomial.X
  have ev (t : ℂ) : (aeval y p).eval t = aeval (Function.update x i t) p := by
    let F : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval t).restrictScalars ℚ
    change F (aeval y p) = _
    rw [comp_aeval_apply]
    have : (fun j => F (y j)) = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y,F]
      · simp [y,F,hj]
    rw [this]
  have e : aeval y p = Polynomial.C z := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [ev,Polynomial.eval_C]
  have := ev (x i)
  rwa [e,Polynomial.eval_C,Function.update_eq_self,eq_comm] at this

variable {L : Ly → List Bool}

/-- Density by releasing coordinates of a polynomial in decreasing
order of weight. -/
theorem constant_all (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i))
    (p : MvPolynomial I ℚ) (z : ℂ)
    (h : ∀ s : Γ, aeval (fun i => a.Z s (L (π i))) p = z)
    (x : I → ℂ) :
    aeval x p = z := by
  classical
  let Forced (S : Finset I) : Prop :=
    ∀ (y : I → ℂ) (s : Γ), (∀ i ∈ S, y i = a.Z s (L (π i))) → aeval y p = z
  suffices ∀ S, Forced S → aeval x p = z by
    apply this p.vars
    intro y s hs
    rw [← h s]
    exact eval₂Hom_congr' rfl (fun i hi _ => hs i hi) rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    rcases S.eq_empty_or_nonempty with e|he
    · exact hf x 1 (by simp [e])
    obtain ⟨i,hiS,hm⟩ := S.exists_max_image (degLy ∘ π) he
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    intro y s hs
    apply release p y i
    refine (hr i s).mono ?_
    rintro u ⟨t,rfl,ht⟩
    refine hf _ t fun j hj => ?_
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, hs j (Finset.mem_erase.mpr ⟨e,hj⟩),
        ht (π j) (hm j hj) (hi.ne e)]

/-- Density and transfer give numerical independence. -/
theorem independent (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i)) :
    AlgebraicIndependent ℚ (fun i => A (L (π i))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have h (s : Γ) : aeval (fun i => a.Z s (L (π i))) p = 0 := by
    have e := a.transfer_point s (rename (fun i => some (L (π i))) p)
    rw [aeval_rename,aeval_rename] at e
    exact e hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  let F := Algebra.ofId ℚ ℂ
  apply (show Function.Injective F from F.injective)
  rw [comp_aeval_apply,map_zero]
  exact a.constant_all π hi hr p 0 h _

theorem transfer_value (s : Γ) (v : I → List Bool) (p : MvPolynomial I ℚ)
    (w : List Bool) (h : A w = aeval (fun i => A (v i)) p) :
    a.Z s w = aeval (fun i => a.Z s (v i)) p := by
  have e := a.transfer_point s (X (some w) - rename (fun i => some (v i)) p)
  simp only [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
  exact e h

/-- A value in the span of positive-weight monomials has an
expression without constant term. -/
theorem exists_poly {E : Type*} [Field E] [Algebra E ℂ] {z : ℂ}
    {g : I → ℂ} {d : I → ℕ} (hn : n ≠ 0)
    (hz : z ∈ Submodule.span E (Set.range (fun b : Exponents d n => Hoffman.monomial g b.1))) :
    ∃ p : MvPolynomial I E, z = aeval g p ∧ constantCoeff p = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,hb⟩,rfl⟩ := hx
    have hne : b ≠ 0 := by rintro rfl; exact hn (by simpa using hb.symm)
    exact ⟨MvPolynomial.monomial b 1, by simp [aeval_monomial,Hoffman.monomial],
      by rw [constantCoeff_monomial,ite_eq_right hne]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,rfl,hp⟩ := ih
    obtain ⟨q,rfl,hq⟩ := jh
    exact ⟨p+q,by simp [hp,hq]⟩
  | smul k x _ ih =>
    obtain ⟨p,rfl,hp⟩ := ih
    exact ⟨C k * p,by simp [hp,Algebra.smul_def]⟩

/-- Key consequence of spanning: as soon as the Lyndon coordinates
are free through weight n, all weight n coordinates are polynomial
expressions in them. -/
theorem expression (hn : n ≠ 0)
    (len : ∀ l, (L l).length = degLy l) (hr : ∀ i : Through n, a.Rich L i.1)
    {w : List Bool} (h : w.length = n) :
    ∃ p : MvPolynomial (Through n) ℚ,
      (∀ s, a.Z s w = aeval (fun i => a.Z s (L i.1)) p) ∧ constantCoeff p = 0 := by
  let g (i : Through n) := A (L i.1)
  have hg (i) : g i ∈ hoffSpan ℚ (degLy i.1) := by
    rw [← a.kz.spanning ℚ]
    exact coeff_mem (len _)
  have eq := span_monomials (a.kz.hoffSpans ℚ).toHoffMul n hg
    (a.independent Subtype.val Subtype.val_injective hr) Subtype.val (fun _ => rfl)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  rw [← a.kz.spanning ℚ] at eq
  obtain ⟨p,hp,hc⟩ := exists_poly hn (eq.le (coeff_mem h))
  exact ⟨p,fun s => a.transfer_value s (fun i : Through n => L i.1) p w hp,hc⟩

theorem detection (hn : n ≠ 0) (hr : ∀ i : Through n, a.Rich ordinary i.1) :
    a.Detection n := by
  intro s hs he
  have zero (i : Through n) : a.delta s (ordinary i.1) = 0 := by
    rcases i.2.lt_or_eq with h|h
    · exact hs.ord _ (by rwa [ordinary_length])
    · exact he _ h
  have same : (fun i : Through n => a.Z s (ordinary i.1)) = fun i => a.Z 1 (ordinary i.1) := by
    funext i
    rw [Z_one,← sub_eq_zero,
      a.displacement hs.ord ((ordinary_length _).trans_le i.2),zero,
      map_zero,mul_zero]
  refine ⟨hs.ker,next hs.ord ?_⟩
  intro w hw
  apply a.delta_zero hs.ord hw.le
  obtain ⟨p,hp,-⟩ := a.expression hn ordinary_length hr hw
  calc
    a.Z s w = a.Z 1 w := by rw [hp s,same,← hp 1]
    _ = A w := by rw [Z_one]

theorem two_unique {l : Ly} (h : degLy l ≤ 2) : l = twoLetter := by
  by_contra hne
  exact Nat.not_lt.mpr h (ge_three l.2 (fun e => hne (Subtype.ext e)))

theorem rich_two (h : L twoLetter = [false,true]) : a.Rich L twoLetter := by
  let f (k : ℕ) := a.Z (a.g^k) (L twoLetter)
  have hi : Function.Injective f := by
    intro k m he
    simp only [f,h,Z_xy,map_pow,a.χ_g,map_ofNat,mul_pow,
      div_left_inj' (by norm_num : (24:ℂ) ≠ 0)] at he
    replace he := mul_right_cancel₀ (pow_ne_zero _ period_ne) he
    rw [pow_right_comm, pow_right_comm (5:ℂ) m] at he
    have he' : ((5:ℕ)^2)^k = ((5:ℕ)^2)^m := by exact_mod_cast he
    exact (pow_right_strictMono₀ (by decide)).injective he'
  intro s
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl,fun j hj ne => (ne (two_unique hj)).elim⟩

theorem rich_shift {l : Ly} (len : ∀ j, (L j).length = degLy j)
    {s : Γ} (hs : a.IA (degLy l) s)
    (hne : a.delta s (L l) ≠ 0)
    (hz : ∀ j, degLy j = degLy l → j ≠ l → a.delta s (L j) = 0) :
    a.Rich L l := by
  intro t
  let f (k : ℕ) := a.Z (s^k * t) (L l)
  have hi : Function.Injective f := by
    intro k m h
    unfold f at h
    rw [(hs.pow k).translate_Z t (len l).le,(hs.pow m).translate_Z t (len l).le,
        add_right_inj, mul_right_inj' (pow_ne_zero _ period_ne),
        hs.pow_apply k (len l).le,hs.pow_apply m (len l).le] at h
    exact_mod_cast mul_right_cancel₀ hne (a.injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_,rfl,fun j hj hjl => ?_⟩
  rcases hj.lt_or_eq with lt|eq
  · exact (hs.pow k).fixed t ((len j).trans_lt lt)
  · have hw := ((len j).trans eq).le
    rw [(hs.pow k).translate_Z t hw,hs.pow_apply k hw,hz j eq hjl]
    simp

theorem ordinary_step (l : Ly) (ht : 3 ≤ degLy l → a.Tests (degLy l)) :
    a.Rich ordinary l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two rfl
  obtain ⟨s,hs,he⟩ := (ht h).lift h (fun j => if j = l then 1 else 0)
  exact a.rich_shift ordinary_length hs (by simp [he l rfl])
    (fun j hj hne => by rw [he j hj,ite_eq_right hne])

/-- Main induction. -/
theorem layer (n : ℕ) (hn : 3 ≤ n) : a.Tests n ∧ a.Detection n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht : a.Tests n := tests_step hn (fun d hd hdn => ih d hdn hd)
    refine ⟨ht, a.detection (by omega) (fun i => a.ordinary_step i.1 (fun hi => ?_))⟩
    rcases i.2.lt_or_eq with h|h
    · exact (ih _ h hi).1
    · rwa [h]

theorem ordinary_rich (l : Ly) : a.Rich ordinary l :=
  a.ordinary_step l fun h => (a.layer _ h).1

/-! ## The modified family -/

theorem exists_move {w : List Bool} (hw : w.length ≠ 0) (hne : A w ≠ 0) :
    ∃ s, a.move w s ≠ 0 := by
  by_contra! hf
  obtain ⟨p,hp,hc⟩ := a.expression hw ordinary_length (fun i => a.ordinary_rich _) rfl
  have h (s : Γ) : aeval (fun i => a.Z s (ordinary i.1)) p = A w :=
    (hp s).symm.trans (sub_eq_zero.mp (hf s))
  have := a.constant_all Subtype.val Subtype.val_injective (fun i => a.ordinary_rich _)
    p (A w) h 0
  rw [aeval_eq_constantCoeff_of_vars (by intros; rfl),hc,map_zero] at this
  exact hne this.symm

private theorem not_several {l : Ly} (h : ¬Several l) (hl : 3 ≤ degLy l) :
    ∃ k, l = oneThree k := by
  rcases l.2.cases with he|⟨k,he⟩|he
  · simp [degLy,he] at hl
  · exact ⟨k,Subtype.ext he⟩
  · exact (h he).elim

private theorem few_unique {l j : Ly} (he : degLy j = degLy l) (h : 3 ≤ degLy l)
    (hj : ¬Several j) (hl : ¬Several l) :
    j = l := by
  obtain ⟨k,rfl⟩ := not_several hl h
  obtain ⟨m,rfl⟩ := not_several hj (by rwa [he])
  simp at he; rw [he]

theorem nonflat (hn : 2 ≤ n) (ho : Odd n) :
    ∃ s, a.IA n s ∧ a.delta s (code [n]) ≠ 0 := by
  have hl := z_length (n:=n) (by omega)
  have ha := admissible_singleton.mpr hn
  have hne : A (code [n]) ≠ 0 := by simp [a.kz.mzv ha,ha.mzv_pos.ne']
  have e := exists_move_ia (w := code [n]) (by simp [code_count_true]) (by rwa [hl])
    (a.exists_move (by omega) hne)
  rw [hl] at e
  obtain ⟨s,hs,h⟩ := e
  rw [move,a.displacement hs.ord hl.le] at h
  exact ⟨s,hs,fun hz => h (by rw [hz,map_zero,mul_zero])⟩

private theorem rich_several {l : Ly} (hl : 3 ≤ degLy l) (hm : Several l) :
    a.Rich modified l := by
  obtain ⟨s,hs,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => if j = l then 1 else 0)
  apply a.rich_shift modified_length hs
  · rw [modified_several hm]
    change a.delta s (ordinary l) ≠ 0
    rw [he l rfl hm, ite_eq_left rfl]
    exact one_ne_zero
  · intro j hj hne
    by_cases h : Several j
    · rw [modified_several h]
      exact (he j hj h).trans (ite_eq_right hne)
    · rw [modified_single h,hj]
      exact hf

private theorem rich_one {l : Ly} (hl : 3 ≤ degLy l) (hm : ¬Several l) :
    a.Rich modified l := by
  have ho : Odd (degLy l) := by
    obtain ⟨k,e⟩ := not_several hm hl
    rw [e,degLy_oneThree]; exact ⟨k+1,by omega⟩
  obtain ⟨s,hs,hmoves⟩ := a.nonflat (by omega) ho
  obtain ⟨t,ht,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => -a.delta s (ordinary j))
  apply a.rich_shift modified_length (ht.mul hs)
  · rw [ht.mul_apply s (modified_length _).le,modified_single hm,hf,add_zero]
    exact hmoves
  · intro j hj hne
    have hjm : Several j := by
      by_contra h; exact hne (few_unique hj hl h hm)
    rw [ht.mul_apply s ((modified_length _).trans hj).le,
      modified_several hjm]
    change a.delta s (ordinary j) + a.delta t (ordinary j) = _
    rw [he j hj hjm,add_neg_cancel]

theorem modified_rich (l : Ly) : a.Rich modified l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two modified_two
  by_cases hm : Several l
  · exact a.rich_several h hm
  exact a.rich_one h hm

include a in
/-- Independence for modified Lyndon coordinates. -/
theorem modified_independent :
    AlgebraicIndependent ℚ (fun l => A (modified l)) :=
  a.independent id Function.injective_id a.modified_rich

/-! ## Deductions -/

include a

open IntermediateField in
theorem generators_Q : AlgebraicIndependent ℚ generators := by
  apply (a.modified_independent.comp _ generatorLy_bijective.1).replace_singletons
  intro i
  obtain ⟨c,hc,he⟩ := a.kz.generator_eq i
  apply mem_acl.mp
  apply le_acl
  change A (modified (generatorLy i)) ∈ _
  have eq : A (modified (generatorLy i)) = (c : ℂ)⁻¹ * generators i := by
    rw [he,zsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hc),one_mul]
  rw [eq]
  exact mul_mem (inv_mem (intCast_mem _ _)) (mem_adjoin_simple_self ℚ (generators i))

theorem generators_qbar : AlgebraicIndependent qbar generators :=
  a.generators_Q.algebraicClosure

theorem basis : HoffmanBasis :=
  ⟨(a.kz.hoffSpans ℚ).basis a.generators_Q, (a.kz.hoffSpans qbar).basis a.generators_qbar⟩

end Actor

open IntermediateField

theorem HoffmanBasis.assemblyStep : ActorAssembly → HoffmanBasis := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.basis

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_CurvePeriodFoundations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Curve Period Foundations -/

section

theorem OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled :
    OAI.NumberTheory.Transcendence.Curves.FreeLine :=
  @OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Proofs_HoffmanBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hoffman Basis -/

section

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assemblyStep_s841
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.Perfect.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Drive.Closure.assembled_s841)
    (@OAI.NumberTheory.Transcendence.Curves.CoverReadyQual.assembled_s841)
    (@OAI.NumberTheory.Transcendence.LoopD.DQual.assembled_s841)

theorem OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis :=
  @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.HoffmanBasis.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly.assembled)
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_HoffmanBasis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Hoffman basis and its free generators -/

section

local notation "ℚ̄" => algebraicClosure ℚ ℂ

namespace OAI.NumberTheory.Transcendence.MixedTate

theorem Hoffman.hoffman_basis : Hoffman.HoffmanBasisOver ℚ ∧ Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.HoffmanBasis.assembled

theorem Hoffman.hoffman_basis_alg_oai : Hoffman.HoffmanBasisOver ℚ̄ :=
  Hoffman.hoffman_basis.2

end OAI.NumberTheory.Transcendence.MixedTate
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg_oai := @OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg_oai
