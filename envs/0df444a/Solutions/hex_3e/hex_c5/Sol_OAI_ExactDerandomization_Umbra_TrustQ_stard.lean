-- Prove2me | solution 1 for OAI.ExactDerandomization.Umbra.TrustQ.stard
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:55.30942+00:00
-- url     : https://prove2.me/submissions/584a6f38-7cd9-4b31-9dc4-da2f72964a56

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Rat
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Set.Piecewise
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Relation
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.Compare
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Real
import Definitions.hex_43.hex_b7.Def_ExactDerandomization
import Definitions.hex_66.hex_2e.Def_OAIQ527L000

section
-- module Solutions.OAIQ527.Logspace_AffineSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite averages, affine spectral gaps, and fourth-moment sampling estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Scalar cutoffs. Piecewise using only arithmetic and min/max. We
use fourth moments (instead of eighth), hence fourth-root flatness.
-/
namespace ExactDerandomization.Analysis
noncomputable section

lemma fourth_nn (x) : 0≤ fourth x := Real.sqrt_nonneg _
lemma fourth_four {x : ℝ} (h : 0≤x) : fourth x^4=x := by
  rw [fourth,show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h]

lemma unit_mem (x) : in01 (smooth x) := by unfold in01 smooth; grind

lemma unit_ic : Ic 1 smooth := by intro x y h; unfold smooth; grind

lemma exp4inc {x y : ℝ} (hx : in01 x) (hy : in01 y) (h : x≤y) :
    x^4 ≤ y^4 ∧ y^4-x^4≤4*(y-x) := by
  have hv : y-x≥0 := by linarith
  refine ⟨pow_le_pow_left₀ hx.1 h _,?_⟩
  have H : y^3+y^2*x+y*x^2+x^3≤4 := calc
    _ ≤ (1:ℝ)^3+1^2*1+1*1^2+1^3 := by obtain ⟨_,_⟩:=hx; obtain ⟨_,_⟩:=hy; gcongr
    _ = _ := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right H hv]

lemma icUnitFour : Ic 4 (fun x=>smooth x^4) := by
  intro x y h
  obtain ⟨e,t⟩ := unit_ic x y h
  obtain ⟨s,r⟩ := exp4inc (unit_mem x) (unit_mem y) e
  exact ⟨s,by dsimp <;> linarith⟩

lemma fade_low {x : ℝ} (h : x≤1/2) : fade x=(smooth (2*x)^4)/2 := by
  have hg : 1≤2*(1-x) := by linarith
  have ht : smooth (2*(1-x))=1 := by unfold smooth; grind
  unfold fade; rw [ht]; ring
lemma fade_symm (x : ℝ) : fade (1-x) = 1-fade x := by
  simp only [fade,sub_sub_cancel]
  ring

lemma fade_ic : Ic 8 fade := by
  intro x y e
  obtain ⟨h1,h2⟩ := icUnitFour (2*x) (2*y) (by linarith)
  obtain ⟨h3,h4⟩ := icUnitFour (2*(1-y)) (2*(1-x)) (by linarith)
  dsimp at *; unfold fade; constructor <;> linarith
lemma fade_bot {x : ℝ} (h : x≤0) : fade x=0 := by
  rw [fade_low (by linarith)]
  have e : 2*x≤0 := by linarith
  simp [smooth,e]
lemma fade_top {x : ℝ} (h : 1≤x) : fade x=1 := by
  have := fade_symm x
  rw [fade_bot (by linarith)] at this; linarith
lemma fade_mem (x) : in01 (fade x) := by
  rcases le_total x 0 with h|h
  · simp [fade_bot h,in01]
  rcases le_total 1 x with e|e
  · simp [fade_top e,in01]
  constructor
  · simpa only [fade_bot (le_refl _)] using (fade_ic 0 x h).1
  · simpa only [fade_top (le_refl _)] using (fade_ic x 1 e).1

lemma rising_bot {a b x : ℝ} (h:a<b) (e:x≤a) : rising a b x=0 :=
  fade_bot (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) (sub_nonneg.2 (le_of_lt h)))
lemma rising_top {a b x : ℝ} (h:a<b) (e:b≤x) : rising a b x=1 :=
  fade_top (by apply (le_div_iff₀ (sub_pos.2 h)).mpr; linarith)
lemma rising_mem (a b x) : in01 (rising a b x) := fade_mem _

lemma shoulder_bot {A W x} (h:0<W) (he:x≤A) : shoulder A W x=0 := by
  have ht : (x-A)/W≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [shoulder,smooth,ht,show x-A-W≤0 from by linarith]

lemma fourth_mul {x y : ℝ} (h : 0≤x) : fourth (x*y)=fourth x*fourth y := by
  simp only [fourth, Real.sqrt_mul h,Real.sqrt_mul (Real.sqrt_nonneg x)]

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α : Type}

lemma rank_nn (s : Finset α) (f : Vals α) (K) : 0≤ rank s f K :=
   Finset.le_max' _ _ (rkSet_zero s f K)

lemma rank_gt {s : Finset α} {f : Vals α} {K v} (h : 0≤v) :
     v < rank s f K ↔ K < (s.filter (fun i=> v<f i)).card := by
   classical
   let r:=rank s f K
   constructor
   · intro h1
     have he := rank_member s f K
     rw [rkSet,Finset.mem_insert] at he
     rcases he with e|e
     · linarith
     · apply lt_of_lt_of_le (Finset.mem_filter.mp e).2
       apply Finset.card_le_card
       intro i hi
       obtain ⟨e,h⟩ := Finset.mem_filter.1 hi
       exact Finset.mem_filter.mpr ⟨e,lt_of_lt_of_le h1 h⟩
   · intro he
     let u := s.filter (fun i=> v<f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine lt_of_lt_of_le hg (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_ge {s : Finset α} {f : Vals α} {K v} (h : 0<v) :
     v ≤ rank s f K ↔ K < (s.filter (fun i=> v≤f i)).card := by
   classical
   constructor
   · intro e
     have he := rank_member s f K
     rw [rkSet,mem_insert] at he
     rcases he with he|he
     · linarith
     apply lt_of_lt_of_le (mem_filter.1 he).2 (card_le_card ?_)
     intro i hi
     obtain ⟨hi,hk⟩ := mem_filter.mp hi
     exact mem_filter.2 ⟨hi,e.trans hk⟩
   · intro he
     let u:=s.filter (fun i=>v≤f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine hg.trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_le {s : Finset α} {f : Vals α} {K v} (h : 0≤v) (e : ∀ i∈s, f i≤v) :
    rank s f K ≤ v := by
  classical
  by_contra! H
  have hk := (rank_gt h).1 H
  have he : (s.filter fun i=>v<f i).Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le hk)
  obtain ⟨i,hi⟩ := he
  exact (not_lt_of_ge (e i (mem_filter.1 hi).1)) (mem_filter.1 hi).2

lemma rank_compare {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, f i - g i ≤ c) : rank s f K-rank s g K ≤ c := by
  by_contra! hs
  have ht := rank_nn s g K
  have h0 : 0 ≤ c+rank s g K := by linarith
  have hv := (@rank_gt _ s f K _ h0).mp (by linarith)
  apply (lt_irrefl (rank s g K))
  apply (rank_gt ht).mpr
  apply lt_of_lt_of_le hv (card_le_card ?_)
  intro i hi; obtain ⟨hi,hx⟩ := mem_filter.1 hi
  exact mem_filter.2 ⟨hi,by linarith [e i hi]⟩

lemma rank_lip {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, |f i - g i| ≤ c) : |rank s f K-rank s g K| ≤ c := by
  rw [abs_le']; constructor
  · exact rank_compare h (fun i hi=> (abs_le'.mp (e i hi)).1)
  · rw [neg_sub]; exact rank_compare h fun i hi=> by have := (abs_le'.mp (e i hi)).2; linarith

end
end ExactDerandomization.Analysis

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityHierarchy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Strictly forward substochastic matrices and the hierarchy of probability rewards.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma gate_shut {z : ℝ} (h:0<z) (v) (e:2*eta z≤v) : gate z v=0 := by
  unfold gate; rw [rising_top _ e]; simp
  unfold eta; linarith

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

variable {n : ℕ} [Fact n.Prime]

lemma rzero (t) (h:t≤delta) : light t=0 := rising_bot (by norm_num [delta,A]) h

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

namespace Prize

variable (n : ℕ) [Fact n.Prime]

lemma par (H : Prize) (k) : (H.iterate n k).P.p=H.P.p := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

end Prize
end
end ExactDerandomization.Hie

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityAtoms
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Rank cutoffs, bounded row atoms, and their Lipschitz estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Analysis
noncomputable section

lemma clip_bounds {a b} (h:a≤b) (x) : a≤ clip a b x ∧ clip a b x≤b := by unfold clip; grind
lemma sandwich {u a b:ℝ} (h:-u≤a) (e:b≤u) (x) :
    clip a b (sat u x)=clip a b x := by unfold sat clip; grind

lemma Lip.raise {a b f} (h : Lip a f) (e:a≤b) : Lip b f :=
   fun x y=> le_trans (h x y) (mul_le_mul_of_nonneg_right e (abs_nonneg _))

lemma Frag.raise {c f} (h : Frag c f) {b} (hb:c≤b) : Frag b f := by
  refine ⟨h.one.trans hb,h.nn,fun x=>(h.ub x).trans hb,h.lip.raise hb,fun x=>?_⟩
  calc f (sat b x) = _:= (h.flat _).symm
       _ = f (sat c x) := by
            unfold sat
            rw [show clip (-c) c (clip (-b) b x)=clip (-c) c x from sandwich (by linarith) hb x]
       _ = _:=h.flat x

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma cut_low {x : ℝ} (h:x≤1/2) : cut x=0 := rising_bot (by norm_num) h

lemma sw_bot {x k} (h:x≤1/2) : sw k x=0 := by rw [sw,cut_low h]; ring
lemma rate0 : rate 0=1 := by norm_num [rate]
lemma cap_hi (P) : 16 ≤ cap P := by unfold cap; linarith
lemma bfrag_low (P k l i) {d} (h:d≤1/2) :
    bfrag P k l i d=0 := by
  have e: tone P d=1/2:=by unfold tone clip; rw [max_eq_left h,min_eq_right (by linarith [cap_hi P])]
  rw [bfrag,e,sw_bot (le_refl _)]; ring

lemma Qc_low {P x} (h:x≤A) : Qc P x=0 := by
  exact shoulder_bot (by norm_num [A]) (show clip 0 (cap P) x ≤ A by
    unfold clip; have : (0:ℝ)≤A:=by norm_num [A]
    exact (min_le_right ..).trans (max_le this h))

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma zp : 0 < zeta := by norm_num [zeta,small,delta,A]
lemma dp : 0 < delta := by norm_num [delta,A]

lemma within_den (x) : 1/2 ≤ den x ∧ den x ≤ 1 := by
  have hp:=zp
  have h:=clip_bounds (a:=zeta/2) (b:=zeta) (by linarith) x
  unfold den; constructor
  · rw [le_div_iff₀ hp]; linarith [h.1]
  · rw [div_le_iff₀ hp]; linarith [h.2]

lemma TS.nn {z C f} (h : TS z C f) x r q : 0≤ f.eval x r q :=
  mul_nonneg (mul_nonneg (h.start.nn x) (h.row.nn r)) (h.quo.nn q)
lemma TS.base {z C f} (h : TS z C f) x r q :
    fourth (f.eval x r q)=fourth (f.start x)*fourth (f.row r)*fourth (f.quo q) := by
  unfold Trio.eval; rw [fourth_mul (mul_nonneg (h.start.nn x) (h.row.nn r)),
    fourth_mul (h.start.nn x)]
lemma TS.flat {z C f} (h : TS z C f) x r q :
    f.eval (sat C x) (sat C r) (sat C q)=f.eval x r q := by
  simp only [Trio.eval,h.start.flat,h.row.flat,h.quo.flat]
lemma TS.rootub {z C f} (h : TS z C f) x r q : fourth (f.eval x r q) ≤ C^3 := by
  rw [h.base]
  have hh:=h.row.one
  have he:=mul_le_mul (h.start.ub x) (h.row.ub r) (fourth_nn _) (by linarith)
  exact (mul_le_mul he (h.quo.ub q) (fourth_nn _) (by positivity)).trans_eq (by ring)

lemma TS.extend {f t c d} (h:TS t c f) (e:c≤d) : TS t d f :=
  ⟨h.start.raise e,h.row.raise e,h.quo.raise e,h.shut,h.off,h.full⟩

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

namespace Blob

lemma thin {S S' : Domain} {u : Blob} {K} {b c : ℝ} (h : S' ⊆ S) (hc : 0 ≤ c) (hb:c < b)
    (hi : ∀ i∈S', b ≤ (u.ts i).1 ∧ u.rk S K ≤ c) :
    S'.card ≤ K := by
  by_contra! he
  obtain ⟨i,hh⟩ := card_pos.mp (lt_of_le_of_lt K.zero_le he)
  let v:=fun i=>(u.ts i).1
  have ht : S' ⊆ S.filter (fun i=> b ≤ v i) :=
     fun j hk=>mem_filter.2 ⟨h hk,(hi j hk).1⟩
  have hs := (@rank_ge _ S v K b (lt_of_le_of_lt hc hb)).mpr
                        (lt_of_lt_of_le he (card_le_card ht))
  exact (not_le_of_gt hb) (le_trans hs (le_trans (le_max_left ..) (hi i hh).2))

lemma expose_subset (S) (t) (g) (b) : expose t g b S ⊆ S := by
  unfold expose; split <;> apply filter_subset

lemma has_room {t} {g u S K} (hg : acc g u S K t) (he:0<t) {b} {i} (h : i∈expose t g b S) :
    (u.ts i).1 > (if b then t/6 else t/3) ∧
       u.rk S K < (if b then t/50 else t/200) := by
    obtain ⟨p,q⟩:=hg
    obtain ⟨h1,h2⟩:=abs_le.1 (p i (expose_subset _ _ _ _ h))
    obtain ⟨h3,h4⟩:=abs_le.1 q
    cases b <;>
      (simp only [expose,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,mem_filter] at h ⊢
       obtain ⟨-,a,b'⟩:=h
       constructor <;> linarith)

lemma protects {t} {g u S K} (hg : acc g u S K t) (he:0<t) {b} {i} (h : i∈expose t g b S) :
    u.val S K (suppT t b) i = 1 := by
  obtain ⟨ha,hb⟩:= has_room hg he h
  cases b <;> (
    simp only [ite_false, if_false,ite_true, if_true,Bool.false_eq_true,val,suppT,Trio.eval] at *
    rw [rising_top (by linarith) (le_of_lt ha), rising_bot (by linarith) (le_of_lt hb)]
    ring)

lemma exposure_count {t} {g u S K} (hg : acc g u S K t) (he:0<t) (b) :
    (expose t g b S).card ≤ K := by
  refine thin (u:=u) (b:=t/6) (c:=t/50) (expose_subset ..) (by linarith)
                    (by linarith) (fun i h=>?_)
  obtain ⟨p,q⟩:=has_room hg he h
  cases b <;> (simp only [ite_false, if_false,ite_true, if_true,Bool.false_eq_true] at *; constructor <;> linarith)

lemma exposed_main {t} {g u S K} (hg : acc g u S K t) (he:0<t) {i} (hi:i∈S)
    (v) {f} (hp : ∀ x≤t/2,f x=0)
    (hh : u.val S K (mainT t f v) i≠0) : i∈expose t g false S := by
  have e1 : t/2 < (u.ts i).1 := by
     by_contra! h
     apply hh
     simp [mainT,val,Trio.eval,hp _ h]
  have e2 : rk S K u<2*eta t := by
     by_contra! h
     apply hh
     simp [mainT,val,Trio.eval, gate_shut he _ h]
  obtain ⟨h1,h2⟩:=abs_le.1 (hg.1 i hi)
  obtain ⟨h3,h4⟩:=abs_le.1 hg.2
  unfold eta at e2
  exact mem_filter.mpr ⟨hi,by linarith,by linarith⟩

lemma exposed_supp {t} {g u S K} (hg : acc g u S K t) (he:0<t) {i} (hi:i∈S)
    (hh : u.val S K (suppT t false) i≠0) : i∈expose t g true S := by
  have e1 : t/4 < (u.ts i).1 := by
    by_contra! h; apply hh; unfold val
    simp only [suppT,Bool.false_eq_true,ite_false, if_false,Trio.eval]
    rw [rising_bot (by linarith) h]; ring
  have e2 : u.rk S K < t/100 := by
    by_contra! h; apply hh; unfold val
    simp only [suppT,Bool.false_eq_true,ite_false, if_false,Trio.eval]
    rw [rising_top (by linarith) h]; ring
  obtain ⟨h1,h2⟩:=abs_le.1 (hg.1 i hi)
  obtain ⟨h3,h4⟩:=abs_le.1 hg.2
  exact mem_filter.mpr ⟨hi,by linarith,by linarith⟩

lemma missing_baseline {t} {g u S K} (hg : acc g u S K t) (he:0<t) (b) {i}
     (hh : (u.ts i).1=u.base) : i∉expose t g b S := by
  intro h
  obtain ⟨p,q⟩:=has_room hg he h
  have hA : u.base≤u.rk S K:=le_max_right ..
  cases b <;> simp at p q <;> linarith

end Blob
end
end ExactDerandomization.At

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionBounds
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Row compression, shutdown thresholds, and accumulated approximation error.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Scalar, entry and row helpers for the full-array compression. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

/- scalar helpers -/
lemma maxnear {x a y b t : ℝ}
    (h:|x-y| ≤ t) (e:|a-b|≤t) : |max x a-max y b| ≤ t := by
  rw [abs_le] at *
  grind
lemma minnear {x a y b t : ℝ}
    (h:|x-y| ≤ t) (e:|a-b|≤t) : |min x a-min y b| ≤ t := by
  rw [abs_le] at *
  grind
lemma absnear {x y t : ℝ} (h : |x-y|≤t) : |(|x|-|y|)|≤t := by
  exact le_trans (abs_abs_sub_abs_le ..) h
lemma addnear {x x' y y' a b:ℝ} (h : |x-x'|≤a) (e : |y-y'|≤b) :
    |x+y-(x'+y')|≤a+b := by
   rw [show x+y-(x'+y')=(x-x')+(y-y') by ring]
   exact (abs_add_le ..).trans (add_le_add h e)
lemma subnear {x x' y y' a b:ℝ} (h : |x-x'|≤a) (e : |y-y'|≤b) :
    |(x-y)-(x'-y')| ≤ a+b := by
   have hi : |(-y)-(-y')| ≤ b := by rw [show -y - -y'=-(y-y') by ring,abs_neg]; exact e
   simpa only [sub_eq_add_neg] using addnear h hi
lemma sat_near {x y a b c d:ℝ} (h:|x-y| ≤ c) (e:|a-b|≤d) :
    |sat a x-sat b y| ≤ c+d := by
   have ha:=abs_nonneg (a-b); have hy:=abs_nonneg (x-y)
   have hc : 0 ≤ c := le_trans hy h
   have hd : 0≤d := le_trans ha e
   have he := show |a-b| ≤ c+d by linarith
   apply minnear he
   apply maxnear _ (le_trans h (by linarith))
   rw [show -a - -b=-(a-b) by ring,abs_neg]; exact he
lemma sat_id {x u:ℝ} (h:|x|≤u) : sat u x=x := by
   obtain ⟨h,e⟩:=abs_le.1 h; simp [sat,clip,h,e]
lemma sat_eq_min {x u:ℝ} (h: -u ≤ x) : sat u x = min u x := by simp [sat,clip,h]
lemma sat_abs {x u:ℝ} (h:0≤u) : |sat u x| = min u |x| := by
   rcases le_total 0 x with h0|h0
   · have he := le_trans (neg_nonpos.2 h) h0
     rw [sat_eq_min he,abs_of_nonneg (le_min h h0),abs_of_nonneg h0]
   rw [abs_of_nonpos h0]; unfold sat clip
   rw [min_eq_right (max_le (by linarith) (by linarith))]
   rw [abs_of_nonpos (max_le (by linarith) h0)]; grind
lemma sat_between {x u:ℝ} (h : 0≤u) : min 0 x ≤ sat u x ∧ sat u x≤ max 0 x := by
   unfold sat clip; grind
lemma sat_add {r h d x y : ℝ} (hh:|d|+r≤h) (he : sat h x=sat h y) (hg: 0 ≤ r) :
    sat r (x+d)=sat r (y+d) := by
   unfold sat clip at he
   have h1:=le_abs_self d; have h2:=neg_le_abs d
   unfold sat clip
   grind

lemma ht_clp {p r} (h:0 ≤ r) : ht (clp r p) = min r (ht p) := by
   simp only [clp,ht,sat_abs h]; grind
lemma near_ht {v w c} (h:near c v w) : |ht v-ht w| ≤ c := maxnear (absnear h.1) (absnear h.2)
lemma ht_near (x : ℝ) (p : Pt) : ht p≤x ↔ near x p 0 := by simp [ht,near]
lemma near_self {c p} (h:0 ≤ c) : near c p p := by simp [near,h]
lemma near_le {v w c d} (h:near c v w) (e:c≤d) : near d v w := ⟨h.1.trans e,h.2.trans e⟩
lemma near_add {v w p q c d} (h:near c v w) (e:near d p q) :
    near (c+d) (v+p) (w+q) := ⟨addnear h.1 e.1,addnear h.2 e.2⟩
lemma near_sub {v w p q c d} (h:near c v w) (e:near d p q) :
    near (c+d) (v-p) (w-q) := ⟨subnear h.1 e.1,subnear h.2 e.2⟩
lemma ht_add (p q) : ht (p+q)≤ ht p+ht q := by
   have e := near_add ((ht_near (ht p) p).1 le_rfl) ((ht_near (ht q) q).1 le_rfl)
   rw [add_zero] at e; exact (ht_near ..).2 e
lemma suit_self (S B b) (h : 0≤b) : suit S b B B := ⟨by simpa,fun _ _=>near_self h⟩
lemma suit0 {S v w} (h : suit S 0 v w) :
   v.base=w.base ∧ ∀ i∈S, v.ts i=w.ts i := by
   constructor
   · have := h.1
     exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
   intro i hi
   have ⟨hx,hy⟩:=h.2 i hi
   exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))))
            (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))))
lemma suit_rk {S b v w} (h:suit S b v w) (K : ℕ) :
    |v.rk S K-w.rk S K|≤b :=
   maxnear (rank_lip (le_trans (abs_nonneg _) h.1) (fun i hi=>(h.2 i hi).1)) h.1

lemma rank_min {α : Type} (S : Finset α) (f : α→ ℝ) (K u) (h:0≤ u) :
   rank S (fun i=>min u (f i)) K=min u (rank S f K) := by

  have he1:=rank_nn S f K; have he2:=rank_nn S (fun i=>min u (f i)) K
  have he3 := le_min h he1
  rcases lt_trichotomy (rank S (fun i=>min u (f i)) K) (min u (rank S f K)) with hs|hs|hs
  · let r:=rank S (fun i=>min u (f i)) K
    have ht := (rank_gt he2).mp (lt_of_lt_of_le hs (min_le_right ..))
    have hh : r < u := lt_of_lt_of_le hs (min_le_left ..)
    refine False.elim (lt_irrefl r ((rank_gt he2).mpr ?_))
    simpa only [lt_min_iff,show rank S (fun i=>min u (f i)) K < u from hh,true_and]
  · exact hs
  · apply False.elim
    let v:=min u (rank S f K)
    have he := (rank_gt he3).mp hs
    rcases le_total u (rank S f K) with h|h
    · rw [min_eq_left h] at he; simp at he
    · rw [min_eq_right h] at he
      refine lt_irrefl _ ((rank_gt he1).mpr (lt_of_lt_of_le he (card_le_card ?_)))
      intro i hi; obtain ⟨hi,hh⟩:=mem_filter.mp hi
      exact mem_filter.2 ⟨hi,lt_of_lt_of_le hh (min_le_right ..)⟩

lemma rank_sat {α : Type} (S : Finset α) (f : α→ℝ) (K u) (h:0≤u) :
   rank S (fun i=> sat u (f i)) K = min u (rank S f K) := by
  unfold sat clip; rw [rank_min S _ K u h]
  have he : rank S (fun i=>max (-u) (f i)) K=rank S f K := by
    have hl:= rank_nn S f K; have hv :=rank_nn S (fun i=>max (-u) (f i)) K
    have hk (v) (he:0≤v) (i) : (v< max (-u) (f i))=(v<f i) := by grind
    rcases lt_trichotomy (rank S (fun i=>max (-u) (f i)) K) (rank S f K) with he|he|he
    · refine False.elim (lt_irrefl _ ((rank_gt hv).mpr ?_))
      simp_rw [hk _ hv]; exact (rank_gt hv).mp he
    · exact he
    · have hu := (rank_gt hl).mp he
      simp_rw [hk _ hl] at hu
      exact False.elim (lt_irrefl _ ((rank_gt hl).mpr hu))
  rw [he]

end
end ExactDerandomization.Buf

end

section

/-! Row update with thresholds capped at 4. While the gate is below
permanent shutdown this cap has no effect on the exceptional representation;
the actual calculation can use a buffered shutdown test emptying its real
slots on detecting u > 2. Our analysis uses the full map before that emptying. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Params
variable (p : Params)

lemma U_nn (v : Blob) : 0 ≤ p.U v := by unfold U; have :=rank_nn p.S (fun i=> ht (v.ts i)) p.n; grind
lemma U_four (v : Blob) : p.U v ≤ 4 := min_le_left ..
lemma U_old {v : Blob} (h : v.base ≤ 4) : v.base ≤ p.U v := by unfold U; grind
lemma Z_w (v : Blob) : p.U v≤p.Z v∧ p.Z v≤3*p.U v ∧ p.Z v≤4 := by
  have h:=p.U_nn v; have e:=p.U_four v
  unfold Z; grind
lemma Z_nn (v : Blob) : 0≤p.Z v := (p.U_nn v).trans (p.Z_w v).1

lemma offbase {v : Blob} {i} (h : 3*p.U v ≤ ht (v.ts i)) :
    (p.push v).ts i=v.ts i := by
   have h1:=p.U_nn v; obtain ⟨h2,h3,-⟩:=p.Z_w v; let z:=line (p.Z v)
   let m:=ht (v.ts i)
   have hx : ht (-z)=p.Z v := by simp [ht,z,p.Z_nn]
   have e : ht (v.ts i-z)≤ m+3*p.U v := by
      rw [sub_eq_add_neg]
      apply le_trans (ht_add _ _)
      rw [hx]; linarith
   have hh : ht (v.ts i-z) ≤7*max 0 (ht (v.ts i)-2*p.U v) := by
      unfold m at e; have H:=le_max_right 0 (ht (v.ts i)-2*p.U v)
      linarith
   obtain ⟨a,b⟩:=max_le_iff.mp hh
   have ht : clp (7*max 0 (ht (v.ts i)-2*p.U v)) (v.ts i-z)=v.ts i-z :=
        Prod.ext (sat_id a) (sat_id b)
   unfold push; change z+clp _ (_-z)=_
   rw [ht]; abel

lemma middle {v : Blob} {i} :
    Between (p.Z v) ((p.push v).ts i).1 (v.ts i).1 ∧
     Between 0 ((p.push v).ts i).2 (v.ts i).2 := by
   let u:=7*max 0 (ht (v.ts i)-2*p.U v)
   have h : 0 ≤ u := by dsimp [u] <;> positivity
   have H (x b : ℝ) : Between b (b+sat u (x-b)) x := by
      have := sat_between (x:=x-b) h; unfold Between
      grind
   exact ⟨H _ _,H _ _⟩

lemma U_near {v w b} (h:suit p.S b v w) :
    |p.U v-p.U w|≤b := by
   have hs : 0≤b := le_trans (abs_nonneg _) h.1
   apply minnear (by simpa)
   apply maxnear (by simpa)
   apply maxnear h.1
   exact rank_lip hs fun i hi=>near_ht (h.2 i hi)
lemma Z_near {v w b} (h:suit p.S b v w) :
    |p.Z v-p.Z w|≤ 3*b := by
   have hs : 0≤b := le_trans (abs_nonneg _) h.1
   have hu:=p.U_near h
   apply minnear (by simp <;> linarith)
   apply maxnear (by linarith)
   apply minnear (le_trans (suit_rk h _) (by linarith))
   rw [← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ)≤3 by norm_num)]
   linarith
lemma smooth_push {v w b} (h:suit p.S b v w) :
    suit p.S (30*b) (p.push v) (p.push w) := by
   have hu:=p.U_near h; have hz:=p.Z_near h
   have hs : 0≤ b:=le_trans (abs_nonneg _) h.1
   refine ⟨le_trans hz (by linarith),fun i hi=>?_⟩
   have he:=h.2 i hi
   have htt := near_ht he
   let r (v:Blob):=7*max 0 (ht (v.ts i)-2*p.U v)
   have hr : |r v-r w|≤21*b := by
     have h1 : |2*p.U v-2*p.U w|≤2*b := by rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num)]; linarith
     have h2 := subnear htt h1
     have h3 := maxnear (show |(0:ℝ)-0|≤b+2*b by simp; linarith) h2
     unfold r; rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num)]
     linarith
   have hh : near (3*b) (line (p.Z v)) (line (p.Z w)) := ⟨hz,show |(0:ℝ)-0|≤3*b from by simp; linarith⟩
   have hl := near_sub he hh
   have hq := near_add hh (show near (b+3*b+21*b)
                            (clp (r v) (v.ts i-line (p.Z v)))
                            (clp (r w) (w.ts i-line (p.Z w))) from
                                  ⟨sat_near hl.1 hr,sat_near hl.2 hr⟩)
   exact near_le hq (by linarith)

end Params

lemma strike_U (p : Params) (v : Blob) (L : ℝ) (hh:4≤L) :
    p.U (struck L v)=p.U v := by
   unfold Params.U struck; have hL : 0≤L := by linarith
   simp_rw [ht_clp hL,rank_min _ _ _ L hL]; grind

lemma strike_rk (S : Domain) (K) (v : Blob) (L) (h : v.base≤L) (hh:0≤L) :
    (struck L v).rk S K = min L (v.rk S K) := by
   unfold struck Blob.rk clp; simp_rw [rank_sat _ _ _ _ hh]; grind

lemma strike_Z (p : Params) (v : Blob) (L) (hh:12≤L) (h:v.base≤4) :
    p.Z (struck L v)=p.Z v := by
   unfold Params.Z
   rw [strike_U p v _ (by linarith),strike_rk _ _ _ _ (by linarith) (by linarith)]
   have he := p.U_four v; grind

lemma strike_push (p : Params) (v : Blob) (L) (hh:12≤L) (h:v.base≤4) :
    struck L (p.push v)= p.push (struck L v) := by
   have he:=strike_U p v L (by linarith)
   have hZ := strike_Z p v L hh h
   have hu:=p.U_four v
   have H (i) : clp L ((p.push v).ts i)=(p.push (struck L v)).ts i := by
      have h0 : 0≤L:=by linarith
      rcases le_total (3*p.U v) (ht (v.ts i)) with hv|hv
      · rw [Params.offbase p hv,Params.offbase p]
        · rfl
        rw [he]
        change 3*p.U v≤ht (clp L (v.ts i))
        rw [ht_clp h0]; exact le_min (by linarith) hv
      obtain ⟨hx,hy⟩:=max_le_iff.mp hv
      have hg1 : |(v.ts i).1|≤L := by linarith
      have hg2 : |(v.ts i).2|≤L := by linarith
      have hg : (struck L v).ts i=v.ts i := Prod.ext (sat_id hg1) (sat_id hg2)
      rw [show (p.push (struck L v)).ts i=(p.push v).ts i from ?_]
      · obtain ⟨h1,h2⟩:=Params.middle p (v:=v) (i:=i)
        obtain ⟨h1a,h1b⟩:=h1; obtain ⟨h2a,h2b⟩:=h2
        obtain ⟨hp,hp'⟩:=abs_le.1 hg1; obtain ⟨hq,hq'⟩:=abs_le.1 hg2
        obtain hh' :=p.Z_nn v; obtain hh'' := (p.Z_w v).2.2
        exact Prod.ext (sat_id (by rw [abs_le]; grind)) (sat_id (by rw [abs_le]; grind))
      dsimp only [Params.push]; rw [he,hZ,hg]
   cases H1:struck L (p.push v) with
   | mk base ts =>
     cases H2:p.push (struck L v) with
     | mk b f =>
       have h1 : base=b := calc
         _ = (struck L (p.push v)).base := by rw [H1]
         _ = (p.push (struck L v)).base := hZ.symm
         _ = b := by rw [H2]
       have h2 : ts=f := calc
         _ = (struck L (p.push v)).ts := by rw [H1]
         _ = (p.push (struck L v)).ts := funext H
         _ = _:= by rw [H2]
       rw [h1,h2]
lemma strike_val {theta C f} {v:Blob} (h:TS theta C f) (S : Domain) (K i L) (he:C≤L)
    (hh:v.base≤L) :
    (struck L v).val S K f i=v.val S K f i := by
   have hg:= h.extend he
   have hl:=h.start.one
   unfold Blob.val
   rw [strike_rk _ _ _ _ hh (by linarith)]
   have hk : sat L (v.rk S K)=min L (v.rk S K) := sat_eq_min (by
      unfold Blob.rk; have :=rank_nn S (fun i=>(v.ts i).1) K; grind)
   rw [← hk]; exact hg.flat _ _ _

/-- At gate-close baseline, any arrays represent zero row outputs. -/
lemma closed {theta C f} {v:Blob} (h:TS theta C f) (he : theta/40 ≤ v.base)
   (S : Domain) (K i) : v.val S K f i=0 := by
   unfold Blob.val Trio.eval
   rw [h.off (v.rk S K) (he.trans (le_max_right ..))]; ring

end
end ExactDerandomization.Buf

end

section

/-! Compression run, preloss and beginning of the comparison. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Run
variable (r : Run)
lemma mid_succ (i) : r.mid (i+1)=(r.pm i).push (r.enter i) := rfl

lemma base_mid (i) : 0≤(r.mid i).base ∧ (r.mid i).base≤4 := by
  cases i with
  | zero=>simp [mid]
  | succ i=>exact ⟨Params.Z_nn ..,(Params.Z_w ..).2.2⟩

end Run
end
end ExactDerandomization.Buf

end

section

/-! Clamped row run. Since U is capped, the actual row is allowed a
shutdown test, discarding the real slots upon detecting U>1. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

lemma suit_idem (S : Domain) (v : Blob) (L R : ℝ) (he:L≤R) :
    suit S 0 (struck L (struck R v)) (struck L v) := by
   refine ⟨by change |v.base-v.base|≤0; simp, fun i hi=>?_⟩
   have hh (p:Pt) : clp L (clp R p)=clp L p := by apply Prod.ext <;> exact sandwich (by linarith) he _
   change near _ (clp L (clp R _)) _
   rw [hh]; exact near_self le_rfl

lemma suit0_trans {S u v w} (h:suit S 0 u v) (e:suit S 0 v w) : suit S 0 u w := by
   obtain ⟨hb,ht⟩:=suit0 h; obtain ⟨he,hf⟩:=suit0 e
   refine ⟨by rw [hb,he]; simp,fun i hi=>?_⟩
   rw [ht _ hi,hf _ hi]; exact near_self le_rfl
lemma suit0_symm {S u v} (h:suit S 0 u v) : suit S 0 v u := by
   obtain ⟨hb,ht⟩:=suit0 h
   refine ⟨by rw [hb]; simp,fun i hi=>?_⟩
   rw [ht _ hi]; exact near_self le_rfl

namespace Run
variable (r : Run)
lemma actual_push (R kap i) : r.actual R kap (i+1)=r.taken i (r.actual R kap i) (R i) (kap i) := rfl
lemma actual_base (R kap i) :
 (r.actual R kap (i+1)).base=(r.pm i).Z (r.shifted i (r.actual R kap i)) := by
   rw [r.actual_push]; unfold taken; split <;> rfl
lemma actual_closed (R kap i) :
   0≤(r.actual R kap i).base ∧ (r.actual R kap i).base≤4 := by
   cases i with
   | zero=>exact r.base_mid _
   | succ i=>rw [r.actual_base]; exact ⟨Params.Z_nn ..,(Params.Z_w ..).2.2⟩

lemma cross_zero {L H i v w} (h:suit r.S 0 (struck H v) (struck H w))
    (hp : 0≤L) (he:∀ j∈r.S, ht (r.inc i j)+L ≤ H) :
    suit r.S 0 (struck L (r.shifted i v)) (struck L (r.shifted i w)) := by
   refine ⟨h.1,fun j hj=>?_⟩
   have hf := (suit0 h).2 j hj
   have hx := he j hj
   let d:=r.inc i j; change ht d+L≤H at hx
   have ha : sat H (v.ts j).1=sat H (w.ts j).1:=congrArg Prod.fst hf
   have hb : sat H (v.ts j).2=sat H (w.ts j).2:=congrArg Prod.snd hf
   have hg : clp L (v.ts j+d)=clp L (w.ts j+d) :=
      Prod.ext (sat_add (by unfold ht at hx; grind) ha hp) (sat_add (by unfold ht at hx; grind) hb hp)
   change near _ (clp L (v.ts j+d)) (clp L (w.ts j+d))
   rw [hg]; exact near_self le_rfl

lemma next_bridge {R kap i L H} (h: r.bridged H (r.mid i) (r.actual R kap i))
    (hs : 12≤L) (hh : L≤R i) (he:∀ j∈r.S,ht (r.inc i j) + L≤H)
    (hp : kap i=true → 1≤(r.pm i).U (r.shifted i (r.actual R kap i))) :
    r.bridged L (r.mid (i+1)) (r.actual R kap (i+1)) := by
    rcases h with h|⟨h,h'⟩
    · let p:=r.pm i; let v:=r.enter i; let w:=r.shifted i (r.actual R kap i)
      have hz := r.cross_zero h (by linarith) he
      change suit r.S 0 (struck L v) (struck L w) at hz
      have h1:=Params.smooth_push (r.pm i) hz
      have hv : v.base ≤4:=(r.base_mid i).2
      have hw : w.base ≤4:=(r.actual_closed R kap i).2
      rw [← strike_push p v L hs hv, ← strike_push p w L hs hw] at h1
      have hC : suit r.S 0 (struck L (r.mid (i+1))) (struck L (p.push w)) :=
              by rw [mul_zero] at h1; rw [r.mid_succ]; exact h1
      by_cases hd:kap i=true
      · right
        rw [r.actual_base]; change 1≤(r.mid (i+1)).base ∧ 1≤p.Z w
        have hs1 : 1≤p.Z w:=le_trans (hp hd) (p.Z_w w).1
        have hs2 : (r.mid (i+1)).base=p.Z w:=(suit0 hC).1
        rw [hs2]; exact ⟨hs1,hs1⟩
      left
      rw [r.actual_push]; dsimp only [taken]; rw [ite_eq_right hd]
      exact suit0_trans hC (suit0_symm (suit_idem _ _ _ _ hh))
    · right
      rw [r.actual_base,r.mid_succ]
      let p:=r.pm i
      refine ⟨le_trans ?_ (p.Z_w _).1,le_trans ?_ (p.Z_w _).1⟩
      · exact h.trans (p.U_old (v:=r.enter i) (r.base_mid i).2)
      exact h'.trans (p.U_old (v:=r.shifted i (r.actual R kap i)) (r.actual_closed R kap i).2)

theorem clamped {R kap theta C f} (h:TS theta C f) (he:theta≤1)
    (H : ℕ→ℝ) (hb : ∀ j ≤ r.L,C≤ H j ∧12 ≤ H j)
    (hz : ∀ i < r.L,H (i+1)≤R i)
    (hh : ∀ i < r.L,∀ j∈r.S, ht (r.inc i j) + H (i+1) ≤ H i)
    (hp : ∀ i < r.L,kap i=true → 1≤(r.pm i).U (r.shifted i (r.actual R kap i)))
    {i} (hi:i∈r.S) :
   (r.actual R kap r.L).val r.S r.K f i=(r.mid r.L).val r.S r.K f i := by
   have h1 (j) (he:j ≤ r.L) : r.bridged (H j) (r.mid j) (r.actual R kap j) := by
     induction j with
     | zero=> exact Or.inl (suit_self _ _ _ le_rfl)
     | succ j ih=>
       exact r.next_bridge (ih (by omega)) (hb _ he).2
           (hz j he) (hh j he) (hp j he)
   obtain ⟨h2,h3⟩:=hb r.L le_rfl
   rcases h1 r.L le_rfl with hs|⟨hs,hk⟩
   · obtain ⟨hV,ht⟩:=suit0 hs
     have hU:=suit_rk hs r.K
     let L:=H r.L
     have hv : (r.actual R kap r.L).base≤ H r.L := by linarith [(r.actual_closed R kap r.L).2]
     have hw : (r.mid r.L).base≤ H r.L := by linarith [(r.base_mid r.L).2]
     have hg := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hU (abs_nonneg _)))
     rw [← strike_val h _ _ _ L h2 hv,← strike_val h _ _ _ L h2 hw]
     unfold Blob.val; dsimp only [L]; rw [hg,ht _ hi]
   · rw [closed h (show theta/40≤ (r.actual R kap r.L).base from by linarith),
         closed h (show theta/40≤(r.mid r.L).base from by linarith)]

end Run

end
end ExactDerandomization.Buf

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RecursivePrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Measured stack encodings and the realization of recursive programs with simultaneous space bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Measured encodings. `cord` appends with overhead on just the new
piece, not the previously suspended stack. -/
namespace ExactDerandomization.Relay
open Counter

lemma lb_one : lb 1=1 := rfl

end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

export Wire (enc dec)

end ExactDerandomization.Relay

end

section

/-! A local recipe layer, with spans accounting for numerical clock difference.
The allowance gap pays for both immediate structural information and any
overshoot in requested precision. -/
namespace ExactDerandomization.Relay
open Counter

lemma movespan {c d t j h e : ℕ} (u:span c d t j h) (hh:d ≤ e) :
    span c e t j h:= u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)

namespace Lot
variable (l:Lot)

lemma Mane.spots {l c b d q p a y} (h:Mane l c b d q p a y) : l.state c b a ∧ l.state c b y:=
   by induction h <;> grind

lemma Mane.mono {l c b d q p a y} (h:Mane l c b d q p a y) {D}
   (he:c ≤ D) (hp:1 ≤ c) :
     Mane l D b d q p a y := by
   have hs {v:Site} (e:l.state c b v) : l.state D b v:=⟨e.1,span_mono e.2 he hp⟩
   have ht {v t} (e:l.jump c b d v t) : l.jump D b d v t:=⟨e.1,span_mono e.2 he hp⟩
   induction h
   · apply Mane.edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (ht ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hs ‹_›)

theorem Mane.issue {l c b d q p a y} (h:Mane l c b d q p a y) (hb:b=l.book q) (hu:q≤l.F.limit)
   (ht : ∀ x, l.F.meter x=charge c (l.book x).w (l.book x).t) :
     Boots l.x l.F l.P q p a y:= by
   have hs {v:Site} (e:l.state c b v) : l.F.atm q v := by
     refine ⟨hu,e.1,?_⟩
     rw [ht q,← hb]
     obtain ⟨-,he⟩:= e; unfold span charge at *; omega
   have he {v t} (e:l.jump c b d v t) : l.F.pull q v t := by
      obtain ⟨hz,hu⟩:= e
      have hl: (b.w-(l.book t).w)+(l.book t).w=b.w:=by omega
      unfold Fare.pull; rw [ht t,ht q,← hb]; unfold span charge at *
      nlinarith [congrArg (fun w=> c*c*w) hl]
   induction h
   · exact .edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (he ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .lend (by assumption) (hs ‹_›)

end Lot

lemma marked (o h) : mark (enc (o,(h:ℕ)))=o := by simp [mark]
lemma unseats0 (o h) : unseat (enc ((o:ℕ),h))=(h:ℕ) :=by simp [unseat]
lemma holdcap {c C g o} {a : ℕ} {d t j k : ℕ}
   (h:span C d j k (lb a+1)) (e:span c d t j (lb o+1))
   (hh:2*c+C≤g) (hc:1≤ c) (hx:1≤ C) :
     span g d t k (lb (enc (o,a))+1) := by
   have h1:=lax h (m:=1) (show 1*C≤g by omega) hx
   have h2:=lax e (m:=2) (show 2*c≤g by omega) hc
   have he : lb (enc (o,a)) ≤2*lb o+lb a+2:=measure_pair o a
   have hl:= Nat.mul_le_mul_left (g*d) (show C+c≤g by omega)
   unfold span
   nlinarith

namespace Cog
variable (f:Cub Slip ℕ)

lemma hitmark {x q o r} (h:f.f x (q,o)=r) (a:Site) :
     locate f x (q,hold o a)=(r,a):=by simp [locate,hold,marked,unseats0,h]

lemma focus_word {l c w j d r p a y} (h:Lot.Mane l c ⟨w,j⟩ d r p a y)
    {C g o t q} (he:f.f l.x (q,o)=r)
    (hr:span C d t j (lb o+1))
    (hf:d≤w) (hz:2*C+c≤g) (hc:1≤ c) (hu:1≤ C) :
    Lot.Mane l g ⟨w,t⟩ d q (focus f p) (hold o a) (hold o y):= by
   have ha {a : Site} (h:l.state c ⟨w,j⟩ a) : l.state g ⟨w,t⟩ (hold o a):=
      ⟨h.1, holdcap h.2 (movespan hr hf) hz hu hc⟩
   have hs {a q} (h:l.jump c ⟨w,j⟩ d a q) : l.jump g ⟨w,t⟩ d (enc (o,a)) q := by
      refine ⟨h.1,holdcap h.2 (movespan hr ?_) hz hu hc⟩
      have hp :(l.book q).w+d ≤ w:=h.1; dsimp only; omega
   induction h
   · rename_i e ha1 ha2
     apply Lot.Mane.edit _ (ha ha1) (ha ha2)
     simp [locate,hold,e,marked,unseats0,he]
   · rename_i q' e y1 ha1 ha2 h3 h4
     refine Lot.Mane.toss ?_ ?_ (ha ha1) (ha ha2) (hs h3) h4
     all_goals simp only [hold,marked,unseats0,he,e,y1]
   · exact .seq (by assumption) (by assumption)
   · rename_i e h ih
     refine .yes ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h ih
     refine .no ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h h' ih ih'
     refine .more ?_ ih ih'; simp only [guard0,hitmark f he,e]
   · rename_i e h; refine .stop ?_ (ha h); simp only [guard0,hitmark f he,e]

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

variable {α β : Type} [Wire α] [Wire β]

lemma gear_at (f:PT (Lore α) Bool) (h:Kn f) (x q a c) :
   (gear f h).f x (q,Pause a c)=f x (q,a) := by simp [gear,Pause]
lemma etches (f:PT (Lore α) β) (h:Kn f) {l : Lot} {c b d q i j w}
    (hz:f l.x (q,i)=j) (hv:l.state c b (Pause i w)) (hy:l.state c b (Pause j w)) :
    Lot.Mane l c b d q (etch f h) (Pause i w) (Pause j w):=
   .edit (by simp [topNote,Pause,hz]) hv hy

end ExactDerandomization.Relay

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DyadicArithmetic
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Fret.Seats.home _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Redundant dyadic digits, signed arithmetic, and bounded-precision numerical queries.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! signed/word arithmetic -/
namespace ExactDerandomization.Relay
open Counter

variable {α} [Wire α]
lemma Zbound (x:ℤ) {k:ℕ} (h:x.natAbs < 2^k)(hs:1≤k):
    lb (enc x)≤3*k+2:=by
   have hu:lb x.toNat≤k:=modest (by omega) hs
   have hv:lb (-x).toNat≤k:=modest (by omega) hs
   have he:lb (enc x)≤2*lb x.toNat+lb (-x).toNat+2:=bead_small _ _
   omega

end ExactDerandomization.Relay

end

section

/-! Finite-horizon redundant digit contract. -/
namespace ExactDerandomization.Rill
open Relay Counter Finset

lemma safe_d {w V H} (h:Checked w V H){t}(he:t≤H): (dsign w t).natAbs≤6 := by
    have hh := abs_le.1 (h.2 t he)
    have hv : |(dsign w t:ℝ)|≤6:= by
      cases t with
      | zero=>
        simp [dsign,pow_zero] at *
        obtain ⟨ha,hb⟩:=abs_le.1 h.1
        rw [abs_le]; constructor <;>linarith
      | succ t=>
        obtain ⟨ha,hb⟩:=abs_le.1 (h.2 t (by omega)); obtain ⟨hz,hx⟩:=hh
        rw [pow_succ] at hz hx
        simp [dsign,abs_le]; constructor <;> linarith
    have hg := abs_le.1 hv; have ht: -(6:ℤ)≤dsign w t ∧ dsign w t≤ 6:=by exact_mod_cast hg
    omega
lemma slate_le (v:ℤ){k}(h:v.natAbs ≤ k) : enc v≤bead k k:= by
    apply bead_mono <;> omega
namespace Port
variable (p:Port)

lemma alone (hp:p.OK) (t c:ℕ) {x} (_:1 ≤ c)(h:lb x+1 ≤ c*c) :
   p.l.state c ⟨p.w,t⟩ (p.s x):=by
   refine ⟨hp.2.2,?_⟩
   have hu : 1≤p.w:=hp.1.trans_le hp.2.1
   unfold span; dsimp only <;> nlinarith [Nat.mul_le_mul_left (c*c) hu]

lemma stale (hp:p.OK) (t c:ℕ) (h:20 ≤ c):
   p.l.state c ⟨p.w,t⟩ (p.s 0):=p.alone hp t c (by omega) (by rw [lb_zero]; nlinarith)

end Port

lemma sumsign (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i)= w H:=by
   induction H with
   | zero=> simp [dsign]
   | succ H ih=>
      have hu :
          ∑ i∈range (H+1),dsign w i*2^(H+1-i) = w H*2:=by
         rw [← ih,sum_mul]
         apply sum_congr rfl; intro i hi
         have hh:=mem_range.1 hi
         rw [show H+1-i=H-i+1 by omega,pow_succ,mul_assoc]
      rw [sum_range_succ,hu]
      simp [dsign] <;> ring

lemma suffixes (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w (H-i)*(2:ℤ)^i=w H:=by
    rw [← sumsign w H]
    let f(i:ℕ) := dsign w i*(2:ℤ)^(H-i)
    have he : ∑ i ∈ range (H+1), f i=∑ i∈range (H+1),f (H-i):=by

       symm; simpa using sum_range_reflect f (H+1)
    rw [show ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i) =∑ i∈range (H+1),f (H-i) from he]
    apply sum_congr rfl; intro i hi; have hx:= mem_range.1 hi
    simp [f,show H-(H-i)=i by omega]
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven
variable (p:Oven)(a:Port)

lemma bank_step (w:ℕ→Tape) (H x i:ℕ): bank w H x (i+1)= bank w H x i+(2:ℤ)^x*dsign (w i) (H-x):=
   sum_range_succ _ _

lemma ave (w:DW)(H x:ℕ)(b:Bool)(i:ℕ):
    p.perch a w H x b (i+1) = score b (p.perch a w H x b i) (dsign (w b i) (H-x)):=by
   cases b <;> simp [score,perch,plusone,chT,chF,chart,bank_step,add_assoc]

lemma enrol (w:DW)(H x q):
    hoop a.l.x (q,p.chT a w H x (p.labels a true))= p.chF a w H x 0:=rfl
lemma progress (w:DW)(H x q):
    march a.l.x (q,p.chF a w H x (p.labels a false))=p.chT a w H (x+1) 0:=by
   simp [march,chF,chT,chart,evenH,sums,bank,sum_range_succ,pow_succ]
lemma sum_data (w:ℕ→Tape) (n t:ℕ) :
    sums w n t (t+1)=∑ i∈range n,w i t:=by
    rw [sums]; unfold bank; rw [sum_comm]
    refine sum_congr rfl fun j hj=>?_
    simpa [mul_comm] using suffixes (w j) t
lemma finished (w:DW)(H):
   p.chT a w H (H+1) 0= (H+1,2^(H+1),0,
                ∑ i∈range (p.labels a true),w true i H, ∑ i ∈ range (p.labels a false),w false i H):= by
   simp [chT,chart,evenH,sum_data,bank]

namespace Thaw
variable {p a k w F T}(h:p.Thaw a k T w F)
include h
lemma windy {b H i m}(ht:H≤p.ext a T)(hv:m≤p.labels a b):
   |bank (w b) H i m| ≤ 6*(m:ℤ)*2^i:=by
   induction m with
   | zero=> simp [bank]
   | succ m ih=>
     have he:=ih (by omega)
     have hp := safe_d (h.child b m hv).1 (show H-i≤p.ext a T by omega)
     have hm : |dsign (w b m) (H-i)|≤(6:ℤ):= by
       rw [abs_le]; omega
     rw [bank_step]
     apply le_trans (abs_add_le _ _)
     push_cast
     rw [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℤ)^i by positivity)]
     nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℤ)^i by positivity)]

lemma timed {b H i}(ht:H≤p.ext a T):
    |p.evenH a w b H i| ≤ 6*p.labels a b*((2:ℤ)^i-1):=by
    induction i with
    | zero=>simp [evenH,sums]
    | succ i ih=>
      have hh:p.evenH a w b H (i+1) =
         p.evenH a w b H i+bank (w b) H i (p.labels a b):=sum_range_succ _ _
      rw [hh,pow_succ]
      apply le_trans (abs_add_le _ _)
      linarith [h.windy (b:=b) (i:=i) ht le_rfl]

lemma cutL {b H i n}(ht:H≤p.ext a T)(he:n≤p.labels a b):
    lb (enc (p.evenH a w b H i+bank (w b) H i n)) ≤ 3*(5+k*a.d+i)+2:= by
    let m:=p.labels a b
    let v:=p.evenH a w b H i+bank (w b) H i n
    apply Zbound _ _ (by omega)
    have hp: |v|≤12*m*(2:ℤ)^i:= by
       unfold v
       apply (abs_add_le ..).trans
       have hc: (n:ℤ) ≤ m:=by exact_mod_cast he
       have hh: |p.evenH a w b H i|≤6*m*((2:ℤ)^i-1):=h.timed ht
       nlinarith [h.windy (i:=i) ht he,mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℤ)^i by positivity)]
    have hc: v.natAbs ≤ 12*m*2^i:=by
       have hg : ((v.natAbs:ℕ):ℤ)=|v|:=Int.natCast_natAbs v
       exact_mod_cast le_trans hg.le hp
    change v.natAbs < _
    rw [pow_add,pow_add]
    have hz:= h.count b
    change m < _ at hz
    apply hc.trans_lt
    apply Nat.mul_lt_mul_of_pos_right (show 12*m<2^5*2^(k*a.d) by omega) (by positivity)

lemma seed_size {b H i n}(ht:H≤p.ext a T)(hn:n≤p.labels a b):
    lb (enc (p.perch a w H i b n))+1 ≤ 200*(i+k*a.d):= by
   have he:k*a.d≥1:=by have hk:=h.pos; have hh:=h.ht.1; exact Nat.mul_pos (by omega) hh
   have h1:=lb_shift i; have h2:=lb_le_inc i
   have hg:=modest (lt_of_le_of_lt hn (h.count b)) he
   have hi(x y:ℤ) (he1:lb (enc x)≤3*(5+k*a.d+i)+2)(he2:lb (enc y)≤3*(5+k*a.d+i)+2):
          lb (enc ((i,2^i,n,x,y):Comb))+1 ≤ 200*(i+k*a.d):=by
     have hq0:=measure_pair x y
     have hq1:=measure_pair n (x,y)
     have hq2:=measure_pair ((2:ℕ)^i) (n,x,y)
     have hq3:=measure_pair i ((2:ℕ)^i,n,x,y)
     change Relay.measure _+1≤_
     change Relay.measure x≤_ at he1
     change Relay.measure y≤_ at he2
     change Relay.measure ((2:ℕ)^i)=_ at h1
     change Relay.measure i≤_ at h2
     change Relay.measure n≤_ at hg
     omega
   cases b
   · exact hi _ _ (h.cutL ht le_rfl) (h.cutL ht hn)
   exact hi _ _ (h.cutL ht hn) (h.cutL ht (Nat.zero_le _))

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven

namespace Thaw

variable {p:Oven} {a:Port} {k w F T}(h:p.Thaw a k T w F)
include h
omit h in
lemma age {t}(ht:t≤T):p.ext a t≤p.ext a T:= Nat.add_le_add_right ht _

lemma mounted {b T' t i n} (ht:t≤T)(he:T'=p.ext a t)(hi:i≤T'+1) (hn:n≤p.labels a b):
    span (bill k) a.d t (T'-i) (lb (enc (p.perch a w T' i b n))+1):= by
   have hc := h.seed_size (T:=T) (ht:=he ▸ (Oven.Thaw.age (p := p) (a := a) ht)) (i:=i) hn
   have hw:= h.pos; have hs := h.low; have hp:= h.ht.1
   let j:=T'-i
   have hj:j+i ≤ t+k*a.d+1:=by
      unfold j; unfold ext at he; omega
   unfold span bill
   change _ + 500*k*j ≤ _
   have hu:200 ≤500*k:=by omega
   have hl:(500*k)*(k+2) ≤500*k*(500*k):=by nlinarith
   have hz:(500*k)*(k*a.d+1)+200*k*a.d≤(500*k)*(500*k)*a.d:=by
        nlinarith [Nat.mul_le_mul_right a.d hl,Nat.mul_le_mul_left k hp]
   nlinarith [Nat.mul_le_mul_right i hu,Nat.mul_le_mul_left (500*k) hj]
lemma admits {b H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1)(hn:n≤p.labels a b):
    a.l.state (price k) ⟨a.w,t⟩ (a.s (enc (p.perch a w H i b n))) := by
    refine ⟨h.ht.2.2,?_⟩
    have hc0:= h.pos
    have hp:1≤bill k:=by unfold bill; omega
    apply movespan _ h.ht.2.1
    have hs:=span_mono (h.mounted ht he hi hn) (D:=price k) (by unfold price; omega) hp
    unfold span price at *
    dsimp only at *
    omega

omit h in
lemma postcardQ (t): p.era a.l.x (postcard a.info t)=p.ext a t:=by simp [era, postcard,ext]
omit h in
lemma frameon (b:Bool) (H i n:ℕ) : (p.perch a w H i b n).1=i ∧ (p.perch a w H i b n).2.2.1=n:= by
    cases b <;> simp [perch,chT,chF,chart]

lemma frequent (b:Bool) {H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H)(hn:n<p.labels a b):
    a.comp t (price k) (p.per b) (a.s (enc (p.perch a w H i b n)))
                                      (a.s (enc (p.perch a w H i b (n+1)))):= by
   let o:= p.perch a w H i b n
   let z:=p.rel a b n
   let f:=p.scans b
   have hv : z.comp (H-i) k f (z.s 0) (z.s (enc (dsign (w b n) (H-i)))) :=
               (h.child b n hn).2.digits _ ((Nat.sub_le ..).trans (he ▸ (Oven.Thaw.age (p := p) (a := a) ht)))
   let g (b:Bool) :Cub Slip ℕ := ⟨p.pointer b,p.pointerK b⟩
   have hh:p.pointer b a.l.x (postcard a.info t, enc o)=postcard z.info (H-i):= by
      have hr:o.2.2.1=n:=((frameon (p := p) (a := a) (w := w)) b H i n).2
      have hz:o.1=i:=((frameon (p := p) (a := a) (w := w)) b H i n).1
      dsimp only [pointer]; rw [dec_round,hr,hz,(postcardQ (p := p) (a := a)),← he]
      simp [rel,postcard,z]
   have ht1:=h.pos
   have hw:a.comp t (price k) (Cog.focus (g b) (p.scans b))
       (hold (enc o) (z.s 0)) (hold (enc o) (z.s (enc (dsign (w b n) (H-i))))) :=
         Cog.focus_word _ hv hh (h.mounted ht he (Nat.le_trans hi (by omega)) hn.le) h.ht.2.1
           (by unfold price bill; omega) (by omega) (by unfold bill; omega)
   refine .seq ?_ (.seq hw ?_)
   · exact etches _ _ (i:=o) rfl (h.admits ht he (hi.trans (by omega)) hn.le) hw.spots.1
   refine etches _ _ (i:=((enc o,enc (dsign (w b n) (H-i))):ℕ×ℕ))
                  ?_ hw.spots.2 (h.admits ht he (show i ≤ H+1 by omega) hn)
   simp [backq,o, p.ave]

omit h in
lemma testH (b:Bool)(H i n t):
   (gear _ (p.testK b)).f a.l.x (postcard a.info t,Pause (p.perch a w H i b n) a.src)=
                  decide (n<p.labels a b):=by
   rw [gear_at]; simp [test,postcard,((frameon (p := p) (a := a) (w := w)) b H i n).2,labels]

lemma throughoutH {H t i n} (b:Bool)(ht:t≤ T) (he:H=p.ext a t)(hi:i≤H)(hn:n≤p.labels a b):
     a.comp t (price k) (p.throughout b)
       (Pause (p.perch a w H i b n) a.src)
       (Pause (p.perch a w H i b (p.labels a b)) a.src) := by
   induction hn using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(testH (p := p) (a := a) (w := w))]; simp) (h.admits ht he (hi.trans (by omega)) le_rfl)
   | of_succ n hf ih=> exact .more (by rw [(testH (p := p) (a := a) (w := w))]; simp [hf])
                                  (h.frequent b ht he hi hf) ih

lemma followQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H):
   a.comp t (price k) p.coal (Pause (p.chT a w H i 0) a.src) (Pause (p.chT a w H (i+1) 0) a.src):=by
   have hz := h.throughoutH true ht he hi (Nat.zero_le _)
   have hu := h.throughoutH false ht he hi (Nat.zero_le _)
   have hp := h.admits ht he (Nat.succ_le_succ hi) (Nat.zero_le (p.labels a true))
   refine .seq hz (.seq ?_ (.seq hu ?_))
   · exact etches _ _ (p.enrol a w H i _) hz.spots.2 hu.spots.1
   exact etches _ _ (p.progress a w H i _) hu.spots.2 hp

omit h in
lemma icy (H i t):
   (gear _ p.stillK).f a.l.x (postcard a.info t,Pause (p.chT a w H i 0) a.src)=
                       decide (i ≤ p.ext a t):=by
    rw [gear_at]; simp [still,chart,chT,(postcardQ (p := p) (a := a)) t]

lemma gloveQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1):
   a.comp t (price k) p.cold (Pause (p.chT a w H i 0) a.src)
                                  (Pause (p.chT a w H (H+1) 0) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(icy (p := p) (a := a) (w := w)),he]; simp) (h.admits (b:=true) (i:=H+1) (n:=0) ht he le_rfl (Nat.zero_le (p.labels a true)))
   | of_succ i hi ih=> exact .more (by rw [(icy (p := p) (a := a) (w := w)),← he]; simp; omega)
                          (h.followQ (i:=i) ht he (by omega)) ih

lemma finds {H t}(ht:t≤T)(he:H=p.ext a t):
   a.comp t (price k) p.astir (a.s 0) (Pause (p.chT a w H (H+1) 0) a.src):= by
   have hz := h.gloveQ ht he (Nat.zero_le _)
   refine .seq (etches (α:=ℕ) (i:=0) _ _ ?_ (a.stale h.ht t (price k) ?_) hz.spots.1) hz
   · simp [start,chT,chart,evenH,bank,sums]
   · have ht:=h.pos; unfold price bill; omega

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

lemma rangeQ (z:ℤ) : codeQ z≤ 31:=by unfold codeQ; omega
lemma resolve {n m:ℤ} (h: (n-2*m).natAbs ≤ 6) :
    diffd (codeQ n) (codeQ m)= n-2*m:=by
   unfold codeQ diffd; omega
lemma lifting {p c H q w R}(h:p.OK)(hv:100≤ c)(hh:Raised p c H q w)(he:Checked w R H):
     p.Feeds (liftarm q) (powder c) H w R:= by
   have hz(v :ℤ) : lb (codeQ v)+1≤ 8:= by
      have he:=lb_mono (rangeQ v); rw [show lb 31=5 by rfl] at he; omega
   refine ⟨he,⟨fun t ht=>?_⟩⟩
   have hc:c ≤ powder c:=by unfold powder; omega
   have hb : 1 ≤ c:= by omega
   let d:=dsign w t
   have hd: lb (enc d)+1 ≤ powder c * powder c:=by
      have he0:=lb_mono (slate_le _ (safe_d he ht))
      change lb (enc d)≤_ at he0
      have hh:lb capD≤20:=by decide
      change lb (bead 6 6)≤20 at hh
      nlinarith
   have hs(y:ℕ) := p.alone h t (powder c) (x:=y) (by omega)
   apply Lot.Mane.seq ((hh t ht).mono hc hb)
   by_cases hy:t=0
   · subst t
     apply Lot.Mane.yes
     · change (gear highZ highK).f _ (postcard p.info 0,Pause (codeQ (w 0)) p.src)=_
       rw [gear_at]; simp [highZ,postcard]
     · have hx:diffd (codeQ (w 0)) 0=dsign w 0:= by
           have he1:= safe_d he ht
           apply (resolve (n:=w 0) (m:=0) (by simpa [dsign] using he1)).trans
           simp [dsign]
       exact etches _ _ (i:=codeQ (w 0)) hx (((hh _ ht).mono hc hb).spots.2) (hs _ hd)
   · apply Lot.Mane.no
     · change (gear highZ highK).f _ (postcard p.info t,Pause (codeQ (w t)) p.src)=_
       rw [gear_at]; simp [highZ,postcard,hy]
     let G:Cub Slip ℕ:= ⟨_,earlyK⟩
     let a:=codeQ (w t)
     have ho:span 10 p.d t (t-1) (lb a+1):=by
        have hh:=h.1; have hz:=hz (w t)
        unfold span a; omega
     have hs0: p.comp t (powder c) (Cog.focus G q)
                 (hold a (p.s 0)) (hold a (p.s (codeQ (w (t-1))))) := by
       apply Cog.focus_word G (hh (t-1) (by omega)) ?_ ho h.2.1 (by unfold powder; omega) hb (by omega)
       simp [G,postcard,earlier]
     refine .seq ?_ (.seq hs0 ?_)
     · exact etches _ _ (i:=codeQ (w t)) rfl (((hh t ht).mono hc hb).spots.2) hs0.spots.1
     have hv := safe_d he ht
     rw [dsign,ite_eq_right hy] at hv
     exact etches _ _ (i:=((codeQ (w t),codeQ (w (t-1))):ℕ×ℕ)) ((resolve hv).trans (by simp [dsign,hy]))
                       hs0.spots.2 (hs _ hd)

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

namespace Coin

theorem place0 (a b)(h:1≤ b) : v (place a b)=(a:ℝ)/b:=by unfold v place; simp [show b-1+1=b by omega]
@[simp] lemma mul0 (a b):v (mult a b)=v a*v b:=by
    rw [mult,place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v, Nat.cast_mul, Int.cast_mul]; rw [div_mul_div_comm]
@[simp] lemma add0 (a b):v (join a b)=v a+v b:=by
    rw [join, place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v]; push_cast; field_simp
@[simp] lemma inv0 (a):v (inv a)=(v a)⁻¹:=by
   unfold inv; split
   · next he=> simp [he,v,ofZ]
   next he=>
     rw [place0 _ _ (by omega)]
     split
     · next h=>
       have ht: (a.1.natAbs:ℝ)=(a.1:ℝ):= by
          have he:a.1.natAbs=a.1.toNat:=by omega
          rw [he]; exact_mod_cast (show ((a.1.toNat:ℕ):ℤ)=a.1 by omega)
       rw [ht]; simp [v]
     · next h=>
       have ht: (a.1.natAbs:ℝ)=-(a.1:ℝ):= by
          have he:a.1.natAbs=(-a.1).toNat:=by omega
          rw [he]; exact_mod_cast (show (((-a.1).toNat:ℕ):ℤ)=-a.1 by omega)
       rw [ht]; simp only [v]; push_cast; field_simp
lemma low_eq (a b) : low a b=true ↔ v a ≤ v b:=by
   rw [v,v,div_le_div_iff₀ (by positivity) (by positivity),low,decide_eq_true_eq]
   norm_cast

@[simp] lemma min0 (a b):v (minimum a b)=min (v a) (v b):=by
    unfold minimum; split
    · next h=> simp [(low_eq _ _).1 h]
    · next h=> have ht:= low_eq a b; grind
@[simp] lemma max0 (a b):v (maximum a b)=max (v a) (v b):=by
    unfold maximum; split <;> have h:=low_eq a b <;> grind

lemma floorok (a:Coin): (floor0 a:ℝ)≤v a∧ v a ≤ (floor0 a:ℝ)+1:=by
   have h:(0:ℤ)<(a.2+1:ℕ):=by positivity
   have ht : 0<((a.2+1:ℕ):ℝ):=by positivity
   constructor
   · rw [v,le_div_iff₀ ht]
     exact_mod_cast (show floor0 a * ((a.2+1:ℕ):ℤ)≤ a.1 from (Int.le_ediv_iff_mul_le h).mp le_rfl)
   rw [v,div_le_iff₀ ht]
   have hp: a.1 < (floor0 a+1)*((a.2+1:ℕ):ℤ) := (Int.ediv_lt_iff_lt_mul h).mp (by dsimp only [floor0]; omega)
   exact_mod_cast hp.le

end Coin
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset

namespace Meld
variable (p:Meld)
open Oven

variable (a:Port)

lemma profile {T w k F} (h: p.P.Thaw a k T w F) {H} (hz:H≤p.P.ext a T)(b:Bool) :
     |(fp p a w H b).v-tally p a F b| ≤ 2*(p.P.labels a b)/(2:ℝ)^H := by
   let n:=p.P.labels a b
   have he : 0< (2:ℝ)^H:=by positivity
   have hp (j:ℕ) (hi:j<n) : |(w b j H:ℝ)/(2:ℝ)^H-F b j|≤2/(2:ℝ)^H := by
      have h1 := (h.child b j hi).1.2 H hz
      rw [div_sub' (ne_of_gt he),abs_div,abs_of_pos he,div_le_div_iff_of_pos_right he]
      simpa [mul_comm] using h1
   unfold fp tally; rw [Coin.place0 _ _ (Nat.one_le_pow _ _ (by omega))]
   push_cast; rw [sum_div,←sum_sub_distrib]
   calc
     _ ≤ _ := abs_sum_le_sum_abs ..
     _ ≤ ∑ _∈range n,2/(2:ℝ)^H:=sum_le_sum fun j hj=> hp j (mem_range.1 hj)
     _= _ := by simp [n] <;> ring

lemma plugv (w:DW)(t):
   (p.plug a w t).v=2^t*(p.f.f a.l.x (a.info,p.fp a w (p.P.ext a t) true,p.fp a w (p.P.ext a t) false)).v:=by
   let H:=p.P.ext a t
   unfold plug result
   rw [p.P.finished]; dsimp only
   rw [show ((dec (postcard a.info t)):History)=(a.info,t) from Wire.eq _]
   have hm: min (2^(H+1)) (2^t)=2^t:=min_eq_right
                      (Nat.pow_le_pow_right (Nat.zero_lt_two) (by unfold H Oven.ext; omega))
   have hz(h): (2^(h+1))/2=(2:ℕ)^h:=by rw [pow_succ]; omega
   change (Coin.mult (Coin.ofZ ((min (_^(H+1)) (2^t):ℕ):ℤ)) _).v=_
   rw [hm]; unfold fp; simp only [Coin.mul0,Coin.ofv,hz]; norm_cast

theorem recipe {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    Checked (p.out a w) V T := by
   refine ⟨hl.on,fun t ht=>?_⟩
   let H:=p.P.ext a t
   let E:= (2:ℝ)^t
   let D:= (2:ℝ)^H
   let x:=p.fp a w H true
   let y:=p.fp a w H false
   have h1 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) true
   have h2 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) false
   have hu:=hl.ht; have hg:=hl.rate; push_cast at hg
   let M:=(2:ℝ)^p.P.margin.f a.l.x a.info
   let n:ℝ:=p.P.labels a true; let m:ℝ:=p.P.labels a false
   let e:=|x.v-p.tally a F true|; let d:=|y.v-p.tally a F false|
   change e≤ 2*n/D at h1
   change d≤ 2*m/D at h2
   have hv:0<D:=by dsimp [D] <;> positivity
   have he1:1≤ E:=one_le_pow₀ (by norm_num)
   have hm:1≤ M:=one_le_pow₀ (by norm_num)
   have hn:0≤n:=by dsimp [n] <;> positivity
   have hn2:0 ≤ m:=by dsimp [m] <;> positivity
   have hp:D=E*M:=by unfold D H Oven.ext; rw [pow_add]
   change L*4*(n+m+1) ≤ M at hg
   have hh : 2*(n+m)≤D:= by nlinarith [mul_le_mul_of_nonneg_right hu (show 0≤n+m by linarith)]
   rw [le_div_iff₀ hv] at h1 h2
   have hh1:e≤1:=by nlinarith
   have hh2:d≤1:=by nlinarith
   have heq:=hl.met _ _ hh1 hh2
   let Z:=(p.f.f a.l.x (a.info,x,y)).v
   change |Z-V|≤L*(e+d) at heq
   have hr:E*(L*(e+d)) ≤ 1:=by
      have h0: E* (L*(e+d))*D ≤ E*(L*(2*n+2*m)) :=by
          have hx := mul_le_mul_of_nonneg_left
                  (show (e+d)*D≤ 2*n+2*m by linarith)
                  (show 0≤ E*L by apply mul_nonneg <;> linarith)
          nlinarith
      have hx : E*(L*(2*n+2*m)) ≤ D:= le_trans (mul_le_mul_of_nonneg_left
                  (show L*(2*n+2*m)≤ M by nlinarith) (show 0≤E by linarith)) hp.symm.le
      nlinarith
   have heq1:|E*Z-E*V|≤1:=by
        rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤E by linarith)]
        exact (mul_le_mul_of_nonneg_left heq (show 0≤E by linarith)).trans hr
   have hz:=Coin.floorok (p.plug a w t)
   rw [p.plugv] at hz
   let Y:ℝ:=p.out a w t
   change Y ≤ E*Z ∧ E*Z≤Y+1 at hz
   change |Y-E*V| ≤2
   rw [abs_le] at heq1 ⊢; constructor <;> linarith

theorem stream {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    a.Feeds p.cooked (powder (price k)) T (p.out a w) V := by
   have hs:=h.pos
   have hp:100≤price k:=by unfold price bill; omega
   apply lifting h.ht hp _ (p.recipe a h hl)
   intro t ht
   have hz:= h.finds ht rfl
   have hB: lb (codeQ (p.out a w t))+1≤ price k*price k:=by
     have hq:=lb_mono (rangeQ (p.out a w t))
     rw [show lb 31=5 by rfl] at hq; nlinarith
   exact .seq hz (etches _ _ rfl hz.spots.2 (a.alone h.ht t (price k) (by omega) hB))

end Meld
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Analysis Finset

lemma rankN_v (S:Finset ℕ)(p:ℕ→ℕ)(k:ℕ):
   (rankN S p k:ℝ)=rank S (fun i=>(p i:ℝ)) k:=by unfold rankN; exact Classical.choose_spec (existsN S p k)

lemma aboveN {S p k i}:
    i < rankN S p k ↔ k < countgt S p i:= by
   classical
   have h1:= @rank_gt ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (Nat.cast_nonneg _)
   rw [←rankN_v] at h1
   simpa [countgt] using h1
lemma topN {S p k i}(h:0 < i):
    i ≤ rankN S p k ↔ k < countge S p i:= by
   classical
   have h1:= @rank_ge ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (by exact_mod_cast h)
   rw [← rankN_v] at h1
   simpa [countge] using h1

lemma earns {S p k i}(h:emin S p k i):
    p i=rankN S p k∧0 < rankN S p k:=by
    have he: rankN S p k ≤ p i:=le_of_not_gt (mt aboveN.1 (not_lt_of_ge h.2.1))
    have hg: p i ≤ rankN S p k:=(topN h.1).2 h.2.2
    exact ⟨le_antisymm hg he,lt_of_lt_of_le h.1 hg⟩
lemma excels {S p k}(h:0 < rankN S p k):∃ i∈S,emin S p k i:= by
   classical
   let f:=fun j=>(p j:ℝ)
   have hh:=rank_member S f k
   unfold f at hh; rw [← rankN_v] at hh
   rcases mem_insert.1 hh with h1|h1
   · have hz: (0:ℝ)<↑(rankN S p k):=by exact_mod_cast h
     linarith
   obtain ⟨i,hi,e⟩:= mem_image.1 (mem_filter.1 h1).1
   have hk:p i=rankN S p k:= by exact_mod_cast e
   refine ⟨i,hi, hk.symm ▸ h, Nat.le_of_not_lt (by
      rw [← aboveN,hk]
      simp), (topN (hk.symm ▸ h)).1 hk.le⟩

lemma scaled_rank {S:Finset ℕ} {p:ℕ→ℝ}{k:ℕ}{L:ℝ}(h:0<L):
    rank S (fun i=>L*p i) k=L*rank S p k:= by
   classical
   let a:=rank S (fun i=>L*p i) k
   let b:=rank S p k
   have h1:=rank_nn S p k
   have h2:=rank_nn S (fun i=>L*p i) k
   change a=L*b
   by_contra! hx
   rcases lt_or_gt_of_ne hx with ht|ht
   · have hz:a/L<b:=(div_lt_iff₀ h).2 (by linarith)
     have hm:= (rank_gt (div_nonneg h2 h.le)).1 hz
     simp only [div_lt_iff₀ h] at hm
     suffices a<a by linarith
     rw [show a<a↔ k<(S.filter (fun i=>a<L*p i)).card from rank_gt h2]
     simpa only [a,mul_comm L] using hm
   · have dm:L*b<a:=ht
     have hm:= (rank_gt (mul_nonneg h.le h1)).1 dm
     suffices b<b by linarith
     apply (rank_gt h1).mpr
     simpa [h] using hm

lemma clipped_rank (S:Finset ℕ)(p:ℕ→ℝ)(k:ℕ) :
    rank S (fun i=>max 0 (p i)) k=rank S p k:= by
   classical
   let a:=rank S (fun i=>max 0 (p i)) k; let b:=rank S p k
   have h1:0≤a:=rank_nn ..; have h2:0≤b:=rank_nn ..
   by_contra hn
   change a≠b at hn
   rcases lt_or_gt_of_ne hn with he|he
   · have hm:= (rank_gt h1).mp he
     apply (lt_irrefl a)
     apply (rank_gt h1).mpr
     simpa only [lt_max_iff,not_lt.mpr h1,false_or] using hm
   · have e:= show b<a from he
     have hm:= (rank_gt h2).mp e
     apply (lt_irrefl b)
     apply (rank_gt h2).mpr
     simpa only [lt_max_iff,not_lt.mpr h2,false_or] using hm

lemma sweepV {S:Finset ℕ}{f:ℕ→ Tape}{V:ℕ→ℝ}{k H}
    (h:∀ i∈S,Checked (f i) (V i) H):
    Checked (fun t=> (rankN S (fun i=> (f i t).toNat) k:ℤ)) (rank S V k) H:=by
   have hp:=rank_nn S V k
   refine ⟨by rw [abs_of_nonneg hp]; exact rank_le (by norm_num) (fun i hi=> (abs_le.1 (h i hi).1).2),
              fun t ht=>?_⟩
   let a(i):ℝ:=f i t
   have hz:= rank_lip (s:=S) (f:=a) (g:=fun i=>2^t * V i) (K:=k) (show (0:ℝ)≤2 by norm_num)
                (fun i hi=>(h i hi).2 t ht)
   have he : (fun i=>max 0 (a i))=(fun i=> ((f i t).toNat:ℝ)):=by
       ext i; by_cases hk:0≤ f i t
       · rw [max_eq_right (by dsimp [a]; exact_mod_cast hk)]
         dsimp [a]; have hz : ((f i t).toNat:ℤ)=f i t:=by omega
         exact_mod_cast hz.symm
       rw [show (f i t).toNat=0 by omega]
       have hh0 := (show a i ≤ 0 by dsimp [a]; exact_mod_cast (by omega: f i t≤0))
       simp [hh0]
   rw [← clipped_rank S a, he,scaled_rank (by positivity)] at hz
   push_cast
   rw [rankN_v]
   exact hz
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset Analysis
namespace Survey
variable (p:Survey)(a:Port)

namespace Clue
variable {p a c T F w}(h:p.Clue a c T F w)
include h
lemma coal (i j) (hi:i<p.topC a)(hj:j<p.topC a):
    p.light.Thaw (p.nest a i j) c T
                   (fun b _=> if b then w i else w j) (fun b _=> if b then F i else F j):=by
   refine ⟨h.cp,h.ok,Nat.zero_le _,fun b=>?_,fun b l _=>?_⟩
   · have hh:1 ≤ c*a.d:= by have ht:=h.cp; have :=h.ok.1; nlinarith
     change 1< 2^(c*a.d); exact lt_of_lt_of_le (by omega:1< c*a.d+1) (growing _)
   · cases b
     · have hp:p.light.rel (p.nest a i j) false l=p.oper a j:=by
          simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench j hj
     · have hp:p.light.rel (p.nest a i j) true l=p.oper a i:=by simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench i hi
omit h in
lemma tight_exam (A B:ℕ):lb (enc (scrutiny A B))+1≤300:=by
    obtain ⟨a0,a1,a2⟩:=show (scrutiny A B).1≤1 ∧ (scrutiny A B).2.1≤1 ∧ (scrutiny A B).2.2≤32 from by
       unfold scrutiny; have hs := rangeQ (A:ℤ); grind
    generalize he:scrutiny A B=f at *
    rcases f with ⟨x,y,z⟩
    have he:= measure_pair x (y,z); have hf:=measure_pair y z
    change x≤1 at a0; change y≤1 at a1; change z≤32 at a2
    have ht: Relay.measure x≤lb 1:=lb_mono a0
    have hu: Relay.measure y≤lb 1:=lb_mono a1
    have hp:Relay.measure z≤lb 32:=lb_mono a2
    change Relay.measure (x,y,z)+1≤300
    rw [lb_one] at ht hu; rw [show lb 32=6 by rfl] at hp; omega
lemma bite {i j t}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a):
    (p.nest a i j).comp t (Oven.price c) p.fetchOne
            (a.s 0) (Pause (scrutiny (w i t).toNat (w j t).toNat) a.src):=by
   let v: DW:= fun b _ => if b then w i else w j
   have h1:= (h.coal i j hi hj).finds ht rfl
   let z:=p.nest a i j
   apply Lot.Mane.seq h1
   have hp:300≤Oven.price c:=by have he:=h.cp; unfold Oven.price Oven.bill; omega
   refine etches _ _ ?_ h1.spots.2 (z.alone h.ok _ _ ?_ ?_)
   · rw [Oven.finished]
     simp [asses,Oven.labels,light,Oven.ext]
   · omega
   have hc:= tight_exam (w i t).toNat (w j t).toNat
   nlinarith

lemma license0 {i j t s:ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    span (Oven.price c) a.d t t (lb (enc ((i,j,e,s):Hoard))+1):=by
    rcases e with ⟨x,y,z⟩
    change x≤_ at g1; change y≤_ at g2; change z≤_ at g3
    have hl:=h.ok.1; have hp:=h.cp
    have HA:=h.amp
    have hh {t} (h:t≤p.topC a): Relay.measure t≤ c*a.d :=
        modest (h.trans_lt HA) (by nlinarith)
    have ht {p:ℕ}(h:p≤32): Relay.measure p≤6:=lb_mono (y:=32) h
    have hz:=measure_pair x (y,z); have hx:=measure_pair y z
    have hv:=measure_pair (x,y,z) s
    have hm:=measure_pair j ((x,y,z),s)
    have hu:=measure_pair i (j,(x,y,z),s)
    have h1:=hh hi; have h2:=hh hj; have h3:=hh g1; have h4:=hh g2
    have h5:=ht g3; have h6:=ht g4
    unfold span Oven.price Oven.bill
    have he1: Relay.measure ((i,j,(x,y,z),s):Hoard)+1 ≤ 100*(c*a.d+1):=by omega
    change Relay.measure ((i,j,(x,y,z),s):Hoard)+1+_≤_
    nlinarith [Nat.mul_le_mul_right a.d (show 200*c≤2000*c*(2000*c) by nlinarith)]

lemma good0 {i j t s : ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,e,s):Hoard) a.src):= by
   have hz:= h.license0 (t:=t) hi hj g1 g2 g3 g4
   have hp := h.cp
   have ht:=span_mono hz (D:=priceB c) (by unfold priceB; omega)
                           (by unfold Oven.price Oven.bill; omega)
   refine ⟨h.ok.2.2,movespan ?_ h.ok.2.1⟩
   unfold span Pause at *; dsimp only; omega

end Clue
end Survey
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill.Survey
open Relay Counter Finset Analysis

lemma volley (N:ℕ→ℕ)(i j s:ℕ):
   chargeQ (i,j,sec N i j,s) (scrutiny (N i) (N j))=(i,j+1,sec N i (j+1),s):=by
   dsimp only [chargeQ,scrutiny,sec,countgt,countge,residue]
   simp only [swing, Nat.add_one_ne_zero,ite_false, if_false]
lemma sec0 (N:ℕ→ℕ)(i:ℕ):sec N i 0=(0,0,0):=by simp [sec,countgt,countge]
lemma secb (N:ℕ→ℕ)(i j:ℕ):
   (sec N i j).1≤j ∧ (sec N i j).2.1≤j ∧ (sec N i j).2.2≤32:=by
   dsimp only [sec,countgt,countge,residue]
   refine ⟨?_,?_,?_⟩
   · simpa using card_filter_le (range j) (fun x=> N i < N x)
   · simpa using card_filter_le (range j) (fun x=> N i≤N x)
   have he:=rangeQ (N i); grind

namespace Clue
variable {p:Survey} {a:Port} {c:ℕ} { T F w}(h:p.Clue a c T F w)
include h

lemma rootP {i j t s}(hi:i≤p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src):=
    let g:=secb (N w t) i j
    h.good0 hi hj (g.1.trans hj) (g.2.1.trans hj) g.2.2 hs

lemma pollen {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a)(hs:s≤32) :
    a.comp t (priceB c) p.per (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
          (Pause ((i,j+1,sec (N w t) i (j+1),s):Hoard) a.src):=by
   let G:Cub Slip ℕ := ⟨_,passK⟩
   let o:Hoard:=(i,j,sec (N w t) i j,s)
   let v:= scrutiny (N w t i) (N w t j)
   have ht0:=h.bite ht hi hj
   have hh:=secb (N w t) i j
   have hg:=h.cp
   have he:a.comp t (priceB c) (Cog.focus G p.fetchOne) (hold (enc o) (a.s 0))
                                      (hold (enc o) (Pause v a.src)) := by
      apply Cog.focus_word G ht0 ?_ (h.license0 hi.le hj.le (hh.1.trans hj.le) (hh.2.1.trans hj.le) hh.2.2 hs)
                     h.ok.2.1 (by unfold priceB; omega) (by unfold Oven.price Oven.bill; omega)
                                                 (by unfold Oven.price Oven.bill; omega)
      simp [G,passQ,postcard,nest]
   refine .seq (etches _ _ (i:=o) rfl (h.rootP hi.le hj.le hs) he.spots.1) (.seq he ?_)
   exact etches _ _ (i:=((enc o,enc v):ℕ×ℕ)) (by simp [regain,o,v,volley]) he.spots.2 (h.rootP hi.le hj hs)

omit h in
lemma checkplane (t i j e s b):
   (gear _ (p.moreK b)).f a.l.x (postcard a.info t,Pause ((i,j,e,s):Hoard) a.src)=
                    decide ((if b then i else j)<p.topC a):= by
   rw [gear_at]; simp [moreB,topC,postcard]
lemma field0 {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.comp t (priceB c) p.pane (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
                     (Pause ((i,p.topC a,sec (N w t) i (p.topC a),s):Hoard) a.src):=by
   induction hj using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP hi.le le_rfl hs)
   | of_succ j hj ih=> exact .more (by rw [(checkplane (p := p) (a := a))]; simp [hj]) (h.pollen ht hi hj hs) ih
omit h in
lemma carr (t i):car p a w t i≤32:= by
    unfold car; split <;> first | omega|exact le_trans (rangeQ _) (by omega)
omit h in
lemma intensity {i t}(hi:i<p.topC a):
    p.totalize a.l.x (postcard a.info t,i,p.topC a,sec (N w t) i (p.topC a), car p a w t i)=
           (i+1,0,sec (N w t) (i+1) 0,car p a w t (i+1)):=by
   classical
   let Q(j):Prop:= emin (range (p.topC a)) (N w t) (p.targetK a) j
   have hn:p.topC a≠0:=by omega
   rw [sec0]; unfold totalize; simp only [postcard,dec_round,sec,ite_eq_right hn]
   by_cases ht:Q i
   · obtain ⟨h1,h2,h3⟩:=ht
     have he: car p a w t (i+1)=codeQ (N w t i):=by
         unfold car; rw [ite_eq_left ⟨i,by omega,show Q i from ⟨h1,h2,h3⟩⟩, (earns (show Q i from ⟨h1,h2,h3⟩)).1]
     simp only [residue,show N w t i≠0 by omega,ite_false, if_false,he]; simp_all [targetK]
   · have he: car p a w t (i+1)=car p a w t i:=by
       have hl : (∃ j < i+1,Q j) ↔ ∃ j < i,Q j:=by
          constructor
          · rintro ⟨j,e,h⟩; refine ⟨j,?_ ,h⟩
            have hg : j ≠ i:=fun h0=>by subst j; contradiction
            omega
          rintro ⟨j,e,h⟩; exact ⟨j,by omega,h⟩
       unfold car; simp_rw [show (∃ j < i+1,emin ..) ↔ _ from hl]
       simp [Q]
     unfold Q emin targetK at ht
     rw [he]; unfold residue; grind

lemma stream0 {t i}(ht:t≤T)(hi:i≤p.topC a):
    a.comp t (priceB c) p.bulb (Pause ((i,0,sec (N w t) i 0,car p a w t i):Hoard) a.src)
         (Pause ((p.topC a,0,sec (N w t) (p.topC a) 0,car p a w t (p.topC a)):Hoard) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP le_rfl (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t _))
   | of_succ i hi ih=>
     have hp:=h.field0 ht hi (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t i)
     refine .more (by rw [(checkplane (p := p) (a := a))]; simp [hi]) (.seq hp (etches _ _ ((intensity (p := p) (a := a) (w := w)) hi) hp.spots.2 ih.spots.1))
                   ih

lemma tasked :
    a.Feeds p.poll (powder (priceB c)) T
       (fun t=> (rankN (range (p.topC a)) (N w t) (p.targetK a):ℤ)) (rank (range (p.topC a)) F (p.targetK a)):= by
    have hp: 100≤priceB c:=by have hg:=h.cp; unfold priceB Oven.price Oven.bill; omega
    apply lifting h.ok hp
    · intro t ht
      have he := h.stream0 ht (Nat.zero_le _)
      have hx: car p a w t (p.topC a)=codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)):= by
         unfold car
         split <;> first | rfl|
           next hh=>
              generalize hA:rankN (range (p.topC a)) (N w t) (p.targetK a)=r
              by_cases hz : 0 < r
              · rw [← hA] at hz; obtain ⟨i,hi,hk⟩:=excels hz; exact (hh ⟨_,mem_range.1 hi,hk⟩).elim
              rw [show r=0 by omega]; rfl
      refine .seq (etches _ _ (i:=0) ?_ (a.stale h.ok t (priceB c) (by omega)) he.spots.1)
              (.seq he (etches _ _ hx he.spots.2 ?_))
      · simp [car,sec0,zeroQ]
      apply a.alone h.ok t (priceB c) (by omega)
      have ht : lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))≤lb 31:=lb_mono (rangeQ _)
      rw [show lb 31=5 by rfl] at ht
      change lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))+1 ≤ _
      nlinarith
    exact sweepV (fun i hi=>(h.bench i (mem_range.1 hi)).1)
end Clue
end ExactDerandomization.Rill.Survey

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded query programs with explicit scratch space and finite-margin guarantees.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! cost calculus for prefix recipes. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
lemma unit1 (d):1 ≤ unitB d:=one_le_pow₀ (by norm_num)
lemma mass1(r d):1 ≤ massB r d:= unit1 _
lemma mass0(r d):0< massB r d:= by unfold massB; positivity
lemma swellB {c d:ℕ}(h:1 ≤ d) : (c:ℝ)< massB c d:= by
    have h1: c<2^c:=by have he:=growing c; omega
    have hh:= lt_of_lt_of_le h1
            (Nat.pow_le_pow_right Nat.zero_lt_two (show c  ≤  c*d by nlinarith))
    unfold massB; exact_mod_cast hh
lemma mass_mul (r k d):massB (r+k) d=massB r d*massB k d:=by unfold massB; rw [add_mul,pow_add]
lemma mass_mono {r k:ℕ}(h:r ≤ k)(d:ℕ):massB r d ≤ massB k d:=by
    unfold massB; gcongr ;norm_num

lemma amplitude {p:Port} {c T i f v}(h:Ears p c T i f v): |v| ≤  massB i p.d:= by
    obtain ⟨w,h,-⟩:=h
    obtain ⟨hb,-⟩:=h
    rw [abs_div,abs_of_pos (mass0 ..),div_le_one (mass0 ..)] at hb
    exact hb
lemma fewer {p:Port}{f c H w F}(h:p.Feeds f c H w F){D T}(he:1 ≤ c)(hk:c  ≤ D)(hv:T ≤  H):
    p.Feeds f D T w F :=
   ⟨⟨h.1.1,fun t hi=>h.1.2 t (hi.trans hv)⟩,
       ⟨fun t hi=>(h.2.digits t (hi.trans hv)).mono hk he⟩⟩
lemma counted {p:Port}{k}(h:Align p k)(i):
    (amount k i p.l.x p.info:ℝ)=massB i p.d:=by
    rw [amount,h.2.2,massB,Nat.mul_comm,pow_mul]; push_cast; rfl
lemma scalen {p:Port}{k}(h:Align p k)(i):(scaleC k i p.l.x p.info).v=massB i p.d:=by
    rw [scaleC,Coin.ofv]; push_cast; exact counted h i

namespace Bid

variable (p:Bid)

lemma behold {x y:ℝ}{d :ℕ}(s:0< d) (e i j o:ℕ) (u:p.Fit e i j)
    (he:|x| ≤ massB i d)(ht:|y| ≤ massB j d)
    {a b:ℝ}(hi:|a-x/massB i d| ≤ 1)(hk:|b-y/massB j d| ≤ 1):
       |p.truef (a*massB i d) (b*massB j d)/massB o d - p.truef x y/massB o d|  ≤
          massB (e+i+j) d*(|a-x/massB i d|+|b-y/massB j d|):=by
    let I:=massB i d; let J:=massB j d
    have hh1:=mass0 i d; have hh2:=mass0 j d
    let v:= |a-x/I|; let w:=|b-y/J|
    have h1: |a*I-x|=I*v:=by
       unfold I v; rw [show a*I-x=I*(a-x/I) from by unfold I; field_simp]
       rw [abs_mul,abs_of_pos hh1]
    have h2: |b*J-y|=J*w:= by
       have he':b*J-y=J*(b-y/J):=by unfold J; field_simp
       rw [he',abs_mul]; exact congrArg (fun t=> t*w) (abs_of_pos hh2)
    have ha: |a*I|  ≤ 2*I := by
       change v ≤ 1 at hi; change 0<I at hh1; change |x| ≤ I at he
       have hh:= abs_add_le (a*I-x) x
       rw [sub_add_cancel] at hh; nlinarith
    have hb:|b*J| ≤ 2*J:=by
       change w ≤ 1 at hk; change 0<J at hh2; change |y| ≤ J at ht
       have hh:= abs_add_le (b*J-y) y; rw [sub_add_cancel] at hh; nlinarith
    have hz:=u.sturdy s ha hb (le_trans he (by linarith)) (le_trans ht (by linarith))
    rw [←sub_div,abs_div,abs_of_pos (mass0 o d)]
    apply le_trans (div_le_self (abs_nonneg _) (mass1 o d))
    apply le_trans hz
    rw [h1,h2, mass_mul,mass_mul]
    have ht : 1 ≤ I:= mass1 ..; have hp:1 ≤ J:=mass1 ..
    change massB e d*(I*v+J*w)  ≤  massB e d*I*J*(v+w)
    rw [show massB e d*I*J*(v+w)=massB e d*(I*J*(v+w)) by ring]
    apply mul_le_mul_of_nonneg_left _ (mass0 e d).le
    have hv:0 ≤ I*v:=mul_nonneg (by unfold I; positivity) (abs_nonneg _)
    have hx0:0 ≤ J*w:=mul_nonneg (by unfold J; positivity) (abs_nonneg _)
    nlinarith

end Bid

end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

namespace Doop

lemma down_clip (x y:ℝ) : |(max x 1)⁻¹-(max y 1)⁻¹| ≤ |x-y| := by
   let a:= max x 1; let b:=max y 1
   have ha:1  ≤  a:=le_max_right ..
   have hb:1 ≤  b:=le_max_right ..
   have he:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp
   have hv : |b-a| ≤ |x-y|:=by
      unfold b a; grind
   change |a⁻¹-b⁻¹| ≤ _
   rw [he,abs_div,abs_of_nonneg (show 0≤a*b by nlinarith)]
   exact le_trans (div_le_self (abs_nonneg _) (by nlinarith)) hv
lemma legit (p:Doop)(i j):p.ration.Fit (fast i j) i j:=by
   refine ⟨fun a b=>?_,fun {d} he {x y z t} hx hy hz ht=>?_⟩
   · cases p <;> simp [ration,gate,val,sub_eq_add_neg]
   let I:=massB i d; let J:=massB j d; let K:=massB (fast i j) d
   have h1:1 ≤ I:=mass1 ..; have h2:1 ≤ J:=mass1 ..
   have hu:2 ≤ massB 2 d:=le_of_lt (by simpa using swellB (c:=2) he)
   have hi : 2*I  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*I ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   have hj : 2*J  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*J ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   let a:=|x-z|; let b:=|y-t|
   have ha:0 ≤ a:=abs_nonneg _; have hb:0 ≤ b:=abs_nonneg _
   have hg:a+b ≤ K*(a+b):=by nlinarith
   cases p
   · change |x+y-(z+t)| ≤ K*(a+b); rw [show _-_=x-z+(y-t) by ring]; exact (abs_add_le ..).trans hg
   · change |x-y-(z-t)| ≤ K*(a+b); rw [show _-_=x-z-(y-t) by ring]; exact (abs_sub _ _).trans hg
   · change |x*y-z*t| ≤ K*(a+b)
     have he1:|x-z| *|y| ≤ a*K:=mul_le_mul_of_nonneg_left (hy.trans hj) ha
     have he2:|y-t| *|z| ≤ b*K:=mul_le_mul_of_nonneg_left (hz.trans hi) hb
     rw [show x*y-z*t=(x-z)*y+(y-t)*z by ring]
     apply le_trans (abs_add_le ..)
     rw [abs_mul,abs_mul]; nlinarith
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · exact (down_clip x z).trans ((le_add_of_nonneg_right hb).trans hg)

lemma geom (p:Doop) (i j d:ℕ) (h:0<d) {x y:ℝ}
   (hx: |x| ≤ massB i d)(hy:|y| ≤ massB j d):
   |p.val x y| ≤ massB (fast i j) d:=by
   let I:=massB i d; let J:=massB j d
   let K:=massB 2 d
   have hs:2 ≤ K:=le_of_lt (by simpa [K] using swellB (c:=2) h)
   have hi:1 ≤ I:=mass1 ..; have hj:1 ≤ J:=mass1 ..
   unfold fast; rw [mass_mul, mass_mul]
   change |p.val x y| ≤ I*J*K
   change |x| ≤ I at hx; change |y| ≤ J at hy
   have hu := mul_le_mul_of_nonneg_left hs (show 0≤I*J by nlinarith)
   have hh: |x|+|y| ≤ I*J*K:=by nlinarith
   cases p
   · exact (abs_add_le ..).trans hh
   · exact (abs_sub ..).trans hh
   · change |x*y| ≤ _; rw [abs_mul]
     nlinarith [mul_le_mul hx hy (abs_nonneg _) (show 0 ≤ I by linarith)]
   · refine le_trans ?_ hh; simp [val,min_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · refine le_trans ?_ hh; simp [val,max_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · change |(max x 1)⁻¹| ≤ _
     have hc:1  ≤  max x 1:=le_max_right ..
     rw [abs_inv,abs_of_nonneg (by linarith)]
     exact le_trans (inv_le_one_of_one_le₀ hc) (by nlinarith)

end Doop

namespace Brick

lemma each0 (p:Knob)(f:Cub CoinQuery Coin)(i:ℕ)(s:Port)(H)(ha:Align s p)
   (hl:Live s p H){v}(hv:(f.f s.l.x (s.info,s.src)).v=v)
   (he:|v| ≤ massB i s.d):
   s.Feeds (solo p f i) (powder 100) H (tapeR p f i s) (v/massB i s.d):=by
   apply lifting ha.1 (by omega)
   · intro t ht
     refine .edit rfl (s.stale ha.1 t _ (by omega)) (s.alone ha.1 t 100 ?_ ?_)
     · omega
     have h1:=lb_mono (rangeQ (tapeR p f i s t))
     rw [show lb 31=5 by rfl] at h1; omega
   refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 he,
              fun t ht=>?_⟩
   let u:=tapeR p f i s t
   have hg:=Coin.floorok (center p f i s.l.x (postcard s.info t,0,s.src))
   have hz : 2^t  ≤  p.store.f s.l.x s.info:= le_trans (Nat.pow_le_pow_right Nat.zero_lt_two ht) hl
   let g:= center p f i s.l.x (postcard s.info t,0,s.src)
   change (u:ℝ) ≤ g.v ∧ g.v ≤ (u:ℝ)+1 at hg
   have hp:g.v=(2:ℝ)^t*(v/massB i s.d):=by
       unfold g center; simp only [postcard,Wire.eq,Coin.mul0,Coin.ofv,Coin.inv0,hv,scalen ha,
                div_eq_mul_inv]; push_cast
       rw [min_eq_right (by exact_mod_cast hz)]
   rw [hp] at hg
   rw [abs_le]; unfold u at hg; constructor <;>linarith

end Brick
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Lyric

lemma cost_hi {p:Lyric}{c:ℕ}(hc:1 ≤ c):1 ≤ p.cost c:= by
   have hp (i:ℕ): 1 ≤ powder i:=by unfold powder; omega
   cases p with
   | solo=> exact hp _
   | use=> exact hc
   | duet=> exact hp _
   | heap b=> cases b <;> exact hp _

lemma Lethe.bnd {p c T s f V}(h:Lethe p c T s f V):
    |V|  ≤  massB f.weight s.d:= by
   induction h with
   | byear he=> exact amplitude he
   | played _ _ hb=> exact hb
   | doo _ _ _ he _ _=> exact he
   | @little s q f V b h he hg ih=>
     let X:=massB f.weight s.d
     have hp:0 ≤ X:= (mass0 ..).le
     have hi (i:ℕ)(e:i∈q.S s):|V i| ≤ X:=ih i e
     cases b
     · rw [ite_eq_right (by simp),abs_of_nonneg (rank_nn ..)]; exact rank_le hp
                              (fun i e=>le_trans (le_abs_self _) (hi _ e))
     · simp only [weight,ite_true, if_true]
       refine le_trans (abs_sum_le_sum_abs ..) ?_
       apply le_trans (b:=∑ i ∈ q.S s,X) (sum_le_sum hi)
       simp only [Branch.S, sum_const,card_range,nsmul_eq_mul]
       have hr:(q.n.f s.l.x s.info:ℝ)< massB q.e s.d:=by unfold massB; exact_mod_cast he
       rw [mass_mul]
       unfold X at *; nlinarith

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
namespace Bid
variable(p:Bid)
lemma fixedjoint {s:Port}{k i j o e c H f g V X w b} (h: Align s k) (he:p.Fit e i j) (hc:1 ≤  c)
   (h1:s.Feeds f c (H+(e+i+j+6)*s.d) w (V/massB i s.d))(h2:s.Feeds g c (H+(e+i+j+6)*s.d) b (X/massB j s.d))
   (hv:|p.truef V X| ≤ massB o s.d) :
   let q:=p.uPair k i j o e f g
   s.Feeds q.cooked (powder (Oven.price (joinCost e i j c))) H (q.out s (fun t _=> if t then w else b)) (p.truef V X /massB o s.d):= by
   have ha:=amplitude (p:=s) (v:=V) (f:=f) (i:=i) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨w,h1⟩; have hb:=amplitude (p:=s) (v:=X) (f:=g) (i:=j) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨b,h2⟩
   let d:=s.d; have hd:1 ≤ s.d:=h.1.1
   let q:=p.uPair k i j o e f g
   let f0:Rill.EV:=fun t _=> if t then V/massB i d else X/massB j d
   let g0:Rill.DW:=fun t _=> if t then w else b
   let C:=joinCost e i j c
   have hC:C≥100∧ c ≤ C:=by unfold C joinCost; omega
   have hM : q.P.margin.f s.l.x s.info=(e+i+j+6)*s.d:=by simp [q,uPair,h.2.1]
   have he0:q.P.Thaw s C H g0 f0:=by
      refine ⟨hC.1,h.1,?_,?_,?_⟩
      · rw [hM]; unfold C joinCost; exact Nat.mul_le_mul_right s.d (by omega)
      · intro b; change 1<2^(C*s.d); have hz:=growing (C*s.d); nlinarith
      intro b i hi; cases b
      · have hu: q.P.scans false=g:=by simp [q,uPair]
        rw [hu, Oven.ext,hM]; exact fewer h2 hc hC.2 le_rfl
      · have hu:q.P.scans true=f:=by simp [q,uPair]
        rw [hu,Oven.ext,hM]; exact fewer h1 hc hC.2 le_rfl
   have hl : q.Lip s (massB (e+i+j) s.d) (p.truef V X/massB o s.d) f0:=by
      refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 hv,
           mass1 ..,?_,fun x y hs hz=>?_⟩
      · rw [hM]; let n:=e+i+j
        change massB n s.d*4*3 ≤ massB (n+6) s.d
        rw [mass_mul n 6]; have hh : 12  ≤ massB 6 s.d:=by
           unfold massB
           calc
              (12:ℝ)  ≤  2^(6:ℕ):=by norm_num
              _ ≤ _:=pow_le_pow_right₀ (by norm_num) (by omega)
        have hp:=mass0 n s.d; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      · have hx:q.tally s f0 true=V/massB i s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        have ht:q.tally s f0 false=X/massB j s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        rw [hx] at hs; rw [ht] at hz; rw [hx,ht]
        simp only [q,uPair,remote,Coin.mul0,Coin.inv0,he.goodC,scalen h,← div_eq_mul_inv]
        exact behold _ hd _ _ _ _ he ha hb hs hz
   exact q.stream s he0 hl
end Bid
namespace Branch
variable (p:Branch)

lemma leased {s:Port}{V H c i f w}(h:p.Faith s i V c H f w)(hc:1 ≤ c)(ho:s.OK):
    s.Feeds (p.bowl f).poll (powder (Survey.priceB (c+p.e+100))) H
       (fun t=> (rankN (p.S s) (fun j=>(w j t).toNat) (p.key s):ℤ)) ((rank (p.S s) V (p.key s))/massB i s.d):=by
   classical
   let u:=p.bowl f
   let W:= fun (j:ℕ)=> V j/massB i s.d
   have hz : u.Clue s (c+p.e+100) H W w:= by
      refine ⟨by omega,ho,?_ ,fun j hj=>fewer (h.tick j (mem_range.2 hj)) hc (by omega) le_rfl⟩
      apply h.cheaply.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
      gcongr; omega
   let v:=massB i s.d
   have hs:rank (p.S s) W (p.key s)=rank (p.S s) V (p.key s)/v:=by
      have hm:W=(fun j=>v⁻¹*V j):=funext fun _=> by unfold v W; ring
      rw [hm,scaled_rank (by unfold v; positivity)]; ring
   rw [← hs]; exact hz.tasked
lemma poems {s:Port}{V H c i f k tapes}
   (h:p.Faith s i V c (H+p.reserve*s.d) f tapes)(hc:1 ≤ c)(ho:Align s k) :
   let u:=p.collect f k i
   s.Feeds u.cooked (powder (Oven.price (p.foldC c))) H (u.out s (fun _ j=>tapes j)) ((∑ j∈p.S s, V j)/massB (i+p.e) s.d):=by
   classical
   let u:=p.collect f k i
   let C:=p.foldC c
   let o:=i+p.e
   let D:=massB i s.d
   let B:=massB o s.d
   have hA:0<D:=mass0 i s.d
   have hB:0<B:=mass0 o s.d
   let W:Rill.EV:= fun b j=> V j/D
   have hk:C≥p.reserve∧C≥100∧ c ≤  C:=by unfold C reserve foldC; omega
   have hN(q:Bool) : u.P.labels s q  ≤  p.n.f s.l.x s.info := by cases q <;> simp [Oven.labels,u,collect]
   let w:DW:=fun _ j=>tapes j
   have hw(b:Bool)(j) (ht:j<u.P.labels s b): (u.P.rel s b j).Feeds (u.P.scans b) c (H+p.reserve*s.d) (w b j) (W b j):=
            h.tick j (mem_range.2 (ht.trans_le (hN b)))
   have he0:u.P.margin.f s.l.x s.info=p.reserve*s.d:= by
         simp [u,collect,reserve,ho.2.1]
   have he:u.P.Thaw s C H w W:=by
      refine ⟨hk.2.1,ho.1,by rw [he0]; exact Nat.mul_le_mul_right _ hk.1,?_,?_⟩
      · intro b; apply lt_of_le_of_lt (hN b)
        apply h.cheaply.trans_le
        exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (by unfold C foldC; omega))
      intro b i h; unfold Oven.ext; rw [he0]; exact fewer (hw b i h) hc hk.2.2 le_rfl
   let m:=p.n.f s.l.x s.info
   let v:=∑ j∈p.S s, V j
   have hi(Den):0 < massB Den s.d:= mass0 ..
   have hb:B=D*massB p.e s.d:= mass_mul ..
   have hr:m < massB p.e s.d:= by unfold massB; exact_mod_cast h.cheaply
   have hl : u.Lip s 1 (v/B) W:=by
     refine ⟨?_,le_rfl,?_,fun x y hx hy=>?_⟩
     · rw [abs_div,abs_of_pos hB,div_le_one hB]
       apply le_trans (abs_sum_le_sum_abs .. )
       have hz:∑ j∈p.S s, |V j| ≤  ∑ _∈p.S s,D:=by
            exact sum_le_sum fun j hz=>amplitude (p:=p.port s j) (i:=i) (f:=f) (c:=c)
                         (T:=H+p.reserve*s.d) ⟨tapes j,h.tick j hz⟩
       apply hz.trans; simp [S,m] at *
       rw [hb]; nlinarith
     · rw [he0]; simp [u,collect,Oven.labels,m] at *
       unfold reserve; rw [add_mul,pow_add]; unfold massB at hr
       have hv: (16:ℝ)  ≤  (2:ℝ)^(6*s.d):=calc
          _  ≤  (2:ℝ)^(6:ℕ):=by norm_num
          _  ≤  _:=pow_le_pow_right₀ (by norm_num) (by have := ho.1.1; omega)
       have hp := mass1 p.e s.d; unfold massB at hp
       nlinarith
     have hx0:u.tally s W true=v/D:=by
       simp only [v,D,W,u,collect,Meld.tally,S,Oven.labels,ite_true, if_true,sum_div]
     rw [hx0]
     simp only [u,collect,Coin.mul0,Coin.inv0,scalen ho,← div_eq_mul_inv,one_mul]
     change |x.v*D/B - v/B|  ≤  |x.v-v/D| +_
     apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
     have hx1:x.v*D/B-v/B=(x.v-v/D)* (D/B):= by field_simp
     rw [hx1,abs_mul,abs_of_nonneg (by positivity : 0 ≤  D/B)]
     apply mul_le_of_le_one_right (abs_nonneg _)
     apply (div_le_one hB).2
     have hz0:=mass1 p.e s.d; nlinarith
   exact u.stream s he hl
end Branch
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Cog
variable (q:Cub ℕ ℕ)

lemma renameR {l c b d n p a u} (h:Lot.Mane l c b d n p a u){x:ℕ} (e:q.f l.x x=n):
   Lot.Mane l c b d x (ren q p) a u:= by
    induction h
    · rename_i he hf hg
      apply Lot.Mane.edit _ hf hg
      simp only [stampT,repx,e]; exact he
    · rename_i eh ek hl hi hm hp
      refine .toss ?_ ?_ hl hi hm hp
      · simp only [stampT,repx,e]; exact eh
      simp only [outerQ,e]; exact ek
    · exact .seq (by assumption) (by assumption)
    · apply Lot.Mane.yes _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.no _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.more _ (by assumption) (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.stop _ (by assumption)
      simp only [stampT,repx,e]; assumption

end Cog
namespace Lot
lemma Mane.rise {l c q w t p d a b}(h:Mane l c ⟨w,t⟩ d q p a b){H}(he:t≤H):
    Mane l c ⟨w,H⟩ d q p a b:=by
   have h1(i j k:ℕ):span c k t i j → span c k H i j:= fun e=>
      le_trans e (Nat.add_le_add_right (Nat.mul_le_mul_left c he) _)
   have hh(a)(e:l.state c ⟨w,t⟩ a):l.state c ⟨w,H⟩ a:=⟨e.1,h1 _ _ _ e.2⟩
   have hg(a q:ℕ)(e:l.jump c ⟨w,t⟩ d a q):l.jump c ⟨w,H⟩ d a q:=⟨e.1,h1 _ _ _ e.2⟩
   induction h
   · exact .edit (by assumption) (hh _ ‹_›) (hh _ ‹_›)
   · rename_i he hf hk hl he0 ho
     exact .toss he hf (hh _ hk) (hh _ hl) (hg _ _ he0) ho
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hh _ ‹_›)

lemma absorb {c t d W :ℕ} (h:1 ≤ c)(hp:t ≤ c*d)(_:1≤W)(hz:d≤W)
     {j k}(h1:span c W t j k):
    span (4*c) W 0 j k:= by
   have hs : t ≤ c*W:= le_trans hp (Nat.mul_le_mul_left c hz)
   have hl:=lax h1 (m:=1) (D:=4*c) (by omega) h; unfold span
   nlinarith [Nat.mul_le_mul_left c hs]
lemma Mane.pause {l c q w t p d a b}(h:Mane l c ⟨w,t⟩ d q p a b)
   (he:1≤ c)(ho:1≤d)(hr:d≤w)(hp:t ≤ c*d):
   Mane l (4*c) ⟨w,0⟩ d q p a b:=by
   have hh(v)(h:l.state c ⟨w,t⟩ v):l.state (4*c) ⟨w,0⟩ v:=
      ⟨h.1,absorb he hp (ho.trans hr) hr h.2⟩
   have hg(v t1)(h:l.jump c ⟨w,t⟩ d v t1):l.jump (4*c) ⟨w,0⟩ d v t1:= by
       have he0 : d≤w-(l.book t1).w:=by have hu:(l.book t1).w+d≤w:=h.1; omega
       exact ⟨h.1,absorb he hp (ho.trans he0) he0 h.2⟩
   induction h
   · exact .edit (by assumption) (hh _ ‹_›) (hh _ ‹_›)
   · rename_i he hf hk hl he0 ho
     exact .toss he hf (hh _ hk) (hh _ hl) (hg _ _ he0) ho
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hh _ ‹_›)
end Lot
end ExactDerandomization.Relay

end

section

/-! Scratch-control algebra. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill

lemma holdroom {p:Port}{c u v:ℕ}(_:p.OK)(h:Punct p c u)(e:Punct p c v):
    Punct p (4*c) (enc (u,v)):=by
   have hc:0 < c:=by by_contra! hx; unfold Punct at *; simp_all
   unfold Punct at *
   have he : lb (enc (u,v))≤ 2*lb u+lb v+2:=measure_pair _ _
   nlinarith
lemma punctspan {p:Port}{c v t}(hc:Punct p c v) (ht:1 ≤ c) :
   span c p.d t t (lb v+1):=by
   unfold Punct span at *
   nlinarith [Nat.mul_le_mul_right p.d (show c ≤ c*c by nlinarith)]
lemma plight {p:Port}{c v t}(hc:Punct p c v) (hp:p.OK)(ht:1 ≤ c):
    p.l.state c ⟨p.w,t⟩ (p.s v):= by
   refine ⟨hp.2.2,movespan ?_ hp.2.1⟩
   have h:=punctspan hc ht (t:=t); unfold span at *; dsimp; omega
lemma punct0 {p:Port}(h:p.OK) {c}(ht:2 ≤ c): Punct p c 0:= by
   unfold Punct; rw [lb_zero]; have he:=h.1; nlinarith
lemma punct_up {p:Port} {c v j}(h:Punct p c v)(ht:c≤j):Punct p j v:=
   h.trans (Nat.mul_le_mul_right p.d ht)

/- holding structural query control and visiting neighboring digit routine.
For same absolute numerical place (special case = zero). -/
namespace Cargo
lemma aboard {p:Port} {c v t q} {f:Cub History ℕ}
   (hp:p.OK)(ht:1 ≤ c)(hz:Punct p c v)
   {u:Site}(he:(transit f p v).comp t c q (p.s 0) u):
   p.comp t (4*c) (encase f q) (p.s v) (hold v u):= by
    have h1:=punctspan hz ht (t:=t)
    have hc : p.comp t (4*c) (Cog.focus ⟨_,mintK f⟩ q)
       (hold v (p.s 0)) (hold v u) := by
      refine Cog.focus_word _ he ?_ h1 hp.2.1 (by omega) ht ht
      simp [mint,transit,postcard]
    exact .seq (etches _ _ (i:=v) rfl (plight (punct_up hz (by omega)) hp (by omega)) hc.spots.1) hc

lemma expands {p:Port}{c q t x y}(h: p.comp 0 c q x y):
   p.comp t c (Cog.ren ⟨_,stripK⟩ q) x y :=
    (Cog.renameR ⟨_,stripK⟩ h (by simp [strip,postcard])).rise (Nat.zero_le _)

end Cargo
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

namespace Camp
variable (r:Camp)

variable (p:Port)(t:ℕ)

lemma round {p:Port}{t c u:ℕ} (h:p.OK)(ht:2≤ c)(v x:ℕ→ℕ)(he:v 0=u) (hn:Punct p c (r.n0 p))
   (hs:∀ i ≤ r.n0 p,Punct p c (v i))
   (hh:∀ i < r.n0 p,r.poster p i (v i) (x i)=v (i+1) ∧
              (Cargo.transit r.recipe p (enc (i,v i))).comp t c r.prog (p.s 0) (p.s (x i))):
    p.comp t (16*c) r.walk0 (p.s u) (p.s (v (r.n0 p))) := by
   let pay:=16*c
   have hc:1 ≤ c:=by omega
   have hu :c≤pay:=by unfold pay; omega
   let z:=r.n0 p
   have hz(i:ℕ)(hi:i≤z):Punct p (4*c) (enc (i,v i)):=holdroom h
                       (by unfold Punct; exact le_trans (Nat.add_le_add_right (lb_mono hi) _) hn) (hs i hi)
   have hx(i:ℕ)(hi:i≤z):p.l.state pay ⟨p.w,t⟩ (p.s (enc (i,v i))):=
                            plight (punct_up (hz i hi) (by unfold pay; omega)) h (by omega)
   have hk (i:ℕ)(hi:i≤z):p.comp t pay r.solve (p.s (enc (i,v i))) (p.s (enc (z,v z))) := by
     have hd(i:ℕ) : (gear _ r.condK).f p.l.x (postcard p.info t,
                                           Pause (i,v i) p.src)=decide (i<z):=by
        rw [gear_at]; simp [postcard,z,cond0,n0]
     induction hi using Nat.decreasingInduction with
     | self=> exact .stop (by exact (hd _).trans (by simp)) (hx z le_rfl)
     | of_succ i hi ih=>
       obtain ⟨hj,hp⟩:=hh i hi
       have hA:=Cargo.aboard h (by omega:1 ≤4*c) (hz i hi.le)
                                               (hp.mono (D:=4*c) (by omega) hc)
       rw [show 4*(4*c)=pay by unfold pay; omega] at hA
       apply Lot.Mane.more ((hd _).trans (by simp [hi]))
                 (Lot.Mane.seq hA ?_) ih
       exact etches _ _ (i:=((enc (i,v i),x i):ℕ×ℕ)) (by simp [work0,postcard]; exact hj)
                       hA.spots.2 (hx _ hi)
   have h0: v 0=u:=he
   have hf:=hk 0 (Nat.zero_le _)
   subst u
   refine .seq (etches _ _ (i:=v 0) rfl ?_ hf.spots.1)
                 (.seq hf (etches _ _ (i:=(z,v z)) rfl hf.spots.2 ?_))
   · exact plight (punct_up (hs 0 (Nat.zero_le _)) hu) h (by omega)
   exact plight (punct_up (hs z le_rfl) hu) h (by omega)
end Camp
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Finset

namespace Badge
variable (p:Badge)
lemma query {s c t V w} (h:Align s p.k)(hc:1 ≤ c)(ht:t=p.m*s.d)
   (hp:s.Feeds p.p c t w (V/massB p.i s.d))
   {j:ℕ}(hk:Punct s c j)
   (he:j=p.test.f s.l.x (s.info, Coin.mult (scaleC p.k p.i s.l.x s.info) (Coin.place (w t) (2^t)))) :
   Cargo.only0 s (p.tariff c) p.check (s.s 0) (s.s j):= by
   let u:=p.one
   let c1:=p.tariffStart c
   have h1:100 ≤ c1∧c ≤ c1:=by unfold c1 tariffStart; omega
   have hw:s.OK:=h.1
   have he1 : (p.one).Thaw s c1 t (fun b i=>w) (fun b i=> (V/massB p.i s.d)):=by
       refine ⟨h1.1,h.1,by change 0  ≤  _; omega,fun b=>?_,fun b i hi=>?_⟩
       · have hh : (p.one).labels s b ≤ 1:=by cases b <;>exact (by simp [one,Oven.labels])
         have hz:=growing (c1*s.d)
         apply lt_of_le_of_lt hh; have :=hw.1; nlinarith
       exact fewer hp hc h1.2 le_rfl
   have hs := he1.finds le_rfl rfl
   let v:Comb:=(t+1,2^(t+1),0,w t,0)
   have hf : s.comp t (Oven.price c1) p.one.astir (s.s 0) (Pause v s.src):= by
      convert hs using 1
      all_goals try with_reducible_and_instances rfl
      rw [p.one.finished]
      simp [v,one,Oven.labels,Oven.ext]
   have hz: 1 ≤  Oven.price c1∧ c ≤  Oven.price c1 ∧ p.m ≤  Oven.price c1:=by
      unfold c1 Oven.price Oven.bill tariffStart; omega
   have he0: Cargo.only0 s (p.tariff c) (Cog.ren ⟨_,p.dispatchK⟩ p.one.astir)
                                     (s.s 0) (Pause v s.src):= by
      apply Lot.Mane.pause (t:=t) _ hz.1 h.1.1 h.1.2.1 (ht ▸ Nat.mul_le_mul_right _ hz.2.2)
      exact Cog.renameR _ hf (by simp [dispatch,postcard,h.2.1,ht])
   apply Lot.Mane.seq he0
   refine etches _ _ (i:=v) ?_ he0.spots.2
         (plight (v:=j) (punct_up hk ?_) h.1 ?_)
   · have hu:2^(t+1)/2=(2:ℕ)^t:=by rw [pow_succ]; omega
     simp [v,valuep,postcard,he,hu,cell]
   · unfold tariff; change c ≤ 4*Oven.price c1; omega
   · unfold tariff; change 1 ≤ 4*Oven.price c1; omega

lemma accuracy {s V w t} (h:Align s p.k)(he:Checked w (V/massB p.i s.d) t):
   let x:= Coin.mult (scaleC p.k p.i s.l.x s.info) (Coin.place (w t) (2^t))
   |x.v - V|  ≤  massB p.i s.d * 2/(2:ℝ)^t:=by
   have hp:=abs_le.1 (he.2 t le_rfl)
   let Q:= (2:ℝ)^t; let R:=massB p.i s.d
   have hq:0<Q:=by unfold Q; positivity
   have hr:0<R:=mass0 ..
   dsimp only
   rw [Coin.mul0,Coin.place0 _ _ (Nat.one_le_pow _ _ (by omega)),scalen h]; push_cast
   change |R*((w t:ℝ)/Q)-V| ≤ R*2/Q
   have hf:(0:ℝ) ≤ R/Q:=by positivity
   have hg : R*((w t:ℝ)/Q)-V=(R/Q)*((w t:ℝ)-Q*(V/R)):= by field_simp
   rw [hg,abs_mul,abs_of_nonneg hf]
   rw [show R*2/Q=R/Q*2 by ring]; exact mul_le_mul_of_nonneg_left (he.2 t le_rfl) hf
end Badge
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

/-! Uniform simultaneous assurance across all permitted catalytic windings. -/

namespace Seats
variable (s:Seats)
lemma has_home {s} (h:hasOK s):s.head.OK:=h _ s.hm
lemma rocks {s k} (h:stable s k):s.hasOK := fun x hx=>(h x hx).1

lemma flex {s c T i f V}(h:band s c T i f V) {D H}(he:1 ≤ c)(hk:c≤D)(hh:H≤T):band s D H i f V:=by
    obtain ⟨w,h⟩:=h; exact ⟨w,fun x hx=> fewer (h x hx) he hk hh⟩
lemma located {s p i c H f V} (h: full s p V i c H f):∃ w,∀ x,s.pass0 x→ p.Faith (s.seat x) i V c H f w:=by
    classical
    have he(j):∃ w,∀ x,s.pass0 x → ∀ e:j∈s.freq p,
          ((s.bench p j).seat x).Feeds f c H w (V j/massB i s.d):=by
       by_cases hi:j∈s.freq p
       · obtain ⟨w,h1⟩:=h.2 j hi; exact ⟨w,fun x hx _=> h1 x hx⟩
       exact ⟨fun _=>0,fun _ _ hz=> (hi hz).elim⟩
    choose w hw using he
    exact ⟨w,fun x hx=>⟨h.1,fun j e=>hw j x hx e⟩⟩
lemma leasedD {s p i c H f V} (h:full s p V i c H f) (hc:1 ≤ c)(he:hasOK s):
     s.band (powder (Survey.priceB (c+p.e+100))) H i (p.bowl f).poll (rank (s.freq p) V (p.key s.head)):= by
    obtain ⟨w,h⟩:=located h
    exact ⟨fun t=> rankN (s.freq p) (fun j=>(w j t).toNat) (p.key s.head), fun x hx=>
             p.leased (h x hx) hc (he x hx)⟩
lemma rhymeD {s:Seats}{p i c H f V k} (h:s.full p V i c (H+p.reserve*s.d) f) (hc:1 ≤ c)(he:stable s k):
     s.band (powder (Oven.price (p.foldC c))) H (i+p.e) ((p.collect f k i).cooked) (∑ j∈s.freq p,V j):=by
    obtain ⟨w,h⟩:=located h
    exact ⟨(p.collect f k i).out s.head (fun _ j=>w j),fun x hx=> p.poems (h x hx) hc (he x hx)⟩
lemma duetD (p:Bid){s:Seats}{k i j o e c H f g V X} (h:stable s k)(he:p.Fit e i j)(hc:1≤ c)
    (h1:s.band c (H+(e+i+j+6)*s.d) i f V)(h2:s.band c (H+(e+i+j+6)*s.d) j g X)
    (hv:|p.truef V X| ≤ massB o s.d):
    s.band (powder (Oven.price (Bid.joinCost e i j c))) H o (p.uPair k i j o e f g).cooked (p.truef V X):=by
    obtain ⟨w,h1⟩:=h1; obtain ⟨b,h2⟩:=h2
    exact ⟨(p.uPair k i j o e f g).out s.head (fun t _=> if t then w else b),
            fun x hx=> p.fixedjoint (h x hx) he hc (h1 x hx) (h2 x hx) hv⟩

lemma avis {s:Seats}{c b q t v i f g} (h: rite s c q b)
    (ha:b=0→s.band c t i g v)(hb:b≠0→s.band c t i f v):
    s.band c t i (Cargo.choose q g f) v:=by
    by_cases hz:b=0
    · obtain ⟨w,hA⟩:=ha hz
      refine ⟨w,fun x hx=>?_⟩
      obtain ⟨ha,ht⟩:=hA x hx
      refine ⟨ha,⟨fun k hk=>?_⟩⟩
      have hc:=Cargo.expands (p:=s.seat x) (h x hx) (t:=k)
      have he:=ht.digits k hk
      refine .seq hc (.yes (show decide (b=0)=true by simp [hz]) (.seq ?_ he))
      exact etches _ _ (i:=b) rfl hc.spots.2 he.spots.1
    obtain ⟨w,hA⟩:= hb hz
    refine ⟨w,fun x hx=>?_⟩
    obtain ⟨ha,ht⟩:=hA x hx
    refine ⟨ha,⟨fun k hk=>?_⟩⟩
    have hc:=Cargo.expands (p:=s.seat x) (h x hx) (t:=k)
    have he:=ht.digits k hk
    refine .seq hc (.no (show decide (b=0)=false by simp [hz]) (.seq ?_ he))
    exact etches _ _ (i:=b) rfl hc.spots.2 he.spots.1

lemma advises {s:Seats}{c b q g C i t v}
   (hp:s.hasOK) (hb:Punct s.head c b)(hc:1 ≤ c)(h:s.rite c q b)
   (ha:(berth C s b).band c t i g v):
    s.band (4*c) t i (Cargo.combine q g C) v:=by
   obtain ⟨w,ha⟩:=ha
   refine ⟨w,fun x hx=>?_⟩
   obtain ⟨hv,he⟩:=ha x hx
   refine ⟨hv,⟨fun k hk=>?_⟩⟩
   have hz:=he.digits k hk
   have ht:=Cargo.aboard (f:=C) (t:=k) (v:=b) (hp x hx) hc hb hz
   have hu := (Cargo.expands (p:=s.seat x) (t:=k) (h x hx)).mono (D:=4*c) (by omega) hc
   refine .seq hu (.seq ht ?_)
   exact etches _ _ (i:=((b,enc (dsign w k)):History)) rfl ht.spots.2
                         (hz.mono (c:=c) (D:=4*c) (by omega) hc).spots.2
end Seats

namespace Lyric
open Seats

lemma sing {p c T s f V}(h:Chor p c T s f V)(hc:1 ≤ c) {H:ℕ} (he:H+f.tail*s.d≤T):
     s.band (f.cost c) H f.weight (choir p f) V := by
   induction h generalizing H with
   | @byear s i q v h=> apply flex h hc le_rfl; exact (Nat.le_add_right ..).trans he
   | @played s i f v h hl hz hb=>
     refine ⟨Brick.tapeR p f i s.head,fun x hx=>?_⟩
     have ht:Brick.tapeR p f i (s.seat x)=Brick.tapeR p f i s.head:=by
         funext j; unfold Brick.tapeR Brick.center
         simp only [postcard,dec_round]
         change Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,x)) _)) =
                      Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,s.head.src)) _))
         rw [hz x hx,hz _ s.hm]
     rw [← ht]
     have hp:H≤T :=(Nat.le_add_right ..).trans he
     exact Brick.each0 p f i (s.seat x) H (h x hx) ((Nat.pow_le_pow_right Nat.zero_lt_two hp).trans hl)
                      (congrArg Coin.v (hz x hx)) hb
   | @doo s i j A B u o h h1 h2 h3 ia ib=>
     let z:=pulse i.weight j.weight
     let v:= H+z*s.d
     have hp:v+max (tail i) (tail j)*s.d ≤ T:=by
          change H+(z+max i.tail j.tail)*s.d ≤ T at he
          unfold v; rwa [add_mul,← add_assoc] at he
     have hi : v+(tail i)*s.d ≤ T := by
         apply le_trans _ hp
         gcongr; exact le_max_left ..
     have hj : v+(tail j)*s.d ≤ T:=by
         apply le_trans _ hp
         gcongr; exact le_max_right ..
     apply duetD u.ration h (u.legit ..) ((cost_hi (p:=i) hc).trans (le_max_left ..)) _ _ h3
     · exact flex (ia hi) (cost_hi hc) (le_max_left ..) le_rfl
     exact flex (ib hj) (cost_hi hc) (le_max_right ..) le_rfl
   | @little s q f V b h hz hf ih=>
     have hp:s.full q V f.weight (f.cost c) (H+(if b then q.reserve else 0)*s.d) (choir p f):= by
         refine ⟨hz,fun j hj=>ih j hj ?_⟩
         unfold tail at he; rwa [add_mul,← add_assoc] at he
     cases b
     · simp only [choir,cost,weight,Bool.false_eq_true,ite_false, if_false]
       simp only [Bool.false_eq_true,ite_false, if_false,zero_mul,add_zero] at hp
       exact leasedD hp (cost_hi hc) (rocks h)
     simp only [choir,cost,weight,ite_true, if_true]
     exact rhymeD hp (cost_hi hc) h

lemma Chor.nominal {p c T s f V}(h:Chor p c T s f V):Lethe p c T s.head f V:=by
    induction h with
    | @byear s r f V h=>
      obtain ⟨w,h⟩:=h; exact .byear ⟨w,h _ s.hm⟩
    | @played s i f v h e hz hb=>
      have hu:f.f s.l.x (s.info,s.head.src)=v:=hz _ s.hm
      subst v; exact .played (stable_home h) e hb
    | doo h _ _ hi ih ik=> exact .doo (stable_home h) ih ik hi
    | little h he _ hi=> exact .little (stable_home h) he hi
lemma Chor.minuet {p c T s i j A B}(h:Chor p c T s i A)(e:Chor p c T s j B) (hs:stable s p)(op:Doop):
    Chor p c T s (bi op i j) (op.val A B):=
   .doo hs h e (op.geom _ _ s.d (stable_home hs).1.1 h.nominal.bnd e.nominal.bnd)

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Seats
lemma higher {s c t q x y i} (h:hear s t c q x y)(hp:1 ≤ c)(he:c ≤ i):hear s t i q x y:=
   fun x hx=>(h x hx).mono he hp
lemma pointed0 {s c v k} (hp:hasOK s) (he:2 ≤ c)(ht:Punct s.head c v)(hz:Punct s.head c k):
   s.hear 0 c (etch (α:=ℕ) (fun _ _=>k) (Kn.fix _)) v k:=fun x hx=>
   etches _ _ (i:=v) rfl (plight ht (hp x hx) (by omega)) (plight hz (hp x hx) (by omega))
lemma blankD {s c}(h:hasOK s)(he:2 ≤ c):s.rite c nothingX 0:=
   pointed0 h he (punct0 (has_home h) he) (punct0 (has_home h) he)

lemma steer {s c z q f g b} (h:rite s c q z)
    (ha:z=0→s.rite c f b)(hb:z≠0→s.rite c g b):
    s.rite c (Cargo.choose q f g) b:=by
   intro x hx
   have hu:=Cargo.expands (p:=s.seat x) (h x hx) (t:=0)
   by_cases he:z=0
   · have hz:=ha he x hx
     exact .seq hu (.yes (show decide (z=0)=true by simp [he])
             (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))
   have hz:=hb he x hx
   exact .seq hu (.no (show decide (z=0)=false by simp [he])
            (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))
lemma importD (P:Cub ℕ ℕ){s:Seats}{t c q x y v}(e:P.f s.l.x s.info=v)
    (h:hear (panelx s v) t c q x y):s.hear t c (transformed P q) x y:=by
   intro z hz
   refine Cog.renameR _ (h z hz) ?_
   change Cargo.switch P s.l.x _=postcard v t
   simp [Cargo.switch,postcard,e]

end Seats

open Seats

namespace Seek
variable (s:Seek)
lemma binpos (i z) : 0<bin i z:=lt_trans Nat.zero_lt_one (cord_fine _ _).2.2

lemma heightp (v k i):(relief v k i).1 = (part v i).card:=by
   induction i with
   | zero=>simp [relief,part]
   | succ i ih=>
     have hh : part v (i+1) = if v i ≠ 0 then insert i (part v i) else part v i:=by
                   unfold part; rw [range_add_one,filter_insert]
     by_cases he:v i=0
     · simp [relief,transfer,he,ih,hh]
     have hm:i ∉ part v i:=by simp [part]
     simp [relief,transfer,he,ih,hh,hm]
lemma countle (v i):(part v i).card  ≤  i:=by simpa [part] using card_filter_le (range i) (fun j=>v j≠0)
lemma catalogs {v:ℕ→ℕ}{i j:ℕ}(h:i ≤ j):part v i ⊆ part v j:=by unfold part; gcongr
lemma ticket {v:ℕ→ℕ}{k i:ℕ} (hi:i<k)(he:v i≠0): (part v i).card < (part v k).card:=by
    apply card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨catalogs hi.le,fun h=>?_⟩
    have hm:i∈part v k:=by simp [part,hi,he]
    rw [← h] at hm; simp [part] at hm
lemma order {v:ℕ→ℕ}{k i j:ℕ}(hi:i<j) (he:v i≠0)(ht:(part v i).card=k):
     (relief v k j).2=bin i (v i):=by
    induction hi with
    | refl=> simp only [relief,transfer,ite_eq_right he,heightp,ht,ite_true, if_true]
    | @step j hi ih=>
      have hh : (relief v k j).1≠ k:=by rw [heightp,← ht]; exact ne_of_gt (ticket hi he)
      simp only [relief,transfer,hh,ite_false, if_false]
      split <;> exact ih
lemma found_min {v:ℕ→ℕ}{k j:ℕ} (ht:k < (part v j).card):
    ∃ i∈part v j, (part v i).card=k:=by
   induction j with
   | zero=>simp [part] at ht
   | succ j ih=>
     by_cases he:k < (part v j).card
     · obtain ⟨i,h,e⟩:=ih he; exact ⟨i,catalogs (by omega) h,e⟩
     rw [←heightp v k] at he ht
     rw [relief,transfer] at ht
     split at ht
     · contradiction
     next h=>
       refine ⟨j,by simp [part,h],?_⟩
       dsimp only at ht; simp_rw [heightp] at ht he; omega
lemma missed {v:ℕ→ℕ}{k j:ℕ}: (relief v k j).2=0 ↔ (part v j).card  ≤  k:=by
   constructor
   · intro h; by_contra! hc
     obtain ⟨i,hx,hv⟩:=found_min hc
     obtain ⟨hx,hz⟩:=mem_filter.1 hx
     rw [order (mem_range.1 hx) hz hv] at h; have := binpos i (v i); omega
   intro h
   induction j with
   | zero=>rfl
   | succ j ih=>
      have he:(relief v k j).2=0:=ih (le_trans (card_le_card (catalogs (by omega))) h)
      by_cases hs:v j=0
      · simpa [relief,transfer,hs]
      have hv : (part v j).card<k:=lt_of_lt_of_le (ticket (k:=j+1) (by omega) hs) h
      simp [relief,transfer,hs,heightp,ne_of_lt hv,he]

lemma casebook (v k i):(relief v k i).2=0 ∨ ∃ j∈part v i,
                (part v j).card=k ∧ (relief v k i).2=bin j (v j):=by
   rcases le_or_gt (part v i).card k with hh|hh
   · exact Or.inl (missed.2 hh)
   obtain ⟨j,h1,h2⟩:=found_min hh; obtain ⟨hx,he⟩:=mem_filter.1 h1
   exact Or.inr ⟨_,h1,h2,order (mem_range.1 hx) he h2⟩

variable (p:Seats)

lemma earns {c}{p:Seats} (h:p.hasOK)(hc:2 ≤ c)(v:ℕ→ ℕ)
     (he:Punct p.head c (s.N p))
     (hp:∀ i < s.N p,Punct p.head c (v i) ∧ (p.bench s.b i).rite c s.mask (v i)):
    let z:=(relief v (s.b.key p.head) (s.N p)).2
    Punct p.head (4*c) z ∧ p.rite (16*(16*c)) s.latch z:=by
   let k:=s.b.key p.head; let m:=s.N p; let w:= relief v k
   have ha:= has_home h
   have hk(i)(hi:i ≤ m) : Punct p.head c i:=by
            unfold Punct; exact le_trans (Nat.add_le_add_right (lb_mono hi) _) he
   have hw(i)(hi:i ≤ m) : Punct p.head (4*c) (w i).2:=by
      rcases casebook v k i with hh|⟨j,h1,-,hg⟩
      · change (w i).2=0 at hh; rw [hh]; exact punct0 ha (by omega)
      change (w i).2=bin j _ at hg; rw [hg]; have he:=lt_of_lt_of_le (mem_range.1 (mem_filter.1 h1).1) hi
      exact holdroom ha (hk j he.le) (hp j he).1
   have hh (i)(hi:i ≤ m): Punct p.head (16*c) (enc (w i)):=by
        have ht : (w i).1 ≤ m:=by change (relief v k i).1 ≤ m; rw [heightp]; exact (countle ..).trans hi
        have he:= holdroom ha (punct_up (hk _ ht) (show c ≤ 4*c by omega)) (hw i hi)
        convert he using 1 <;> first | (with_reducible_and_instances rfl) | (grind)
   dsimp only; refine ⟨hw m le_rfl,fun x hx=>?_⟩
   have hz:=h x hx
   have hr:=s.tent.round (t:=0) (p:=p.seat x) hz (by omega:2 ≤ 16*c) (fun i=>enc (w i)) v rfl
        (vscale he) (fun i hi=>hh i hi) (show ∀ i < s.tent.n0 (p.seat x),
        _ from fun i hi=> by
          have hn:i < m:=hi
          have hs:= ((hp i hn).2 x hx).mono (D:=16*c) (by omega) (by omega)
          constructor
          · unfold Camp.poster tent fill; simp only [dec_round]; rfl
          convert hs using 1 <;> simp [Cargo.transit,tent,road,seat,Branch.port])
   unfold Port.comp at *
   refine .seq (etches _ _ (i:=0) rfl ?_ hr.spots.1) (.seq hr
              (etches _ _ (i:=w m) rfl hr.spots.2 ?_))
   · exact plight (punct0 hz (by omega)) hz (by omega)
   exact plight (punct_up (hw m le_rfl) (by omega)) hz (by omega)
 where
    vscale {c n p}(e:Punct p c n): Punct p (16*c) n:=punct_up e (by omega)
end Seek
end ExactDerandomization.Fret

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Programs implementing sparse endpoint pools and row compression.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats
open Poolx
lemma spread {s:Seats}{p} (h:s.stable p)(i j):(film s i j).stable (campk p):=by
    intro x hx; have he:=h x hx
    refine ⟨he.1,?_,?_⟩
    · change p.height.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
      rw [dec_round]; exact he.2.1
    change p.bank.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
    rw [dec_round]; exact he.2.2
lemma spanFilm {s:Seats}{p H}(h:Live s.head p H)(i j): Live (film s i j).head (campk p) H:=by
    change (2:ℕ)^H  ≤  p.store.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1
    rw [dec_round]; exact h

end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Board
open Fret.Lyric

namespace Lu
noncomputable section
namespace Standard
variable {s p T}(h:Standard s p T)
include h
lemma shins(c i n:ℕ) (he:(n:ℝ) ≤ massB i s.d) : Chor p c T s (son n i) (n:ℝ):=by
    have hp : (Coin.ofZ n).v=(n:ℝ):=by simp
    rw [← hp]; apply Chor.played h.st h.he (fun x _=> rfl)
    rw [hp,abs_of_nonneg (by positivity)]; exact he
lemma rove (c n):Chor p c T s (kohn n) (n:ℝ):=h.shins c n n (swellB (stable_home h.st).1.1).le
lemma sil {c}: Chor p c T s zeroE 0:=by
    convert h.shins c 0 0 (by simp [massB]) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
variable {c f g x y}
lemma up0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.sup f g) (max x y):=
     he.minuet hg h.st .greater
lemma ring0 (he:Chor p c T s f x)(w)(hb:|x|  ≤  massB w s.d):Chor p c T s (reset f w) x:=by
    have ht:Doop.val .plus x 0=x:=add_zero _
    have hu:|Doop.val .plus x 0|  ≤  massB w s.d:=by rw [ht]; exact hb
    convert Chor.doo h.st he h.sil hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact ht.symm)
end Standard
end
end Lu

end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Poolx.Nice Lu Board
open Fret.Lyric Holds
noncomputable section
namespace Test
lemma f_marg (d i j:ℕ)(hd:1  ≤  d):
    massB i d*2/(2:ℝ)^((i+j+6)*d) < (massB j d)⁻¹/2 := by
   change massB i d*2/massB (i+j+6) d<_
   have hi:=mass0 i d; have hj:=mass0 j d
   have hx:4 < massB 6 d:=by have h:=swellB (c:=6) hd; norm_num at h <;> linarith
   rw [mass_mul,mass_mul]
   field_simp <;> nlinarith

end Test

end
end ExactDerandomization.Reed

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInterfaces
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Typed estimator requests, traversal interfaces, and terminal configurations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset

open Scheme

namespace Dome
variable (p:Dome)
lemma future {u}(h:p.won u 0):p.won u (p.high u):=(p.till ..).2 ⟨le_rfl,h⟩

open Rod

lemma Shape.bookB {p} (h:Shape p)(u v t): p.l.book (bell u v t)=⟨p.W u,t⟩:=by rw [h.strut,p.s.born]

end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod
open Seats
namespace Dome
variable (p:Dome)

namespace Suite
variable {p:Dome}{u}(h:p.Suite u)
include h
/-- Issue after inserting a command in the main program. -/
lemma hired (f:ℕ)(t:ℕ)(hl:bell u f t ≤ p.F.limit){i b c}
    (he:1  ≤  c)(hh:c ≤ p.slope)
    (hg:Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (bell u f t) p.l.P (0,i) b):
    p.talk (bell u f t) i b:= by
   refine (hg.mono hh he).issue ?_ hl h.shape.rateC
   rw [h.shape.bookB]

lemma descend {v:ℕ}(hk:p.W v+p.D u  ≤  p.W u): p.won v 0 ∧
                 p.high u+p.slope*p.D u ≤ p.high v:= by
   have h0:=p.future h.paid
   have hp:=Nat.mul_le_mul_left p.slope hk
   have hr:p.loadC v (p.high u+p.slope*p.D u) ≤  p.H:= by unfold won loadC at *; nlinarith
   obtain ⟨hz,hh⟩:= (p.till ..).1 hr; exact ⟨hh,hz⟩

lemma pull_shot {v:ℕ} (hk:p.W v+p.D u ≤ p.W u)(i t q)
     {c z:ℕ}(hz:Punct (p.chord u i q).head c z)(hm:1 ≤ c)(x:ℕ):p.l.jump c ⟨p.W u,t⟩ (p.D u) z (bell v x t):=by
   unfold Lot.jump; rw [h.shape.bookB v]
   dsimp only; refine ⟨hk,movespan (punctspan hz hm (p:=(p.chord u i q).head)) ?_⟩
   change p.D u ≤ _; omega

end Suite

/- virtual underlying p.chord, map info to hole for the external shot. -/
namespace Bullet
lemma past (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     (t b j:ℕ)(h1:j∈p.P)(ht:Punct (p.chord u i q).head c b)
     {a a':Pane}(ha:p.r.proper a)(ha':p.r.proper a')
     (hv:p.talk (bell v y t) (glove a i) (b,glove a' j)):
    Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (postcard q t) (snap f)
            (0,glove a i) (b,glove a' j):=by
   let sr (a:Pane)(j:ℕ):=(p.chord u j q).seat (glove a j)
   have hph (j) (e:j∈p.P)(a)(ha:p.r.proper a):(sr a j).OK:=he.pit e q (glove a j) ⟨a,ha,rfl⟩
   apply Lot.Mane.toss (q':=bell v y t) (a':=(b,glove a' j)) _ rfl _ _ _ hv
   · change lookup f p.x _=_; simp only [lookup,postcard,dec_round,hr,bell]
   · exact plight (punct0 (hph i hz a ha) hm) (hph _ hz _ ha) (le_trans (by omega) hm)
   · exact plight (p:=sr a' j) ht (hph j h1 _ ha') (by omega)
   apply he.pull_shot hh i t q _ (by omega)
   exact punct0 (has_home (he.pit hz q)) hm

lemma copy (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {t b:ℕ}(ht:Punct (p.chord u i q).head c b)(hv:p.swears (bell v y t) i b):
    hear (p.chord u i q) t c (snap f) 0 b:=by
   rintro x ⟨a,ha,rfl⟩
   exact past p he hm hz hh hr t b i hz ht ha ha (hv a ha)

lemma clef (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he:p.Suite u)(hm:roomS ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {H E S}(ht:S ≤ H){X:ℝ}(hv:p.Voice v i y H (E*p.D u) X):
   band (p.chord u i q) c S E (snap f) X:= by
   obtain ⟨w,hA,hv⟩:=hv
   refine ⟨w,fun x hx=>⟨⟨hA.1,fun t hg=> hA.2 t (hg.trans ht)⟩,⟨fun t hg=>?_⟩⟩⟩
   have he1:=safe_d hA (hg.trans ht)
   have hl : Punct (p.chord u i q).head c (enc (dsign w t)):=by
      unfold Punct; have hh : lb (enc (dsign w t)) ≤  lb capD:=lb_mono (slate_le _ he1)
      have hi:=he.well.1; change _+_ ≤  c*p.D u
      unfold roomS at hm; nlinarith
   exact copy p he (by unfold roomS at hm; omega) hz hh hr hl (hv t (hg.trans ht)) x hx

end Bullet
end Dome
end ExactDerandomization.Chime

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationGraph
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform numerical encodings and finite configuration graphs of randomized machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Base

lemma wrap_lo {m a z} (h : a < m) : wrap m a z % m = a := by
  rw [wrap, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
lemma wrap_hi {m a z} (h : a < m) : wrap m a z / m = z := by
  rw [wrap,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h, Nat.zero_add]

lemma enc_dec (m d z : ℕ) : enc m (upper m d z) (dec m d z) = z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    simp only [enc, upper,dec,Fin.cons_zero,Fin.cons_succ,ih,wrap, Nat.mod_add_div]

lemma dec_enc (m z : ℕ) {d : ℕ} (v : Vec d) (h : ∀ i, v i < m) :
    dec m d (enc m z v) = v ∧ upper m d (enc m z v) = z := by
  induction d with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
  | succ d ih =>
    obtain ⟨e,e'⟩ := ih (fun i=>v i.succ) (fun i=>h _)
    simp [enc,dec,upper,wrap_lo (h 0),wrap_hi (h 0),e,e']
    funext i; refine Fin.cases ?_ ?_ i <;> simp

lemma upper_le {a b} (m d) (h : a≤b) : upper m d a ≤ upper m d b := by
  induction d generalizing a b with
  | zero => exact h
  | succ d ih => exact ih (Nat.div_le_div_right h)

lemma wrap_bound {m a z k} (h : a < m) (e : z<k) : wrap m a z < m*k := by
  unfold wrap
  nlinarith

lemma enc_bound {m z k d} (e : z<k) (v : Vec d) (h : ∀ i, v i < m) :
    enc m z v < m^d * k := by
  induction d with
  | zero => simpa [enc] using e
  | succ d ih =>
    calc enc m z v < m*(m^d*k) := wrap_bound (h _) (ih _ (fun i=>h _))
         _ = _ := by ring

namespace R
variable {w h : ℕ}

lemma id_recov (m w h n) :
    (recov w h m n).id m = n := by
  unfold id recov wrap
  simp only [Nat.mod_add_div, enc_dec]

lemma recov_id {A : R w h} {m} (he : A.Small m) : recov w h m (A.id m)=A := by
  obtain ⟨_,hs,hi,ht⟩ := he
  have hl (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).1) (fun i=> (ht i).1)
  have hr (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).2) (fun i=> (ht i).2)
  have hin (z : ℕ) := dec_enc m z A.inp hi
  simp only [id, recov,(hr _).2,(hl _).2,(hin _).2,(hr _).1,(hl _).1,
    (hin _).1,wrap_hi hs,wrap_lo hs]

lemma id_lt {A : R w h} {m} (he : A.Small m) :
    A.id m < total w h m :=
  enc_bound (enc_bound (enc_bound (wrap_bound he.2.1 he.1)
    _ he.2.2.1) _ fun i=>(he.2.2.2 i).1) _ fun i=>(he.2.2.2 i).2

lemma recov_mono (m w h) (a b) (he : a≤b) :
    (recov w h m a).tm ≤ (recov w h m b).tm :=
  Nat.div_le_div_right (upper_le _ _ (upper_le _ _ (upper_le _ _ he)))

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

namespace Source
variable {q w h : ℕ} (P : Source q w h)

lemma steps_to {x n b y} (h : P.next x n b = some y) :
    P.legal x (P.row x n) ∧ (P.row x n).tm<P.clock x ∧ P.legal x (P.row x y) ∧
      (P.row x n).step P.mach x b=P.row x y := by
  dsimp only [next] at h; split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    unfold row at he
    simp only [row,ident, R.recov_id he.2.2.1]; exact ⟨he.1,he.2.1,he.2.2,trivial⟩
  · simp at h

lemma mem {x n} (h : P.legal x (P.row x n)) : n ∈ P.dom x := by
  have e := R.id_lt h.1
  simp only [row,R.id_recov] at e; exact Finset.mem_range.mpr e

lemma forward {x n b y} (e : P.next x n b = some y) : n < y := by
  by_contra! hy
  have hm := R.recov_mono (P.mrad x) w h y n hy
  have hk := congrArg R.tm (P.steps_to e).2.2.2
  simp only [row,R.step] at hk; omega

lemma S_nonneg (x n j) : 0≤ P.S x n j := by unfold S; positivity
lemma S_le (x n j) : P.S x n j ≤ 1 := by unfold S edge; split <;> split <;> norm_num

lemma S_pos {x n j} :
    0<P.S x n j ↔ P.next x n false=some j ∨ P.next x n true=some j := by
  unfold S edge; split <;> split <;> simp_all

open Finset
lemma avg_S (x n) (f) :
    P.avg x n f = ∑ j ∈ P.dom x, P.S x n j * f j := by
  let term (b : Bool) j : ℚ := if P.next x n b= some j then f j/2 else 0
  have he (b : Bool) : payoff f (P.next x n b)/2=∑ j∈P.dom x,term b j := by
    cases h : P.next x n b with
    | none => simp [term,payoff,h]
    | some j => simp [term,payoff,h,P.mem (P.steps_to h).2.2.1]
  have hk (j) : P.S x n j * f j= term false j + term true j := by
    unfold S edge term; split <;> split <;> norm_num <;> ring
  simp [avg,add_div,he,hk,sum_add_distrib]

lemma S_sub (x n) : ∑ j ∈ P.dom x, P.S x n j ≤ 1 := by
  have h := P.avg_S x n (fun _=>1)
  simp at h
  rw [← h]; unfold avg
  cases P.next x n false <;> cases P.next x n true <;> norm_num [payoff]

lemma dead {x n} (e : P.fin x n=true) (b) : P.next x n b = none := by
  simp only [fin,decide_eq_true_eq] at e
  simp [next,e.2.1]

lemma bounded (x k n) : 0≤P.potential x k n ∧ P.potential x k n ≤ 1 := by
  induction k generalizing n with
  | zero => unfold potential reward; split <;> norm_num
  | succ k ih =>
    cases h : P.fin x n with
    | true => simp [potential,reward,h,avg,P.dead h,payoff]
    | false =>
      have H (b) : 0 ≤ payoff (P.potential x k) (P.next x n b) ∧
            payoff (P.potential x k) (P.next x n b) ≤ 1 := by
        cases P.next x n b <;> simp [payoff, ih]
      have ht := H true
      have hf := H false
      simp [potential,reward,h,avg]
      constructor <;> linarith

lemma stable (x n k) (h : P.clock x ≤ (P.row x n).tm+k) :
    P.potential x k n=P.potential x (k+1) n := by
  induction k generalizing n with
  | zero =>
    have he (b) : P.next x n b=none := by
      simp only [Nat.add_zero] at h; simp [next,not_lt.2 h]
    simp [potential,avg,he,payoff]
  | succ k ih =>
    have he (b) : payoff (P.potential x k) (P.next x n b) =
                    payoff (P.potential x (k+1)) (P.next x n b) := by
      cases hb : P.next x n b with
      | none => rfl
      | some j =>
        apply ih
        have H := congrArg R.tm (P.steps_to hb).2.2.2
        simp only [R.step] at H
        omega
    change P.reward x n+ _=P.reward x n+_
    unfold avg; rw [he,he]

lemma pr_eq (x n) : P.pr x n=P.reward x n + P.avg x n (P.pr x) := by
  exact stable P x n (P.clock x) (by omega)

end Source
end ExactDerandomization.Base

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Fourth-root norms and integrated error estimates for the compressed estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Dyadic estimates, with nonnegative integer exponents only. -/
namespace ExactDerandomization.Est
noncomputable section
open Analysis At Hie Buf Finset

lemma box0 (i) : 0<box i := by unfold box; positivity
lemma dry0 (i) : 0<dry i := by unfold dry; have := box0 i; positivity
lemma box_one (i) : 1≤box i := by unfold box; exact one_le_pow₀ (by norm_num)
lemma dry_one (i) : dry i ≤ 1 := by unfold dry; exact inv_le_one_of_one_le₀ (box_one i)
lemma boxP (i j : ℕ) : box (i+j)=box i*box j := pow_add ..
lemma dryP (i j : ℕ) : dry (i+j)=dry i*dry j := by simp only [dry,boxP,mul_inv]
lemma boxM (i j) : box (i*j)=(box i)^j := pow_mul ..
lemma box_mono : Monotone box := by
   intro a b e; unfold box; gcongr; linarith

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega
lemma gap_end (L : ℕ) : gapD L (L-1)=1 := by simp [gapD]

end
end ExactDerandomization.Est

end

section

/-! Averaging on the rate conditions, without any frozen bits.
In this calculation w=0. The outer variant uses deterministic exact
endpoint equality. -/
set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]
lemma rr (i) : rate i = dry i^4 := rfl

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]

lemma shrink {a b} (h:a≤b) : rate b/rate a=dry (b-a)^4 := by
   have he : rate b=dry (b-a)^4*rate a := by
      calc rate b=dry (b-a+a)^4 := by rw [Nat.sub_add_cancel h,rr]
           _ = _ := by rw [dryP,rr,mul_pow]
   rw [he,mul_div_cancel_right₀ _ (rate_pos _).ne']
lemma swell {a b} (h:a≤b) : rate a/rate b=box (b-a)^4 := by
   rw [← inv_div (rate b),shrink h,dry,inv_pow]
   simp
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchicalEstimator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The hierarchical estimator and its well-founded error induction.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Analytical estimator over the hierarchy. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

namespace Scene
variable (v : Scene n)
lemma aligned (i) : (v.stage i).p=v.P := Prize.par ..
lemma fits (h:v.SetUp) {i} (hi:i≤v.roof) : 2^i ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega) hi) h.fuel

end Scene

lemma stayed (p : Const) (k l : ℕ) (he:l≤k+pad p) :
   rate k/rate l≤box (4*pad p) := by
   rcases le_total l k with hs|hs
   · rw [shrink hs]; calc _ ≤ (1:ℝ)^4 := pow_le_pow_left₀ (dry0 _).le (dry_one _) 4
                          _ ≤ _:=by norm_num; exact box_one _
   · rw [swell hs, ← boxM]; apply box_mono; omega

namespace Kind

lemma lowp (k : Kind) : delta ≤ k.theta := by cases k <;> norm_num [theta,delta,A]
lemma highp (k : Kind) : k.theta≤1:=by cases k <;> norm_num [theta,delta,A]
lemma wall (p : Const) (k l) (v : Kind) {x} (h:x≤v.theta) :
    v.piece p k l x=0 := by
   cases v
   · exact bfrag_low _ _ _ _ h
   · exact bfrag_low _ _ _ _ h
   · exact Qc_low h
   · exact rzero _ h

end Kind

namespace Quest
variable (p:Quest)

lemma wall0 (s:Scene n) {x} (h:x≤p.tag.theta/2) : p.phi s x=0 := by
   have hz :=p.tag.lowp; have he :=dp
   unfold phi; split
   · apply Kind.wall; linarith
   · exact rising_bot (by linarith) h

lemma ampl {s : Scene n} {M} (h : p.ready s M) : p.i≤p.a+pad s.P := by
   obtain ⟨-,-,-,-,-,ht⟩:=h
   cases he:p.tag <;> rw [he] at ht <;>
     first | exact ht | exact ht.1 | (obtain rfl':= show p.i=p.a from ht.1; omega)

end Quest

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset
variable {n : ℕ} [Fact n.Prime]

namespace Tonic
variable {p : Const} (u : Tonic p)
lemma fee {q:Quest} {s:Scene n} (hv:Tonic s.P) {M} (h:q.ready s M) :
    TS q.tag.theta hv.R (q.trio s) :=
    hv.entry q.tag q.i q.a q.main q.two (q.ampl h)
end Tonic

end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}

namespace Scene
variable (s:Scene n)
lemma mature (i) : s.stage (i+1)=(s.stage i).next n := rfl

end Scene
end
end ExactDerandomization.Net

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityDecision
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Conditioning at the initial configuration and deterministic separation of acceptance probabilities.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Stage
noncomputable section
open Hie Est At Analysis Buf Net Finset

namespace Raw
variable {q w h : ℕ} (P : Base.Source q w h) (x : Word) (u : Wares)

lemma honestly : (H P x u).Correct := by
   let Q:=H P x u
   change Q.Correct; refine ⟨?_,fun i=>?_,fun i=>?_,?_⟩
   · constructor
     · intro i j; change 0≤(P.S x i j:ℝ); exact_mod_cast (P.S_nonneg x i j)
     · intro i j; change (P.S x i j:ℝ) ≤1*rate 0; rw [rate0,one_mul]; exact_mod_cast P.S_le x i j
     · intro i; change ∑ j∈P.dom x,(P.S x i j:ℝ)≤ 1
       exact_mod_cast P.S_sub x i
     intro i j hi
     change 0< (P.S x i j:ℝ) at hi
     have he:=(P.S_pos (x:=x) (n:=i) (j:=j)).1 (by exact_mod_cast hi)
     have ht b (e : P.next x i b=some j): i∈P.dom x ∧ j∈P.dom x∧i<j :=
       ⟨P.mem (P.steps_to e).1,P.mem (P.steps_to e).2.2.1,P.forward e⟩
     rcases he with h|h <;> exact ht _ h
   · change 0≤(P.reward x i:ℝ); unfold Base.Source.reward; split <;> norm_num
   · have hp:=P.bounded x (P.clock x) i
     change (0:ℝ)≤ (P.pr x i:ℝ) ∧ (P.pr x i:ℝ)≤1
     unfold Base.Source.pr; exact_mod_cast hp
   ext i
   have ht:=P.pr_eq x i
   rw [P.avg_S] at ht
   change (P.pr x i:ℝ)= (P.reward x i:ℝ)+∑ j∈P.dom x,(P.S x i j:ℝ)*(P.pr x j:ℝ)
   exact_mod_cast ht

end Raw

variable {q w h n : ℕ} [Fact n.Prime]

namespace Matter
variable (m : Matter q w h n)
lemma cseq {p:m.w0.Proof} (he:m.ready p) {k : ℕ} (h:k≤ m.B) :
      (m.s.stage k).S ⊆ range (m.w0.levels m.B) := by
   have hk (j : ℕ) : (m.s.stage j).S ⊆ range (2^m.B*m.w0.p.M^j) := by
      induction j with
      | zero=>
        change range (m.P.size m.x) ⊆ range _
        simpa using range_mono he.2.1
      | succ j ih=>
        intro x hx
        rw [m.s.mature,Stg.next] at hx
        obtain ⟨y,hv,i,hu,rfl⟩:=repr_copy hx
        have hl:=mem_range.1 (ih hv)
        let M:=m.w0.p.M
        have hM:(m.s.stage j).p.M=M:=by rw [m.s.aligned]; rfl
        apply mem_range.2
        rw [hM]; rw [hM] at hu
        unfold radix; rw [pow_succ]
        change i+M*y<2^m.B*(M^j*M)
        nlinarith
   apply (hk k).trans (range_mono ?_)
   let M:=m.w0.p.M
   have he:M≤2^M:= le_trans (by omega) (exp_big M)
   change 2^m.B*M^k ≤ 2^((1+M)*m.B)
   rw [add_mul,pow_add,pow_mul,pow_mul]
   gcongr <;> first | omega | positivity | exact Nat.one_le_pow M 2 (by omega)
lemma lineup {p:m.w0.Proof} (he:m.ready p) : m.s.SetUp := by
   refine ⟨Raw.honestly ..,rfl,he.2.2.2.1,he.2.2.2.2,
        fun i hi=> le_trans (card_le_card (m.cseq he hi)) (by simp [s]),fun i hi=>?_,p.wind⟩
   apply (m.cseq he hi).trans (range_mono ?_)
   apply le_trans _ he.2.2.2.2
   change 2^m.w0.density m.B ≤ 2^(m.w0.top m.B+m.B+m.w0.density m.B+1)
   exact Nat.pow_le_pow_right (by omega) (by omega)

end Matter
end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform prime-field enumeration and finite arithmetic for deterministic probability decisions.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset

variable {n:ℕ} [Fact n.Prime]

namespace Print
set_option synthInstance.maxSize 4096
noncomputable section

omit [Fact (Nat.Prime n)] in
lemma rn (x:Page)(h:brief x n): ncard (den n x)=x:= by
   obtain ⟨⟨ht,hf⟩,hq,hz⟩:=h
   simp [ncard,den,vmap,ZMod.val_natCast,Nat.mod_eq_of_lt,ht,hf,hq,hz]
lemma built (x:Stamp)(h:on x n):∃ s:Channel n,badge s=x:=by
   obtain ⟨ha,hb,hk⟩:=h
   have hp : den n x.1 ≠0:= by
      intro he; apply hb; rw [← rn x.1 ha,he]; simp [ncard,vmap,Prod.ext_iff]
   exact ⟨(⟨den n x.1,hp⟩,den n x.2),by simp [badge,rn x.1 ha,rn x.2 hk]⟩
lemma fill (x:Issue)(h:revealed x n): ∃ s:Env n 0,issued s=x:=by
   rcases x with ⟨a,b,c⟩
   obtain ⟨u,rfl⟩:= built a h.1
   obtain ⟨v,rfl⟩:= built b h.2.1
   obtain ⟨w,rfl⟩:= built c h.2.2
   exact ⟨(u,v,w,(0:Salt 0)),rfl⟩

end
open Kn

end Print
end ExactDerandomization.Grain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_SparseRows
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Sparse row encodings, slot selection, and virtual baselines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Stem
open Counter Relay Rill Fret Reed Analysis Hie At Finset Seats Buf

namespace Depot
noncomputable section
variable (p:Depot)
namespace Trust
variable {p:Depot}(h:p.Trust)
include h

lemma snatch {i} (hi:i∈p.S)(hh:p.y.ts i ≠ line p.y.base):∃ j,p.live j∧p.pos j=i:= by
   by_contra! hp
   exact hh (h.off i hi (fun j he hx=> hp j he hx))

lemma coast_true (K): p.y.rk p.S K=coast p K:= by
   let b:=p.y.base; let s:=p.space
   let f(i):=(p.qpoint i).1
   let g(i):=(p.y.ts i).1
   have hv {x:ℝ} (hx:b ≤ x):
        ((range p.n).filter (fun i=> x< f i)).card=(p.S.filter (fun i=> x< g i)).card:=by
      let l:=(range p.n).filter (fun i=>x<f i); let w:=p.S.filter (fun i=> x< g i)
      have hh (i)(hi:i∈l):p.live i ∧ f i=g (p.pos i):=by
         by_cases ht:p.live i
         · exact ⟨ht,congrArg Prod.fst (ite_eq_left ht)⟩
         have hh:f i=b:=congrArg Prod.fst (show p.qpoint i=line p.y.base from ite_eq_right ht)
         have hl:x<f i:=(mem_filter.1 hi).2; linarith
      have he: l.image p.pos=w:=by
          ext i; constructor
          · intro ht; obtain ⟨j,h1,rfl⟩:=mem_image.1 ht
            exact mem_filter.2 ⟨h.into j (hh j h1).1,(mem_filter.1 h1).2.trans_eq (hh j h1).2⟩
          intro ht; obtain ⟨ha,hb⟩:=mem_filter.1 ht
          have he:p.y.ts i ≠ line p.y.base:=fun hg=> (not_lt_of_ge hx)
                                                        (hb.trans_eq (congrArg Prod.fst hg))
          obtain ⟨j,h1,h2⟩:=h.snatch ha he
          have hs:f j=g (p.pos j):=congrArg Prod.fst (show p.qpoint j=p.y.ts (p.pos j) from ite_eq_left h1)
          rw [h2] at hs
          exact mem_image.2 ⟨j,mem_filter.2 ⟨mem_range.2 (h.card0 j h1),hb.trans_eq hs.symm⟩,h2⟩
      rw [← show l.image p.pos=p.S.filter _ from he]
      symm; refine card_image_iff.2 (fun i hi j hj hz=>h.uniq i j (hh i hi).1 (hh j hj).1 hz)
   let u:=max (rank p.S g K) b
   let v:=coast p K
   have hh(x:ℝ) : (x<u)↔ x<v:=by
      change x < max (rank p.S g K) b ↔ x < max (rank (range p.n) f K) b
      by_cases ht:b ≤ x
      · rw [lt_max_iff,lt_max_iff]; have hg:=h.hp.trans ht
        rw [rank_gt hg,rank_gt hg,hv ht]
      have ht:x<b:=by linarith
      simp [lt_max_iff,ht]
   change u=v; rcases lt_trichotomy u v with he|he|he
   · exact False.elim (lt_irrefl _ ((hh u).2 he))
   · exact he
   exact False.elim (lt_irrefl _ ((hh v).1 he))

open scoped Classical
variable {z:ColorF p}

lemma restates {i}(he:p.live i): (ColorF.mapG p z).first (p.pos i)=z.pts i:=by
   have hh:∃ j,p.live j∧p.pos j=p.pos i:=⟨i,he,rfl⟩
   simp only [ColorF.mapG,dite_eq_left hh]
   obtain ⟨ht,hz⟩:= Classical.choose_spec hh; rw [h.uniq (Classical.choose hh) _ ht he hz]

lemma region (c:GoodS z)(he:0< z.tau):
     Blob.acc (ColorF.mapG p z) p.y p.S z.K z.tau:=by
   refine ⟨fun i hi=>?_,(h.coast_true z.K).symm ▸ c.2⟩
   unfold ColorF.mapG; dsimp only
   split
   · next hp=>
     obtain ⟨ha,hb⟩:= Classical.choose_spec hp
     have hu:=c.1 _ ha
     unfold qpoint at hu; rw [ite_eq_left ha,hb] at hu
     exact hu
   simp only [sub_self,abs_zero] <;> positivity

lemma onward {c:ColorF p}(z:GoodS c)(he:0 < c.tau) (b:Bool):
    Blob.expose c.tau (ColorF.mapG p c) b p.S =
        ((range p.n).filter (ColorF.hoot p c b)).image p.pos:=by
    let D:= Blob.expose c.tau (ColorF.mapG p c) b p.S
    have ht {i}(hh:p.live i): p.pos i∈D↔ColorF.hoot p c b i:=by
       have he:= h.into i hh
       cases b <;> unfold D <;>
           simp only [Blob.expose,ColorF.hoot,h.restates hh,he,show (ColorF.mapG p c).kth=c.kth from rfl,mem_filter,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] <;> grind
    change D=_
    ext i; constructor
    · intro hz
      have hi:i∈p.S:= Blob.expose_subset p.S _ _ _ hz
      have hF: p.y.ts i≠ line p.y.base:=by
          intro hh
          exact Blob.missing_baseline (h.region z he) he b (congrArg Prod.fst hh) hz
      obtain ⟨j,hv,rfl⟩:=h.snatch hi hF
      exact mem_image.2 ⟨j,mem_filter.2 ⟨mem_range.2 (h.card0 j hv),(ht hv).1 hz⟩,rfl⟩
    intro hi; obtain ⟨j,hv,rfl⟩:=mem_image.1 hi
    exact (ht (mem_filter.1 hv).2.1).2 (mem_filter.1 hv).2

lemma amount0 {c:ColorF p}(hc:GoodS c)(he:0 < c.tau)(b:Bool):
    ((range p.n).filter (ColorF.hoot p c b)).card  ≤  c.K:=by
   have hv:=Blob.exposure_count (h.region hc he) he b
   rw [h.onward hc he b,card_image_iff.2] at hv
   · exact hv
   intro i hi j hj ht
   exact h.uniq _ _ (mem_filter.1 hi).2.1 (mem_filter.1 hj).2.1 ht
end Trust
end
end Depot
end ExactDerandomization.Stem

end

section

namespace ExactDerandomization.Stem
open Counter Relay Rill Fret Reed Analysis Hie At Finset Seats Buf Lu Depot.Trust
open Lyric
noncomputable section
/- main (b=false) weight argument o. b=true witness uses score I,
not the upper guarding score. -/

namespace Cage
variable (p:Cage)

variable (s: Seats) (d:Depot)(θ:ℝ)(o:Bool→Trio) (c T:ℕ)

namespace Ink
variable {p s d θ o c T}(h:Ink p s d θ o c T)
include h
private lemma crew (i j) : Lu.Standard (film s i j) (campk p.kn) T:=
    ⟨h.goodF i j,spanFilm h.expire ..⟩

omit h in
lemma fix0(i j a): (film s i j).bench (p.relay0) a=film s a 0:=by
                simp [film,bench,Branch.port,panelx,stairs]
lemma crowny {i} (he:i=0∨i<p.m):Chor (campk p.kn) c T (film s i 0) p.crown (d.y.rk d.S p.k) := by
    have hv : (film s i 0).freq p.relay0=range d.n:=by rw [h.mp]
    let F:=fun i=>(d.qpoint i).1
    have he0 : Chor (campk p.kn) c T (film s i 0) (.heap false p.relay0 (p.firstC true)) (rank (range d.n) F p.k):=by
       rw [← hv]
       apply Chor.little (h.goodF i 0)
       · change p.m < 2^((p.m+2)*s.d)
         rw [h.hi,mul_one]; have hz:= Relay.growing (p.m+2); omega
       intro a hz
       rw [hv,h.mp] at hz
       rw [(fix0 (p := p) (s := s))]
       exact .byear (h.hues a (mem_range.1 hz) true)
    rw [h.ok.coast_true]
    unfold coast; rw [max_comm]
    exact (h.crew ..).up0 (.byear (h.srcT i he)) he0

lemma sculpt {i} (hi:d.live i) (b):
    Chor (campk p.kn) c T (film s i 0) (p.figure b) (d.y.val d.S p.k (o b) (d.pos i)) := by
   have hn:i<p.m:=(h.ok.card0 i hi).trans_eq h.mp
   have ht : d.qpoint i=d.y.ts (d.pos i):= ite_eq_left hi
   apply h.composition hn hi b _ (h.crowny (Or.inr hn)) _
   · rw [← ht]; exact .byear (h.hues i hn true)
   rw [← ht]; exact .byear (h.hues i hn false)
end Ink

namespace Ink
variable {p s d θ o c T}(h:Ink p s d θ o c T)
include h
omit h in
private lemma probeB (b f:Bool) (i x):p.probeX b f s.l.x ((film s i 0).info,x)  ≤ 1:=by
   cases f <;> simp [probeX] <;> grind
lemma orb {f q}(hq:Test.extra (p.realkey f) p.lo*s.d ≤ T){X:ℝ}
   (hx:Chor (campk p.kn) c T (film s q 0) (p.realkey f) X):
    ∃ a:Coin, |X-a.v|  ≤  θ/10000 ∧ ∀ b,(film s q 0).rite (p.tolls f c) (p.badge0 b f).check
                                              (p.probeX b f s.l.x ((film s q 0).info,a)):=by
   let m:=film s q 0; let v:=p.realkey f
   have hM:1 ≤ c:=by have:=h.hc; omega
   let C:= p.gauge f c; let H:=p.pin f*s.d
   obtain ⟨w,h0⟩:=flex (sing hx hM (H:=H) (by
         unfold Test.extra at hq; rw [add_mul] at hq; exact hq))
          (Lyric.cost_hi hM) (show v.cost c ≤ C by unfold C gauge Test.seatC v; omega) le_rfl
   let Y:=Coin.mult (scaleC (campk p.kn) v.weight m.l.x m.info) (Coin.place (w H) (2^H))
   have hm:= (h.crew q 0).st; have hi:=stable_home hm
   have hz:(p.badge0 true f).i=v.weight:=rfl
   have ht:= (p.badge0 true f).accuracy hi (h0 _ m.hm).1
   change |Y.v-X|  ≤  massB v.weight s.d*2/(2:ℝ)^H at ht
   have hd:1 ≤ s.d := h.hi.ge
   have he : |Y.v-X| < (massB p.lo s.d)⁻¹/2:= lt_of_le_of_lt ht (Test.f_marg s.d v.weight p.lo hd)
   have hg := h.θp; have hp:0<(massB p.lo s.d)⁻¹ :=by positivity
   refine ⟨Y,?_,fun b x hh=>?_⟩
   · rw [abs_sub_comm]; linarith
   let i:=p.probeX b f s.l.x (m.info,Y)
   have hP : lb i  ≤ 1:= by exact lb_mono ((probeB (p := p) (s := s)) b f q Y)
   have hv:4 ≤ C:=by unfold C gauge Test.seatC; omega
   exact (p.badge0 b f).query (hm x hh) (by  omega)
                    (t:=H) rfl (h0 x hh) (show Punct (m.seat x) C i by
                         unfold Punct; change _+_ ≤ C*s.d; nlinarith) rfl
lemma asks {q v b f}:
      p.probeX b f s.l.x ((film s q 0).info,v)≠0 ↔
        if f then θ*(ratioX b f).v < v.v else v.v < θ*(ratioX b f).v:=by
   cases f <;> unfold probeX <;> simp [Coin.low_eq,h.θq]

end Ink
end Cage
end
end ExactDerandomization.Stem

end

section

namespace ExactDerandomization.Stem.Cage
open Counter Relay Rill Fret Reed Analysis Hie At Finset Seats Buf Lu Depot.Trust
open Lyric
noncomputable section
open scoped Classical
variable (p:Cage) (s:Seats) (d:Depot)(θ:ℝ)(o:Bool→Trio) (c T:ℕ)

namespace Ink
variable {p s d θ o c T}(h:Ink p s d θ o c T)
include h
lemma ht0 : 0<θ:=by
   have hp:0<(massB p.lo s.d)⁻¹:=by positivity
   have hv:=h.θp; linarith
lemma colorBlock {i} (v w: Coin)(b:Bool){z:Ballot d}(hp:z.wt.tau=θ)(hf:z.wt.kth=w.v)(hy:z.wt.pts i=v.v):
   z.wt.hoot d b i ↔
     d.live i ∧ p.probeX b true s.l.x ((film s i 0).info,v)≠0
                ∧ p.probeX b false s.l.x ((film s 0 0).info,w)≠0:=by
   rw [h.asks (q:=i),h.asks (q:=0)]
   unfold ColorF.hoot
   rw [hp,hf,hy]
   cases b
   · simp only [Bool.false_eq_true,ite_false, if_false,ite_true, if_true,ratioX]
     rw [Coin.place0 _ _ (by norm_num),Coin.place0 _ _ (by norm_num)]; norm_num <;> ring_nf <;> simp
   simp only [ite_true, if_true,ratioX, Bool.false_eq_true,ite_false, if_false]
   rw [Coin.place0 _ _ (by norm_num),Coin.place0 _ _ (by norm_num)]; norm_num <;> ring_nf <;> simp

lemma cost_vol(b:Bool):1 ≤  c∧c ≤ p.OutC c∧2 ≤ p.OutC c∧1  ≤ p.tolls b c∧p.tolls b c  ≤ p.OutC c:=by
   have hz:=h.hc
   cases b <;> unfold OutC goodz tolls Badge.tariff Oven.price Oven.bill Badge.tariffStart <;> omega

lemma chose (hp:prepare p*s.d ≤ T):∃ u,Style p s d θ c u:= by
    let f(i:ℕ):=(d.qpoint i).1
    let v:= coast d p.k
    have hP:p.Peer false*s.d ≤ T ∧ p.Peer true*s.d ≤ T:=by unfold prepare at hp; rw [add_mul] at hp; omega
    have hs:Chor (campk p.kn) c T (film s 0 0) (p.realkey false) v:=by
       unfold v; rw [← h.ok.coast_true p.k]; exact h.crowny (Or.inl rfl)
    obtain ⟨w,hU,hW⟩:=h.orb (f:=false) hP.1 hs
    have he(i:ℕ):∃ w:Coin,i<p.m→ |f i-w.v|  ≤  θ/10000 ∧ ∀ b,(film s i 0).rite (p.tolls true c)
                                    (p.badge0 b true).check (p.probeX b true s.l.x ((film s i 0).info,w)):=by
       by_cases hi:i<p.m
       · obtain ⟨w,h⟩:=h.orb (f:=true) (X:=f i) hP.2 (Chor.byear (h.hues i hi true))
         exact ⟨w,fun _=>h⟩
       exact ⟨Coin.ofZ 0,fun h=> (hi h).elim⟩
    choose wt hw using he
    let u:Ballot d:=⟨⟨θ,p.k,w.v,fun i=>(wt i).v⟩⟩
    refine ⟨u,rfl,rfl,⟨fun i hi=>(hw i ((h.ok.card0 i hi).trans_eq h.mp)).1,hU⟩,fun i hi b=>?_⟩
    let x:=film s i 0
    have hg:= h.get i hi
    have hz:= (h.colorBlock (wt i) w b (z:=u) (i:=i) rfl rfl rfl)
    have hl:= h.cost_vol false; have hr:=h.cost_vol true
    have ha:x.rite (p.OutC c) (transformed ⟨_,centerK⟩ (p.badge0 b false).check)
                  (p.probeX b false s.l.x ((film s 0 0).info,w)):=importD _ (Board.centeral s i 0)
                                     (higher (hW b) hl.2.2.2.1 hl.2.2.2.2)
    have hb:=higher ((hw i hi).2 b) hr.2.2.2.1 hr.2.2.2.2
    have hh:= Seats.blankD (rocks (h.goodF i 0)) hl.2.2.1
    unfold Game; split
    · next e=>
      obtain ⟨h1,h2,h3⟩:=hz.mp e
      exact ⟨steer ha (fun he=> (h3 he).elim) (fun hi=>steer hb (fun he=> (h2 he).elim)
                                     (fun _=> higher hg.1 hl.1 hl.2.1)),punct_up hg.2 hl.2.1⟩
    next e=>
      refine ⟨steer ha (fun _=>hh) (fun hA=>steer hb (fun _=>hh) ?_),punct0 (stable_home h.align).1 hl.2.2.1⟩
      intro hC
      have h1: d.tag i=0:=by by_contra he; apply e (hz.2 ⟨he,hC,hA⟩)
      rw [h1] at hg; exact higher hg.1 hl.1 hl.2.1

lemma shoots {u:Ballot d}(he:Style p s d θ c u)(i:ℕ)(b:Bool):
     let v:= valN p _ u b i
     (film s i 0).rite (voteC p c) (p.belt b) v ∧ Punct s.head (voteC p c) v:=by
    dsimp only
    let m:=p.OutC c
    let S:=film s i 0
    have hl:= (h.cost_vol true).2.2.1
    let q:=p.shaft b
    have hu : q.b.key S.head=i:=by simp [q,shaft,Branch.key,fellow,leftQ,S,film,info,panelx]
    have hz : Punct S.head m (q.N S):=by
       have he1:= lb_le_inc p.m
       change lb p.m +1 ≤ p.OutC c*s.d
       unfold OutC goodz; rw [h.hi]; omega
    have hA:= q.earns (rocks (h.goodF i 0)) hl (Game p d u b) hz (fun j hj=>by
         have hv:S.bench q.b j=film s j 0:=by
             simp [S,bench,film,q,shaft,fellow,Branch.port,panelx,stairs]
         rw [hv]; exact ⟨(he.serve j hj b).2,(he.serve j hj b).1⟩)
    dsimp only at hA
    rw [hu] at hA
    exact ⟨hA.2,punct_up hA.1 (by unfold voteC; omega)⟩

end Ink

namespace Style
variable {p s d θ c u}(h:Style p s d θ c u)
include h
omit h in
lemma markers {o T} (hx:p.Ink s d θ o c T)(b): Seek.part (Game p _ u b) p.m=
         (range d.n).filter (ColorF.hoot d u.wt b):=by
   unfold Seek.part; rw [hx.mp]; ext i; simp only [mem_filter]
   by_cases hp:ColorF.hoot d u.wt b i
   · have hs:d.tag i≠0:=hp.1
     unfold Game; rw [ite_eq_left hp]; simp only [hp]; tauto
   unfold Game; rw [ite_eq_right hp]; simp only [hp] <;> simp
lemma ck {o T} (hx:p.Ink s d θ o c T)(b):(Seek.part (Game p _ u b) p.m).card ≤ p.k:=by
    rw [(markers (u := u)) hx,← h.rightP]; exact hx.ok.amount0 h.legally (h.height.symm ▸ hx.ht0) b

omit h in
lemma park {b i}(hi:listed p d u b i):
     let k:=child p _ u b i
     ColorF.hoot d u.wt b k ∧ valN p d u b i=Seek.bin k (Game p _ u b k)∧(Seek.part (Game p d u b) k).card=i:=by
    let v:=Game p d u b
    obtain ⟨j,hj,hr,hg⟩:= (Seek.casebook v i p.m).resolve_left hi
    have hs:child p d u b i=j:=by change Relay.mark ((Seek.relief v i p.m).2)=_; rw [hg]; simp [Seek.bin,Relay.mark]
    have hh:v j≠0:=(mem_filter.1 hj).2
    dsimp only; rw [hs]
    unfold v Game at hh; split at hh
    · exact ⟨by assumption,hg,hr⟩
    contradiction
lemma many {b i}(hi:listed p d u b i){T o}(hx:p.Ink s d θ o c T):i<p.k:=by
    have ht:= not_le.1 (mt Seek.missed.2 (show (Seek.relief (Game p _ u b) i p.m).2≠0 from hi))
    exact ht.trans_le (h.ck hx b)
omit h in
lemma hears {T o b i} (hx:p.Ink s d θ o c T)(he:ColorF.hoot d u.wt b i):∃ j,listed p d u b j∧child p d u b j=i:=by
    let v:=Game p d u b; let u0:=(Seek.part v i).card
    have ha : v i≠0:=by unfold v Game; rw [ite_eq_left he]; exact he.1
    have hg:valN p d u b u0=Seek.bin i (v i):=Seek.order ((hx.ok.card0 i he.1).trans_eq hx.mp) ha rfl
    refine ⟨u0,?_,?_⟩
    · unfold listed; rw [hg]; exact ne_of_gt (Seek.binpos ..)
    unfold child; rw [hg]; simp [Seek.bin,Relay.mark]
omit h in
lemma lonely {T o b i j}(hx:p.Ink s d θ o c T)
    (ht:listed p d u b i)(he:listed p d u b j)(hp:d.pos (child p d u b i)=d.pos (child p d u b j)): i=j:=by
   have ha:=(park (p := p) (d := d) (u := u)) ht; have hz:=(park (p := p) (d := d) (u := u)) he
   dsimp only at ha hz
   have hb:=hx.ok.uniq _ _ ha.1.1 hz.1.1 hp
   rw [hb,hz.2.2] at ha; exact ha.2.2.symm
end Style
end
end ExactDerandomization.Stem.Cage

end

section

namespace ExactDerandomization.Stem.Cage
open Counter Relay Rill Fret Reed Analysis Hie At Finset Seats Buf Lu Depot.Trust Ink
open Lyric
noncomputable section
open scoped Classical
variable (p:Cage) (s:Seats)(d:Depot)(θ:ℝ)(o:Bool→Trio)(c T:ℕ)

namespace Ink
variable {p s d θ o c T}(h:Ink p s d θ o c T)
include h
lemma spaceG: 1  ≤  voteC p c ∧ voteC p c ≤ p.lastP c ∧ p.lastP c  ≤ p.totalG c:=by
    have he:=(h.cost_vol true).2.2.1; unfold lastP totalG; unfold lastP voteC at *; omega
theorem fruitage {u:Ballot d}(hs:Style p s d θ c u)(i b) (H:ℕ)
   (hk:H+p.skyG*s.d ≤ T):
    (film s i 0).band (p.totalG c) H (p.root b) (p.fruit b) (spice p d i o b u):=by
   have ⟨hC,hD,hH⟩:=h.spaceG
   let q:=p.belt b; let j:=valN p d u b i; let C:= p.lastP c
   have hu:=h.shoots hs i b
   have hp:= h.goodF i 0
   have hj: (film s i 0).rite C q j:= higher hu.1 hC hD
   have hc:1 ≤  C:=hC.trans hD; have hm:1 ≤ c:=by have:=h.hc; omega
   have hA:H+(p.figure b).tail*s.d  ≤  T:=by
       have he:(p.figure b).tail  ≤  p.skyG:=by cases b <;> unfold skyG <;> omega
       exact (Nat.add_le_add_left (Nat.mul_le_mul_right s.d he) H).trans hk
   apply Seats.avis (higher hj hc hH)
   · intro hz
     unfold spice; rw [ite_eq_left hz]
     let f:=p.zbase b
     have hf: Chor (campk p.kn) c T (film s i 0) f 0:=by
        have ht:Lu.Standard (film s i 0) (campk p.kn) T:=⟨hp,spanFilm h.expire i 0⟩
        convert ht.shins c (p.root b) 0 (by simp) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
     exact flex (sing hf hm (H:=H) (by have he:H  ≤  T:= (Nat.le_add_right ..).trans hA
                                       simpa only [f,zbase,tail,son,zero_mul,add_zero]))
             (Lyric.cost_hi hm) (by change powder 100  ≤  4*(p.lastP c); unfold lastP powder; omega) le_rfl
   intro hj0
   let a:=Style.child p d u b i
   have ht : Style.listed p d u b i:= hj0
   have hh:d.live a:=(Style.park ht).1.1
   have ha:berth ⟨_,rearmK⟩ (film s i 0) j= film s a 0:=by
       simp only [berth,j,a,film,info,panelx,Style.child,rearmM,stairs,Reed.V,dec_round,ite_true, if_true]
   apply advises (rocks hp) (punct_up hu.2 hD) hc hj
   rw [ha]
   unfold spice; rw [ite_eq_right hj0,←h.seats0 b]
   apply flex (sing (h.sculpt hh b) hm hA) (cost_hi hm) _ le_rfl
   change p.exitP c b  ≤  C; unfold C lastP; cases b <;> omega
end Ink

lemma bloom (h:Ink p s d θ o c T) (hp:p.skyG*s.d ≤ T):∃ u,Harvest p s d θ o c T u:=by
   obtain ⟨u,hv⟩:= h.chose (show _ from (Nat.mul_le_mul_right _ (show prepare p  ≤  p.skyG by unfold skyG; omega)).trans hp)
   obtain ⟨h1,h2,h3⟩:=h.spaceG
   exact ⟨u,hv,h1.trans (h2.trans h3),fun i b=>⟨higher (h.shoots hv i b).1 h1 (h2.trans h3),
            punct_up (h.shoots hv i b).2 (h2.trans h3)⟩,h.fruitage hv⟩

end
end ExactDerandomization.Stem.Cage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Terrain.Stone.D _root_.OAI.ExactDerandomization.Terrain.Stone.W _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Instruction encodings and resource parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset

/- Types used by the spine of the system. -/
variable {α} [Wire α]

namespace Age
lemma gap_step {n i:ℕ} (h:i+1<L n):gap n i=2*gap n (i+1):=by
   unfold gap; rw [show L n-1-i=L n-1-(i+1)+1 by omega,pow_succ]; omega
lemma endbirth {n i a b:ℕ}(h:i+1=L n)(ha:Brole a)(hb:¬Brole b)(ht:b ≤ 64):
    slackT n a i=1∧ weight n a i+1 ≤ weight n b 0:=by
   have hk:slackT n a i=1:=by unfold slackT gap; rw [ite_eq_left ha,h.symm]; simp
   have hc:slackT n b 0=1:=ite_eq_right hb
   have hp:= sooner (k:=0) (hk.trans hc.symm)
                    (show a<b by unfold Brole at *; omega) ht
   rw [hc] at hp; exact ⟨hk,hp⟩

end Age
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
open Foil Age
noncomputable section
variable {q w h:ℕ}(r:Rock q w h)
namespace Moon

lemma craned (x:Word) (a:ℕ) (he:Print.publish (r.n x) a=true):
   a ≤  hill0 r x:=by
   change decide _=_ at he; obtain ⟨hg,hx⟩:=of_decide_eq_true he
   obtain ⟨s,hA⟩:= Print.fill (dec a) hg
   have h0:=Print.boxbound s; rw [hA,hx] at h0
   exact h0.le.trans (by unfold hill0 WaresCap; omega)

lemma scouttop {v:Crt} (x) (hp:permit r.w (r.B x) (r.n x) v):
   enc v  ≤  topo r x:=by
   obtain ⟨a,⟨m,l⟩,⟨⟨i,u,k,t⟩,b,j,h1⟩,p⟩:=v
   let N:=hill0 r x
   have he:m ≤ M r x:= hp.2.1
   have hG:l<Period m a:= hp.2.2.1
   have hl:l ≤ m:= by
       unfold Period at hG
       split at hG
       · have hx:= Relay.lb_le_inc m; change l<Relay.lb m at hG; omega
       omega
   have hz:p ≤ N:= craned r x p hp.1
   let q:Scout:=((i,u,k,t),b,j,h1)
   have HH:a ≤ N∧ m  ≤  N :=by
       have hx: a ≤ 17:=by
         obtain ⟨⟨_,hj⟩,_⟩|⟨⟨_,hj⟩,_⟩:=hp.2.2.2
         all_goals dsimp only at hj
         · unfold Bob at hj
           change _ ∨ a=12∧ _ ∨ a=14 ∨a=15 ∨a=16∧_ at hj
           grind
         grind
       unfold N hill0; omega
   have hk : i ≤ N ∧ u ≤ N ∧ k ≤ N ∧ t ≤ N∧ b ≤ N∧ j ≤ N:=by
      let L:=roof r x
      rcases hp.2.2.2 with ⟨hs,ht⟩|⟨hs,ht⟩
      · obtain ⟨h1,h2,h3,h4,h5,h6⟩:=ht
        obtain ⟨ha,hb⟩:=hs.1
        change b<5 at ha; change b≠0∨j=0 at hb
        change i ≤ u at h2; change k ≤ t at h3; change u+m ≤ roof r x at h4; change t+m ≤ roof r x at h5
        change (aspect (b,j)).sane r.w.p i k at h6
        unfold N hill0
        interval_cases b <;> simp_all [aspect,Kind.sane] <;> omega
      obtain ⟨hg,hv,hU,ht⟩:=ht
      obtain ⟨ha,hb,hc,hd⟩:=hs.1
      change i ≤ u at hv; change u+m ≤ roof r x at hU; change t=0 at hc; change k=0 at hb; unfold N hill0
      change _∨b=6 at ha
      rcases ha with ha|ha
      · change b=5∧j=0 at ha; omega
      subst b; change i=u ∧ j< r.w.p.T at ht; omega
   obtain ⟨hk,hk1,hk2,hk3,hk4,hk5⟩:=hk
   have hsB:enc q ≤  enc (hill N):=by
      refine bead_mono (bead_mono hk (bead_mono hk1 (bead_mono hk2 hk3)))
                    (bead_mono hk4 (bead_mono hk5 (show enc h1  ≤  enc true from ?_)))
      cases h1 <;> decide
   exact bead_mono HH.1 (bead_mono (bead_mono HH.2 (hl.trans HH.2)) (bead_mono hsB hz))

end Moon
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit
noncomputable section
open scoped Classical
namespace Night
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma topo_hi (x P a) (he:(stageC r v x P).active a):a ≤ topo r x := by
    change decide _=true at he
    obtain h|⟨ht,hq⟩:= of_decide_eq_true he
    · rw [h]; omega
    rw [← hq]; exact scouttop r x ht

lemma cap_time (x P a t) (he:t  ≤  (stageC r v x P).high a):
     t  ≤  T r v x:=he.trans (Nat.sub_le ..)
lemma Orchestra (x P a i) (h:(stageC r v x P).active a)
    (he: lb i ≤  v.e*Age.D a): i  ≤  qlim r v x:=by
   change decide _=true at h
   apply (below i).le.trans
   unfold qlim; apply Nat.pow_le_pow_right (by omega)
   exact he.trans (by rw [mul_comm v.e]; refine Nat.mul_le_mul_right _ ?_
                      exact (licensedD r (of_decide_eq_true h)).2.trans (licensedW r (of_decide_eq_true h)))

lemma town (x a b z:ℕ)(h:a ≤ x) (hf:b ≤ z):hole a b ≤ hole x z:=bead_mono h hf
lemma launch (x P a c t) (he:(stageC r v x P).active a)(hb:c ≤ billQ r v x)(hh:t ≤ (stageC r v x P).high a):
    bell a c t  ≤  (stageC r v x P).F.limit:=by
    apply le_trans (town _ _ _ _ (town _ _ _ _ (topo_hi r v x P a he) hb) (cap_time r v x P a t hh))
    change bell (topo r x) (billQ r v x) (T r v x)  ≤  fRock r v x; exact Nat.le_add_right ..
lemma localC(x P a o i t)(hq:(stageC r v x P).active a)(h:lb i  ≤  v.e*Age.D a)
     (ho:o  ≤  32)(he:t ≤ (stageC r v x P).high a):
    post a o i t  ≤  (stageC r v x P).F.limit:=by
   apply launch _ _ _ _ _ _ _ hq _ he
   unfold billQ; dsimp only
   have hp:= Orchestra r v x P a i hq h
   exact le_trans (town _ _ _ _ ho hp) (by omega)
lemma pairbill (x P i j) (h:(stageC r v x P).dual i j)(b:Bool): (stageC r v x P).pulseQ i j b  ≤
                (stageC r v x P).F.limit:=by
   change decide _=true at h
   have hp: paired r v x (i,j):= of_decide_eq_true h
   let q:=stageC r v x P; change bell _ (idx b (Scheme.inside i) j) _  ≤  _
   obtain hh : licensed r x (cell i) ∧ Scheme.inside i  ≤  tiny r v ∧ j ≤ tiny r v:=by
       have hu:=hp.2; dsimp only at hu
       unfold tiny; split at hu
       · next hx=> exact ⟨Or.inl hx,by omega,by omega⟩
       obtain ⟨he,ht,h0,h1,h2⟩:=hu; exact ⟨he,by omega,by omega⟩
   apply launch r v _ P (cell i) _ 0 (decide_eq_true hh.1) _ (Nat.zero_le _)
   have hv : idx b (Scheme.inside i) j  ≤  idx true (tiny r v) (tiny r v):=
                         bead_mono (show enc b ≤ enc true by cases b <;> decide)
                                       (bead_mono hh.2.1 hh.2.2)
   unfold billQ; dsimp only; omega
end Night
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night

noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)

lemma lower0(x b i j k)(hj:j<k)(hi:moon0 r x b i j):bright r x b i j < bright r x b i k:= by
   apply card_lt_card
   rw [Finset.ssubset_iff_subset_ne]
   refine ⟨by unfold bin0; gcongr,fun hn=>?_⟩
   have hp:j∈bin0 r x b i k:=mem_filter.2 ⟨mem_range.2 hj,hi⟩
   rw [← hn] at hp
   exact lt_irrefl _ (mem_range.1 (mem_filter.1 hp).1)
lemma equal0 (x b i j k)(hj:moon0 r x b i j)(hk:moon0 r x b i k)(he:bright r x b i j=bright r x b i k):
    j=k:=by
   rcases lt_trichotomy j k with h|h|h
   · have ht:=lower0 r x b i j k h hj; omega
   · exact h
   have ht:=lower0 r x b i k j h hk; omega

lemma fly_pair {x i z h v a b} (he:Flight r x i z a b)(hz:Flight r x i h a v):b=v∧ z=h:= by
    unfold Flight at he hz
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he
                obtain ⟨_,_,hp,hM,hB⟩:=hz
                have hs:=equal0 r x true a b v hl hp (by omega); subst b; exact ⟨rfl,by omega⟩
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                let M:=r.w.p.M; have hk : 0<M:=by have hh:=r.w.p.mOK; unfold M; omega
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *; grind
                simp only [ite_eq_right he0] at *
                obtain ⟨_,_,hA,hB,hE⟩:=he; obtain ⟨_,_,hs,hV,hU⟩:=hz
                unfold M at hk
                constructor <;> nlinarith
lemma fly_one {x i z u v b} (he:Flight r x i z u b)(hz:Flight r x i z v b):u=v:=by
    unfold Flight at he hz; let M:=r.w.p.M
    have hk :0<M:=by have hh:=r.w.p.mOK; unfold M;omega
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he; obtain ⟨_,_,hp,hM,hB⟩:=hz
                exact equal0 r x false b u v hl hp (by omega)
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *
                  obtain ⟨_,_,_,hB⟩:=he; obtain ⟨_,_,_,hU⟩:=hz
                  unfold M at hk; nlinarith
                simp only [ite_eq_right he0] at *; grind

end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night Dome
noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma travel(x i z s a b): stopped r x i z s a=some b ↔ map0 r x i z s a b := by
   let f(j):=lastP r x (walkq i z s a) j
   let n:=unitN r x (walkq i z s a)
   have he(j):f j=true↔ map0 r x i z s a j:=by simp [lastP,f]
   have ht(j)(h:n=j+1): f j=true:= (Prime.uniquely h).2
   have hs (h:n=0) : ∀ j < r.n x+1,f j=false:=Prime.unique_small.1 h
   unfold stopped; change (if n=0 then none else some (n-1))=_↔ _
   cases e:n with
   | zero=>
     simp only [ite_true, if_true,reduceCtorEq,false_iff]
     intro h
     have hg : b < r.n x+1:=by cases s <;> unfold map0 at h <;> unfold Flight at h <;> simp at h <;> omega
     have hh := hs e b hg
     simp [(he b).2 h] at hh
   | succ j=>
     have ha := (he j).1 (ht j e)
     simp only [Nat.succ_ne_zero,ite_false, if_false,Nat.add_sub_cancel,Option.some.injEq]
     refine ⟨fun ht=>ht ▸ ha,fun hv=>?_⟩
     cases s
     · exact fly_one r ha hv
     exact (fly_pair r ha hv).1

lemma decideWay (x i z b a w):
   wrapP r x (packB b i z,0,glove w a)=AtM (stopped r x i z b a) w a:=by
    unfold wrapP stopped; simp only [packB,bellV,idx,glove,dec_round,Dome.AtM]
    split<;> rfl

theorem motion (x:Word)(P:Cog)(Lt:6  ≤  v.slope)
    (hp:∀ b i j a m,Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j)
                      (basic r) a m →Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j) P a m)
    (i:ℕ):
    (stageC r v x P).Streams (atom i) (stopped r x i):=by
   let u:=stageC r v x P
   have he:=dawn r v x P 0 (Or.inl rfl) (by omega)
   have hC (a:ℕ)(h:a∈u.P)(b:Rod.Pane)(hh:u.r.proper b)(t:ℕ)(ht:t ≤ 1):
                         u.l.state v.slope ⟨1,0⟩ (t,glove b a) := by
      refine ⟨he.shape.account _ h b hh,?_⟩
      unfold span; dsimp only; have hm:lb t  ≤ 1:= lb_mono (y:=1) ht
      nlinarith
   have htop (z b a c)(h:stopped r x i z b a=some c):c∈ u.P:=by
      have he:=(travel r ..).1 h
      apply mem_range.2; cases b <;> simp only [map0,Flight,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] at he
      · exact Nat.lt_succ_of_le he.1
      exact Nat.lt_succ_of_le he.2.1
   constructor
   · intro z hz a ha b w hw
     have ht:= decideWay r x i z b a w
     have hm : u.l.state v.slope ⟨1,0⟩ (AtM (stopped r x i z b a) w a) := by
        cases he:stopped r x i z b a
        · exact hC a ha w hw 0 (by omega)
        · next e=> exact hC e (htop z b a _ he) w hw 1 le_rfl
     have he0 : u.pulseQ (atom i) z b=packB b i z:=by
            unfold Dome.pulseQ; simp [u,stageC,Dome.s,Scheme.before,schedule,Orbit.location,
                                                packB,cell,Scheme.inside,atom,hole]
     change u.talk (u.pulseQ (atom i) z b) _ _
     rw [he0]
     have hi: Lot.Mane u.l v.slope ⟨1,0⟩ 1 (packB b i z) P (0,glove w a) _ :=
         hp b i z _ _ (Lot.Mane.edit ht (hC _ ha w hw _ (by omega)) hm)
     have hc := Night.pairbill r v x P (atom i) z hz b
     change u.pulseQ (atom i) z b ≤ u.F.limit at hc; rw [he0] at hc
     exact he.hired _ _ hc (by omega) (by change v.slope ≤ v.slope; exact le_rfl) hi
   · intro z _ a _ b w he
     refine ⟨htop _ _ _ _ he,?_⟩
     rw [travel]; rw [travel] at he; cases b <;> exact he
   intro i0 _ z hz j hj a b he hv
   rw [travel] at he hv; exact (fly_pair r he hv).2
end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Mold
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Scheme Orbit Rod Torch
noncomputable section

variable {α} [Wire α]

variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

variable (s:Stash) {l:Lot}
lemma seated {c b q d a y}(h:Lot.Mane l c b d q (codeRank r v s (who q)) a y){m:ℕ}(he:who q ≤ m):
    Lot.Mane l c b d q (visitMain r v s m) a y:=by
   induction m with
   | zero=> rw [Nat.eq_zero_of_le_zero he] at h; exact h
   | succ m ih=>
     by_cases hf:who q=m+1
     · rw [hf] at h
       exact .yes (show decide (who q=m+1)=true from decide_eq_true hf) h
     exact .no (show decide (who q=m+1)=false by simp [hf]) (ih (by omega))

lemma sizeR {i:Crt} (x) (ht: licensed r x (unitV i)):i.1 ≤ 17:=by
   rcases ht with h|⟨he,hx⟩
   · exact (Age.cpos i h).elim
   rw [show (dec (unitV i):Crt)=i from Wire.eq _] at he
   obtain ⟨⟨_,hm⟩,_⟩|⟨⟨_,hm⟩,_⟩:=he.2.2.2
   · unfold Bob at hm; grind
   grind

end
end ExactDerandomization.Helix.Mold

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorMachine
attribute [-simp] _root_.OAI.ExactDerandomization.Terrain.Stone.D _root_.OAI.ExactDerandomization.Terrain.Stone.W _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The finite estimator program and its instruction-level resource contracts.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
noncomputable section

variable {q w h:ℕ}

namespace Line

variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma sc : u.plotM.SetUp:=by obtain ⟨p,h⟩:=h0.ok; exact u.m.lineup h
lemma e0 : u.D.Suite 0:= h0.draft (Or.inl rfl)
omit h0 in
lemma walls {a q}(he:u.D.active a)(hp:unitK q=a): who q ≤ 17:=by
   unfold who; rw [hp]; split
   · omega
   next ht=>
     obtain ⟨hs,hv⟩:= (((auth (u := u)) a).1 he).resolve_left ht
     apply Mold.sizeR _ u.x
     rw [Mold.unitV,show enc (uphold a)=a from hv]
     exact Or.inr ⟨hs,hv⟩
omit h0 in
lemma assigned {a q b c v i j}(he:u.D.active a)(hp:unitK q=a)
     (hx:Lot.Mane u.D.l c v b q (codeRank u.r u.v u.s (who q)) i j):Lot.Mane u.D.l c v b q u.prog i j:=
        seated u.r u.v u.s hx ((walls (u := u)) he hp)

end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))
lemma Launch {a}(he:u.D.active a) (i o t:ℕ)(hv:u.smallQ a i)(ho:o ≤ 32)(ht:t ≤ u.D.high a):
      post a o i t ≤  u.D.F.limit:= Night.localC _ _ _ _ _ _ _ _ he hv ho ht
namespace CageQ
variable (p:CageQ)

namespace Front
variable {u:Line (q:=q) (w:=w) (h:=h)}{p:CageQ}(he:Front u p)
include he
lemma awake {i} (hi:u.smallQ p.visN i):u.smallQ p.dataN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.visN at hi
      change _ ≤ u.eye.e*u.D.D p.dataN; rwa [he.grain]
lemma back0 {i} (hi:u.smallQ p.dataN i):u.smallQ p.visN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.dataN at hi
      change _ ≤ u.eye.e*u.D.D p.visN; rwa [← he.grain]

lemma point0(h0:u.Chart) (i:ℕ)(hp:u.smallQ p.visN i): u.eye.BaseX u.torch.p p.visN i:=by
    have hx:= h0.rent he.path
    have ht:u.eye.ear u.torch.p p.visN i=post p.dataN p.tagop i 0:=he.ear0 i
    refine ⟨he.baseC,⟨he.path,hx.well.1,hx.well.2,topo_hi _ _ _ _ _ he.path⟩,hp,?_,?_ ,?_ ,?_,he.tip⟩
    · exact highflex u.r u.x p.visN (of_decide_eq_true he.path)
    · rw [ht]; exact he.aloud i hp
    · rw [ht,bellT]
    unfold ConeX.less; rw [ht,bellU]; exact he.price

end Front

namespace Trace
variable {u:Line (q:=q) (w:=w) (h:=h)}{p:CageQ}
lemma caseM {x a f} (hA:Trace u p x a f)(i:ℕ)(hi:a i≠0)(hk:u.smallQ p.dataN i):
     u.eye.Pond u.torch.p p.visN i (a i) x (f i):=by
    have ht:=hA.road i hk; rw [ite_eq_right hi] at ht; cases ht
    assumption
end Trace
end CageQ

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma bootsBasic (i:ℕ):u.D.Streams (Was.atom i) (Was.stopped u.r u.x i):=by
   apply Was.motion _ _ _ _ h0.above6
   intro b i j a m hp
   have hl:unitK (Was.packB b i j)=0:=bellU ..
   refine (Line.Chart.assigned (u := u)) h0.e0.stage hl ?_
   unfold who; rw [ite_eq_left hl]
   exact hp

omit h0 in
lemma voteRoot {i j} (hi:i  ≤  u.v.bonus)(hj:j  ≤  u.v.bonus):u.D.dual (Was.atom i) j:=by
     apply decide_eq_true
     unfold paired
     simp only [cell,Scheme.inside,Was.atom,hole,dec_round,ite_true, if_true]; exact ⟨True.intro,hi,hj⟩
lemma basic0 {i j x y:ℕ}(hm:Was.Flight u.r u.x i j x y)(hi:i ≤  u.v.bonus)(hj:j ≤ u.v.bonus):
     u.D.curve (Was.atom i) j true x=some y:=by
   have ht: u.n=u.D.peak:=rfl
   rw [(h0.bootsBasic i).lines ((voteRoot (u := u)) hi hj) (show x∈ u.D.P from mem_range.2
                                                            (Nat.lt_succ_of_le hm.1))]
   exact (Was.travel u.r ..).2 hm

lemma Rope {p:CageQ}(ht:p.Front u) (i x h j a c m:ℕ)
    (he:u.smallQ p.dataN i) (hr:u.smallQ p.visN h)(hs:h≠0)(hi:x∈u.D.P)
    (hv:offer u.s.pave u.x (stem p.visN i h) =rope a j)
    (hA : u.D.W 0+u.D.D p.visN ≤ u.D.W p.visN)
    (hB:u.D.W a+u.D.D p.visN  ≤  u.D.W p.visN)
    (hD:u.D.D a  ≤ 2*u.D.D p.visN)(hc:c∈u.D.P)
    (hh:u.D.swears (post p.dataN p.tagop i 0) x h)
    (ho:u.eye.Pond u.torch.p a j m x c):
    u.eye.Flora u.torch.p p.visN i x (some (h,c)):=by
   let z:=u.eye; let v:=u.torch.p; let L:=stem p.visN i h
   have hQ : z.h0 v p.visN i h=Was.atom 0 ∧ z.f0 v p.visN i h=Was.atom 0
        ∧z.ip v p.visN i h=0 ∧v.shift.f z.D.x L=(1,0) ∧ z.b1 v p.visN i h=true ∧
         z.s1 v p.visN i h=a ∧ z.i1 v p.visN i h=j:=by
      let w:=offer u.s.pave u.x L
      change w.1.1=_∧ w.2.2.1=_∧w.1.2=_∧ w.2.2.2=_∧w.2.1.1=_∧w.2.1.2.1=_∧w.2.1.2.2=_
      have hr : w=rope a j:=hv; simp [hr,rope]
   obtain ⟨hU,hV,hZ,hf,hj,ha,hW⟩:=hQ
   have hp:=ht.point0 h0 i (ht.back0 he)
   have hS(z:ℕ)(hz:z∈u.D.P):u.D.curve (Was.atom 0) 0 true z=some z:=by
       apply h0.basic0 _ (Nat.zero_le _) (Nat.zero_le _)
       have hc : z ≤ u.n:=by exact Nat.le_of_lt_succ (mem_range.1 hz)
       simp [Was.Flight,hc]
   have hY:z.Allow p.visN (Was.atom 0) 0:=by
      refine ⟨(voteRoot (u := u)) (Nat.zero_le _) (Nat.zero_le _),?_⟩
      unfold Was.atom; rw [show cell (hole 0 0)=0 by simp [cell,hole]]
      exact hA
   apply Flora.wet
   apply Pond.born (m:=x) (m':=c) ?_ hj ?_ ?_ (h':=m) ?_
   · have hg: c ≤ z.D.peak:=Nat.le_of_lt_succ (mem_range.1 hc)
     refine ⟨hp,hs,?_,hr,?_,?_,?_,hi,hi,hc,hc,?_,?_,?_⟩
     · change z.D.echo (u.eye.ear _ _ _) _ = _
       rw [show u.eye.ear u.torch.p p.visN i=post p.dataN p.tagop i 0 from ht.ear0 i]
       exact u.D.identity hh
     · rw [hZ]; unfold wideQ; rw [lb_zero]; have hv:=hp.posX; have hs:=hp.lowp.2.1
       nlinarith
     · rw [hZ,hU]; exact hY
     · rw [hV]; exact hY
     · rw [hZ,hU]; exact hS x hi
     · rw [hV]; exact hS c hc
     change min _ ((v.shift.f z.D.x L).1*c+(v.shift.f z.D.x L).2)=_
     rw [hf]; simp [hg]
   · rw [ha]; exact hB
   · rw [ha]; exact hD
   rw [ha,hW]; exact ho
end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf
noncomputable section

/- Scalar prices determined before unfolding predecessor calls. -/
namespace MintV
lemma shore (p:MintV)(m i:ℕ): p.shellQ m (i+1)=p.roofX (gap m i):=by simp [shellQ]
lemma shorn (p:MintV)(m i:ℕ) (h:i<Age.L m): p.shellQ m i=p.roofX (2*gap m i):=by
   cases i with
   | zero=>rfl
   | succ i=>simp only [p.shore,gap_step h]
lemma fluc (p:MintV){d:ℕ}(h:p.fine)(hp:1  ≤  d):16  ≤  p.roofX d:=by
    have he: 4 ≤ p.sealR*d:=by have:=h.1; nlinarith
    calc
      (16:ℝ)  ≤  2^(4:ℕ):=by norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) he
lemma decor (p:MintV){m i:ℕ}(h:p.fine)(hi:i<Age.L m)(v:At.Pt)
    (he: ht v  ≤  massB p.tokenH (gap m i)):
    ht v+p.shellQ m (i+1)  ≤  p.shellQ m i:=by
   let d:=gap m i
   rw [p.shore,p.shorn m i hi]
   have hp:= p.fluc h (d:=d) (gap_pos ..)
   have hu:ht v ≤  p.roofX d:=he.trans (mass_mono h.2 _)
   change ht v + p.roofX d  ≤  p.roofX (2*d)
   have hx:p.roofX (2*d)=p.roofX d*p.roofX d:=by unfold roofX massB; rw [←pow_add]; congr 1; ring
   rw [hx]; nlinarith
end MintV
open MintV
variable {q w h:ℕ}

namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Fabric
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)
lemma leg(x):(v.marathon x).L=Age.L v.m:=rfl
namespace Good
variable {v:Fabric u}(e:u.Chart)(hu:v.Good)
include e hu
lemma encs {i:ℕ}(hx:i∈ v.world.S):i< u.n:= mem_range.1 (e.sc.ids _ hu.2.1 hx)
lemma n0 {i:ℕ}(hx:i∈ v.S0):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
lemma n1 {i:ℕ}(hx:i∈ v.S1):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
end Good

namespace HistoryC
variable {p:MintV}{x i:ℕ}

lemma Compared.set {a:HistoryC v p x i}(h:Compared v a) (hi:i=Age.L v.m)(he:p.fine)
     {θ C f z} (hp:At.TS θ C f) (hh:θ  ≤ 1)(hc:C ≤  p.roofX 1)(hx:z∈(v.marathon x).S):
     (actual v a i).val (v.marathon x).S (v.marathon x).K f z=
                  ((v.marathon x).mid i).val (v.marathon x).S (v.marathon x).K f z := by
     unfold actual
     rw [← v.leg x] at hi
     subst i
     apply Run.clamped _ hp hh (p.shellQ v.m)
     · intro j hj
       let d:= if j=0 then 2*gap v.m 0 else gap v.m (j-1)
       have hx:1 ≤ d:=by
         unfold d; split; have :=gap_pos v.m 0; omega
         exact gap_pos ..
       refine ⟨le_trans hc ?_,?_⟩
       · change (2:ℝ)^_ ≤  (2:ℝ)^(p.sealR*d); gcongr; norm_num
       change 12 ≤  p.roofX d
       have he1:= p.fluc he hx; linarith
     · exact fun j _=>(p.shore v.m j).le
     · intro j hj y he0
       exact p.decor he hj _ (h.shield j hj y he0)
     · exact h.cooling
     exact hx

end HistoryC
end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section

namespace Line
namespace Fabric
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
open Label
variable (v:Fabric u)

lemma ageEnd (a)(ha:¬ Brole a):u.D.D (v.c a 0)=1:=by
    unfold c rowL; change Age.D _=_
    rw [Line.rolff,slackT,ite_eq_right ha]

end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer
open Fret.Seats Reed
noncomputable section

namespace Studio

lemma arr {i x y q c d l b M n t} (h:l.Mane c b d (postcard (stacc q i) t) (M n) x y) {j:ℕ}(ht:n ≤ j):
     Lot.Mane l c b d (post q n i t) (arrange M j) x y:=by
    have hf: Lot.Mane l c b d (post q n i t) (erode (M n)) x y:=by
        apply Cog.renameR _ h; simp [collapse,post]
    induction j with
    | zero=>have he:n=0:=by omega
            subst n; exact hf
    | succ j ih=>
      by_cases he:n=j+1
      · subst n
        exact .yes (show decide (opt _=j+1)=true by rw [optionX]; simp) hf
      exact .no (show decide (opt _=j+1)=false by rw [optionX]; simp [he]) (ih (by omega))

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
lemma stationed {p:Cog}{a:ℕ} (_:u.Chart)(he:u.D.active a)(hr:a≠0)
    (hh:∃ _:(uphold a).1≠0, ∀ i,(i=2∨i=4∨i=10∨i=11∨i=15)→(uphold a).1≠i)
    (hx:u.s.scripted (uphold a).1=p):Parcel u a p:=by
   intro v b c0 x y ht hq
   apply (Line.Chart.assigned (u := u)) he ht
   unfold who; rw [ht,ite_eq_right hr]
   obtain ⟨hI,hY⟩:=hh
   unfold codeRank; rw [ite_eq_right hI,ite_eq_right (fun e=>hY _ e rfl),hx]
   exact hq

lemma echoTicket {a x i j c o m:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)
   (hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)(hh:2 ≤ c)(he:c ≤ u.v.slope)(hv:rite (stk u a x i) c (f o) j)
   (hz:Parcel u a (arrange f m)):
    u.D.swears (post a o i 0) x j:= by
   intro b hb
   apply h.hired _ 0 (u.Launch h.stage i o 0 ht hs (Nat.zero_le _)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr (hv (Dome.glove b x) ⟨_,hb,rfl⟩) hr

lemma scoreTicket {a x i j c o m H:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)(hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)
   (hh:2 ≤ c)(he:c ≤ u.v.slope)(hx:H ≤ u.D.high a)
   {V:ℝ}(hp: band (stk u a x i) c H j (f o) V)(hz:Parcel u a (arrange f m)):
    u.D.Voice a x (hole o i) H (j*u.D.D a) V:=by
   obtain ⟨w,hp⟩:=hp
   refine ⟨w,(hp _ (hm (stk u a x i))).1,?_⟩
   intro t hk b he'
   apply h.hired _ t (u.Launch h.stage i o t ht hs (hk.trans hx)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr ((hp _ ⟨b,he',rfl⟩).2.digits t hk) hr

lemma soonerC {a b H c}(he:u.D.Suite b)(hp:u.D.W a+u.D.D b  ≤ u.D.W b)
    (hh:c ≤  u.v.slope)(hz:H ≤ u.D.high b): H+c*u.D.D b  ≤  u.D.high a:=by
    apply le_trans _ (he.descend hp).2
    exact Nat.add_le_add hz (Nat.mul_le_mul_right _ hh)
end Studio

end
end ExactDerandomization.SiteX

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Choice of simultaneous resource and error parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Terrain
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon
open SiteX SiteX.Line
open Rain

noncomputable section
open scoped Classical
variable {q w h:ℕ} {r:Rock q w h}

namespace Bank
/- Monetary knobs separated from the syntactic program.
Overspending c for canonical tapes scheduled LAST. Width e is
small label sizing, independent of c. -/

namespace Green
variable {p:MintV} (h0:Green r p)
include h0
lemma tested : p.fine:=by
   unfold MintV.fine; have hh:=h0.honest; omega
lemma boxesK {d i:ℕ}(hp:1 ≤  d)(he:i < r.w.p.K):
   lb i  ≤  p.vol*d:=by
   have hm:=h0.rooms; have hh:=lb_le_inc i; nlinarith
lemma office {i m j s:ℕ}(hd:i+1=Age.L m)
     (hj:j < capacity 2 r.w.p.K (Age.L m) i)(hs:lb s ≤ hu p r):
    lb (Seek.bin j s) ≤ hx p r:= by
     have h1:lb (enc (j,s)) ≤ 2*lb j+lb s+2:=measure_pair j s
     have h2:= h0.trunks (by omega) hj
     have h3 : gap m i=1:=by simp [gap,← hd]
     rw [h3] at h2; unfold hx Seek.bin; have hx:= h0.rooms; omega
end Green

end Bank
open Bank
namespace Stone
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)

lemma zeroR(a i): 1+u.D.D (v.c a i)  ≤  u.D.W (v.c a i):= by
    have he:=(W v a i); have hp:=(D v a i); have hh:=weights v.m a i; have hq:=pace v.m a i
    omega

namespace Rector
variable {v:Fabric u}{p:MintV}(h0:Rector v p)
include h0

variable (hc:v.activeR)
lemma frontT (hc:v.activeR) (b): (v.terminal b).Front u:=by
   cases b
   · apply h0.provision (by decide) (by decide) (h0.midUnits hc 9 0 (Or.inr ⟨rfl,Or.inl (by decide)⟩))
                                     (h0.midUnits hc 10 0 (Or.inr ⟨rfl,Or.inl (by decide)⟩))
     intro j hj; rw [D]; exact h0.book.saving.boxesK ((pace ..).1) hj
   apply h0.provision (by decide) (by decide) (h0.midUnits hc 9 0 (Or.inr ⟨rfl,Or.inl (by decide)⟩))
                                     (h0.midUnits hc 11 0 (Or.inr ⟨rfl,Or.inl (by decide)⟩))
   intro j hj; rw [D]; exact h0.book.saving.boxesK ((pace ..).1) hj
end Rector
end Stone
end
end ExactDerandomization.Terrain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RowEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Evaluation of row scores, ranks, and compressed numerical values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Era

variable {u:Line (q:=q) (w:=w) (h:=h)}
lemma billed (r:Rock q w h): 4≤ tariff r∧Bullet.roomS  ≤ tariff r∧powder 100  ≤  tariff r:=by
    unfold tariff; omega

open Was

end Era
end
end ExactDerandomization.Cambria

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform configuration, copy-arc, and reward evaluation.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Aqua

variable (r:Rock q w h)

variable {n:ℕ} [Fact n.Prime]
omit [Fact (Nat.Prime n)] in
lemma priceT {k:ℕ}(h:2^k ≤ n):(dbox n k).v=(rate k)⁻¹:=by simp [dbox,rate,h]
omit [Fact (Nat.Prime n)] in
lemma priceV {k:ℕ}(h:2^k ≤ n):(qua n k).v=rate k:=by rw [Coin.inv0,priceT h, inv_inv]
end Aqua

end
end ExactDerandomization.Spring

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Correctness of the numerical row-compression evaluation.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Aurora
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est
noncomputable section
open scoped Classical

namespace Folk

lemma time (p:Folk){c T I S f A}(hS:Lu.Standard S I T)(h:∀ i:ℕ,Chor I c T S (f i) (A i)):
    Chor I c T S (bind f p) (meanF p A):=by
    induction p with
    | var i=>exact h i
    | pin a=>exact hS.rove _ _
    | play p a b i j=> exact Chor.minuet i j hS.st _
lemma val6 (a v) : meanF (flop a) v=(max (a.meanF v) 1)⁻¹:=rfl
lemma borne (i:ℕ)(v)(h:0 < i): meanF (price i) v=1/(i:ℝ):=by
    rw [val6,val0,max_eq_left];simp; exact_mod_cast h

/- Surface p(x,y). -/
lemma ticking(a v):meanF (tick a) v=smooth (a.meanF v):=by simp [smooth]
lemma powering(a v): meanF (power4 a) v = a.meanF v^4:=by
    unfold power4; dsimp only
    rw [val3,val3];ring
lemma art(a v):meanF (heaven a) v = smooth (2*a.meanF v)^4:=by
    unfold heaven; rw [powering,ticking,val3,val0]; norm_num
lemma sweetness(a v):meanF (sweetF a) v=fade (a.meanF v):=by
   unfold sweetF; rw [val3,val1,val2,borne 2 _ (by omega),art,art,val2,val0]; norm_num [fade] <;> ring

lemma town(t:ℕ)(p:Folk)(v)(h:0<t): meanF (climate t p) v=rising (1/(t:ℝ)) (2/t) (p.meanF v):=by
    unfold climate; rw [sweetness,val2,val3,val0,val0]
    unfold rising; norm_num
    congr 1
    field_simp <;> ring
lemma zoo : 1/(powerZ:ℝ)=zeta:=by norm_num [powerZ,zeta,At.small,Hie.delta,Hie.A]
lemma azone:1/(az:ℝ)=Hie.A:=rfl
lemma azto:1/(az2:ℝ)=delta:=by norm_num [az2,delta,Hie.A]
lemma homes(p v): (vacation p).meanF v= At.divisor (p.meanF v):=by
   let M:=powerZ
   let r:=Folk.times (pin M) (lo (price (M*2)) (price M) p)
   let x:=p.meanF v
   have he0 :0<M:=by unfold M powerZ; omega
   have hp: r.meanF v=den x:=by
       unfold r; rw [val3,val0,lowF,borne M _ he0,borne (M*2) _ (by omega)]
       have hk:1/(M:ℝ)=zeta:= zoo
       have hv:1/(((M*2:ℕ):ℝ))=zeta/2:=by rw [←hk]; push_cast <;> ring
       rw [hk,hv]; unfold den; rw [div_eq_mul_inv]
       rw [mul_comm]; rw [show ↑M= zeta⁻¹ by rw [←hk];simp]
       unfold x; rw [div_eq_mul_inv]
   unfold vacation; change (Folk.times _ (flop (Folk.times (pin 2) r))).meanF v=(den x)⁻¹
   rw [val3,val6,val3,hp,val0]
   have hh:= within_den x; norm_num
   rw [max_eq_left (by linarith :1 ≤ 2*den x)]
   ring_nf
lemma tract {n:ℕ}(hn:0<n)(z:ℝ)(he:1/(n:ℝ)=z)(p x v):
   (gourd n p x).meanF v=p.meanF v*gate z (x.meanF v):=by
    unfold gourd; rw [val3,val2,val0,town _ _ _ (by omega)]
    unfold gate eta; rw [←he];push_cast <;> ring_nf

lemma feved(P:Const)(v):(fever P).meanF v=cap P:=by unfold fever cap; simp
lemma correctq(P:Const)(x v):(localq P x).meanF v=Qc P (x.meanF v):=by
   unfold localq; dsimp only
   rw [val1,val4,val2,val2,val3,powering,ticking,val3,lowF,feved,borne _ _ (by decide)]
   simp only [azone,val0,Nat.cast_zero,Hie.Q,Qc,Analysis.shoulder,az,Hie.A]
   norm_num <;> ring_nf
   rw [borne _ _ (by omega)]; norm_num [clip,cap] <;> ring_nf

lemma pairS {M:ℕ}(h:0<M)(i p v):(sliceF M i p).meanF v=share M i (p.meanF v):=by
    unfold sliceF share; dsimp only; rw [val1,val3,town _ _ _ (by decide),borne M _ h]
    split <;> first
    | rw [val2,val0,town _ _ _ (by decide)]; unfold slice; norm_num [bound0,bound1]; ring_nf
    | rw [val0]; unfold slice; norm_num [bound0,bound1];ring_nf
lemma excel (P:Const)(k l:ℕ)(j:Option ℕ)(w x v)(he:w.meanF v=rate k/rate l):
   (binC P (decide (k=0)) j w x).meanF v=bfrag P k l j (x.meanF v):=by
    unfold binC; dsimp only
    let p:= lo (price 2) (fever P) x
    have hp : p.meanF v=tone P (x.meanF v):=by unfold p; rw [lowF, feved,borne _ _ (by omega)];rfl
    have hh(x:Folk): (climate 2 x).meanF v=cut (x.meanF v):=by rw [town _ _ _ (by omega)]; unfold cut;norm_num
    rw [val3,val3,show meanF (lo _ _ _) v=_ from hp, val3,hh, hp]
    let y:= tone P (x.meanF v)
    have hu :(if decide (k=0) then pin 1 else Folk.diff (pin 1) (climate 2 (Folk.times (price 16) p))).meanF v=
            highcut k y:=by
        simp only [decide_eq_true_eq]; unfold highcut; split
        · simp only [val0,Nat.cast_one]
        rw [val2,val0,hh,val3,hp,borne _ _ (by omega)]; unfold y;norm_num <;> ring_nf
    unfold bfrag sw
    rw [hu]
    congr 1
    cases j
    · simp [dirShare]
    next j=>
       have hz:=P.mOK; simp only [dirShare]; erw [pairS (show 0<P.M by omega)]; rw [val3,hp,he]

end Folk
end
end ExactDerandomization.Aurora

end

section

namespace ExactDerandomization.Aurora
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
noncomputable section
open scoped Classical
namespace Nick
variable (p:Nick)
open Folk
lemma realC : 1/(p.toastC:ℝ)=p.king.theta:=by
    cases h:p.king
    · simp [toastC,h,Kind.theta]
    · simp [toastC,h,Kind.theta]
    · simp [toastC,h,Kind.theta]
    norm_num [toastC,h,Kind.theta,delta,Hie.A]
lemma realD : 0<p.toastC:=by cases h:p.king <;> norm_num [toastC,h,Folk.az,Folk.az2]

variable {n:ℕ} [Fact n.Prime]
lemma fareC {s:Scene n} {q:Quest}(h:p=green q) (x:ℕ → ℝ)(he:x 3 = rate q.a/rate q.i):
    Folk.meanF (p.league s.P (var 0)) x = q.phi s (x 0) := by
   let y:= p.toastC; have hi:(0:ℝ)<y:=by exact_mod_cast p.realD
   have hg:1/(p.toastC:ℝ)=q.tag.theta:=by rw [p.realC,h]
   have hk := Folk.azto
   unfold league Quest.phi
   have hv:p.main=q.main:=by rw [h]
   rw [hv]
   by_cases ht : q.main=true
   · rw [ite_eq_left ht,ite_eq_left ht,h]
     rw [show (green q).king=q.tag from rfl]
     cases hl:q.tag
     · exact Folk.excel s.P q.a q.i none (var 3) (var 0) x he
     · next i=> exact Folk.excel s.P q.a q.i (some i) (var 3) (var 0) x he
     · next b i=> exact Folk.correctq s.P (var 0) x
     change (Folk.climate Folk.az2 (var 0)).meanF x = light _
     rw [Folk.town _ _ _ (by decide),hk]; unfold light; rw [← hk]
     congr 1 ; first|rfl|norm_num [Folk.az2]
   rw [ite_eq_right ht,ite_eq_right ht,Folk.sweetness,Folk.val2,Folk.val3,Folk.val0,Folk.val0,Folk.outV]
   unfold prep rising
   rw [←hg]
   change fade _ = _
   push_cast
   congr 1
   have hh : p.toastC = y:=rfl
   rw [hh];field_simp <;> ring
lemma ten {s:Scene n}{q:Quest}(h:p=green q) (x:ℕ → ℝ)(he:x 3=rate q.a/rate q.i):
    Folk.meanF (p.factorR s.P) x = (q.trio s).eval (x 0) (x 1) (x 2):=by
   unfold factorR
   rw [Folk.val3,Folk.val3,p.fareC h x he]
   unfold humor; rw [Folk.tract p.realD _ p.realC,Folk.outV,Folk.val0]
   rw [Nat.cast_one,one_mul]
   have ht:p.mainC=q.two:=by rw [h];rfl
   rw [ht,h]
   cases h:q.two <;> simp [Quest.trio,h,Trio.eval,At.mainT,Folk.homes]
lemma many (x:ℕ → ℝ):
   Folk.meanF p.witness x = (suppT p.king.theta false).eval (x 0) (x 1) (x 2):=by
    unfold witness Trio.eval; rw [Folk.val3,Folk.sweetness]
    simp only [suppT,Bool.false_eq_true,ite_false, if_false,mul_one,Folk.val2,Folk.val3,Folk.outV,Folk.val0]
    rw [Folk.town _ _ _ (by have := p.realD; omega), ←p.realC,Folk.outV]
    congr 1
    · unfold rising; congr 1
      have hh: (0:ℝ)<p.toastC:= by exact_mod_cast p.realD
      push_cast; field_simp <;> ring
    push_cast <;> ring_nf
end Nick
end
end ExactDerandomization.Aurora

end

section

namespace ExactDerandomization.Aurora
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Stem Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Scroll
lemma copyB (s:Nick):decodeP (copyN s)=s:=by cases s with
    | mk k b v=> cases k <;> first|rfl|  next z i=>cases z<;>rfl

lemma within {w:Wares}{q:Quest} (he:q.tag.sane w.p q.i q.a) :
    copyN (Nick.green q)∈bankS w:=by
   simp only [copyN, bankS, mem_product,mem_range,mem_univ, and_self, and_true]
   cases h:q.tag
   all_goals simp only [ruler,shaped]
   · omega
   all_goals rw [h] at he; unfold Kind.sane at he
   any_goals omega
   next b k=> cases b<;> dsimp only at * <;>omega

end Scroll

namespace Fort
open Scroll
variable (r:Rock q w h)(p:MintV)

lemma real0 (p:Nick): (theta p).v=p.king.theta:=by
    rw [theta,Coin.place0 _ _ p.realD]; norm_num [p.realC]

lemma decant (v:Tags){l:Lot}{q b x y d c}{s:Nick}(h:Lot.Mane l c b d q (inner r p v s) x y)
    {a:List Profile}(he: copyN s ∈ a)(ht:book0 l.x q=copyN s): l.Mane c b d q (entire r p v a) x y:=by
    induction a with
    | nil=>contradiction
    | cons p a ih=>
       by_cases hp:p=copyN s
       · subst p; refine .yes ?_ ?_
         · change decide (book0 l.x q=_) =true;rw [ht]; simp
         rwa [copyB]
       refine .no ?_ (ih ((List.mem_cons.1 he).resolve_left (Ne.symm hp)))
       change decide (book0 l.x q=_) =false; rw [ht]; simp [Ne.symm hp]

end Fort
end
end ExactDerandomization.Aurora

end

section

namespace ExactDerandomization.Aurora
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Stem Spring Scroll
open Cambria.Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Fort

variable (p:MintV) (r:Rock q w h)
section
open Cage
lemma countLink (s t:Cage)(he:∀ b:Bool,s.firstC b=t.firstC b)(he':s.crown=t.crown)(he0:s.nest=t.nest)
    (he1:s.m=t.m)(he2:s.lo=t.lo):s.skyG=t.skyG ∧ ∀ c,s.totalG c=t.totalG c:=by
   have hf(b):s.figure b=t.figure b:=by
      unfold figure; rw [he,he,he',he0]
   have hr(b):s.realkey b=t.realkey b:=by cases b;exact he';exact he _
   have ht(b):s.Peer b=t.Peer b:=by unfold Peer; rw [hr,he2]
   constructor
   · unfold skyG Ink.prepare; rw [hf,hf,ht,ht]
   intro c
   have hJ(b): s.exitP c b=t.exitP c b:=by unfold exitP; rw [hf]
   have hH (b):s.tolls b c=t.tolls b c:=by
      unfold tolls Badge.tariff Badge.tariffStart Cage.gauge badge0; dsimp only; unfold Cage.pin; rw [hr,he2]
   unfold totalG Cage.lastP Ink.voteC OutC
   rw [hJ,hJ,hH,hH]; unfold goodz;rw [he1]
lemma flow {v W:Tags}(n:Nick): (legion r p v n).skyG=(legion r p W n).skyG ∧ ∀ c,
                       (legion r p v n).totalG c=(legion r p W n).totalG c:=
   countLink _ _ (fun _=>rfl) rfl rfl rfl rfl
lemma fungal (S T:Nick→Cage) (i:Finset Profile)(n:Nick)(c:ℕ)(hn:copyN n∈i)
   (h:(S n).skyG=(T n).skyG)(he:(S n).totalG c=(T n).totalG c):
     let q:= c+∑ j∈i,weightD (T (decodeP j)) c
     (S n).skyG ≤q∧ (S n).totalG c ≤ q:=by
   intro q
   have h0:= single_le_sum (fun j _=>Nat.zero_le (weightD (T (decodeP j)) c)) hn
   rw [copyB] at h0
   have hz:weightD (T n) c ≤ q:=le_trans h0 (Nat.le_add_left ..)
   unfold weightD at hz; omega
lemma story0 (n:Nick)(v:Tags)(hc:copyN n ∈ bankS r.w) :
         (legion r p v n).skyG ≤ budget4 p r ∧ (legion r p v n).totalG (priceR p r) ≤ budget4 p r:=
    fungal (legion r p v) (legion r p none0) (bankS r.w) n (priceR p r) hc (flow p r n).1 ((flow p r n).2 _)

end
end Fort

namespace Grape
open Line Line.Fabric
open Fort
namespace Dew
open Line Line.Fabric Fret.Seats
variable (e:Dew u)
namespace Ready
variable {e:Dew u}(h0:e.Ready)
include h0
omit h0 in
lemma account: e.cost ≤ budget4 e.p u.r ∧ 4 ≤ e.cost∧Bullet.roomS ≤ e.cost :=
     ⟨Nat.le_add_right ..,by have hh:=Cambria.Era.billed u.r; unfold cost priceR;omega,
                            by have hh:=Cambria.Era.billed u.r;unfold cost priceR;omega⟩
omit h0 in
lemma now : e.g +1=Age.L e.a.m:=by unfold g Age.L;omega
omit h0 in
lemma last :u.D.D e.f=1:= e.a.ageEnd _ (by decide)
lemma fee : u.D.Suite e.f:=h0.manager.chart.rent (h0.manager.frontT h0.lit false).pos
omit h0 in
lemma toward :u.D.D e.own.dataN=1∧ u.D.W e.own.visN+1 ≤ u.D.W e.f∧ u.D.W e.own.dataN+1 ≤ u.D.W e.f:=by
   let v:=e.a
   change u.D.D (v.c 3 e.g)=1∧ u.D.W (v.c 4 e.g)+_ ≤ u.D.W (v.c 9 0)∧ u.D.W (v.c 3 e.g)+_≤_
   rw [Stone.D,Stone.W,Stone.W,Stone.W]
   have p(k:ℕ)(h:Brole k):= Age.endbirth (a:=k) (b:=9) (Ready.now (e := e)) h (by decide) (by decide)
   exact ⟨(p 3 (by decide)).1,(p 4 (by decide)).2,(p 3 (by decide)).2⟩
omit h0 in
lemma elder : e.own.m=e.court.m:=by
   unfold own Fabric.β Cage.m court legion
   dsimp only
   let m:=e.a.m
   have he : Est.gapD (Age.L m) e.g=1:= Est.gap_end ..
   change capacity 2 u.w0.p.K (Age.L m) e.g=_
   unfold lengthF capacity; rw [he]; rfl
lemma epi: copyN e.stage0 ∈ bankS u.r.w := within h0.manager.good.2.2.2.2.2.2
lemma flex: e.court.skyG ≤ budget4 e.p u.r ∧ e.court.totalG e.cost ≤ budget4 e.p u.r :=
   story0 e.p u.r e.stage0 u.v h0.epi
omit h0 in
lemma used(x:ℕ): (e.bench x).d=1:=(Ready.last (e := e))
lemma above : e.T ≤ u.D.H:=by
    unfold Dew.T
    have ht:= Studio.stayedC h0.fee (le_refl _) h0.burn
    rwa [Ready.last (e := e),mul_one] at ht
lemma hoped {x:ℕ}(he:x∈u.D.P): (e.bench x).stable e.court.kn∧ Live (e.bench x).head e.court.kn e.T:=by
    have hF:=h0.fee; have hs:=hF.shape.price
    refine ⟨Mold.knows u.r u.v u.x u.prog e.f x (of_decide_eq_true hF.stage) he hs,
                  Studio.vital _ h0.above⟩
lemma fitF {x}(h:x∈u.D.P)(i j): Lu.Standard (e.fig x i j) (campk e.court.kn) e.T:=
                       ⟨spread (h0.hoped h).1 i j, spanFilm (h0.hoped h).2 i j⟩
end Ready
end Dew
end Grape
end
end ExactDerandomization.Aurora

end

section

namespace ExactDerandomization.Aurora.Grape
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Stem Spring Scroll
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Dew
open Fort
variable (e:Dew u)
namespace Ready
variable {e:Dew u}(h0:e.Ready)
include h0
lemma ankle0 : e.t.a  ≤ u.plotM.roof∧e.t.i ≤ u.plotM.roof:=by
    have hu:=h0.manager.good.2
    change e.t.ready u.plotM _ at hu
    obtain ⟨hi,hu,hk,hx,hm,hz⟩:=hu
    change _  ≤ u.plotM.roof∧ _  ≤ u.plotM.roof
    omega

omit h0 in
lemma bookG (i j x): let v:=sages u.x (e.fig x i j).info; v=kit 9 (e.a.m,0) (bitR e.t) (enc (Print.issued e.a.dye)):=by
    intro v; unfold v fig film panelx sages V info; dsimp only; rw [dec_round]; change (dec _ : Crt)=_
    exact dec_round ..
omit h0 in
lemma receipt(i j x o)(b:Bool): (starsK o b).f u.x (e.fig x i j).info=
             hole e.own.dataN (hole o (if b then 0 else i)):=by
   have ht:=(Ready.bookG (e := e)) i j x
   let v:= (e.fig x i j)
   change sages u.x v.info=_ at ht
   have hf : ∀ z :ℕ, enc (stint (sages u.x v.info) z e.g)= e.a.c z e.g:=by
       intro z; rw [ht]; rfl
   have hb:lb (Age.MV (sages u.x v.info))-1=e.g:=by rw [ht]; rfl
   have hx: leftQ.f u.x v.info=i:=by simp [leftQ,v,film,panelx,Fret.Seats.info,Reed.V]
   cases b
   · change hole (enc (stint (sages u.x v.info) 3 _)) (hole o (leftQ.f u.x v.info))=_
     rw [hb,hx,hf];rfl
   change hole (enc (stint (sages u.x v.info) 3 _)) (hole o 0)=_
   rw [hb,hf];rfl
lemma debt (x i j) (hx:x∈u.D.P): Chor (campk e.court.kn) e.cost e.T (e.fig x i j)
                (localF u.r) (rate e.t.a /rate e.t.i):=by
    let f:=e.fig x i j; let q:=adj u.r u.x f.info
    have hr:=h0.ankle0
    have hq :=h0.manager.chart.sc
    have ha:2^e.t.a≤u.n:=u.plotM.fits hq hr.1
    have hb:2^e.t.i≤u.n:=u.plotM.fits hq hr.2
    have hm:q.v=rate e.t.a/rate e.t.i:=by
       unfold q Fort.adj; dsimp only
       rw [(Ready.bookG (e := e))]; change (Coin.mult (Aqua.qua u.n e.t.a) (Aqua.dbox u.n e.t.i)).v=_
       rw [Coin.mul0,Aqua.priceT hb,Aqua.priceV ha,div_eq_mul_inv]
    have hk:=h0.fitF hx i j
    rw [← hm]; refine Chor.played hk.st hk.he (fun x _=>rfl) ?_
    rw [hm,abs_of_nonneg (div_nonneg (rate_pos _).le (rate_pos _).le)]; change _ ≤ massB _ ((e.bench x).d)
    rw [(Ready.used (e := e))]; unfold massB; rw [mul_one]
    exact stayed _ _ _ (Quest.ampl _ h0.manager.good.2)

end Ready
namespace LensF
variable {e:Dew u}{x:ℕ}{f:e.a.Hinge e.p e.g x}(hS:e.LensF x f)
include hS
lemma porch(i:ℕ)(hp:i<e.court.m): u.smallQ e.own.dataN i:=
   let h:=hS.ready0; let v:=h.manager.frontP h.lit e.g (by have :=(Ready.now (e := e));omega)
   v.awake (v.size0 i ((lt_of_lt_of_le hp) (le_of_eq (Ready.elder (e := e)).symm)))
lemma gotK(i:ℕ):Punct (e.bench x).head e.cost (f.depot.tag i):=by
    unfold Punct; change lb (f.depot.tag i)+1 ≤ e.cost*(e.bench x).d
    rw [(Ready.used (e := e))]; have h:=hS.cert0 i; unfold cost priceR;omega
lemma photo (i:ℕ)(hi:i<e.court.m):
   (e.fig x i 0).rite e.cost e.court.ask (f.depot.tag i):=by
     have hp:= hS.ready0; have he:=hS.under0.found.next i (hS.porch i hi)
     exact Bullet.copy u.D hp.fee (by have :=(Ready.account (e := e));omega) hS.inP (by rw [(Ready.last (e := e))];exact (Ready.toward (e := e)).2.2)
                  ((Ready.receipt (e := e)) i 0 x 0 false) (hS.gotK i) he
lemma price : e.T  ≤  u.D.high e.own.dataN:=by
     have h:= hS.ready0
     have he:u.D.W e.own.dataN+u.D.D e.f ≤ u.D.W e.f:=by rw [(Ready.last (e := e))]; exact (Ready.toward (e := e)).2.2
     have ht:= Studio.soonerC h.fee he h.burn le_rfl; rw [(Ready.last (e := e)),mul_one] at ht; exact ht
lemma surfD (i): (e.fig x i 0).band e.cost e.T e.p.sealR e.court.base f.depot.y.base:=by
     have h:= hS.ready0
     have hz:=hS.under0.at0
     let z:=e.own
     have ht:u.D.W z.dataN+u.D.D e.f  ≤ u.D.W e.f:=by rw [(Ready.last (e := e))]; exact (Ready.toward (e := e)).2.2
     apply Bullet.clef u.D h.fee (Ready.account (e := e)).2.2 hS.inP ht
                   ((Ready.receipt (e := e)) i 0 x 5 true) hS.price
     rw [(Ready.last (e := e)), ←(Ready.toward (e := e)).1]; exact hz
lemma felt (i:ℕ)(hi:i<e.court.m)(b:Bool): (e.fig x i 0).band e.cost e.T e.p.sealR (e.court.partR b)
            (Reed.sideq (f.depot.qpoint i) b):=by
     have h:= hS.ready0
     let z:=e.own
     have ht:u.D.W z.dataN+u.D.D e.f  ≤ u.D.W e.f:=by rw [(Ready.last (e := e))]; exact (Ready.toward (e := e)).2.2
     apply Bullet.clef u.D h.fee (Ready.account (e := e)).2.2 hS.inP ht
                 ((Ready.receipt (e := e)) i 0 x (if b then 1 else 2) false) hS.price
     rw [show u.D.D e.f=u.D.D e.own.dataN from (Ready.last (e := e)).trans (Ready.toward (e := e)).1.symm]; exact (hS.under0.hue b).ready _ (hS.porch i hi)

lemma sum_house(b:Bool)(v:ℕ→ℝ) : |(e.a.trio b).eval (v 0) (v 1) (v 2)| ≤ massB (root0 e.p b) 1:=by
    let a:= e.t
    cases b
    · have hs:=hS.ready0; obtain ⟨p,hp,ht⟩:=hs.manager.book.saving.money
      let h:= e.a.trio false; let X:=h.eval (v 0) (v 1) (v 2)
      have hf:TS e.θ p.T.R h:= Tonic.fee (s:=u.plotM) (q:=e.t) p.T hs.manager.good.2
      have h1:0≤ X:=hf.nn ..
      have h2:fourth X ≤ p.T.R^3:=hf.rootub ..
      change |X| ≤ _; rw [abs_of_nonneg h1,←fourth_four h1]
      exact le_trans (pow_le_pow_left₀ (fourth_nn X) h2 4) hp
    change |(suppT e.θ false).eval _ _ _| ≤ _
    obtain ⟨e1,e2⟩:=rising_mem (e.θ/4) (e.θ/3) (v 0)
    obtain ⟨h1,h2⟩:= rising_mem (e.θ/200) (e.θ/100) (v 1)
    change |rising _ _ (v 0)*(1-rising _ _ (v 1))*1| ≤ _
    have he:=mass1 (root0 e.p true) 1; rw [abs_le]; constructor <;> nlinarith

lemma express(i:ℕ)(b:Bool) :
    let k:=campk e.court.kn
    let p:=e.fig x i 0
    let v(y:Lyric):= Chor k e.cost e.T p y
    let d:=f.depot; let y:=d.y.ts (d.pos i); let r:=d.y.rk d.S e.court.k
    v (e.court.firstC true) y.1 → v e.court.crown r →v (e.court.firstC false) y.2 →
     v (e.court.figure b) (d.y.val d.S e.court.k (e.a.trio b) (d.pos i)):= by
   intro K p P d y r hA hB hC
   let s:=u.plotM
   let t:=e.t
   let V :ℕ → ℝ
     | 0=>y.1
     | 1=>r
     | 2=>y.2
     | _=>rate t.a/rate t.i
   let m:=Nick.green t; let f:=m.temple u.w0.p b
   have he:Folk.meanF f V=(e.a.trio b).eval y.1 r y.2:=by
       cases b
       · exact m.ten (s:=s) (q:=t) rfl V rfl
       exact m.many V
   let v:ℕ→Lyric
      | 0=>e.court.firstC true
      | 1=>e.court.crown
      | 2=>e.court.firstC false
      | _=>localF u.r
   have hx:= hS.ready0.fitF hS.inP i 0
   have hz(n:ℕ):Chor K e.cost e.T p (v n) (V n):=by
      match n with
      | 0=>exact hA
      | 1=>exact hB
      | 2=>exact hC
      | n+3=>exact hS.ready0.debt x i 0 hS.inP
   change Chor K e.cost e.T p (reset (Folk.bind v f) (root0 e.p b)) _
   have hr:= Folk.time f hx hz
   rw [he] at hr; refine hx.ring0 hr (root0 e.p b) ?_
   rw [show p.d=1 from (Ready.used (e := e)) x]; exact hS.sum_house b V
lemma scored :
     e.court.Ink (e.bench x) f.depot e.θ (e.a.trio) e.cost e.T :=by
   have h:=hS.ready0
   have he:= h.hoped hS.inP
   refine ⟨hS.under0.solid,he.1,fun i j=>(h.fitF hS.inP i j).1,(Ready.used (e := e)) _,
                hS.under0.card0.trans (Ready.elder (e := e)),(Ready.account (e := e)).2.1,he.2,?_ ,
               fun i=>real0 (Nick.green e.t),fun i hi=>⟨hS.photo i hi,hS.gotK i⟩,fun i _=>hS.surfD i,
               hS.felt,fun b=>rfl,fun {i} _ _ b=>hS.express i b⟩
   rw [(Ready.used (e := e))]
   have hx:=h.manager.book.saving.minutes
   have hp: delta ≤ e.θ:= Kind.lowp ..
   change (massB (e.p.low+5) 1)⁻¹ ≤_
   rw [mass_mul, mul_inv,show massB 5 1=(32:ℝ) by norm_num [massB]]
   norm_num [delta,Hie.A] at hx hp ⊢ <;> linarith
end LensF
end Dew
end
end ExactDerandomization.Aurora.Grape

end

section

namespace ExactDerandomization.Aurora.Grape
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Stem Spring Scroll
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Dew

open Fort Depot.Trust Cage
variable (e:Dew u)
namespace Dose
variable {e:Dew u}
variable {x:ℕ}
variable (v:Dose e x)

namespace Lens
variable {v:Dose e x} (hlg:v.Lens)
include hlg
lemma opted :Studio.Parcel u e.f (inner u.r e.p u.v e.stage0):=by
    have ht:= hlg.hp.ready0
    intro p b c x y hv hp
    apply hlg.assigned p b c x y hv
    apply Fort.decant
    · exact hp
    · exact Finset.mem_toList.mpr ht.epi
    unfold book0; rw [hv]
    unfold uphold Dew.f Fabric.c rowL clr; rw [Wire.eq];rfl
lemma readout {i:ℕ}(ht:u.smallQ e.f i)(b:Bool):
     u.D.swears (post e.f (e.a.terminal b).tagop i 0) x (v.codeS b i):=by
    have hs:=hlg.hp.ready0; let k:=e.a.terminal b
    have hm:= hlg.part.budget
    have hh:= hs.flex.2; have ht0:4 ≤ e.cost:=(Ready.account (e := e)).2.1
    have hv:(e.fig x i 0).rite (budget4 e.p u.r) (divisionB u.r e.p u.v e.stage0 k.tagop) (v.codeS b i):=by
       cases b <;> exact higher (hlg.part.stem i _).1 hm hh
    have h3:k.tagop ≤ 4:=by cases b<;>simp [k]
    exact Studio.echoTicket hs.fee h3 ((show k.tagop ≤ 32 from le_trans h3 (by omega))) ht (by have ht1:=(Ready.account (e := e)).1;omega) hs.burn hv hlg.opted

lemma position {b:Bool}{i:ℕ}(hp:v.codeS b i≠0) :
   let p:= v.p; let j:=Relay.mark (v.codeS b i)
   i< (e.a.terminal b).m ∧ p.live j ∧ j<p.n∧ x∈e.a.S0 ∧ p.pos j∈e.a.S1:=by
    intro p j; have hz:= hlg.part.style; have he:=hlg.hp.scored
    have ht:p.live j:= (Stem.Cage.Style.park (b:=b) (i:=i) hp).1.1
    have hQ:= hlg.hp.under0
    refine ⟨hz.many hp he,ht,hQ.solid.card0 _ ht,
              by by_contra! hn; exact hQ.kill hn _ ht,hQ.dst ▸ hQ.solid.into _ ht⟩

lemma seats (b:Bool) (i:ℕ):u.smallQ (e.a.terminal b).visN (v.codeS b i):=by
    have ht:=hlg.part.style
    have he:=hlg.hp.ready0
    have hh:=he.manager
    let p:=v.p; let k:= Relay.mark (v.codeS b i)
    have hd:u.D.D (e.a.terminal b).visN=1:=by
        cases b <;> exact (e.a.ageEnd _ (by decide))
    change lb _ ≤ u.eye.e*u.D.D _
    rw [hd,mul_one]
    by_cases hv:v.codeS b i=0
    · rw [hv,lb_zero]; have hp:=hh.book.cost0; change _ ≤ u.eye.e at hp; unfold Bank.hx Bank.hu Bank.hi at hp;omega
    have hq := Stem.Cage.Style.park (b:=b) (i:=i) hv
    let t:= ColorF.hoot p v.stageT.wt b k
    have hT: v.codeS b i=Seek.bin k (p.tag k):= hq.2.1.trans
                                       (congrArg (fun n=>Seek.bin k n) (show Cage.Game e.court p v.stageT b k=p.tag k from ite_eq_left hq.1))
    have hp0 : k < capacity 2 u.w0.p.K (Age.L e.a.m) e.g:=
         lt_of_lt_of_le (hlg.position hv).2.2.1 hlg.hp.under0.card0.le
    exact le_trans (by rw [hT]; exact hh.book.saving.office (Ready.now (e := e)) hp0 (hlg.hp.cert0 _)) hh.book.cost0

lemma journey {i:ℕ}(hi:u.smallQ e.f i)(b:Bool):
    let c:=e.a.terminal b
    u.eye.Flora u.torch.p c.visN i x (if v.codeS b i=0 then none else some (v.codeS b i,v.plex b i)):=by
   intro c; have he:= hlg.hp.ready0; have hf:=he.manager.frontT he.lit b; let z:=u.eye
   have hu : c.dataN=e.f:=rfl
   let a:=v.codeS b i; let j:= Relay.mark a
   have hh:=hlg.readout hi b
   by_cases hp:a=0
   · rw [ite_eq_left hp]; refine Cone.ConeX.Flora.abs ?_
     have ha:=hf.point0 he.manager.chart i (hf.back0 hi)
     refine ⟨ha,hlg.hp.inP,?_⟩
     rw [show u.eye.ear u.torch.p c.visN i=_ from hf.ear0 i]
     exact (u.D.identity hh).trans hp
   rw [ite_eq_right hp]
   obtain ⟨ht,hP,hJ,hL,hK⟩:=hlg.position hp
   have hz: True:= trivial
   have hF:= hlg.hp.under0
   have hG:= he.manager.frontP he.lit e.g (by have hh:=(Ready.now (e := e)); omega)
   have hS:j<e.own.m:= lt_of_lt_of_le hJ hF.card0.le
   let k:= v.plex b i
   apply he.manager.chart.Rope hf i x a j e.own.visN k (v.p.tag j) hi (hlg.seats b i) hp hlg.hp.inP _ _ _ _
        (Fabric.Good.n1 he.manager.chart he.manager.good hK) hh
        (hF.found.caseM j hP (hG.awake (hG.size0 _ hS)))
   · have hL(z:ℕ)(hh:z=10∨z=11):
             offer u.s.pave u.x (Cone.ConeX.stem (e.a.c z 0) i a)=rope e.own.visN j:=by
         unfold Mold.offer; dsimp only
         rw [Stone.roleR,ite_eq_right (by omega:z≠2),ite_eq_right (by omega:z≠4),ite_eq_right (by omega:z≠15)]
         have he:tailR (uphold (e.a.c z 0))=e.own.visN:=by
                unfold tailR uphold Fabric.c rowL clr; rw [Wire.eq];rfl
         rw [he]
     have he:c.visN=e.a.c (if b then 11 else 10) 0:=rfl
     exact he.symm ▸ hL (if b then 11 else 10) (by split<;>omega)
   · cases b<;>exact Stone.zeroR ..
   · rw [← hf.grain]; rw [hu,(Ready.last (e := e))]
     exact le_trans (Ready.toward (e := e)).2.1 ((Nat.le_add_right _ _).trans hf.price)
   rw [← hG.grain,←hf.grain,hu,(Ready.last (e := e)),(Ready.toward (e := e)).1]; omega

lemma synced {y:ℕ}(hg:x∈e.a.S0)(he:y∈e.a.S1)(b:Bool):
     e.a.aimE b x y=v.p.y.val v.p.S e.court.k (e.a.trio b) y:=by
   have hp:=hlg.hp; have hh:=hp.ready0.manager
   have hl :=hh.book.saving
   obtain ⟨v0,hv,hC⟩:=hl.money
   have hT:TS e.θ v0.T.R (e.a.trio b) :=by
      cases b
      · exact Tonic.fee (s:=u.plotM) (q:=e.t) v0.T hh.good.2
      exact v0.T.support _
   have ha:=hp.under0; have hd:=hp.ready0
   have hS:= ha.y0.set e.a (Ready.now (e := e)) hl.tested hT (Kind.highp _) hC (show y∈(e.a.marathon x).S from he)
   unfold Fabric.aimE At.Grid.pre; rw [ite_eq_left (show x∈e.a.grid.src ∧ y∈e.a.grid.dst∧ (false=false ∨ y∈e.a.grid.narrow) from ⟨hg,he,Or.inl rfl⟩)]
   rw [show v.p.y= _ from ha.ton,show v.p.S=e.a.S1 from ha.dst]
   change ((e.a.marathon x).mid _).val _ _ _ _=_
   have hc: (e.a.frame.L) =e.g+1:= (Ready.now (e := e)).symm
   rw [hc]; exact hS.symm

lemma upcoming(b:Bool)(i:ℕ):
     v.chargeE b i=Cage.spice e.court v.p i e.a.trio b v.stageT:=by
    unfold chargeE Cage.spice
    by_cases ht:v.codeS b i=0
    · rw [ite_eq_left ht]; exact (ite_eq_left ht).symm
    rw [ite_eq_right ht]; refine (hlg.synced (hlg.position ht).2.2.2.1 (hlg.position ht).2.2.2.2 b).trans ?_
    exact (ite_eq_right ht).symm

lemma secure0 {b:Bool} {i:ℕ}(ht:u.smallQ e.f i):
   u.D.Voice e.f x (hole (Fabric.heated b) i) (u.D.high e.f) (Fabric.Tscale e.p b) (v.chargeE b i):=by
   have he:= hlg.part; have hf:= hlg.hp.ready0; have hs:= he.budget
   have hn:(e.fig x i 0).band (budget4 e.p u.r) e.high (root0 e.p b)
                   (divisionB u.r e.p u.v e.stage0 (Fabric.heated b)) (v.chargeE b i):=by
      rw [hlg.upcoming]
      have hc:e.high + e.court.skyG*(e.bench x).d ≤ e.T:=by
                      rw [(Ready.used (e := e))]; exact Nat.add_le_add_left (show _  ≤  _ by have := hf.flex.1; omega) _
      cases b <;> exact Seats.flex (he.song _ _ _ hc) hs hf.flex.2 le_rfl
   have hp:Fabric.heated b ≤ 4:=by cases b <;> decide
   have hg := Studio.scoreTicket (j:=root0 e.p b) hf.fee hp (le_trans hp (by omega)) ht
                              (le_trans (by have hh:=(Ready.account (e := e)); change _  ≤  e.cost;omega) (Ready.account (e := e)).1)
                                                  hf.burn le_rfl hn hlg.opted
   rw [(Ready.last (e := e)),mul_one] at hg; exact hg

end Lens

end Dose
end Dew
end
end ExactDerandomization.Aurora.Grape

end

section

namespace ExactDerandomization.Aurora.Grape.Dew
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Stem Spring Scroll
open Line Line.Fabric Fret.Seats Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Dew u}
namespace Dose.Lens
open Depot.Trust Cage
variable {x:ℕ}{v:Dose e x}(hh:v.Lens)
include hh
lemma roofp : 0<e.θ:=hh.hp.scored.ht0
lemma k0T: v.stageT.wt.tau=e.θ∧v.stageT.wt.K=e.court.k:=
    ⟨hh.part.style.height,hh.part.style.rightP⟩
lemma area : Blob.acc (panelF v) v.p.y v.p.S e.court.k e.θ:=by
    have hs:= hh.part.style.legally
    rw [←hh.k0T.1,←hh.k0T.2]; apply hh.hp.under0.solid.region hs
    rw [hh.k0T.1];exact hh.roofp
lemma supported(b y) :
    y∈Blob.expose e.θ (panelF v) b v.p.S ↔ ∃ i,v.codeS b i≠0 ∧ v.plex b i=y:=by
    have hp:= hh.hp.under0; have hs:=hh.part.style
    have hb:0<v.stageT.wt.tau:=by rw [hs.height]; exact hh.roofp
    rw [←hs.height,show Blob.expose _ _ _ _=_ from hp.solid.onward hs.legally hb b]
    constructor
    · intro h; obtain ⟨i,he,rfl⟩:=mem_image.1 h
      obtain ⟨j,h1,h2⟩:=Stem.Cage.Style.hears hh.hp.scored (mem_filter.1 he).2
      exact ⟨j,h1, congrArg _ h2⟩
    rintro ⟨i,hk,rfl⟩
    let g:=Relay.mark (v.codeS b i)
    have hr: ColorF.hoot v.p v.stageT.wt b g:=(Stem.Cage.Style.park (b:=b) (i:=i) hk).1
    apply mem_image.2;exact ⟨g,mem_filter.2 ⟨mem_range.2 (hp.solid.card0 g hr.1),hr⟩, rfl⟩
lemma defend(b y)(he:e.a.aimE b x y ≠0):
    ∃ i,v.codeS b i≠0 ∧ v.plex b i=y:=by
   apply (hh.supported _ _).1
   have h: x∈e.a.S0∧y∈e.a.S1:=by
        unfold Fabric.aimE At.Grid.pre at he
        split at he
        · next h=>exact ⟨h.1,h.2.1⟩
        contradiction
   rw [hh.synced h.1 h.2] at he
   have hz: y∈v.p.S:=by rw [show v.p.S=e.a.S1 from hh.hp.under0.dst]; exact h.2
   cases b
   · apply Blob.exposed_main hh.area hh.roofp hz _ _ he
     intro a h; exact Quest.wall0 e.t u.plotM h
   exact Blob.exposed_supp hh.area hh.roofp hz he
lemma blessed(i:ℕ)(hi:v.codeS false i≠0): e.a.aimE true x (v.plex false i)=1:=by
    obtain ⟨ht,hp,hz,hc,hj⟩:=hh.position hi
    rw [hh.synced hc hj]
    exact Blob.protects hh.area hh.roofp ((hh.supported false _).2 ⟨i,hi,rfl⟩)
lemma sunny(b i j)(hi:v.codeS b i≠0)(hj:v.codeS b j ≠0)(ho:v.plex b i=v.plex b j):i=j:=
    Stem.Cage.Style.lonely hh.hp.scored hi hj ho
end Dose.Lens

namespace Supply
open Dose
variable {e:Dew u}
lemma sealed0 (h:e.Ready)(f:stageX (e:=e))(hc:∀ x,∀ h:x∈u.D.P,(f x h).Lens):
       e.a.Tgood e.p (catalogue f):=by
   let p:=catalogue f
   have ha{x b i}(he:(p b).awake x i): x∈u.D.P:=by
        unfold p Producer.awake catalogue at he; dsimp only at he
        split at he <;> first | assumption | contradiction
   have hz(x i)(he:x∈u.D.P)(b):
         (p b).tag x i=(f x he).codeS b i ∧ (p b).locate x i=(f x he).plex b i:=
             ⟨dite_eq_left he,dite_eq_left he⟩
   have hh{b x i}(hi:x∈u.D.P) :
       (p b).scoreF (e.a.aimE b) x i=(f x hi).chargeE b i:=by
     unfold Producer.scoreF Producer.awake; obtain ⟨ht,hq⟩:=hz x i hi b

     by_cases he:(p b).tag x i=0
     · rw [ite_eq_right (not_not_intro he)]; apply Eq.symm (ite_eq_left _); rwa [←ht]
     rw [ite_eq_left he,hq]; exact (ite_eq_right (fun h=>he (ht.trans h))).symm
   have hw:= h.manager
   constructor
   · intro b
     let t:=e.a.terminal b; let c:=p b
     refine ⟨⟨?_,?_,?_⟩,hw.frontT h.lit b,?_,?_⟩
     · intro x i hi
       have he:=ha hi; obtain ⟨ht,hq⟩:=hz x i he b
       have hl := (hc x he).position (show (f x he).codeS b i≠0 from fun e=>hi (ht.trans e))
       exact ⟨hl.2.2.2.1,hq ▸ hl.2.2.2.2⟩
     · intro x i j he hi hu
       have ht:=ha he; obtain ⟨hq,hv⟩:=hz x i ht b; obtain ⟨hb,hc0⟩:=hz x j ht b
       apply (hc x ht).sunny b i j (fun h=>he (hq.trans h)) (fun h=>hi (hb.trans h))
       exact hv.symm.trans (hu.trans hc0)
     · intro x y hY
       have he:x∈u.D.P:= by
          apply Fabric.Good.n0 hw.chart hw.good
          unfold Fabric.aimE At.Grid.pre at hY; split at hY
          · next h=> exact h.1
          contradiction
       obtain ⟨i,h1,h2⟩:= (hc x he).defend b y hY
       obtain ⟨ht,hq⟩:= hz x i he b; exact ⟨i,(fun h=>h1 (ht.symm.trans h)),hq.trans h2⟩
     · intro x hx
       let g:=hc x hx
       constructor
       · intro i hi; exact (hz x i hx b).1 ▸ g.readout hi b
       · intro i hi; exact (hz x i hx b).1 ▸ g.seats b i
       · intro i hj
         by_contra hk; obtain ⟨h1,h2⟩:=hz x i hx b
         exact (not_lt_of_ge hj) (g.position (b:=b) (i:=i) (fun h=>hk (h1.trans h))).1
       · intro i hi
         have hg:=g.journey hi b; obtain ⟨h1,h2⟩:=hz x i hx b

         rw [← h2, ←h1] at hg
         exact hg
     intro x hx
     refine ⟨fun i hi=>?_⟩
     have hx':= (hc x hx).secure0 (i:=i) (b:=b) hi
     rw [← hh hx] at hx'
     rw [show u.D.D t.dataN=1 from (Ready.last (e := e)),mul_one]
     exact hx'
   intro x i hi; have he:= ha hi; obtain ⟨ht,hq⟩:= hz x i he false
   exact hq.symm ▸ (hc x he).blessed i (fun h=>hi (ht.trans h))

theorem givenE (hh:e.Ready)
    (hp:Studio.Parcel u e.f (Fort.baseTc u.r e.p u.v))
    (hs:∀ x∈ u.D.P,∃ v, e.LensF x v): ∃ f,e.a.Tgood e.p f:=by
   have ht(x)(hx:x∈u.D.P):∃ v:Dose e x,v.Lens:=by
       obtain ⟨v,hv⟩:=hs x hx
       have hZ:e.court.skyG*(e.bench x).d ≤ e.T:=by rw [(Ready.used (e := e)),mul_one]; exact le_trans hh.flex.1 (Nat.le_add_left ..)
       obtain ⟨u,he⟩:=Cage.bloom _ _ _ _ _ _ _ hv.scored hZ
       exact ⟨⟨v,u⟩,hv,he,hp⟩
   choose f he using ht; exact ⟨_, sealed0 hh f he⟩
end Supply
end
end ExactDerandomization.Aurora.Grape.Dew

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_UniformEstimator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Simultaneous correctness of one uniform estimator program on all inputs.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}

variable {u:Line (q:=q) (w:=w) (h:=h)}

namespace TrustQ
variable {p:MintV}{k:ℕ}(he:TrustQ u p k)
include he
lemma owns(v:Fabric u)(hp:v.Good):Stone.Rector v p:=⟨he.plan.t0,he.chart,hp⟩

lemma scripted(i):u.s.scripted i=Codex.produce p u.r u.v i:=by rw [he.page]

lemma pearls {a i:ℕ}(hp:u.D.active a)(hm:a≠0)(hk:(uphold a).1=i)
      (hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u a (Codex.produce p u.r u.v i):= by
     have hx:=he.chart
     apply Studio.stationed
     all_goals first|exact hp|exact hx|exact hm|skip
     · rw [hk]; exact ⟨hz,he1⟩
     rw [hk]; exact he.scripted i

lemma pearlR (v: Fabric u)(i j:ℕ)(h:u.D.active (v.c i j))(hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u (v.c i j) (Codex.produce p u.r u.v i):=
      he.pearls h (Age.cpos _) (Stone.roleR ..) hz he1
end TrustQ

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}

namespace Elect
variable (p:MintV) (v:Fabric u)

namespace Promised
variable {p:MintV}{i:ℕ}(hg:Promised u p i)
include hg
lemma sooner {b}(hi:u.D.active b)(hp:u.D.W b+u.D.D i ≤ u.D.W i)(he:u.D.Suite i):FullV u p b:=
   hg b hi (by have := he.well.1; omega)
end Promised
end Elect

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(hQ:TrustQ u p k)
include hQ

lemma stard_oai (v:Fabric u)(hp:v.Good)(hi:v.activeR)
      (hc:Promised u p (v.c 9 0)):∃ f,v.Tgood p f:=by
    let s:Aurora.Grape.Dew u:=⟨p,v⟩
    have ht:=hQ.owns v hp
    have hs:= ht.midUnits hi 9 0 (Or.inr ⟨rfl,Or.inl (by omega)⟩)
    have he:s.Ready:=⟨ht,hi,hQ.plan.funds.h4⟩
    let j:=s.g
    have hm:j<Age.L v.m:=by have hh:j+1=Age.L v.m:=(Aurora.Grape.Dew.Ready.now (e := s)); omega
    apply Aurora.Grape.Dew.Supply.givenE he (hQ.pearlR v 9 0 hs.stage (by omega) (by intro i; omega))
    intro x hx
    have hn :u.D.W (v.c 3 j)+u.D.D (v.c 9 0) ≤ u.D.W (v.c 9 0):=by
         rw [show u.D.D (v.c 9 0)=1 from (Aurora.Grape.Dew.Ready.last (e := s))]; exact (Aurora.Grape.Dew.Ready.toward (e := s)).2.2
    have hl:= hc.sooner (ht.midUnits hi 3 j (Or.inl ⟨by decide,by decide,hm⟩)).stage hn hs
    obtain ⟨a,h1,hA⟩:= hl.old.φ v hp hi j hm rfl x hx
    refine ⟨a,he,hx,h1,fun i=>?_⟩
    have hh:= hA i; rwa [show gap v.m j=1 from (by unfold gap; rw [show Age.L v.m=j+1 from (Aurora.Grape.Dew.Ready.now (e := s)).symm]; simp),mul_one] at hh

end TrustQ

end
end ExactDerandomization.Umbra

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Umbra.TrustQ.stard_oai := @OAI.ExactDerandomization.Umbra.TrustQ.stard_oai
