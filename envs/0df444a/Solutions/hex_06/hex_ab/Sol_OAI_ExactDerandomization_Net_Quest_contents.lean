-- Prove2me | solution 1 for OAI.ExactDerandomization.Net.Quest.contents
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:50.066545+00:00
-- url     : https://prove2.me/submissions/72505fa1-5fc8-4302-975f-8668a8fcecf6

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
import Definitions.hex_74.hex_be.Def_OAIQ527L002

section
-- module Solutions.OAIQ527.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_AffineSampling
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat _root_.OAI.ExactDerandomization.Est.s_one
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
lemma four_fourth {x : ℝ} (h : 0≤x) : fourth (x^4)=x := by
  unfold fourth; rw [show 4=2*2 from rfl,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq h]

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

lemma rising_ic {a b : ℝ} (h:a<b) : Ic (8/(b-a)) (rising a b) := by
  have ht : 0<b-a := sub_pos.mpr h
  intro x y he
  obtain ⟨eh,eg⟩ := fade_ic ((x-a)/(b-a)) ((y-a)/(b-a)) (by gcongr)
  refine ⟨eh,?_⟩
  unfold rising
  convert eg using 1 <;> first | rfl | ring
lemma rising_bot {a b x : ℝ} (h:a<b) (e:x≤a) : rising a b x=0 :=
  fade_bot (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 e) (sub_nonneg.2 (le_of_lt h)))
lemma rising_top {a b x : ℝ} (h:a<b) (e:b≤x) : rising a b x=1 :=
  fade_top (by apply (le_div_iff₀ (sub_pos.2 h)).mpr; linarith)
lemma rising_mem (a b x) : in01 (rising a b x) := fade_mem _

lemma shoulder_ic (A W : ℝ) (e : 0<W) : Ic 5 (shoulder A W) := by
  intro x y he
  obtain ⟨h,h'⟩ := icUnitFour ((x-A)/W) ((y-A)/W) (by gcongr)
  dsimp at h h'
  have hu := mul_le_mul_of_nonneg_left h (le_of_lt e)
  have hv : W * (smooth ((y-A)/W)^4-smooth ((x-A)/W)^4) ≤ 4*(y-x) := by
    calc _ ≤ W*(4*((y-A)/W - (x-A)/W)) := mul_le_mul_of_nonneg_left h' (le_of_lt e)
         _ = _ := by field_simp <;> ring
  unfold shoulder
  constructor
  · exact add_le_add hu (max_le_max_left _ (by linarith))
  · rcases le_total 0 (x-A-W) with hg|hg <;> rcases le_total 0 (y-A-W) with hs|hs <;>
      simp [hg,hs] <;> linarith

lemma shoulder_bot {A W x} (h:0<W) (he:x≤A) : shoulder A W x=0 := by
  have ht : (x-A)/W≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [shoulder,smooth,ht,show x-A-W≤0 from by linarith]

lemma shoulder_spec (A W x) (h:0<W) :
    max 0 (x-A-W) ≤ shoulder A W x ∧ shoulder A W x ≤ max 0 (x-A) := by
  constructor
  · unfold shoulder; exact le_add_of_nonneg_left (by positivity)
  rcases le_total x A with ht|ht
  · rw [shoulder_bot h ht]
    exact le_max_left _ _
  unfold shoulder
  rw [max_eq_right (show 0≤ x-A from by linarith)]
  rcases le_total W (x-A) with he|he
  · rw [max_eq_right (show 0≤x-A-W from by linarith)]
    have hs : 1≤ (x-A)/W := by rw [le_div_iff₀ h]; linarith
    unfold smooth; rw [max_eq_right (by linarith), min_eq_left hs]; linarith
  · have hs : in01 ((x-A)/W) := ⟨by apply div_nonneg <;> linarith, by rw [div_le_iff₀ h]; linarith⟩
    rw [smooth,max_eq_right hs.1,min_eq_right hs.2,max_eq_left (show x-A-W≤0 from by linarith),add_zero]
    have H := pow_le_pow_of_le_one hs.1 hs.2 (show 1≤ (4:ℕ) by omega)
    calc _ ≤ W*((x-A)/W)^1 := mul_le_mul_of_nonneg_left H (le_of_lt h)
         _ = _ := by field_simp

lemma fourth_mono : Monotone fourth := fun _ _ h=>Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

lemma fourth_mul {x y : ℝ} (h : 0≤x) : fourth (x*y)=fourth x*fourth y := by
  simp only [fourth, Real.sqrt_mul h,Real.sqrt_mul (Real.sqrt_nonneg x)]

end
end ExactDerandomization.Analysis

end

section

/-! Basic finite averages in the statistical analysis. -/
namespace ExactDerandomization
namespace Analysis
noncomputable section
open Finset

variable {α β : Type}

variable [Fintype α] [Fintype β]

lemma av_mulc (x : ℝ) (f : α → ℝ) : av (fun i=> f i*x) = av f *x := by
  simpa only [mul_comm x] using av_cmul x f
lemma av_sub (f g : α → ℝ) : av (fun i=>f i-g i)=av f-av g := by
  simp only [av,avs,sum_sub_distrib,sub_div]
lemma av_div (f : α → ℝ) (x : ℝ) : av (fun i=> f i/x) = av f/x := by
  simp only [div_eq_mul_inv,av_mulc]

lemma av_nonneg (f : α → ℝ) (h : ∀ i, 0≤f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _=>h i) (Nat.cast_nonneg _)

lemma av_swap (f : α → β → ℝ) : av (fun i=> av (f i))=av (fun j=> av (fun i=> f i j)) := by
  simp only [av,avs,← sum_div]
  rw [sum_comm]
  ring

lemma av_sum {γ : Type} (s : Finset γ) (f : γ → α → ℝ) :
    av (fun i=>∑ j∈s, f j i) = ∑ j∈s,av (f j) := by
  simp only [av,avs,← sum_div]
  rw [sum_comm]

lemma av_equiv (e : α ≃ β) (f : β → ℝ) : av (fun i=> f (e i)) = av f := by
  simp only [av,avs,card_univ,Fintype.card_congr e]
  rw [Fintype.sum_equiv e _ f fun i=>rfl]
lemma av_perm (e : Equiv.Perm α) (f : α → ℝ) : av (fun i=> f (e i))=av f :=
  av_equiv e f
lemma av_prod (f : α × β → ℝ) : av f = av (fun a=> av (fun b=> f (a,b))) := by
  simp only [av,avs,card_univ,Fintype.card_prod,Nat.cast_mul,← sum_div]
  rw [Fintype.sum_prod_type]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma av_const [Nonempty α] (c : ℝ) : av (fun _ : α=> c) = c := by
  simp [av,avs,Fintype.card_pos.ne']
lemma av_zero : av (fun _ : α=> (0:ℝ)) = 0 := by simp [av,avs]

lemma av_card [Nonempty α] (f : α → ℝ) :
    (Fintype.card α : ℝ)*av f = ∑ i,f i := by rw [mul_comm]; simp [av,avs,Fintype.card_pos.ne']

variable [Nonempty α]

lemma av_sq_le (f : α → ℝ) : av f ^2 ≤ av (fun i=>f i^2) := by
  let c := av f
  have h := av_nonneg (fun i=> f i^2 - (2*c*f i)+c^2) (fun i=>by nlinarith [sq_nonneg (f i-c)])
  rw [av_add, av_sub, av_const,av_cmul] at h
  dsimp [c] at h <;> nlinarith

lemma av_four_le (f : α → ℝ) : av f ^4 ≤ av (fun i=>f i^4) := by
  calc av f ^4 = (av f^2)^2 := by ring
       _ ≤ (av (fun i=>f i^2))^2 := pow_le_pow_left₀ (sq_nonneg _) (av_sq_le f) _
       _ ≤ av (fun i=>(f i^2)^2) := av_sq_le _
       _ = _ := by simp only [pow_succ, pow_zero] <;> ring_nf

lemma var2_sum (f : α → ℝ) : var2 f = av (fun i=> f i^2) - av f^2 := by
  unfold var2
  have he (i : α) : (f i-av f)^2=f i^2-(2*av f)*f i+(av f)^2 := by ring
  simp only [he,av_add,av_sub,av_const,av_cmul]
  ring

lemma var2_best (f : α → ℝ) (z : ℝ) : var2 f ≤ av (fun i=>(f i-z)^2) := by
  rw [var2_sum]
  have he (i : α) : (f i-z)^2=f i^2-2*z*f i+z^2 := by ring
  simp only [he,av_add,av_sub,av_cmul,av_const]
  nlinarith [sq_nonneg (av f-z)]

lemma var2_pair (f : α → ℝ) :
   av (fun i=> av (fun j=> (f i-f j)^2)) = 2*var2 f := by
  have h (i j : α) : (f i-f j)^2=f i^2-(2*f i)*f j+f j^2 := by ring
  simp only [h,av_add,av_sub,av_cmul,av_const,av_mulc,var2_sum]
  ring

lemma pair_four (f : α → ℝ) (h : av f=0) :
    av (fun i=> f i^4) ≤ av (fun i=> av (fun j=> (f i-f j)^4)) := by
  apply av_mono; intro i
  have he := av_four_le (fun j=>f i-f j)
  simpa only [av_sub,av_const,h,sub_zero] using he

end
end Analysis
end ExactDerandomization

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Square

variable {n : ℕ} [NeZero n]

lemma cab (i : ZMod n) : ‖c i‖ = 1 := Circle.norm_coe _
lemma csq (i : ZMod n) : normSq (c i)=1 := by rw [← Complex.sq_norm,cab]; norm_num
lemma cconj (i : ZMod n) : conj (c i)=c (-i) := by
  have hi : c i * c (-i) = 1 := by rw [c,c,← AddChar.map_add_eq_mul]; simp
  have ht := mul_conj (c i)
  rw [csq, Complex.ofReal_one] at ht
  exact mul_left_cancel₀ (by intro h; simp [h] at hi) (ht.trans hi.symm)

lemma ortho (x : T n) : ∑ k : T n, e k x = if x=0 then (order n:ℂ) else 0 := by
  have h (a : ZMod n) : ∑ k, c (k*a) = if a=0 then (n:ℂ) else 0 := by
    simp only [c,AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar _)]
    split <;> simp_all
  have hi (a b : ZMod n) : e (a,b) x=c (a*x.1)*c (b*x.2) := AddChar.map_add_eq_mul _ _ _
  rw [Fintype.sum_prod_type]
  simp only [hi,← mul_sum,← sum_mul,h]
  rcases x with ⟨a,b⟩
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,T,order,Prod.ext_iff]

lemma cross (x y : T n) : ∑ k : T n, e k x * conj (e k y) =
    if x=y then (order n:ℂ) else 0 := by
  have hi (k : T n) : e k x * conj (e k y) = e k (x-y) := by
    simp only [e,cconj,c,← AddChar.map_add_eq_mul]
    congr 1
    unfold dot; simp only [Prod.fst_sub, Prod.snd_sub] <;> ring
  simp only [hi,ortho,sub_eq_zero]

lemma parse (f : T n → ℂ) :
    ∑ k, normSq (hat f k) = order n * ∑ x, normSq (f x) := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,← mul_conj]
  have he (k) : hat f k*conj (hat f k) =
       ∑ x, ∑ y, (e k x * conj (e k y)) * (f x*conj (f y)) := by
    simp only [hat, map_sum,map_mul]; rw [sum_mul]; simp only [mul_sum]; congr! 2; ring
  simp only [he]
  rw [sum_comm]
  rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_comm]; simp_rw [← sum_mul,cross] <;> simp

lemma hat_sub (f g : T n → ℂ) (k) :
    hat (fun i=> f i-g i) k = hat f k-hat g k := by simp [hat,mul_sub,sum_sub_distrib]

lemma hat_shift (f : T n → ℂ) (y k : T n) :
    hat (fun x=> f (x+y)) k = e k (-y) * hat f k := by
  have he (x : T n) : e k x = e k (-y)*e k (x+y) := by
    simp only [e,c,← AddChar.map_add_eq_mul]
    congr 1
    simp only [dot,Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add] <;> ring
  calc hat (fun x=> f (x+y)) k = ∑ x, e k (-y)*(e k (x+y)*f (x+y)) := by
         unfold hat; apply sum_congr rfl; intro x _
         rw [← mul_assoc,← he]
       _ = _ := by
         rw [← mul_sum]
         congr 1
         exact Fintype.sum_equiv (Equiv.addRight y) _ _ fun i=> rfl

lemma e_shear (b) (d : ZMod n) (x y : T n) :
    e (shear (!b) (-d) x) (shear b d y)=e x y := by
  unfold e; congr 1; cases b <;> simp [dot,shear] <;> ring

lemma hat_sh (f : T n → ℂ) (b : Bool) (d : ZMod n) (k) :
    hat (fun i=> f (shear b d i)) k = hat f (shear (!b) (-d) k) := by
  exact Fintype.sum_equiv (shPerm b d) _ _ fun x => by simp only [shPerm,Equiv.coe_fn_mk,e_shear]

lemma allmass (f : T n→ℝ) :
    ∑ k, mass f k = (order n:ℝ)^2*av (fun i=> (f i)^2) := by
  unfold mass
  rw [parse,pow_two,mul_assoc,av_card]
  simp [sq]

lemma at0 (f : T n→ℝ) :
    mass f 0 = (order n:ℝ)^2*(av f)^2 := by
  unfold mass
  have he : hat (fun i=> (f i:ℂ)) 0 = ↑(∑ i, f i) := by simp [hat,e,c,dot]
  rw [he, ← av_card]
  simp [sq]

lemma vnonzero (f : T n→ℝ) :
    ∑ k, (if k=0 then 0 else mass f k) = (order n:ℝ)^2*var2 f := by
  have he (k) : (if k=0 then 0 else mass f k) = mass f k-(if k=0 then mass f k else 0) := by
    split <;> simp_all
  simp only [he,sum_sub_distrib,allmass,var2_sum]
  simp [at0] <;> ring

lemma pos_threshold : 0<threshold := by
  have hp:=Real.pi_pos
  have h := Real.strictAntiOn_cos (show (0:ℝ)∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (show Real.pi/8∈ Set.Icc 0 Real.pi by constructor <;> linarith) (show 0<Real.pi/8 by linarith)
  rw [Real.cos_zero] at h
  unfold threshold; linarith

lemma far_threshold (i : ZMod n) (h : ¬ near i) :
    threshold ≤ normSq (c (-i)-1) := by
  rw [normSq_sub,csq]
  simp only [map_one,mul_one]
  let t := 2*Real.pi* (lift i:ℝ)/n
  have he : c (-i) = Complex.exp (-(t:ℂ)*I) := by
    have H := ZMod.stdAddChar_coe (N:=n) (-lift i)
    simp [lift] at H
    simp [t,c,lift,H]; congr 1; ring
  have hr : (Complex.exp (-(t:ℂ)*I)).re = Real.cos t := by
    rw [Complex.exp_mul_I]; simp [← Complex.ofReal_cos]
  have hn : 0<(n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hp := Real.pi_pos
  obtain ⟨h1,h2⟩ := ZMod.valMinAbs_mem_Ioc i
  unfold near at h; push Not at h
  have h3 : (n:ℝ) ≤ 16 * |(lift i:ℝ)| := by exact_mod_cast h
  have h1' : -(n:ℝ)< (lift i:ℝ)*2 := by exact_mod_cast h1
  have h2' : (lift i:ℝ)*2 ≤ (n:ℝ) := by exact_mod_cast h2
  have hh : |t| = 2*Real.pi* |(lift i:ℝ)| /n := by
    simp [t,abs_mul,abs_div,abs_of_nonneg (le_of_lt hp),abs_of_nonneg (le_of_lt hn)]
  have hu : |t| ≤ Real.pi := by
    rw [hh,div_le_iff₀ hn]; cases le_total 0 (lift i:ℝ) with
    | inl w=>rw [abs_of_nonneg w]; nlinarith
    | inr w=>rw [abs_of_nonpos w]; nlinarith
  have hl : Real.pi/8≤|t| := by rw [hh,le_div_iff₀ hn]; nlinarith
  have hz := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/8 by linarith) hu hl
  have hnz : Real.cos |t| = Real.cos t := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  rw [hnz] at hz
  rw [he,hr]
  unfold threshold; linarith

end Square
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α β γ : Type}

lemma samesq (a b : ℝ) (h : 0≤a*b) :
    (a-b)^4 ≤ 4*(a^2-b^2)^2 ∧
      (a^2-b^2)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  have : 0 ≤ (a-b)^2*(a*b) := by positivity
  constructor <;> nlinarith [(show 0≤ (a-b)^4 by positivity)]

lemma oppsq (a b : ℝ) (h : a*b≤0) :
    (a-b)^4 ≤ 4*(a^2+b^2)^2 ∧
      (a^2+b^2)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  have : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  have hc : a*b*(a^2+b^2)≤0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
  constructor <;> nlinarith [sq_nonneg (a^2+b^2),sq_nonneg (a-b)]

lemma signedsq (a b : ℝ) :
    (a-b)^4 ≤ 4*(a*|a|-b*|b|)^2 ∧
      (a*|a|-b*|b|)^2 ≤ 2*(a-b)^2*(a^2+b^2) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    simpa only [sq] using samesq a b (mul_nonneg ha hb)
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    simpa [sq] using oppsq a b (mul_nonpos_of_nonneg_of_nonpos ha hb)
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]
    have e := oppsq a b (mul_nonpos_of_nonpos_of_nonneg ha hb)
    constructor <;> linarith [e.1,e.2]
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]
    have e := samesq a b (mul_nonneg_of_nonpos_of_nonpos ha hb)
    constructor <;> linarith [e.1,e.2]

lemma signedsq_eps (A a b : ℝ) (h : 0≤A) :
    32*A*(a*|a|-b*|b|)^2 ≤ a^4+b^4+2048*A^2*(a-b)^4 := by
  have he := mul_le_mul_of_nonneg_left (signedsq a b).2 (show 0≤32*A by positivity)
  nlinarith [sq_nonneg (a^2-32*A*(a-b)^2),sq_nonneg (b^2-32*A*(a-b)^2)]

lemma even4 (a b : ℝ) :
    ((a+b)/2)^4 + (a-b)^4/16 ≤ (a^4+b^4)/2 := by nlinarith [sq_nonneg (a^2-b^2)]

variable [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]

/-- L4 Poincare via L2 on signed-squares. -/
lemma e4 {G : Family γ α} {C : ℝ} (hC : 1≤C) (h : expands G C)
    (f : α → ℝ) (ef : av f=0) :
    let A := C*Fintype.card γ
    mass4 f ≤ 1024*A^2 * av (fun j : γ=>energy 4 f (G j)) := by
  let A := C*(Fintype.card γ)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  let g i := f i*|f i|
  have h1 : mass4 f ≤ 8*var2 g := by
    have he (i j : α) : (f i-f j)^4 ≤ 4*(g i-g j)^2 := (signedsq (f i) (f j)).1
    have hu : av (fun i=> av (fun j=> (f i-f j)^4)) ≤
         av (fun i=> av (fun j=>4*(g i-g j)^2)) := av_mono (fun i=> av_mono (he i))
    simp only [av_cmul,var2_pair] at hu
    have hh := pair_four f ef
    unfold mass4; linarith
  have h2 : mass4 f ≤ 8*A*av (fun j=>energy 2 g (G j)) := by
    have H := h g
    unfold energies at H
    rw [← av_card] at H
    dsimp only [A] <;> linarith
  have h3 (j : γ) :
      32*A* energy 2 g (G j) ≤ mass4 f+mass4 f+2048*A^2*energy 4 f (G j) := by
    have he : av (fun i=>32*A*(g (G j i)-g i)^2) ≤
         av (fun i=> f (G j i)^4 + f i^4 +2048*A^2*(f (G j i)-f i)^4) :=
      av_mono fun i=> signedsq_eps A _ _ hA
    rw [av_cmul,av_add,av_add,av_cmul,
      show av (fun i=>f (G j i)^4) = _ from
        av_perm (G j) (fun i=>f i^4)] at he
    exact he
  have hu := av_mono (f:=fun j=>32*A* energy 2 g (G j)) (g:=fun j =>
                 mass4 f+mass4 f+2048*A^2*energy 4 f (G j)) h3
  simp only [av_add, av_cmul, av_const] at hu
  dsimp; dsimp only [A] at h2 hu
  linarith

omit [Nonempty α] in
lemma K_av (G : Family γ α) (f : α → ℝ) : av (lazyK G f)=av f := by
  unfold lazyK
  rw [av_swap]
  simp only [av_div,av_add]
  have e (j : γ) := av_perm (G j) f
  simp only [e,av_const]
  ring

omit [Nonempty α] in
lemma K_dec (G : Family γ α) (f : α → ℝ) :
    mass4 (lazyK G f) + (av fun j=>energy 4 f (G j))/16 ≤ mass4 f := by
  have H : av (fun i=> (lazyK G f i)^4) ≤ av (fun i=> av (fun j=> ((f (G j i)+f i)/2)^4)) :=
    av_mono fun i=> av_four_le (fun j=> (f (G j i)+f i)/2)
  have e (j : γ) :
     av (fun i=>((f (G j i)+f i)/2)^4) + energy 4 f (G j)/16 ≤ mass4 f := by
    have hi := av_mono (f:=fun i=> ((f (G j i)+f i)/2)^4 + (f (G j i)-f i)^4 /16)
        (g:=fun i=> (f (G j i)^4+f i^4)/2) (fun i=> even4 _ _)
    rw [av_add,av_div,av_div,av_add,show av (fun i=>f (G j i)^4) = _ from
           av_perm (G j) (fun i=>f i^4)] at hi
    unfold energy mass4
    linarith
  unfold mass4
  rw [av_swap (fun i j=> ((f (G j i)+f i)/2)^4)] at H
  have he := av_mono (f:=fun j : γ=> av (fun i=>((f (G j i)+f i)/2)^4) +
                   energy 4 f (G j)/16) (g:=fun _=> mass4 f) e
  rw [av_add,av_div,av_const] at he
  dsimp only [mass4] at *
  linarith

lemma loss_bounds (hC : 1≤ C) :
    0 < loss γ C ∧ loss γ C < 1 := by
  have h : (1:ℝ) ≤ Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have h' : 1 ≤ C * Fintype.card γ := by nlinarith
  unfold loss
  have h0 : 1 < 16384 * (C * ↑(Fintype.card γ)) ^ 2 := by nlinarith
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact inv_lt_one_of_one_lt₀ h0

lemma K_shrink {G : Family γ α} (hC : 1≤ C) (h : expands G C)
    (f : α → ℝ) (ef : av f=0) : mass4 (lazyK G f) ≤ (1-loss γ C)*mass4 f := by
  have h1 := K_dec G f
  have h2 := e4 hC h f ef
  set V := av (fun j : γ=>energy 4 f (G j))
  set A := C*↑(Fintype.card γ)
  change mass4 f ≤ 1024*A^2*V at h2
  change _ ≤ (1-(16384*A^2)⁻¹) * mass4 f
  have hA : 0 < A := mul_pos (by linarith)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have he : (16384*A^2)⁻¹ * mass4 f ≤ V/16 := by
    field_simp
    linarith
  linarith

lemma walk_mix {G : Family γ α} (hC : 1 ≤ C) (h : expands G C) (f : α → ℝ)
    (d : ℕ) :
    mass4 (fun i=> walk G f d i-av f) ≤ (1-loss γ C)^d * (16*mass4 f) := by
  let g := fun i=> f i-av f
  have eg : av g=0 := by simp [g,av_sub,av_const]
  have eg1 : mass4 g ≤16*mass4 f := by
    have hz (i : α) : (f i-av f)^4 ≤ 8*(f i^4 + av f^4) := by
      have hs := even4 (f i) (av f)
      linarith [(show 0≤ ((f i+av f)/2)^4 by positivity)]
    have H := @av_mono α _ _ _ (show (fun i=>(f i-av f)^4) ≤
                    (fun i=>8*(f i^4+av f^4)) from hz)
    simp only [av_cmul,av_add,av_const] at H
    dsimp only [g,mass4]
    linarith [av_four_le f]
  have he (d : ℕ) :
      mass4 (walk G g d) ≤ (1-loss γ C)^d * (16*mass4 f) ∧
          av (walk G g d)=0 ∧ walk G g d = fun i=>walk G f d i-av f := by
    induction d with
    | zero => simpa only [pow_zero,one_mul,walk] using And.intro eg1 ⟨eg,rfl⟩
    | succ d ih =>
      obtain ⟨e1,e2,e3⟩ := ih
      refine ⟨?_,?_,?_⟩
      · rw [walk,pow_succ']
        exact le_trans (K_shrink hC h _ e2)
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1-loss γ C from sub_nonneg.2 (le_of_lt (loss_bounds hC).2)))
      · rw [walk,K_av,e2]
      · funext i
        simp only [walk,lazyK,e3,av_div,av_add,av_sub,av_const]
        ring
  obtain ⟨h1,h2,h3⟩ := he d
  rwa [← h3]

end
end ExactDerandomization.Analysis

end

section

/-!
Uniform affine mixing input for the paper, part 1: an elementary Fourier
proof of a square torus gap. Additional permutations of an external
coordinate are permitted during shear moves. This provides the needed
finite statement without assuming a property-(T) result.
-/
namespace ExactDerandomization.Analysis.Square
noncomputable section
open Finset Complex

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma lift_zero (a : ZMod n) : lift a=0 ↔ a=0 := ZMod.valMinAbs_eq_zero _

lemma swing_near (x y : ZMod n) (a : Bool) (h : near x) (e : near y) :
    lift (x + (amount a:ZMod n) * y) = lift x + amount a * lift y := by
  rw [lift, ZMod.valMinAbs_spec]
  constructor
  · simp [lift]
  · simp only [Set.mem_Ioc]
    unfold near at h e
    have h1:= le_abs_self (lift x); have h2:= neg_le_abs (lift x)
    have h3:= le_abs_self (lift y); have h4:= neg_le_abs (lift y)
    cases a <;> dsimp [amount] <;> omega

lemma squash (x y : ℤ) (a : Bool) (h : |y| ≤ |x|) (e : x ≠ 0) :
    |x| < |y+amount a*x| ∧ decide ((y+amount a*x > 0)=(x>0))=a := by
  obtain ⟨h0,h1⟩ := abs_le.1 h
  rcases e.lt_or_gt with w|w
  · rw [abs_of_neg w] at *
    cases a <;> simp [amount,lt_abs] <;> omega
  · rw [abs_of_pos w] at *
    cases a <;> simp [amount,lt_abs] <;> omega

lemma ping {k : T n} {b : Shears} (h : core k) (hb : sector k=b.1) :
    let v := move b k
    v≠0 ∧ (!sector v)=b.1 ∧ signcode v=b.2 := by
  rcases k with ⟨x,y⟩; obtain ⟨hk,hx,hy⟩ := h
  have he : ¬(lift x=0 ∧ lift y=0) := by
    intro h; apply hk; simp [lift_zero x |>.1 h.1,lift_zero y |>.1 h.2]
  rcases b with ⟨b,s⟩
  cases b
  · simp only [sector, decide_eq_false_iff_not] at hb
    have hv : lift y ≠ 0 := by intro hy; simp [hy] at hb
    have hg := squash (lift y) (lift x) s (by omega) hv
    change (x+_,y)≠0 ∧ _
    refine ⟨fun h=>hv ((lift_zero y).2 (congrArg Prod.snd h)),?_⟩
    simp only [move,shPerm,shear,sector,Equiv.coe_fn_mk,signcode,Bool.not_false,
       swing_near x y s hx hy]
    constructor
    · simp [le_of_lt hg.1]
    · simpa only [eq_comm (a:=(lift y > 0))] using hg.2
  · simp only [sector, decide_eq_true_eq] at hb
    have hv : lift x ≠ 0 := by
      intro h
      simp [h] at hb
      apply he ⟨h,(lift_zero y).mpr ?_⟩
      simpa only [lift_zero] using hb
    have hg := squash (lift x) (lift y) s hb hv
    change (x,y+_)≠0 ∧ _
    refine ⟨fun h=>hv ((lift_zero x).2 (congrArg Prod.fst h)),?_⟩
    simp only [move,shPerm,shear,sector,Equiv.coe_fn_mk,signcode,Bool.not_true,
        swing_near y x s hy hx]
    exact ⟨by simp [not_le.2 hg.1],hg.2⟩

lemma sqcompare (x y : ℂ) :
    2*normSq x ≤ 3*normSq y +6*normSq (y-x) := by
  simp only [normSq_apply, sub_re, sub_im]
  nlinarith [sq_nonneg (2*x.re-3*y.re), sq_nonneg (2*x.im-3*y.im)]

variable {α : Type} [Fintype α] [Nonempty α]
variable (F : α → T n → ℝ)
omit [Nonempty α] in
lemma ann (k) : 0 ≤ atoms F k := av_nonneg _ (fun _=> normSq_nonneg _)

omit [Nonempty α] in
lemma trial (k : T n) (b : Shears) (u : Equiv.Perm α) :
    2 * atoms F k ≤ 3 * atoms F (move b k) + 6*changed F b u k := by
  have he (i) : 2 * mass (F i) k ≤
            3 * mass (F (u i)) (move b k) +6*mass (changeF F b u i) k := by
    unfold changeF mass
    simp_rw [ofReal_sub]
    rw [hat_sub,hat_sh (fun j=>(F (u i) j:ℂ)) b.1 (-(amount b.2:ZMod n)) k,neg_neg]
    exact sqcompare _ _
  unfold changed atoms
  rw [← av_perm u (fun i=> mass (F i) (move b k))]
  rw [← av_cmul,← av_cmul,← av_cmul,← av_add]
  exact av_mono he

omit [Nonempty α] in
lemma deflect (u : Shears → Equiv.Perm α) :
    4 * ∑ k, (if core k then atoms F k else 0) ≤
       3 * ∑ k, (if k=0 then 0 else atoms F k) + 6 * ∑ b, ∑ k, changed F b (u b) k := by
  let ok (k : T n) b := core k ∧ sector k=b
  classical
  let dirsum k b := if ok k b then atoms F k else 0
  let back k b s := if (!sector k)=b ∧ signcode k=s ∧ k≠0 then atoms F k else 0
  have ev (b s : Bool) : 2 * ∑ k, dirsum k b ≤
        3 * ∑ k, back k b s + 6*∑ k, changed F (b,s) (u (b,s)) k := by
    let m : Equiv.Perm (T n) := move (b,s)
    rw [← Fintype.sum_equiv m (fun k=>back (m k) b s) (fun k=>back k b s) (fun _=>rfl),
       mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    by_cases h : ok k b
    · have hg := ping (b:=(b,s)) h.1 h.2
      have hp : (!sector (m k))=b ∧ signcode (m k)=s ∧ m k≠0 :=
        ⟨hg.2.1,hg.2.2,hg.1⟩
      unfold dirsum back; rw [ite_eq_left h,ite_eq_left hp]; exact trial F k _ _
    · simp only [dirsum,h,ite_false, if_false,mul_zero]
      have ht : 0≤back (m k) b s := by unfold back; split; apply ann; rfl
      have hx : 0 ≤ changed F (b,s) (u (b,s)) k := ann _ _
      linarith
  have ea : (∑ b : Shears, 2 * ∑ k, dirsum k b.1) ≤
      ∑ b : Shears, (3 * ∑ k, back k b.1 b.2 + 6*∑ k, changed F b (u b) k) :=
     sum_le_sum fun b _ => ev b.1 b.2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm, sum_comm (f:=fun (b : Shears) k=>back k b.1 b.2)] at ea
  have hd (k : T n) : ∑ b : Shears, dirsum k b.1 = 2*(if core k then atoms F k else 0) := by
    rw [Fintype.sum_prod_type]
    cases hb : sector k <;> by_cases e : core k <;> simp [dirsum, ok, hb,e]
  have he (k : T n) : ∑ b : Shears, back k b.1 b.2 = if k=0 then 0 else atoms F k := by
    rw [Fintype.sum_prod_type]
    cases hb : sector k <;> cases hs : signcode k <;> by_cases h : k=0 <;> simp [back,hb,hs,h]
  simp only [hd, he,← mul_sum] at ea
  linarith

omit [Nonempty α] in
lemma disp_shift (b : Bool) (k : T n) :
    atoms (shifted F b) k = normSq (evalC b k-1)*atoms F k := by
  have he (i : α) :
       mass (shifted F b i) k = normSq (evalC b k-1)*mass (F i) k := by
    unfold shifted mass
    simp_rw [ofReal_sub]
    rw [hat_sub,hat_shift (fun j=>(F i j:ℂ)) (axial b) k]
    have ht : e k (-axial b)=evalC b k := by cases b <;> simp [evalC,e,dot,axial]
    simp only [ht]
    rw [← sub_one_mul]; exact map_mul _ _ _
  simp only [atoms, he,av_cmul]

omit [Nonempty α] in
lemma wings (k : T n) :
    threshold*((if k=0 then 0 else atoms F k)-(if core k then atoms F k else 0)) ≤
       ∑ b : Bool, atoms (shifted F b) k := by
  rw [Fintype.sum_bool]
  have h0 (b) := ann (shifted F b) k
  by_cases he : k=0
  · rw [ite_eq_left he]
    rw [ite_eq_right (show ¬core k from fun h=> h.1 he)]
    linarith [h0 true,h0 false]
  rw [ite_eq_right he]; split
  · linarith [h0 true,h0 false]
  · rename_i hv
    have hh : ¬ near k.1 ∨ ¬ near k.2 := by unfold core at hv; tauto
    have hz := ann F k
    simp only [sub_zero]
    rcases hh with hl|hr
    · have hw : threshold ≤ normSq (evalC true k - 1) := far_threshold _ hl
      linarith [mul_le_mul_of_nonneg_right hw hz, disp_shift F true k, h0 false]
    · have hw : threshold ≤ normSq (evalC false k - 1) := far_threshold _ hr
      linarith [mul_le_mul_of_nonneg_right hw hz, disp_shift F false k,h0 true]

lemma gapFuel_pos : 1< 6+4/threshold := by linarith [div_pos (show 0<(4:ℝ) by norm_num) pos_threshold]

omit [Nonempty α] in
lemma meanSqNN : 0 ≤ meanSq F := av_nonneg _ (fun _=> av_nonneg _ (fun _=>sq_nonneg _))

omit [Nonempty α] in
lemma packA :
    ∑ k, atoms F k = (order n:ℝ)^2 * meanSq F := by
  unfold atoms meanSq
  rw [← av_sum Finset.univ (fun k i=>mass (F i) k)]
  simp only [allmass,av_cmul]

omit [Nonempty α] in
/-- shear on chart large-first operates on first physical coordinate;
left action is simultaneous on any allowed external index. -/
lemma square_gap (u : Shears → Equiv.Perm α) :
    av (fun i=>var2 (F i)) ≤
        (6+4/threshold) * ((∑ b : Shears, meanSq (changeF F b (u b))) +
             ∑ b : Bool, meanSq (shifted F b)) := by
  have he : ∀ k:T n, (if k=0 then 0 else atoms F k) =
                        av fun i=>if k=0 then 0 else mass (F i) k := by
    intro k; split
    · next h=> simp only [av_zero]
    · rfl
  have hmain : ∑ k:T n, (if k=0 then 0 else atoms F k) =
       (order n:ℝ)^2*av (fun i=>var2 (F i)) := by
    simp only [he]
    rw [← av_sum Finset.univ (fun k i=>if k=0 then 0 else mass (F i) k)]
    simp only [vnonzero,av_cmul]
  have H:=deflect F u
  simp only [changed,hmain,packA,← mul_sum] at H
  have J := Finset.sum_le_sum (s:=(Finset.univ : Finset (T n))) fun k _ => wings F k
  rw [sum_comm (f:=fun (k:T n) b=> atoms (shifted F b) k),← mul_sum,sum_sub_distrib,hmain] at J
  simp only [packA,← mul_sum] at J
  set Tt := ∑ b:Bool, meanSq (shifted F b)
  set Ts := ∑ b:Shears, meanSq (changeF F b (u b))
  set Tl := ∑ k:T n, if core k then atoms F k else 0
  set L := av (fun i=>var2 (F i))
  let A := (order n:ℝ)^2
  have hA : 0 < A := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hp := pos_threshold
  have e1 : 4*Tl≤3*(A*L)+6*(A*Ts) := H
  have e2 : A*L - Tl ≤ A*Tt /threshold :=
     (le_div_iff₀ hp).2 (by rw [mul_comm]; exact J)
  have e3 : L ≤6*Ts+4/threshold*Tt := by
    apply le_of_mul_le_mul_left _ hA
    simp only [div_eq_mul_inv] at e2 ⊢ <;> linarith
  have et : 0 ≤ Tt := Finset.sum_nonneg fun b _=> meanSqNN _
  have es : 0 ≤ Ts := Finset.sum_nonneg fun b _=> meanSqNN _
  have er : 0 ≤4/threshold := by positivity
  nlinarith

end
end ExactDerandomization.Analysis.Square

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

variable {α β γ : Type}
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

lemma var2_decomp (f : α → ℝ) (z : ℝ) :
    av (fun i=> (f i-z)^2) = var2 f+(av f-z)^2 := by
  rw [var2_sum]
  simp only [sub_sq,av_add,av_sub,av_mulc,av_const,av_cmul]
  ring

lemma var2_prod (f : α × β → ℝ) :
    var2 f= av (fun i=>var2 (fun j=> f (i,j))) + var2 (fun i=> av (fun j=>f (i,j))) := by
  simp only [var2_sum,av_prod,av_sub]
  ring

omit [Nonempty α] in
lemma var2_project (f : α → β → ℝ) :
    var2 (fun i=> av (f i)) ≤ av (fun j=>var2 (fun i=>f i j)) := by
  let z j:= av (fun i=>f i j)
  have h (i : α) : (av (f i)-av z)^2≤ av (fun j=> (f i j-z j)^2) := by
    rw [← av_sub]; exact av_sq_le _
  have hz : av z = av (fun i=> av (f i)) := by dsimp only [z]; rw [← av_swap f]
  have he := av_mono (f:=fun i=> (av (f i)-av z)^2) (g:=fun i=> av (fun j=> (f i j-z j)^2)) h
  rw [hz,av_swap (fun i j=>(f i j-z j)^2)] at he
  exact he

omit [Nonempty α] in
/-- Product permutations and projection onto first factor. -/
lemma energy_project (f : α × β → ℝ) (p : Equiv.Perm α) (q : Equiv.Perm β) :
    energy 2 (fun i=> av (fun j=> f (i,j))) p ≤ energy 2 f (p.prodCongr q) := by
  unfold energy
  rw [av_prod]
  apply av_mono
  intro i
  change (av _-av _)^2 ≤ av (fun j : β=> (f (p i,q j)-f (i,j))^2)
  rw [← av_perm q (fun j=> f (p i,j)),← av_sub]
  exact av_sq_le _

variable [Zero α] [DecidableEq α]
variable [hp : Nonempty (Punc α)]

omit [Nonempty α] hp in
lemma punc_sum (f : α → ℝ) :
    ∑ i:Punc α, f i.val = ∑ a:α, if a=0 then 0 else f a := by
  simp_rw [show ∀ a, (if a=0 then 0 else f a) = if a≠0 then f a else 0 by intro a; grind]
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p:=fun a : α=>a≠0) (by simp) f]

omit hp in
lemma card_punc :
    Fintype.card (Punc α)+1 = Fintype.card α := by
  have ht := Fintype.card_pos (α:=α)
  simp [Punc]; omega

lemma av_insert (f : α → ℝ) (h : ∀ i, 0≤f i) :
    av (fun i:Punc α=> f i.val) ≤ 2*av f := by
  set N := (Fintype.card α:ℝ)
  set M := (Fintype.card (Punc α):ℝ)
  have hM : 1≤ M := by dsimp only [M]; exact_mod_cast (show 1 ≤ Fintype.card (Punc α) from Fintype.card_pos)
  have h1 : N=M+1 := by
    dsimp only [N,M]; exact_mod_cast (card_punc (α:=α)).symm
  have e : M*av (fun i:Punc α=> f i.val) ≤ N*av f := by
    dsimp only [N,M]; rw [av_card,av_card,punc_sum]
    apply sum_le_sum; intro i _
    split; apply h; exact le_rfl
  have he := av_nonneg f h
  nlinarith

lemma var_insert (f : α → ℝ) :
    var2 (fun i:Punc α=> f i.val) ≤2*var2 f :=
  le_trans (var2_best _ (av f))
       (av_insert (fun i=>(f i-av f)^2) (fun _=>sq_nonneg _))

lemma rows_ctrl (f : α → α → ℝ) :
    av (fun i:Punc α=>av fun j=> (f i j-ctr f)^2) ≤ 5*rows f+4*rows (switch f) := by
  let g (i:Punc α) := av fun j:Punc α=> f i j
  have hv : ctr f=av g := rfl
  have hi (i:Punc α) : av (fun j=> (f i j-ctr f)^2) ≤
        5*var2 (f i) + 2*(g i-ctr f)^2 := by
    rw [var2_decomp]
    let u : Punc α → ℝ := fun j=> av (f i)-f i j
    have hs := av_sq_le u
    have he : av (fun j:Punc α => u j^2) ≤ 2*var2 (f i) := by
      convert av_insert (fun j=> (f i j-av (f i))^2) (fun _=>sq_nonneg _) using 1
      all_goals try with_reducible_and_instances rfl
      congr 1
      ext j; dsimp [u] <;> ring
      rfl
    have hu : av u=av (f i)-g i := by simp [u,g,av_sub,av_const]
    rw [hu] at hs
    nlinarith [sq_nonneg (av (f i)+ctr f-2*g i)]
  have he := av_mono (f:=fun i:Punc α=>av fun j=> (f i j-ctr f)^2)
          (g:=fun i:Punc α=> 5*var2 (f i) + 2*(g i-ctr f)^2) hi
  rw [av_add,av_cmul,av_cmul,hv] at he
  have hs : var2 g ≤ 2*rows (switch f) := by
    refine le_trans (var2_project (fun (i : Punc α) (j:Punc α)=> f i j)) ?_
    unfold rows; rw [← av_cmul]
    exact av_mono fun j=>var_insert (switch f j.val)
  rw [hv]
  change _ ≤ 5 * rows f + 2 * var2 g at he
  linarith

omit [Fintype α] [Nonempty α] [DecidableEq α] in
lemma nonempty_punc : Nonempty (Punc (α×α)) := by
  obtain ⟨i,hi⟩ := hp
  exact ⟨⟨(i,i),by intro h; exact hi (congrArg Prod.fst h)⟩⟩

/-- Return normalization factors explicitly. -/
lemma punctured [Nonempty (Punc (α×α))] (f : α → α → ℝ) :
    (Fintype.card (Punc (α×α)):ℝ)*var2 (fun i : Punc (α×α)=> f i.val.1 i.val.2) ≤
      (Fintype.card (Punc α):ℝ)*Fintype.card α*(9 * (rows f + rows (switch f))) := by
  set M := (Fintype.card (Punc α):ℝ)
  set N := (Fintype.card α:ℝ)
  let z := ctr f
  have hz : ctr (switch f) = z := av_swap _
  let u x y := (f x y-z)^2
  let L := ∑ i : Punc α, ∑ j:α, u i.val j
  let R := ∑ j : Punc α, ∑ i:α, u i j.val
  have he : (Fintype.card (Punc (α×α)):ℝ)*var2 (fun i : Punc (α×α)=> f i.val.1 i.val.2) ≤ L+R := by
    refine le_trans (mul_le_mul_of_nonneg_left (var2_best _ z) (Nat.cast_nonneg _)) ?_
    rw [av_card]; dsimp only [L,R]
    change ∑ i : Punc (α × α), (fun j:α × α=>u j.1 j.2) i.val ≤ _
    rw [punc_sum (fun j : α×α=>u j.1 j.2),Fintype.sum_prod_type, punc_sum (fun i : α=>∑ j:α,u i j),
       punc_sum (fun j:α=>∑ i:α,u i j)]
    have eu (v:α → ℝ) (i : α) : (if i=0 then 0 else ∑ j,v j) =
          ∑ j, if i=0 then 0 else v j := by split <;> simp_all
    simp_rw [eu]
    nth_rw 3 [sum_comm]
    rw [←sum_add_distrib]
    apply sum_le_sum; intro i _
    rw [← sum_add_distrib]
    apply sum_le_sum; intro j _
    by_cases a:i=0 <;> by_cases b:j=0 <;> simp [a,b,u]
    positivity
  have et (p : α→α→ℝ) :
      ∑ i:Punc α,∑ j:α,(p i.val j-ctr p)^2 =
            M*N*av (fun i:Punc α=>av fun j:α=> (p i.val j-ctr p)^2) := by
    have hv (q : Punc α → α → ℝ) :
        ∑ i,∑ j,q i j=M*N*av (fun i=>av (q i)) := by
      simp_rw [← av_card, av_cmul]
      dsimp only [M,N] <;> ring
    exact hv _
  have hu : L ≤ M*N*(5*rows f+4*rows (switch f)) := by
    dsimp only [L,u,z]
    rw [et]; exact mul_le_mul_of_nonneg_left (rows_ctrl f) (by dsimp only [M,N] <;> positivity)
  have hv : R ≤ M*N*(5*rows (switch f)+4*rows f) := by
    dsimp only [R,u]; rw [← hz]
    change ∑ i:Punc α,∑ j:α, (switch f i.val j-ctr (switch f))^2 ≤ _
    rw [et]
    exact mul_le_mul_of_nonneg_left (rows_ctrl (switch f)) (by dsimp only [M,N] <;> positivity)
  linarith

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
open Square

namespace Affine

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma face_face (b) (x : V n) : face b (face b x)=x := by cases b <;> simp [face]

omit [NeZero n] in
lemma orient (aff b c) (x : T n) (y) :
    act aff (b,c) (face b (x,y))=face b (lead c aff y x,y) := by
  simp only [act,Equiv.trans_apply,face_face]; rfl

omit [NeZero n] in
lemma locked (b i) : Fperm (n:=n) (b,tran i) = Equiv.refl _ := by
  apply Equiv.ext; intro ⟨⟨j,k⟩,hx⟩; apply Subtype.ext
  cases b <;> simp [Fperm,act,face,leadPerm,lead]

section Torus

variable {α : Type} [Fintype α] [Nonempty α] (f : α × V n → ℝ)
    (p : Family Gen α)

omit [Nonempty α] in
lemma chart_cost (b : Bool) (hn : ∀ i : Bool,p (b,tran i)=Equiv.refl _) :
    chart f b ≤ gap0 * ∑ c:Cmd, stepE f p (b,c) := by
  let F y i x := f (i,face b (x,y))
  let H (c:Cmd) (y x : T n) (i:α) :=
      (F y (p (b,c) i) (lead c true y x)-F y i x)^2
  let Z c (y : T n) := av fun i:α=> av fun x:T n=> H c y x i
  have he (y : T n) :
      av (fun i=>var2 (F y i)) ≤ gap0*∑ c:Cmd,Z c y := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    have ho := square_gap (F y) (fun s=> p (b,sh s))
    have hj : (∑ s:Shears, meanSq (changeF (F y) s (p (b, sh s)))) =
           ∑ s:Shears,Z (sh s) y := rfl
    have hk : (∑ s:Bool, meanSq (shifted (F y) s))=∑ s:Bool,Z (tran s) y := by
      apply sum_congr rfl; intro i _
      simp only [Z,H,hn,tran,lead,ite_true, if_true]
      rfl
    rw [hj,hk] at ho
    refine ho.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [gapFuel_pos]))
    refine le_add_of_nonneg_right (sum_nonneg ?_)
    intro i _
    exact av_nonneg _ fun i=> av_nonneg _ (fun _=> sq_nonneg _)
  have ht (c:Cmd) : stepE f p (b,c) = av (Z c) := by
    unfold stepE energy; rw [av_prod]
    unfold Z
    rw [av_swap (f:=fun y i=>av fun x=>H c y x i)]
    congr 1
    funext i
    let L (r : V n) := (f (((p (b,c)).prodCongr (act true (b,c))) (i,r)) - f (i,r))^2
    change av L= _
    rw [← av_perm (face b) L,av_prod,av_swap (fun (x y:T n)=>L (face b (x,y)))]
    congr 1
    funext y
    congr 1
    funext x
    unfold L; simp only [Equiv.prodCongr_apply,Prod.map_apply,orient]; rfl
  unfold chart
  rw [av_swap (fun i (y:T n) =>var2 (F y i))]
  simp_rw [ht,← av_sum]
  rw [← av_cmul]
  exact av_mono he

omit [Nonempty α] in
lemma torus (hp : ∀ b i : Bool,p (b,tran i)=Equiv.refl _) :
    av (fun i : α=>var2 (fun j:V n=>f (i,j))) ≤
       gap0* ∑ j:Gen, stepE f p j := by
  have hk (i:α) : var2 (fun j:V n=>f (i,j)) ≤
          av (fun y:T n=>var2 (fun x=> f (i,face true (x,y)))) +
          av (fun y:T n=>var2 (fun x=> f (i,face false (x,y)))) := by
    rw [var2_prod]
    apply add_le_add
    · simp only [face,ite_true, if_true,Equiv.prodComm_apply]; exact le_rfl
    · simpa only [face,Bool.false_eq_true,ite_false, if_false,Equiv.refl_apply] using
         var2_project (fun (x y:T n)=>f (i,(x,y)))
  have he := av_mono (g:=fun i=>
          av (fun y:T n=>var2 (fun x=> f (i,face true (x,y)))) +
          av (fun y:T n=>var2 (fun x=> f (i,face false (x,y)))))
           (f:=fun i:α=>var2 (fun j:V n=>f (i,j))) hk
  rw [av_add] at he
  rw [Fintype.sum_prod_type,Fintype.sum_bool,mul_add]
  refine le_trans he (add_le_add ?_ ?_)
  · exact chart_cost f p _ (hp true)
  · exact chart_cost f p _ (hp false)

end Torus
end Affine
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis.Affine
noncomputable section
open Square Finset

variable {n : ℕ} [Fact n.Prime]

instance frame_NE : Nonempty (Frame n) := nonempty_punc

lemma slice_frame {y : T n} (hy : y≠0)
    (f : T n → ℝ) :
    var2 f ≤ gap0*∑ c : Cmd, energy 2 f (lead c false y) := by
  let j : Bool := decide (y.1≠0)
  let v := if j then y.1 else y.2
  have hv : v≠0 := by
    simp only [v]; split
    · next h=> simpa only [j,decide_eq_true_eq] using h
    · next h=>
      have eh : y.1=0 := by simpa [j] using h
      exact fun e=>hy (Prod.ext eh e)
  let p := zoom v hv
  have he (c:Shears) (x : T n) :
      p (shear c.1 (-(amount c.2:ZMod n)) x) = lead (sh c) false y (p x) := by
    rcases c with ⟨a,b⟩; cases a <;> simp [p,zoom,shear,lead,shPerm] <;> ring
  have ht (i) (x : T n) :
      p (x+axial i) = lead (ov i j) false y (p x) := by
    cases i <;> simp [p,zoom,lead,crossTerm,axial,v,mul_add] <;> split <;> simp_all
  let F := fun (_ : Unit) x=> f (p x)
  let u := fun (_ : Shears) => Equiv.refl Unit
  have H := square_gap F u
  have hz : av (fun i=>var2 (F i))=var2 f := by
    simp only [F,av_const,var2_sum,av_perm p f,
       av_perm p (fun i=> f i^2)]
  have ek (c) : meanSq (changeF F c (u c))=energy 2 f (lead (sh c) false y) := by
    simp only [meanSq,changeF,F,av_const,he]
    exact av_perm p (fun x=> (f (lead (sh c) false y x)-f x)^2)
  have ej (i) : meanSq (shifted F i)=energy 2 f (lead (ov i j) false y) := by
    simp only [meanSq, shifted,F,av_const,ht]
    exact av_perm p (fun x=> (f (lead (ov i j) false y x)-f x)^2)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [hz,ek,ej] at H
  have hh (c : Cmd) : 0 ≤ energy 2 f (lead c false y) :=
     av_nonneg _ (fun _=>sq_nonneg _)
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (show 0≤gap0 by linarith [gapFuel_pos]))
  have hd :
     ∑ i : Bool, energy 2 f (lead (ov i j) false y) ≤
       ∑ i : Bool × Bool, energy 2 f (lead (Sum.inr i) false y) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum; intro i _
    apply single_le_sum (fun j _=>hh (ov i j)) (mem_univ j)
  exact add_le_add (le_add_of_nonneg_right (sum_nonneg fun i _=> hh (tran i))) hd

variable (F : Frame n → ℝ) (f : V n → ℝ)

lemma fE_le (hf : ∀ i : Frame n,f i.val=F i) (b : Bool) (c) :
    weighingU n * av (fun i : Punc (T n)=> fSliceE f b c i.val) ≤
      weighingF n*energy 2 F (Fperm (b,c)) := by
  let g := fun i:V n => (f (act false (b,c) i)-f i)^2
  have he (i : Frame n) : (F (Fperm (b,c) i)-F i)^2 = g i.val := by
    rw [← hf,← hf]; rfl
  have hs (x : V n) :
      (∑ i:Frame n,g i.val)=∑ i:V n,g i := by
    rw [punc_sum]
    apply sum_congr rfl; intro i _; split
    · next h=> subst i; simp [g,nodrift]
    · rfl
  unfold energy weighingF
  rw [av_card]
  simp only [he]
  rw [hs 0,← Fintype.sum_equiv (face b) (fun i=>g (face b i)) g (fun _=>rfl),
     Fintype.sum_prod_type, sum_comm]
  have hc (y : T n) :
      (order n:ℝ)* fSliceE f b c y = ∑ x:T n,g (face b (x,y)) := by
    unfold fSliceE energy fSlice
    rw [av_card]; simp only [g,orient]
  unfold weighingU
  rw [mul_assoc,← av_cmul,av_card]
  simp only [hc]
  rw [punc_sum (fun y : T n=> ∑ x:T n,g (face b (x,y)))]
  exact sum_le_sum fun i _=> by split; apply sum_nonneg fun _ _=>sq_nonneg _; exact le_rfl

lemma slice_E (b : Bool) (hf : ∀ i : Frame n,f i.val=F i) :
    weighingU n * rows (fSlice f b) ≤
       gap0 * weighingF n * ∑ c:Cmd, energy 2 F (Fperm (b,c)) := by
  have he : rows (fSlice f b) ≤ gap0 * ∑ c:Cmd,av (fun i : Punc (T n)=> fSliceE f b c i.val) := by
    rw [← av_sum,← av_cmul]
    exact av_mono fun i=> slice_frame i.prop (fSlice f b i.val)
  have hs := sum_le_sum (s:=(univ : Finset Cmd)) fun c _ => fE_le F f hf b c
  rw [← mul_sum,← mul_sum] at hs
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ weighingU n by unfold weighingU; positivity)
  have hu := mul_le_mul_of_nonneg_left hs (show 0≤gap0 by linarith [gapFuel_pos])
  linarith

lemma frame_gap :
    var2 F ≤ (9*gap0)*energies Fperm F := by
  let f (i : V n) := if h : i≠0 then F ⟨i,h⟩ else 0
  have hf (i : Frame n) : f i.val=F i := by simp [f,i.prop]
  have ek := punctured (fun (i j : T n)=>f (i,j))
  have he := slice_E F f true hf
  have hg := slice_E F f false hf
  change weighingF n * var2 (fun i : Frame n=> f (i.val.1,i.val.2)) ≤
          weighingU n * (9*(rows _+rows _)) at ek
  have h0 : (fun i : Frame n=> f (i.val.1,i.val.2))=F := funext hf
  have h1 : fSlice f true = fun i j=> f (i,j) := by ext; rfl
  have h2 : fSlice f false = fun i j=> f (j,i) := by ext; rfl
  rw [h0] at ek
  change weighingF n*var2 F≤ weighingU n * (9*(rows (fun i j=>f (i,j))
                                    +rows (fun i j=>f (j,i)))) at ek
  rw [← h1,← h2] at ek
  unfold energies
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  apply le_of_mul_le_mul_left (a:=weighingF n)
  · linarith
  · exact Nat.cast_pos.mpr Fintype.card_pos

variable (l : ℕ) [NeZero l]

/-- Uniform spectral input needed by the conditional averaging. -/
theorem slice_gap : expands (gens (n:=n) l) (10*gap0) := by
   intro f
   rw [var2_prod]
   have h1 := torus f Fperm locked
   have hx : gap0 * ∑ j:Gen,stepE f Fperm j=gap0*energies (gens l) f := rfl
   rw [hx] at h1
   let g i := av fun j=> f (i,j)
   have h2:=frame_gap g
   have hu : energies Fperm g ≤ energies (gens l) f :=
      sum_le_sum fun j _ => energy_project f _ _
   have he := mul_le_mul_of_nonneg_left hu (show 0≤9*gap0 by linarith [gapFuel_pos])
   change _ + var2 g ≤ _
   linarith

theorem bits_gap : expands (α:=V l) (act true) gap0 := by
  intro f
  have h := torus (fun x : Unit × V l=> f x.2) (fun _=>Equiv.refl Unit) (fun _ _=>rfl)
  simp only [av_const] at h
  unfold stepE energy at h
  unfold energies energy
  simp only [Equiv.prodCongr_apply,Prod.map_snd,av_prod,av_const] at h ⊢
  exact h

end
end ExactDerandomization.Analysis.Affine

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

lemma pct_pos {n} (h : 0<n) (k) : 0<pct n k := by unfold pct; unfold side; positivity

lemma side_zero {n : ℕ} (h : 0<n) : side n 0=n := by simp [side]; omega
lemma side_antitone (n : ℕ) : Antitone (side n) := by
  intro a b e
  exact Nat.add_le_add_right (Nat.div_le_div_left
       (Nat.pow_le_pow_right (by omega) e) (pow_pos (by omega) _)) 1
lemma side_le {n} (h : 0<n) (k : ℕ) : side n k≤n :=
  le_trans (side_antitone n (Nat.zero_le k)) (le_of_eq (side_zero h))

lemma rate_ratio {n k} (hp : 0<n) :
    (2^k:ℝ)⁻¹ ≤ (side n k:ℝ)/n ∧
     (2^k≤n → (side n k:ℝ)/n ≤ 2 * (2^k:ℝ)⁻¹) := by
  have h0 : 0 < 2^k := pow_pos (show 0< (2:ℕ) by omega) _
  have e := Nat.mod_lt (n-1) h0
  have h : n-1 = (side n k-1)*2^k+(n-1)%(2^k) := by
    simp [side,Nat.div_add_mod']
  have ht : (side n k-1)*2^k+2^k=side n k*2^k := by
    rw [show (side n k -1)*2^k+2^k=(side n k-1+1)*2^k by ring]
    congr 1
  constructor
  · have hu : n≤ side n k*2^k := by omega
    have he : (n:ℝ) ≤ side n k* (2:ℝ)^k := by exact_mod_cast hu
    field_simp <;> linarith
  · intro hg
    have hu : side n k *2^k≤2*n := by omega
    have he : (side n k:ℝ)* (2:ℝ)^k≤2*n := by exact_mod_cast hu
    field_simp <;> linarith

lemma pct_bounds {n k} (h : 2^k≤n) : rate k ≤ pct n k ∧ pct n k ≤16*rate k := by
  have hn : 0<n := lt_of_lt_of_le (by positivity) h
  obtain ⟨h1,h2⟩ := rate_ratio (k:=k) hn
  refine ⟨pow_le_pow_left₀ (by positivity) h1 4,?_⟩
  have he := pow_le_pow_left₀ (by positivity) (h2 h) 4
  unfold pct rate
  calc _ ≤ _ := he
       _ = _ := by ring

variable {n : ℕ} [Fact n.Prime]

lemma wrest (k) (v : V (side n k)) :
    restr k (vwide k v : V n) ∧ vshort k (vwide k v : V n) = v := by
  have h (i : ZMod (side n k)) : (↑i.val:ZMod n).val=i.val := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt i) (side_le (NeZero.pos n) k))]
  simp only [restr, each,vwide,vshort,vmap,h,ZMod.val_lt,ZMod.natCast_zmod_val] <;> simp
lemma restw (k) (v : V n) (h : restr k v) : vwide k (vshort k v)=v := by
  unfold restr each at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [vwide,vshort,vmap,ZMod.val_natCast,Nat.mod_eq_of_lt,h1,h2,h3,h4,ZMod.natCast_zmod_val]

lemma hit_open (k) (y : ZMod n) (s : pc n k) : hit k y (openP k y s) := by
  simp only [openP,hit,vEval,sub_add_cancel]
  exact (wrest k s.2).1
lemma close_open (k) (y : ZMod n) (s : pc n k) : closeP k y (openP k y s)=s := by
  simp only [openP,closeP,vEval,sub_add_cancel,(wrest k s.2).2]
lemma open_close (k) (y : ZMod n) (s : Channel n) (h : hit k y s) :
    openP k y (closeP k y s)=s := by
  simp only [openP,closeP,restw k _ h]; simp only [vEval,add_sub_cancel_right]

lemma ratioP (n : ℕ) [Fact n.Prime] (k) :
    (Fintype.card (pc n k):ℝ)=(Fintype.card (Channel n):ℝ)*pct n k := by
  simp only [Channel,pc,pct,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  field_simp
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

lemma conditionP (k) (y : ZMod n) (f : Channel n → ℝ) :
    av (fun s=>if hit k y s then f s else 0) = pct n k * atP k y f := by
  classical
  have he : ∑ s : Channel n, (if hit k y s then f s else 0)=∑ s,f (openP k y s) := by
    rw [← sum_filter]
    symm
    let e : pc n k ≃ {s:Channel n//hit k y s} :=
      ⟨fun s=>⟨openP k y s,hit_open k y s⟩,fun s=>closeP k y s,
         close_open k y,fun s=>Subtype.ext (open_close k y _ s.prop)⟩
    rw [sum_subtype _ (p:=hit k y) (by simp) f]
    exact Fintype.sum_equiv e _ (fun s=> f s.val) (fun _=>rfl)
  rw [← av_card,← av_card] at he
  rw [ratioP] at he
  unfold atP
  apply mul_left_cancel₀ (show (Fintype.card (Channel n):ℝ)≠0 by positivity)
  rw [he,mul_assoc]

lemma contained (k j : ℕ) (e : j≤k) {y : ZMod n} {s} (h : hit k y s) : hit j y s := by
  have := side_antitone n e
  simp only [hit, restr, each] at *; omega

lemma marginal (k) (y : ZMod n) : av (ind k y)=pct n k := by
  unfold ind
  simpa only [ind,atP,av_const,mul_one] using conditionP k y (fun _=>1)

lemma pct_le (n : ℕ) [Fact n.Prime] (k) : pct n k ≤ 1 := by
  rw [← marginal k (0:ZMod n),← av_const (α:=Channel n) 1]
  apply av_mono; intro i; dsimp [ind]; split <;> norm_num

lemma marginal_box (k) : av (ri n k)=pct n k := by
  have h := marginal k (0:ZMod n)
  rw [av_prod] at h
  unfold ri
  simpa only [ri,ind,hit,vEval,zero_smul, add_zero,av_const] using h

lemma affine_eval (u t : ZMod n) (h) (s : Channel n) (y : ZMod n) :
    vEval (affineChannel u t h s) y=vEval s (t+y*u) := by
  simp [vEval,affineChannel,scale,add_smul,mul_smul,add_assoc]

lemma average_excl (f : V n→ℝ) (w : V n) (z : ZMod n) (e:z≠0) :
    (Fintype.card (Frame n):ℝ)*av (fun t:Frame n=> f (w+z • t.val)) + f w =
        (Fintype.card (V n):ℝ)*av f := by
  have hu := av_perm (scale z e) (fun t=> f (w+t.val))
  change av (fun t : Frame n=> f (w+z • t.val))=_ at hu
  rw [hu,av_card,av_card,punc_sum (fun t:V n=>f (w+t)),← Fintype.sum_equiv (Equiv.addLeft w)
                 _ f (fun i=>rfl)]
  have he (i:V n) : (if i=0 then 0 else f (w+i))=
                             f (w+i)-(if i=0 then f w else 0) := by split <;> simp_all
  simp [he,sum_sub_distrib]

lemma pairMean {k j} {x y : ZMod n} (he : y≠x) :
    atP k x (ind j y) ≤ 2*pct n j ∧ (k=j → atP k x (ind j y) ≤ pct n j) := by
  let f (v : V (side n k)) (s : Frame n) := ind j y (openP k x (s,v))
  let value v := av (f v)
  have hk : atP k x (ind j y)=av value := by rw [atP,av_prod,av_swap]
  let M : ℝ := Fintype.card (Frame n)
  let N : ℝ := Fintype.card (V n)
  have h0 : 1 ≤ M := by
    dsimp only [M]; exact_mod_cast (show 1≤ Fintype.card (Frame n) from Fintype.card_pos)
  have hmm : M+1=N := by
    dsimp only [M,N]; exact_mod_cast card_punc (α:=V n)
  have hv (v : V (side n k)) : M*value v + ri n j (vwide k v)=N*pct n j := by
    have e := average_excl (ri n j) (vwide k v) (y-x) (sub_ne_zero.2 he)
    rw [marginal_box] at e
    have eq : f v= _ := show f v = fun s:Frame n=>ri n j (vwide k v+(y-x) • s.val) by
      ext s
      have hl : vEval (openP k x (s,v)) y=vwide k v+(y-x) • s.val := by
        simp only [vEval,openP,sub_smul]; abel
      simp only [f,ind,hit,ri,hl]
    dsimp only [value]; rw [eq]; exact e
  constructor
  · rw [hk]
    refine le_trans (av_mono (f:=value) (g:=fun _ => 2*pct n j) (fun i=>?_)) (le_of_eq (av_const _))
    have e := hv i
    have hq := pct_pos (NeZero.pos n) j
    have hr : 0 ≤ ri n j (vwide k i) := by unfold ri; split <;> norm_num
    nlinarith
  intro e; subst k
  rw [hk]
  refine le_trans (av_mono (f:=value) (g:=fun _ => pct n j) (fun i=>?_)) (le_of_eq (av_const _))
  have he := hv i
  rw [ri,ite_eq_left (wrest j i).1] at he
  have ht := pct_le n j
  nlinarith

lemma pair_avg (k j) (x y : ZMod n) :
    av (fun i=> ind k x i * ind j y i) = pct n k * atP k x (ind j y) := by
  rw [← conditionP]
  apply congrArg av
  funext i
  unfold ind; split <;> simp_all

lemma ind_mul (k) (x : ZMod n) (i) : ind k x i*ind k x i=ind k x i := by unfold ind; split <;> norm_num

/-- Variance estimate for deterministic test set. -/
lemma count_var {α : Type} (s : Finset α) (g : α → ZMod n)
    (h : Set.InjOn g s) (k : ℕ) :
    let f i := ∑ j ∈ s, ind k (g j) i
    av f = s.card*pct n k ∧ var2 f ≤ s.card*pct n k := by
  let p:=pct n k
  let f (i) := ∑ j∈s, ind k (g j) i
  have he : av f=s.card*p := by simp only [f,av_sum,marginal,sum_const,nsmul_eq_mul,p]
  refine ⟨he,?_⟩
  rw [var2_sum]
  change av (fun i=> (f i)^2)-_≤_
  classical
  have hi (a) (ha : a∈s) (b) (hb : b∈s) :
      av (fun i=>ind k (g a) i*ind k (g b) i) ≤
           p*p+(if a=b then p else 0) := by
    by_cases hx:a=b
    · subst a; rw [ite_eq_left rfl]; simp only [ind_mul,marginal]; dsimp [p] <;> nlinarith
    · rw [ite_eq_right hx,add_zero,pair_avg]
      have eq := pairMean (k:=k) (j:=k) (x:=g a) (y:=g b) (fun w=>hx (h ha hb w.symm))
      exact mul_le_mul_of_nonneg_left (eq.2 rfl) (le_of_lt (pct_pos (NeZero.pos n) k))
  have hj : av (fun i=>(f i)^2) =
       ∑ a∈s,∑ b∈s, av (fun i=>ind k (g a) i*ind k (g b) i) := by
    have h (i) : f i^2 = ∑ a∈s,∑ b∈s,ind k (g a) i*ind k (g b) i := by
      simp_rw [←mul_sum,←sum_mul]; rw [sq]
    simp only [h,av_sum]
  have hu := sum_le_sum (s:=s) fun a ha => sum_le_sum (s:=s) (fun b hb=> hi a ha b hb)
  have hr (a) (ha : a∈s) :
      ∑ b∈s,(p*p+(if a=b then p else 0)) = s.card*(p*p)+p := by simp [sum_add_distrib,ha]
  rw [hj]
  rw [sum_congr rfl hr, sum_const,nsmul_eq_mul] at hu
  change _-(av f)^2 ≤ (s.card:ℝ)*p
  rw [he]; linarith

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

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

namespace Meter
variable {α β : Type}

variable (u : Meter α)

lemma I0 : u.I (fun _=>0)=0 := by simpa using u.scl 0 (fun _=>0)
lemma positive {f} (h : ∀ i,0≤f i) : 0≤u.I f :=
   le_trans (le_of_eq u.I0.symm) (u.mono h)
lemma Ineg (f) : u.I (fun i=> -f i) = -u.I f := by simpa using u.scl (-1) f
lemma Isub (f g): u.I (fun i=>f i-g i)=u.I f-u.I g := by
  simp only [sub_eq_add_neg,u.add,u.Ineg]
lemma m2nn (f) : 0≤ u.m2 f := u.positive fun _=>sq_nonneg _
lemma m4nn (f) : 0≤ u.m4 f := u.positive fun _=> by positivity
lemma Lnn (f) : 0≤u.L f := fourth_nn _
lemma L4 (f) : u.L f^4=u.m4 f := fourth_four (u.m4nn _)

lemma LP {f : α → ℝ} {c : ℝ} (hc : 0≤ c) : u.L f ≤ c ↔ u.m4 f ≤ c^4 := by
  constructor
  · intro h; rw [← L4]; exact pow_le_pow_left₀ (u.Lnn _) h _
  · intro h
    exact (fourth_mono h).trans_eq (four_fourth hc)

lemma abs4 (z : ℝ) : |z|^4=z^4 := by rcases le_total 0 z with h|h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h]; ring
lemma neg4 (z : ℝ) : (-z)^4=z^4 := by ring
lemma Labs (f) : u.L (fun i=>|f i|) = u.L f := by simp [L,m4,abs4]
lemma Lzero : u.L (fun _=>0)=0 := by simp [L,m4,u.I0,fourth]
lemma Lneg (f) : u.L (fun i=> -f i)=u.L f := by simp [L,m4,neg4]
lemma Lmul (f) (c : ℝ) : u.L (fun i=>c*f i)=|c| * u.L f := by
  unfold L m4
  simp only [mul_pow,u.scl,fourth_mul (show 0 ≤ c^4 by positivity)]
  have he := four_fourth (x:=|c|) (abs_nonneg _)
  rw [abs4] at he
  rw [he]

lemma cs (f g : α → ℝ) : (u.I fun i=> f i*g i)^2 ≤ u.m2 f*u.m2 g := by
  let x:=u.I fun i=> f i*g i
  have ht (p q:ℝ) : 0 ≤ p^2*u.m2 f-2*p*q*x+q^2*u.m2 g := by
    let F i:=p*f i-q*g i
    have he (i) : (F i)^2=p^2*f i^2-2*p*q*(f i*g i)+q^2*g i^2 := by unfold F; ring
    have hq:= u.m2nn F
    rw [m2] at hq
    simp only [he,u.add,u.Isub,u.scl] at hq
    exact hq
  have hh:=u.m2nn g
  rcases hh.eq_or_lt with hh|hh
  · by_contra h
    have he:x≠0:=by
      intro e; apply h; change x^2≤_;rw [e,← hh]; norm_num
    have hu:=ht 1 ((u.m2 f +1)/x)
    rw [←hh] at hu
    have hl : (u.m2 f+1)/x*x=u.m2 f+1:= by field_simp
    nlinarith [u.m2nn f]
  · have hu:= ht (u.m2 g) x
    change x^2≤_
    by_contra! hs
    nlinarith [mul_lt_mul_of_pos_right hs hh]

lemma m2m4 (f) : u.m2 (fun i=>f i^2)=u.m4 f := by
  unfold m2 m4
  simp only [← pow_mul]

lemma Holder2 (f g : α → ℝ) :
    u.I (fun i=> f i^2*g i^2) ≤ u.L f^2*u.L g^2 := by
  have he := u.cs (fun i=>f i^2) (fun i=>g i^2)
  rw [m2m4,m2m4,←L4,← L4] at he
  set x := u.I _
  have hd : 0≤ u.L f^2*u.L g^2 := by positivity
  nlinarith

lemma Holder3 (f g : α → ℝ) :
    u.I (fun i=> f i*g i^3) ≤ u.L f * u.L g^3 := by
  have he := u.cs (fun i=>f i*g i) (fun i=>g i^2)
  have hs := u.Holder2 f g
  rw [m2m4,←L4,m2] at he
  simp only [mul_pow] at he
  have hk (i : α) : f i*g i*g i^2=f i*g i^3 := by ring
  simp_rw [hk] at he
  have hz : 0≤u.L f *u.L g^3 := by have := u.Lnn f; have := u.Lnn g; positivity
  nlinarith [mul_le_mul_of_nonneg_right hs (show 0≤ u.L g^4 by positivity)]

lemma mink (f g : α → ℝ) : u.L (fun i=> f i+g i)≤ u.L f+u.L g := by
  let z:=fun i=> f i+g i
  have he:u.L z ^4=u.I (fun i=> f i*z i^3)+u.I (fun i=>g i*z i^3) := by
    rw [← Meter.add,u.L4]; unfold m4
    congr 1; ext i; unfold z; ring
  have hu:=u.Lnn z
  change u.L z≤_
  by_contra! hv
  have hh : 0< u.L z := by linarith [u.Lnn f,u.Lnn g]
  have hx := u.Holder3 f z; have hy := u.Holder3 g z
  nlinarith [mul_lt_mul_of_pos_right hv (pow_pos hh 3)]

end Meter
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine

/- formula over any ring -/
namespace Wrap
variable {R : Type} [CommRing R]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma act_formula (aff : Bool) (g : Gen) (x : V m) : act aff g x=pol aff g x := by
  have hl (x y : T m) (c) : lead c aff y x=lower aff c x y := by
    cases c with
    | inl b =>
      cases b with
      | inl b => rcases b with ⟨c,d⟩; cases c <;> rfl
      | inr b => cases aff <;> cases b <;> simp [lead,lower,axial,Prod.ext_iff]
    | inr b => rcases b with ⟨c,d⟩; cases c <;> cases d <;> simp [lead,lower,crossTerm,Prod.ext_iff]
  cases g with
  | mk b c=> cases b <;> simp [face,act,pol,leadPerm,hl]

omit [NeZero m] in
lemma reduce_add (x y) : reduceV m (x+y)=reduceV m x+reduceV m y := by
  simp [reduceV,vmap]

omit [NeZero m] in
lemma reducePol (g) (x) : reduceV m (pol true g x)=pol true g (reduceV m x) := by
  let p (v : ℤ × ℤ) := ((v.1: ZMod m),(v.2:ZMod m))
  have he (c) (x y : ℤ × ℤ) : p (lower true c x y) = lower true c (p x) (p y) := by
    cases c with
    | inl b => cases b with
      | inl b=> rcases b with ⟨i,j⟩; cases i <;> simp [lower,p]
      | inr b=> cases b <;> simp [lower,p]
    | inr b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> simp [lower,p]
  change (p _, p _) = pol true _ (p _,p _)
  cases g with
  | mk b c=> cases b <;> simp [pol,he]

lemma reraise (x : V m) : reduceV m (raiseV x)=x := by
  simp [reduceV,vmap,raiseV]

lemma modulo (z : Four ℤ) :
    raiseV (reduceV m z)=vmap (fun i=>i%(m:ℤ)) z := by
  simp only [reduceV,raiseV,vmap,ZMod.val_intCast]

omit [NeZero m] in
lemma affine_apply (g) (x y : V m) (b : ZMod m) :
    act true g (x-b • y)=act true g x-b • act false g y := by
  simp only [act_formula]
  have he c (x y z v : T m) :
      lower true c (x-b • z) (y-b • v) = lower true c x y - b • lower false c z v := by
    cases c with
    | inl a =>
      cases a with
      | inl a=> rcases a with ⟨i,j⟩; cases i <;> ext <;> simp [lower] <;> ring
      | inr a=> cases a <;> ext <;> simp [lower] <;> ring
    | inr a=> rcases a with ⟨i,j⟩; cases i <;> cases j <;> ext <;> simp [lower] <;> ring
  cases g with
  | mk b c=> cases b <;> simp [pol,he]

lemma rem_one (x : ℤ) (h : -(4*(m:ℤ)) ≤ x ∧ x < 4*(m:ℤ)) :
    x+(m:ℤ)*((↑(chooseOne m x).val:ℤ)-5)=x%(m:ℤ) := by
  have hm : 0<(m:ℤ) := by exact_mod_cast NeZero.pos m
  have h1 : -4 ≤ x/(m:ℤ) := (Int.le_ediv_iff_mul_le hm).2 (by linarith [h.1])
  have h2 := Int.ediv_lt_of_lt_mul hm h.2
  have he : (↑(chooseOne m x).val : ℤ)-5=-(x/(m:ℤ)) := by dsimp [chooseOne]; omega
  rw [he]
  have h := Int.emod_add_mul_ediv x (m:ℤ)
  linarith

lemma pol_bounded (x : V m) (g) :
    each (fun i : ℤ=> -(4*(m:ℤ)) ≤ i ∧ i < 4*(m:ℤ)) (pol true g (raiseV x)) := by
  let ith (p : T m) := ((p.1.val:ℤ),(p.2.val:ℤ))
  let f i := -(4*(m:ℤ)) ≤ i ∧ i < 4*(m:ℤ)
  have h1 (p : ZMod m) : 0 ≤ (p.val:ℤ) ∧ (p.val:ℤ) < m := by
    constructor; positivity; exact_mod_cast ZMod.val_lt p
  have hp (p : ZMod m) : f p.val := by have h:=h1 p; dsimp [f]; omega
  have he (c) (p q : T m) :
      f (lower true c (ith p) (ith q)).1 ∧ f (lower true c (ith p) (ith q)).2 := by
    have h := h1 p.1; have h' := h1 p.2; have e:=h1 q.1; have e' := h1 q.2
    cases c with
    | inl b => cases b with
      | inl b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> dsimp [ith,f,lower,amount] <;> omega
      | inr b=> cases b <;> dsimp [ith,f,lower] <;> omega
    | inr b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> dsimp [ith,f,lower] <;> omega
  cases g with
  | mk b c =>
   cases b
   · exact ⟨(he c x.1 x.2).1,(he c x.1 x.2).2,hp _,hp _⟩
   · exact ⟨hp _,hp _,he c x.2 x.1⟩

variable {n : ℕ} [Fact n.Prime]

lemma affine_box (k : ℕ) (g) (s : pc n k) :
    act true g (vwide k s.2:V n)+reduceV n (addin (side n k) (guessP k g s))
       = vwide k (act true g s.2) := by
  let z := pol true g (raiseV s.2)
  let l := side n k
  have hv (x:V l) : vwide k x=reduceV n (raiseV x) := by
    simp only [reduceV,vwide,raiseV,vmap,Int.cast_natCast]
  have he : act true g s.2=reduceV l z := by rw [act_formula]; dsimp [z,l]; rw [reducePol,reraise]
  rw [hv,hv,act_formula,← reducePol, ← reduce_add,he, modulo]
  apply congrArg (reduceV n)
  obtain ⟨e,h,i,t⟩ := pol_bounded s.2 g
  exact Prod.ext (Prod.ext (rem_one _ e) (rem_one _ h)) (Prod.ext (rem_one _ i) (rem_one _ t))

lemma variant_pin (k) (g) (y : ZMod n) (s : pc n k) :
    Variant k g (guessP k g s) (openP k y s)=openP k y (gens (side n k) g s) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change act true g (vwide k s.2-y • s.1.val) + _ = vwide k _ - y • act false g s.1.val
    rw [affine_apply]
    change _ = vwide k (act true g s.2)-_
    rw [← affine_box k g s]; abel

end Wrap
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 1024

namespace ExactDerandomization.Analysis
noncomputable section
open Finset Square _root_.OAI.ExactDerandomization.Analysis.Affine

namespace Env

variable {n w d : ℕ} [Fact n.Prime]
theorem hits (k j) (x y : ZMod n) (s : Slice n k j w) :
    mask k j x y (outward k j x y s) := ⟨hit_open ..,hit_open ..⟩

theorem two_cond (k j : ℕ) (x y : ZMod n) (f : Env n w → ℝ) :
    av (fun s=> if mask k j x y s then f s else 0) =
        pct n k * pct n j * cond k j x y f := by
  let h (v w : Channel n) := av fun t : Channel n × Salt _ => f (v,w,t)
  have he (v : Channel n) :
      av (fun a : Channel n × Channel n × Salt w =>
        if mask k j x y (v,a) then f (v,a) else 0)
       = if hit k x v then pct n j*atP j y (h v) else 0 := by
    cases em : decide (hit k x v)
    · have h : ¬hit k x v := decide_eq_false_iff_not.mp em
      simp [mask,h,av_zero]
    have hx : hit k x v := of_decide_eq_true em
    simp only [mask, hx,true_and,ite_true, if_true]
    rw [av_prod,← conditionP j y (h v)]
    congr 1
    ext i
    by_cases e : hit j y i
    · simp [e,h]
    · simp [e,av_zero]
  rw [av_prod]
  change av (fun a=> av (fun b=> if mask k j x y (a,b) then f (a,b) else 0)) = _
  simp_rw [he]
  rw [conditionP]
  unfold atP cond
  rw [av_cmul, mul_assoc,av_prod]
  unfold outward h
  simp only [av_prod]

end Env
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

lemma expands_product {α β γ δ : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Fintype δ]
    {f : Family γ α} {g : Family δ β} {C : ℝ}
    (hf : expands f C) (hg : expands g C) (hC : 0≤C) :
    expands (unionG f g) C := by
  intro w
  rw [var2_prod,energies,Fintype.sum_sum_type,mul_add,add_comm]
  apply add_le_add
  · refine le_trans (hf _) (mul_le_mul_of_nonneg_left ?_ hC)
    unfold energies
    exact sum_le_sum fun i _=> energy_project w (f i) (Equiv.refl β)
  · let v (i : α) (j) := w (i,j)
    have he := av_mono (f:=fun i=>var2 (v i)) (g:=fun i=>C*energies g (v i)) (fun i=>hg _)
    simp only [energies,av_cmul,av_sum] at he
    refine he.trans (le_of_eq ?_)
    congr 1
    apply sum_congr rfl
    intro i _
    unfold energy
    rw [av_prod]
    rfl

lemma nonneg_en {α γ : Type} [Fintype α] [Fintype γ] (g : Family γ α) (f) :
    0 ≤ energies g f :=
  sum_nonneg fun _ _=>av_nonneg _ fun _=>sq_nonneg _

namespace Env
variable {n w d : ℕ} [Fact n.Prime]

lemma full_gap (k j : ℕ) :
    expands (mixP k j : Family Choice (Slice n k j d)) (10*gap0) := by
  have hh : 0≤gap0 := by linarith [gapFuel_pos]
  refine expands_product (slice_gap _) (expands_product (slice_gap _)
       (expands_product (slice_gap _) ?_ (by positivity)) (by positivity)) (by positivity)
  intro f
  have H := bits_gap (2^d) f
  have hg : 0≤energies (act true) f := nonneg_en _ _
  exact le_trans H (mul_le_mul_of_nonneg_right (by linarith) hg)

theorem winner_roll (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (s : Slice n k j d)
    (a : Atom) :
    let o := exportP k j x y e z
    rol k j e a (winner k j x y a (o s)) (o s) = o (fullact k j a s) := by
  rcases a with ⟨b, i|i|i|i⟩ <;> cases b <;>
    rcases s with ⟨s1,s2,s3,s4⟩ <;>
    simp [rol,rollG,winner,exportP,outward,unionG,subSalt,mixP,fullact,
        Wrap.variant_pin,close_open,rolling]

omit [Fact (Nat.Prime n)] in
lemma atom_mix (k j : ℕ) (f : Slice n k j d → ℝ) (s) :
    lazyK (mixP k j) f s= weight*∑ a:Atom,f (fullact k j a s) := by
   have he (f:Atom→ℝ) : weight*∑ a,f a=av f := by unfold weight av avs; simp [div_eq_mul_inv] <;> ring
   rw [he,av_prod,av_swap]
   unfold lazyK fullact
   congr 1
   funext i
   simp [av,avs]

lemma pathFold (α : Type) [Fintype α] (l) (f : Paths α (l+1)→ℝ) :
    ∑ a,f a = ∑ a:α,∑ b:Paths α l,f (a,b) := Fintype.sum_prod_type _

lemma sampler_identity (k j : ℕ) (x y : ZMod n) (e : d ≤ w) (z : Salt (w-d)) (l : ℕ)
    (f : Env n w → ℝ) (s : Slice n k j d) :
    sampling k j x y e l f (exportP k j x y e z s) =
       walk (mixP k j) (panel k j x y e z f) l s := by
  induction l generalizing s with
  | zero =>
    simp [sampling,walk,go,live,exportP,panel]
  | succ l ih =>
    let o := exportP k j x y e z
    unfold sampling
    rw [walk,atom_mix,mul_sum,pathFold]
    apply sum_congr rfl; intro a _
    simp_rw [pathFold Roller]
    rw [sum_comm]
    let b := winner k j x y a (o s)
    have he (p : Paths Atom l) (v : Paths Roller l) :
       (if live k j x y e (l:=l+1) (a,p) (b,v) (o s) then
          weight^(l+1) * f (go k j e (l:=l+1) (a,p) (b,v) (o s)) else 0) =
       weight * (if live k j x y e p v (o (fullact k j a s)) then
          weight^l*f (go k j e p v (o (fullact k j a s))) else 0) := by
      have hg : rol k j e a b (o s)=o (fullact k j a s) := winner_roll ..
      rw [live,ite_eq_left rfl,go,Equiv.trans_apply,hg]
      split; rw [pow_succ',mul_assoc]; rw [mul_zero]
    rw [Finset.sum_eq_single b]
    · rw [← ih]
      simp only [sampling, mul_sum]
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun v _=> he p v))
    · intro v _ h
      have hv : v ≠ winner k j x y a (exportP k j x y e z s) := h
      simp [live,hv]
    · simp

/-- Kernel contraction for this sampling definition. Handles high salt
bits z held fixed; target here is the mean in that panel. -/
lemma sampler_est (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (l : ℕ)
    (f : Env n w → ℝ) :
    let o := exportP k j x y e z
    let g := panel k j x y e z f
    mass4 (fun s=>sampling k j x y e l f (o s) - av g) ≤
        (1-loss Choice (10*gap0))^l * (16*mass4 g) := by
  simp only [sampler_identity]
  exact walk_mix (by linarith [gapFuel_pos]) (full_gap k j) _ _

end Env
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
variable {α : Type}

lemma difference_L (u : Meter α) (f g : α → ℝ) :
    |u.L f-u.L g| ≤ u.L (fun i=>f i-g i) := by
  have H (f g : α→ℝ) : u.L f≤u.L g + u.L (fun i=>f i-g i) := by
    have ht:=u.mink g (fun i=>f i-g i)
    simp_all
  have ht:u.L (fun i=>g i-f i)=u.L (fun i=>f i-g i) := by
    convert u.Lneg (fun i=>f i-g i) using 2 <;> first | (with_reducible_and_instances rfl) | (ext i; simp)
  obtain h:= H f g
  obtain h':=H g f
  rw [abs_le]
  constructor <;> linarith

lemma integralRoot (u : Meter α) (f : α → ℝ) (h : ∀ i,0≤f i) :
    fourth (u.I f)=u.L (fun i=>fourth (f i)) := by
  simp [Meter.L,Meter.m4,fourth_four (h _)]

lemma mixtures (u : Meter α) (f g : α→ℝ) (h:∀ i,0≤f i) (e:∀ i,0≤g i) :
    (fourth (u.I f)-fourth (u.I g))^4 ≤
                    u.I (fun i=>(fourth (f i)-fourth (g i))^4) := by
   rw [integralRoot u f h,integralRoot u g e]
   let f' := fun i=>fourth (f i)
   let g' := fun i=>fourth (g i)
   have he := difference_L u f' g'
   have ht := pow_le_pow_left₀ (abs_nonneg _) he 4
   rw [Meter.abs4,u.L4] at ht
   exact ht

lemma four_distance {x y C : ℝ} (h:0≤x) (e:0≤y) (hx:x≤C) (hy:y≤C) :
    |x^4-y^4|≤4*C^3* |x-y| := by
  rw [show x^4-y^4=(x-y)*(x^3+x^2*y+x*y^2+y^3) by ring,abs_mul,
     abs_of_nonneg (show 0≤x^3+x^2*y+x*y^2+y^3 by positivity)]
  have hh : x^3+x^2*y+x*y^2+y^3≤4*C^3 := by
    calc _ ≤ C^3+C^2*C+C*C^2+C^3 := by gcongr; linarith
         _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (x-y))]
lemma ordinary {s t u : ℝ} (h : 0 ≤ s) (e : 0≤t) (hs:fourth s ≤ u) (ht:fourth t ≤ u) :
    |s-t| ≤ 4*u^3 * |fourth s-fourth t| := by
  convert four_distance (fourth_nn s) (fourth_nn t) hs ht using 2 <;> first | (with_reducible_and_instances rfl) | (rw [fourth_four h,fourth_four e])
lemma fidelity {s t u C : ℝ} (h : 0 ≤ s) (e : 0≤t) (g:0≤u) (he:s≤C*u) (hc:1≤C) :
    rel (s-t) u ≤32*C * |fourth s-fourth t| := by
  let v:=fourth s
  let w:=fourth t
  let x:=max 1 v
  have hx: 1≤x:=le_max_left ..
  have hv:=fourth_nn s; change 0≤v at hv
  have hw: v≤x:=le_max_right ..
  rcases le_total 1 |v-w| with h1|h1
  · exact le_trans (min_le_left ..) (show 1≤32*C * |v-w| by nlinarith)
  · have hj : w ≤ 2*x:= by rw [abs_le] at h1; linarith [h1.1]
    have hl : x^3≤C*(1+u) := by
      rcases le_total v 1 with h2|h2
      · rw [show x=1 from max_eq_left h2]
        nlinarith
      · rw [show x=v from max_eq_right h2]
        have ht : v^3 ≤ v^4:= by exact pow_le_pow_right₀ h2 (by omega)
        have hk:v^4=s:=fourth_four h
        nlinarith
    have hp : 0<1+u:=by linarith
    have he := ordinary h e (show v≤2*x by linarith) hj
    refine le_trans (min_le_right ..) ((div_le_iff₀ hp).mpr ?_)
    change |s - t|≤32*C * |v-w| * (1+u)
    nlinarith [mul_le_mul_of_nonneg_right hl (abs_nonneg (v-w))]

end
end ExactDerandomization.Analysis

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityHierarchy
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy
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

/-! The exact hierarchy. Nat IDs, ordered (strictly forward). -/
namespace ExactDerandomization
noncomputable section
open Finset Analysis
namespace Hie

lemma wt_mm (S : Domain) (C D : Mat) (x) :
    wt S (mm S C D) x = ∑ y∈S, C x y * wt S D y := by
  simp_rw [wt,mm,mul_sum]
  rw [sum_comm]

lemma mm_mv (S:Domain) (C D : Mat) (f : Vec) :
    mv S (mm S C D) f=mv S C (mv S D f) := by
  ext x; simp only [mv,mm,sum_mul,mul_sum,mul_assoc]; rw [sum_comm]

lemma sb0 (S S' f) : SB S S' f 0 zero := by
  constructor <;> simp [wt,zero]

lemma data_bounds {S S' f k C F} (h : SB S S' f 1 C) (e : SB S S' f k F)
    (hf:0<f) : SB S S' f (k+1) (combine S C F) := by
  have h0 (x y) : 0≤ mm S F C x y :=
    sum_nonneg (fun z _=> mul_nonneg (e.nn x z) (h.nn z y))
  constructor
  · intro x y; exact add_nonneg (h.nn x y) (h0 x y)
  · intro x y
    have hee : mm S F C x y ≤ wt S F x *f := by
       unfold wt mm; rw [sum_mul]
       exact sum_le_sum fun z _=>mul_le_mul_of_nonneg_left
                     (by simpa using h.key z y) (e.nn x z)
    have ht := e.row x
    change C x y+mm S F C x y≤_
    nlinarith [h.key x y]
  · intro x
    have hz : wt S (mm S F C) x ≤ wt S F x := by
      rw [wt_mm]; unfold wt
      apply sum_le_sum
      intro y _
      exact (mul_le_mul_of_nonneg_left (h.row y) (e.nn x y)).trans_eq (by simp)
    simp only [wt,combine,Pi.add_apply, sum_add_distrib]
    change wt S C x+wt S (mm S F C) x ≤ _
    linarith [h.row x,e.row x]
  · intro x y he
    by_cases hx: 0<C x y
    · exact h.loc x y hx
    change 0<C x y+_ at he
    have hp : 0 < mm S F C x y := by linarith
    obtain ⟨z,hz,ht⟩ : ∃ z∈S, 0<F x z*C z y := by
      by_contra! hn
      exact (not_lt_of_ge (show mm S F C x y≤0 from sum_nonpos hn)) hp
    have hs := (mul_pos_iff.mp ht).resolve_right (by have:=h.nn z y; grind)
    obtain ⟨h1,h2,h3⟩ := h.loc z y hs.2
    obtain ⟨h4,h5,h6⟩ := e.loc x z hs.1
    exact ⟨h4,h2,h6.trans h3⟩

lemma Qnn (t) : 0≤Q t :=
    (le_max_left _ _).trans (shoulder_spec A A t (by norm_num [A])).1
lemma Qhi (t) : Q t ≤ max 0 (t-A) :=
    (shoulder_spec A A t (by norm_num [A])).2
lemma Qlo (t) : t-2*A≤Q t :=
    le_trans (b:=max 0 (t-A-A)) (by grind)
       (shoulder_spec A A t (by norm_num [A])).1
lemma Qic : Ic 5 Q := shoulder_ic A A (by norm_num [A])

lemma Fbounds {f G g} (hp : 0<f) (h : ∀ x, in01 (g x)) (x y) :
    0≤ correct f G g x y ∧
       correct f G g x y ≤ max 0 (G x y-A*f) := by
  unfold correct
  have hn := Qnn (G x y/f)
  have hk := h y
  refine ⟨mul_nonneg (mul_nonneg (le_of_lt hp) hn) hk.1,?_⟩
  have hu := mul_le_mul_of_nonneg_left hk.2
                        (show 0≤f*Q (G x y/f) by positivity)
  rw [mul_one] at hu
  have e := Qhi (G x y/f)
  have hs := mul_le_mul_of_nonneg_left e (le_of_lt hp)
  have hz : f*(G x y/f-A)=G x y-A*f := by field_simp
  rcases le_total 0 (G x y/f-A) with he|he
  · rw [max_eq_right he,hz] at hs
    exact (hu.trans hs).trans (le_max_right _ _)
  · rw [max_eq_left he,mul_zero] at hs
    exact (hu.trans hs).trans (le_max_left _ _)

lemma Fle {f G g} (hp : 0<f) (h : ∀ x,in01 (g x)) {x y} (e : 0≤G x y) :
    correct f G g x y ≤ G x y := by
  refine le_trans (Fbounds hp h x y).2 (max_le e ?_)
  have : 0 ≤ A*f := mul_nonneg (by norm_num [A]) (le_of_lt hp)
  linarith

lemma Fsb {f G g S S' k} (hp : 0<f) (h : ∀ x,in01 (g x)) (e : SB S S' f k G) :
    SB S S' f k (correct f G g) := by
  have he (x y) := Fle hp h (e.nn x y)
  exact ⟨fun x y=> (Fbounds hp h x y).1,fun x y=> le_trans (he x y) (e.key x y),
    fun x=> le_trans (sum_le_sum (fun i _=>he x i)) (e.row x),
    fun x y hh=>e.loc x y (lt_of_lt_of_le hh (he x y))⟩

lemma Fgrow {S S' f k C} {F F' g g'} (h : SB S S' f k C) (hp : 0<f)
    (e : ∀ x,0 ≤ g x) (hg : g ≤ g') (ht : F≤F') :
    correct f (combine S C F) g ≤ correct f (combine S C F') g' := by
  intro x y
  have hu : combine S C F x y≤ combine S C F' x y := by
    exact add_le_add_right (
    sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (ht x i) (h.nn i y)) _
  have he := (Qic _ _ (div_le_div_of_nonneg_right hu (le_of_lt hp))).1
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (le_of_lt hp))
          (hg y) (e y) (mul_nonneg (le_of_lt hp) (Qnn _))

lemma csr {f C g S S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C) (t : ℕ) :
    SB S S' f t (adjust S f g C t) := by
  induction t with
  | zero=> simpa [adjust] using sb0 S S' f
  | succ t ih=>
    simpa [adjust] using Fsb hp h (data_bounds hc ih hp)

lemma mono_steps {f C g S S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C) :
    Monotone (adjust S f g C) := by
  apply monotone_nat_of_le_succ; intro t
  induction t with
  | zero=> exact (csr hp h hc 1).nn
  | succ t ih=> exact Fgrow hc hp (fun i=>(h i).1) le_rfl ih

lemma substochastic {f S C g S'} (hp : 0<f) (h : ∀ x,in01 (g x)) (hc : SB S S' f 1 C)
    (t : ℕ) :
    let F := adjust S f g C t
    SB S S' ((t+1:ℕ)*f) 1 (residual S C F) ∧
    (∀ x y, 0<F x y → A*f ≤ residual S C F x y) := by
  let F:=adjust S f g C t
  have he := csr hp h hc t; change SB S S' f t F at he
  have hv := data_bounds hc he hp
  let H:=combine S C F
  have hsub (x y) : F x y ≤ max 0 (H x y-A*f) := by
    have he := mono_steps hp h hc (show t≤t+1 by omega)
    exact le_trans (he x y) (Fbounds hp h x y).2
  let T:=residual S C F
  have hk (x y) : T x y=H x y-F x y := rfl
  have hm (x y) (hg:0<F x y) : A*f ≤ T x y := by
    rw [hk]; have he := hsub x y
    grind
  refine ⟨?_,hm⟩
  have hu (x y) : T x y ≤ H x y := by rw [hk]; exact sub_le_self _ (he.nn _ _)
  constructor
  · intro x y
    rcases le_total (F x y) 0 with h0|h0
    · change 0≤T x y
      have eh : 0≤H x y:=hv.nn x y
      rw [hk]; linarith
    · rcases eq_or_lt_of_le h0 with h'|h'
      · change 0≤T x y
        rw [hk,← h',sub_zero]; exact hv.nn x y
      · exact le_trans (mul_nonneg (by norm_num [A]) (le_of_lt hp)) (hm x y h')
  · intro x y
    simpa using le_trans (hu x y) (hv.key x y)
  · intro x
    have h1 : wt S (mm S F C) x≤ wt S F x := by
      rw [wt_mm]
      exact sum_le_sum fun i _=>by simpa using
          mul_le_mul_of_nonneg_left (hc.row i) (he.nn x i)
    have e : wt S T x=wt S C x+wt S (mm S F C) x-wt S F x := by
      simp [T,residual,wt,combine,sum_sub_distrib,sum_add_distrib]
    change wt S T x≤_
    rw [e]; linarith [hc.row x]
  · intro x y hi; exact hv.loc x y (lt_of_lt_of_le hi (hu x y))

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma transfer_diff {S f g C} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (n x y : ℕ) : diff S f g C (n+1) x y ≤ 5 * mm S (diff S f g C n) C x y := by
  let v t := combine S C (adjust S f g C t) x y
  let h t := diff S f g C t x y
  have H : 0 ≤ mm S (diff S f g C n) C x y :=
     sum_nonneg fun i _=> mul_nonneg (sub_nonneg.2 (mono_steps hf hg hc n.le_succ x i)) (hc.nn i y)
  have hdiff : v (n+1)-v n = mm S (diff S f g C n) C x y := by
    simp only [v,diff,combine,Pi.add_apply,Pi.sub_apply,mm,sum_sub_distrib,sub_mul]
    ring
  have he : v n/f ≤ v (n+1)/f := div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨h1,h2⟩ := Qic _ _ he
  have hu : h (n+1)=f*(Q (v (n+1)/f)-Q (v n/f))*g y := by
    change f*_ *_-f*_ *_=_; ring
  change h (n+1) ≤ _
  have hv : f*(v (n+1)/f - v n/f)=mm S (diff S f g C n) C x y := by rw [← hdiff]; field_simp
  rw [hu]
  have hh := mul_le_mul_of_nonneg_left (hg y).2
       (show 0≤f*(Q (v (n+1)/f)-Q (v n/f)) by exact mul_nonneg (le_of_lt hf) (sub_nonneg.2 h1))
  have ht := mul_le_mul_of_nonneg_left h2 (le_of_lt hf)
  linarith

lemma sub_choose (S : Domain) (y k : ℕ) :
    ∑ x∈sub S y, ((sub S x).card.choose k : ℝ) = ((sub S y).card.choose (k+1) : ℝ) := by
  induction y with
  | zero => simp [sub]
  | succ y ih =>
    by_cases he:y∈ S
    · have e : sub S (y+1)=insert y (sub S y) := by ext x; simp [sub]; grind
      have hu : y∉sub S y := by simp [sub]
      rw [e,sum_insert hu,ih,card_insert_of_notMem hu]
      push_cast [Nat.choose]
      ring
    · rw [show sub S (y+1)=sub S y by ext x; simp [sub]; grind]
      exact ih

lemma factorial {S f g C} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (T x y : ℕ) : diff S f g C T x y ≤ f*((5/A)^T/T.factorial) := by
  let U t := adjust S f g C t
  let R := residual S C (U (T+1))
  let M := S.filter (fun y=>0<U (T+1) x y)
  obtain ⟨hsb,hmin⟩ := substochastic hf hg hc (T+1)
  have hcap : M.card*(A*f) ≤ (1:ℝ) := by
    calc
     (M.card:ℝ)*(A*f) = ∑ _y ∈ M, A*f := by simp
     _ ≤ ∑ i∈M, R x i := sum_le_sum fun i hi=>hmin x i (mem_filter.1 hi).2
     _ ≤ ∑ i∈S,R x i := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _=>hsb.nn x i
     _ ≤ 1 := hsb.row x
  let D t := diff S f g C t
  have HD (t z) : 0≤D t x z := sub_nonneg.2 (mono_steps hf hg hc (Nat.le_add_right _ 1) x z)
  have E (t : ℕ) (h : t ≤ T) :
       ∀ y, D t x y ≤ f * (5*f)^t * ((sub M y).card.choose t) := by
    induction t with
    | zero =>
      have hp := (csr hf hg hc 1).key
      intro y
      simp
      simpa [D,diff,zero,adjust] using hp x y
    | succ t ih =>
      intro y
      refine le_trans (transfer_diff hc hf hg t x y) ?_
      have he : mm S (D t) C x y = ∑ i∈sub M y, D t x i*C i y := by
        have ht : sub M y ⊆ S:= fun z hz=> (mem_filter.1 (mem_filter.1 hz).1).1
        apply (sum_subset ht ?_).symm
        intro z hz hy
        by_cases H: 0<D t x z
        · have hk : 0<U (T+1) x z := by
            have ht : 0 ≤ U t x z:=(csr hf hg hc t).nn x z
            have hu : U (t+1) x z≤U (T+1) x z:=mono_steps hf hg hc (by omega) x z
            change 0<U (t+1) x z-U t x z at H
            linarith
          have hv : y≤z := by
            by_contra! hv
            exact hy (mem_filter.2 ⟨mem_filter.2 ⟨hz,hk⟩,hv⟩)
          have hs : C z y=0 := by
            by_contra e
            have hi := (hc.loc z y (lt_of_le_of_ne (hc.nn _ _) (Ne.symm e))).2.2
            omega
          simp [hs]
        · have h0 : D t x z=0:=le_antisymm (le_of_not_gt H) (HD t z)
          simp [h0]
      change 5*mm S (D t) C x y ≤ _
      rw [he,mul_sum]
      calc
       _ ≤ ∑ i∈sub M y, f*(5*f)^(t+1) * ((sub M i).card.choose t) := by
          apply sum_le_sum; intro i _
          have ht := ih (by omega) i
          rw [pow_succ]
          calc
            _ ≤ 5*(D t x i*f) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by simpa using hc.key i y) (HD t i)) (by norm_num)
            _ ≤ 5*(f*(5*f)^t*((sub M i).card.choose t)*f) := by gcongr
            _ = _ := by ring
       _ = _ := by rw [← mul_sum,sub_choose]
  refine le_trans (E T le_rfl y) ?_
  let n : ℕ := (sub M y).card
  have he := Nat.choose_le_pow_div (α:=ℝ) T n
  have ht : 5*f*(n:ℝ) ≤ 5/A := by
    have hu : (n:ℝ) ≤ M.card := Nat.cast_le.mpr (card_le_card (filter_subset ..))
    unfold A at *; nlinarith
  change f*(5*f)^T*(n.choose T) ≤ _
  have hF := pow_le_pow_left₀ (show 0≤ 5*f*(n:ℝ) by positivity) ht T
  calc _ ≤ f*(5*f)^T*((n:ℝ)^T/T.factorial) := by gcongr
       _ = f*((5*f*(n:ℝ))^T/T.factorial) := by ring
       _ ≤ _ := by gcongr

lemma good_col {S f g C T} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i))
    (ht : kOK T) (x y : ℕ) (h : g y=1) :
    residual S C (adjust S f g C T) x y ≤ good*f := by
  let F:=adjust S f g C T
  let w:=combine S C F x y
  have he := le_trans (factorial hc hf hg T x y)
      (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hf))
  change correct _ _ _ _ _-F x y ≤ _ at he
  change w-F x y≤_
  have hh := mul_le_mul_of_nonneg_left (Qlo (w/f)) (le_of_lt hf)
  change f*Q (w/f)*g y - F x y ≤ f*_ at he
  have hs : f*(w/f)=w := by field_simp
  rw [h] at he
  unfold good A at *
  linarith

/-- Unsigned terms of residual dominated by residual. -/
lemma cover {S f g C T} (hc : Step S f C) (hf : 0<f) (hg : ∀ i,in01 (g i)) (x y : ℕ) :
    let F:=adjust S f g C T
    C x y+ F x y+mm S F C x y ≤ (1+2*T/A)*residual S C F x y := by
  let F:=adjust S f g C T
  let D:=residual S C F
  change _ ≤ (1+2*T/A)*D x y
  have hu := (csr hf hg hc T).nn x y
  obtain ⟨ht,hs⟩ := substochastic hf hg hc T
  have h := ht.nn x y
  have HH : D x y=C x y+mm S F C x y-F x y:=rfl
  have hv := (csr hf hg hc T).key x y
  change 0≤F x y at hu
  rcases eq_or_lt_of_le hu with e|e
  · change 0≤ D x y at h; unfold A; nlinarith
  have he := hs x y e
  change A*f≤D x y at he
  change F x y≤ _ at hv
  unfold A at *; nlinarith

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

lemma gate_mem (z v) : in01 (gate z v) := by
  obtain ⟨h,e⟩ := rising_mem (eta z) (2*eta z) v
  unfold in01 gate; constructor <;> linarith
lemma gate_full {z : ℝ} (h:0<z) (v) (e:v≤eta z) : gate z v=1 := by
  unfold gate; rw [rising_bot _ e]; simp
  unfold eta; linarith
lemma gate_shut {z : ℝ} (h:0<z) (v) (e:2*eta z≤v) : gate z v=0 := by
  unfold gate; rw [rising_top _ e]; simp
  unfold eta; linarith

variable {n : ℕ} [Fact n.Prime]

lemma tally_eq (l) (S : Domain) (s : Channel n) : tally l S s=∑ i∈S,ind l i s := by
  unfold tally retain ind
  rw [card_filter]; push_cast; rfl

lemma injNat (S : Domain) (h : legal n S) : Set.InjOn (fun i:ℕ=>(i:ZMod n)) ↑S := by
  intro i hi j hj e; have he:=congrArg ZMod.val e
  simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.1 (h hi)),
         Nat.mod_eq_of_lt (mem_range.1 (h hj))] using he

lemma tally_av (l) (S : Domain) :
    av (fun i : Channel n=> tally l S i)=S.card*pct n l := by
  simp only [tally_eq,av_sum,marginal,sum_const,nsmul_eq_mul]
lemma tally_var (l) (S:Domain) (h:legal n S) :
    var2 (fun i:Channel n=>tally l S i)≤S.card*pct n l := by
  simp only [tally_eq]; exact (count_var _ _ (injNat S h) _).2

lemma tally_cond {S: Domain} (h:legal n S) {j k : ℕ} (e : 2^k≤n)
    (x : ℕ) (hx:x<n) :
    atP j (x:ZMod n) (tally k S) ≤ 1+S.card*(32*rate k) := by
  have he (i) (hi : i∈S) :
      atP j (x:ZMod n) (ind k i)≤ 32*rate k+(if i=x then 1 else 0) := by
    rcases eq_or_ne i x with h'|h'
    · rw [h',ite_eq_left rfl]
      unfold atP
      have H : 1 ≤ 32*rate k+1 := by have:=rate_pos k; linarith
      refine le_trans (b:=av (fun _ : pc n j=>1)) (av_mono (fun i=>?_)) ?_
      · dsimp only [ind]; split <;> linarith
      rw [av_const]; exact H
    · rw [ite_eq_right h',add_zero]
      have hk : (i:ZMod n)≠x := fun he=> h' (injNat (range n) (subset_refl _) (h hi) (mem_range.2 hx) he)
      have hu := (pairMean (k:=j) (j:=k) hk).1
      linarith [(pct_bounds e).2]
  have hu := sum_le_sum (s:=S) he
  unfold atP
  simp only [tally_eq,av_sum]
  simp only [atP] at hu
  refine le_trans hu ?_
  by_cases hx:x∈S <;> simp [sum_add_distrib,hx] <;> linarith

lemma gate_bound {z : ℝ} (hp:0<z) {l : ℕ} (hl : 2^l≤n)
    {K j : ℕ} {G S r} (hg : ∀ x y, 0≤G x y) (hr : ∀ x, wt S G x ≤ r)
    (h : legal n S) {x y : ℕ} (hy:y<n)
    (he : (1+32*r/eta z)*128 ≤ (K+1:ℝ)) :
    atP j (y:ZMod n) (cost S G l K x z) ≤ 1/128 := by
  let d := rate l
  have hd : 0<d := rate_pos _
  have hz : 0 < eta z := div_pos hp (by norm_num)
  let W := S.filter (fun i=> eta z*d<G x i)
  have hh : (W.card:ℝ)*(eta z*d) ≤ r := by
    refine le_trans (b:=∑ i∈W,G x i) ?_ (le_trans (b:=wt S G x) ?_ (hr x))
    · rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun i hi=>le_of_lt (mem_filter.1 hi).2
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _=>hg _ _
  have h1 (s : Channel n) : (↑K+1:ℝ)*cost S G l K x z s≤ tally l W s := by
    unfold cost
    split
    · unfold tally; simp
    · next e=>
      have he : eta z < panel_rank S G l K x s := lt_of_not_ge (fun h=>e (gate_full hp _ h))
      have ht := (rank_gt (le_of_lt hz)).1 he
      have hu : (((retain l S s).filter fun i=> eta z < G x i/rate l))=retain l W s := by
        ext i; simp only [retain,W,mem_filter,lt_div_iff₀ (rate_pos l),d]; tauto
      rw [hu] at ht; rw [mul_one]; unfold tally
      exact_mod_cast (show K+1≤ _ from ht)
  have h2 : (K+1:ℝ)*atP j (y:ZMod n) (cost S G l K x z)≤atP j (y:ZMod n) (tally l W) := by
    unfold atP; rw [← av_cmul]
    exact av_mono fun i=>h1 _
  have hs : atP j (y:ZMod n) (tally l W) ≤ 1+32*r/eta z := by
    refine le_trans (tally_cond (fun i hi=> h (mem_filter.1 hi).1) hl _ hy) ?_
    apply add_le_add_right
    rw [le_div_iff₀ hz]; dsimp only [d] at hh <;> linarith
  have hw : (0:ℝ)<K+1 := by positivity
  apply le_of_mul_le_mul_left _ hw
  linarith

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

lemma mark_mem (S G l K x y) (s : Channel n) : in01 (mark S G l K x y s) := by
  unfold mark light throttle
  obtain ⟨h,e⟩ := rising_mem delta (2*delta) (G x y/rate l)
  obtain ⟨w,v⟩ := gate_mem delta (panel_rank S G l K x s)
  exact ⟨mul_nonneg h w,(mul_le_mul e v w (zero_le_one)).trans_eq (by ring)⟩

lemma score_mem (S G l K J y) (s t : Channel n) :
    in01 (score S G l K J y s t) :=
  ⟨rank_nn _ _ _,rank_le (by norm_num) fun i _=>(mark_mem ..).2⟩

lemma expect_mem {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ}
    (h : ∀ x, in01 (f x)) : in01 (av f) :=
  ⟨av_nonneg _ (fun x=>(h x).1),le_trans
    (av_mono (f:=f) (g:=fun _=>1) (fun i=>(h i).2)) (le_of_eq (av_const _))⟩

lemma rfull (t) (h:2*delta ≤ t) : light t=1 := rising_top (by norm_num [delta,A]) h
lemma rzero (t) (h:t≤delta) : light t=0 := rising_bot (by norm_num [delta,A]) h

lemma U_heavy {S S' G k l} (he:legal n S) (hr : SB S S' (rate l) k G) (hl : 2^l ≤ n)
    (K J y : ℕ) (hy:y∈S)
    (hK : (1+32*k / eta delta)*128≤(K+1:ℝ))
    (hJ : limitJ J ≤ (rowhi S G l y).card*rate l) :
    (9/10 : ℝ) ≤ U n S G l K J y := by
  let W:=rowhi S G l y
  let z i (t:pc n l) := cost S G l K i delta (openP l (y:ZMod n) t)
  let T (s:Channel n) := tally l W s
  let m:= (W.card:ℝ)*pct n l
  have hu : limitJ J ≤ m := le_trans hJ
           (mul_le_mul_of_nonneg_left (pct_bounds hl).1 (Nat.cast_nonneg _))
  have hm : 128 ≤ m := by unfold limitJ at hu; linarith
  have hm0 : 0 < m := by linarith
  let loss (s:Channel n) (t : pc n l) := ∑ i∈retain l W s,z i t
  let v s t := score S G l K J y s (openP l (y:ZMod n) t)
  have hh (s : Channel n) t :
      m^2*(1-v s t) ≤ 4*(T s-m)^2 + 4*m*loss s t := by
    let B:=retain l W s
    let S0 := B.filter fun i=> throttle S G l K i (openP l (y:ZMod n) t) delta=1
    have e : loss s t=T s - S0.card := by
      have he (i) : z i t=1-(if throttle S G l K i (openP l (y:ZMod n) t) delta=1 then 1 else 0) := by
        dsimp [z,cost]; split <;> norm_num
      simp only [loss,T,tally, S0,B, he,card_filter,sum_sub_distrib,sum_const,nsmul_eq_mul, mul_one]
      push_cast; rfl
    have h1 : 0 ≤ v s t := (score_mem ..).1
    have h2 : 0 ≤ loss s t := sum_nonneg fun i _=>by unfold z cost; split <;> norm_num
    by_cases ht : T s < m/2
    · nlinarith [sq_nonneg m,mul_nonneg (sq_nonneg m) h1]
    by_cases hv : m/4 < loss s t
    · nlinarith [sq_nonneg (T s-m),mul_nonneg (sq_nonneg m) h1]
    have ha : 1 ≤ v s t := by
      have hg : J<S0.card := by
        have hk : (J:ℝ)< S0.card := by unfold limitJ at hu; linarith
        exact_mod_cast hk
      apply (rank_ge (s:=retain l S s) (f:=fun i=>mark S G l K i y (openP l (y:ZMod n) t))
                (show (0:ℝ)<1 by norm_num)).2 (lt_of_lt_of_le hg (card_le_card ?_))
      intro i hi
      simp only [retain,S0,B,W,rowhi,mark,mem_filter] at *
      obtain ⟨⟨⟨h,k⟩,ha⟩,he⟩ := hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨h, ha⟩, ?_⟩
      rw [he, rfull _ ((le_div_iff₀ (rate_pos l)).2 k),mul_one]
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg m),sq_nonneg (T s-m)]
  have hc : U n S G l K J y=av (fun t=> av (fun s=>v s t)) := rfl
  have ht : av T=m := tally_av ..
  have hv2 : av (fun s=>(T s -m)^2) ≤ m := by
    rw [← ht]
    exact le_trans (tally_var l W (fun i e=>he (mem_filter.1 e).1)) (le_of_eq ht.symm)
  have hz : av (fun t=>av fun s=> loss s t) ≤ m/128 := by
    rw [av_swap]
    have e1 (s) : av (loss s) ≤ T s /128 := by
      have hh (i) : av (z i) ≤ 1/128 := gate_bound (by norm_num [delta,A])
         hl hr.nn hr.row he (mem_range.1 (he hy)) hK
      unfold loss
      rw [av_sum]
      refine le_trans (sum_le_sum (fun i _=>hh i)) (le_of_eq ?_)
      simp [T,tally] <;> ring
    rw [← ht,← av_div]
    exact av_mono (fun s=>e1 s)
  have H : av (fun t=>av fun s=>m^2*(1-v s t)) ≤
      av (fun t=>av fun s=>4*(T s-m)^2+4*m*loss s t) :=
      av_mono fun t=>av_mono fun s=>hh s t
  simp only [av_cmul,av_add,av_sub,av_const] at H
  rw [hc]
  by_contra! ht
  set V := av (fun t=> av (fun s=>v s t))
  have hg : m*m*(1-V) ≤4*m+4*m*(m/128) := by
    nlinarith [mul_le_mul_of_nonneg_left hz (show 0≤4*m by positivity)]
  nlinarith [mul_pos (show 0<(9/10-V) by linarith)
                           (show 0 < m^2 by positivity)]

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

variable (n : ℕ) [Fact n.Prime]

lemma gamma_mem (t) : in01 (gamma t) := by
  obtain ⟨e,h⟩ := rising_mem (1/2) (4/5) t
  unfold in01 gamma; constructor <;> linarith
lemma gamma_anti : Antitone gamma := by
  intro x y h; have e := (rising_ic (a:=1/2) (b:=4/5) (by norm_num)) x y h
  unfold gamma; linarith [e.1]
lemma gamma_full {x} (h:x≤1/2) : gamma x=1 := by rw [gamma,rising_bot (by norm_num) h]; simp
lemma gamma_stop {x} (h:4/5≤x) : gamma x=0 := by rw [gamma,rising_top (by norm_num) h]; simp

namespace Stg
variable {n} (P : Stg)

variable (n)

theorem V_recur (k x) :
    P.probed n (k+1) x = max (P.probed n k x) (P.testU n k x) := rfl

lemma V_mono : Monotone (P.probed n) := by
  apply monotone_nat_of_le_succ; intro k x
  rw [V_recur]; exact le_max_left _ _

lemma pilot_bounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f k (P.pilots n k).E := by
  induction k with
  | zero=> simpa [pilots] using sb0 P.S S' P.f
  | succ k ih=>
    simpa only [probed,pilots,f,update,Nat.cast_add,Nat.cast_one] using
      Fsb (g:=fun x=> gamma (P.probed n (k+1) x)) (rate_pos _) (fun x=>gamma_mem _)
             (data_bounds h ih (rate_pos _))

lemma tbounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f (k+1:ℝ) (P.testG n k) :=
   data_bounds h (P.pilot_bounds n h k) (rate_pos _)
lemma cbounds {S'} (h : SB P.S S' P.f 1 P.C) (k : ℕ) :
    SB P.S S' P.f k (P.corr n k) :=
    csr (rate_pos _) (fun _=>gamma_mem _) h k

lemma cpilot {S'} (h : SB P.S S' P.f 1 P.C) {k : ℕ} (hk:k≤P.p.T) :
    P.corr n k≤ (P.pilots n k).E := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    refine Fgrow h (rate_pos _) (g:=P.gm n P.p.T) (g':=P.gm n (k+1)) (fun _=>(gamma_mem _).1)
                     ?_ (ih (by omega))
    exact fun x=>gamma_anti (P.V_mono n hk x)

lemma dbounds {S'} (h : SB P.S S' P.f 1 P.C) :
    SB P.S S' ((P.p.T+1:ℕ)*P.f) 1 (P.D n) :=
    (substochastic (rate_pos _) (fun _=> gamma_mem _) h P.p.T).1

lemma columns (he : legal n P.S) (h : Step P.S P.f P.C) (hl:2^P.i ≤ n)
    {k x : ℕ} (hk:k<P.p.T) (hx:x∈P.S) (hg:0<P.gm n (k+1) x) :
    (rowhi P.S (P.testG n k) P.i x).card*P.f ≤ limitJ P.p.J := by
  by_contra! e
  have hn : ((k:ℝ)+1)<=P.p.T := by exact_mod_cast (show k+1≤ P.p.T from hk)
  have hK := P.p.KOK
  have hs := U_heavy he (P.tbounds n h k) hl P.p.K P.p.J x hx (by unfold eta delta A at *; linarith) (le_of_lt e)
  have ht := le_max_right (P.probed n k x) (P.testU n k x)
  have hh : P.gm n (k+1) x=0 := by
    unfold gm; rw [V_recur,gamma_stop]
    unfold testU at ht ⊢; linarith
  linarith

lemma cols (he : legal n P.S) (h : Step P.S P.f P.C) (hl:2^P.i ≤ n)
    {k x : ℕ} (hk:k<P.p.T) (hx:x∈P.S) (hg:0<P.gm n P.p.T x) :
    (rowhi P.S (P.nextG n k) P.i x).card*P.f ≤ limitJ P.p.J := by
  have hp := P.columns n he h hl hk hx
                        (lt_of_lt_of_le hg (gamma_anti (P.V_mono n hk x)))
  have hu i j : P.nextG n k i j≤ P.testG n k i j := add_le_add_right
     (sum_le_sum fun z _=>mul_le_mul_of_nonneg_right (P.cpilot n h hk.le i z) (h.nn z j)) _
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
              (le_of_lt (rate_pos _))) hp
  intro j hj; obtain ⟨e,hj⟩ := mem_filter.1 hj; exact mem_filter.2 ⟨e,hj.trans (hu ..)⟩

end Stg
end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma fromrad (M x i) (h:i < M) :
    radix M x i / M=x ∧ radix M x i % M=i := by
  simp [radix,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_mul_div_left i x (show 0<M by omega)]
lemma inside {M x j : ℕ} {S : Domain} (h:x∈S) (e:j<M) : radix M x j∈copyZone M S :=
    mem_image.2 ⟨(x,j),mem_product.2 ⟨h,mem_range.2 e⟩,rfl⟩
lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩
lemma member_copy {M x} {S:Domain} (h:0<M) :
    x∈copyZone M S ↔ x/M∈S := by
  constructor
  · intro h; obtain ⟨y,e,j,k,rfl⟩:=repr_copy h; rwa [(fromrad M y j k).1]
  intro he
  simpa [radix,Nat.mod_add_div] using inside he (Nat.mod_lt x h)
lemma eval_copies {M S} (f : Vec) :
    ∑ x∈copyZone M S,f x = ∑ x∈S,∑ i∈range M,f (radix M x i) := by
  rw [copyZone,sum_image]; exact sum_product ..
  intro a ha b hb e
  have h1:=fromrad M a.1 a.2 (mem_range.1 (mem_product.1 ha).2)
  have h2:=fromrad M b.1 b.2 (mem_range.1 (mem_product.1 hb).2)
  change radix M a.1 a.2 = radix M b.1 b.2 at e; rw [e] at h1; grind

lemma share_nn (M i) (t) : 0 ≤ share M i t := by
  have he : in01 (slice t) := rising_mem _ _ _
  unfold share in01 at *
  obtain ⟨he,h⟩:=he
  split
  · exact add_nonneg (by linarith) (by positivity)
  · positivity

lemma share_sum (M) (h:0<M) (t) : ∑ j∈range M,share M j t = 1 := by
  simp only [share,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  simp [h]
  field_simp
  linarith

lemma share_le {M i} (he:i<M) (t) : share M i t≤1 := by
  rw [← share_sum M (by omega) t]
  exact single_le_sum (fun i _=>share_nn M i t) (mem_range.2 he)

namespace Stg
variable (P : Stg) (n : ℕ) [Fact n.Prime]

lemma mpos : 0 < P.p.M := by have := P.p.mOK; omega
lemma fac_mem (x i) : in01 (P.fac n x i) := by
  unfold fac; split; norm_num [in01]
  exact rising_mem _ _ _

lemma edge_w (x y) {i} (h:i<P.p.M) :
    P.newMat n x (radix P.p.M y i) =
       P.fac n (x/P.p.M) (x%P.p.M)*P.D n (x/P.p.M) y *
                      share P.p.M i (P.D n (x/P.p.M) y/P.f) := by
  dsimp only [newMat];  rw [(fromrad _ y _ h).1,(fromrad _ y _ h).2]

lemma edge_small (h : Step P.S P.f P.C) (x y) :
    P.newMat n x y ≤ rate (P.i+1) := by
  let f := P.fac n (x/P.p.M) (x%P.p.M)
  let d := P.D n (x/P.p.M) (y/P.p.M)
  let s := share P.p.M (y%P.p.M) (d/P.f)
  have hb : rate (P.i+1)=P.f/16 := by unfold Stg.f rate; rw [pow_succ]; ring
  rw [hb]; change f*d*s≤_
  have hD:=P.dbounds n h
  have hp : 0≤d:= hD.nn ..
  have hm : 0 ≤ s:=share_nn ..
  have hf : f≤1:=(P.fac_mem ..).2
  have he := mul_le_mul_of_nonneg_right (show f*d≤d by nlinarith) hm
  refine le_trans he ?_
  have hz : 0<P.f:=rate_pos _
  rcases le_total bound1 (d/P.f) with e|e
  · have hw : s=(P.p.M:ℝ)⁻¹ := by
      dsimp only [s,share,slice]
      rw [rising_top (by norm_num) e]; split <;> simp
    have hd : d ≤ (P.p.T+1:ℝ)*P.f := by
      simpa only [Nat.cast_add,Nat.cast_one,one_mul] using hD.key (x/P.p.M) (y/P.p.M)
    rw [hw,← div_eq_mul_inv]
    have h' : 16*(P.p.T+1:ℝ) < P.p.M := by exact_mod_cast P.p.mOK
    apply (div_le_iff₀ (show 0<(P.p.M:ℝ) by linarith)).2
    nlinarith
  · have hs : s≤1 := share_le (Nat.mod_lt _ P.mpos) _
    have he:= (div_le_iff₀ hz).1 e
    unfold bound1 at he; nlinarith

lemma newGood (h : Step P.S P.f P.C) :
    Step (P.next n).S (P.next n).f (P.next n).C := by
  have he := P.dbounds n (S':=P.S) h
  constructor
  · intro x y
    exact mul_nonneg (mul_nonneg (P.fac_mem ..).1 (he.nn ..)) (share_nn ..)
  · intro x y; rw [one_mul]; exact P.edge_small n h x y
  · intro x
    have H (y : ℕ) : ∑ j∈range P.p.M, P.newMat n x (radix P.p.M y j) =
        P.fac n (x/P.p.M) (x%P.p.M)*P.D n (x/P.p.M) y := by
      let a := P.fac n (x/P.p.M) (x%P.p.M)
      let t := P.D n (x/P.p.M) y
      refine Eq.trans (b:=∑ j∈range P.p.M,a*t*share P.p.M j (t/P.f)) (sum_congr rfl ?_) ?_
      · intro i hi; exact P.edge_w n _ _ (mem_range.1 hi)
      · rw [← mul_sum,share_sum _ P.mpos, mul_one]
    change ∑ y∈copyZone P.p.M P.S,P.newMat n x y≤1
    rw [eval_copies]
    simp only [H,← mul_sum]
    exact (mul_le_mul (P.fac_mem ..).2 (he.row _) (sum_nonneg (fun _ _=>he.nn ..))
            (by norm_num)).trans_eq (one_mul _)
  · intro x y hi
    let M:=P.p.M
    have ha : 0<P.D n (x/M) (y/M) := by
      have ht := he.nn (x/M) (y/M)
      by_contra! hc
      change 0 < _*P.D n (x/M) (y/M)*_ at hi
      rw [le_antisymm hc ht] at hi; simp at hi
    obtain ⟨ha,hb,hc⟩:=he.loc _ _ ha
    refine ⟨(member_copy P.mpos).2 ha, (member_copy P.mpos).2 hb,?_⟩
    by_contra! H
    exact (not_lt_of_ge (Nat.div_le_div_right H)) hc

lemma nonprimary (h : Step P.S P.f P.C) (x y j) (hj:j≠0)
    (ht : share P.p.M j (P.D n x y/P.f)≠0) :
    1/2 < P.probed n P.p.T y ∧ P.fac n y j=1 := by
  have hp : 1/2 < P.probed n P.p.T y := by
    by_contra! e
    have hu := good_col h (rate_pos _) (fun x => (show in01 (P.gm n P.p.T x) from gamma_mem _)) P.p.tOK x y (gamma_full e)
    change P.D n x y≤_ at hu
    apply ht
    dsimp [share,slice]
    rw [rising_bot (by norm_num)
          ((div_le_iff₀ (rate_pos P.i)).mpr (le_trans hu (by
             change good*rate P.i ≤ bound0*rate P.i; exact mul_le_mul_of_nonneg_right (by norm_num [good,bound0]) (le_of_lt (rate_pos _))))),ite_eq_right hj]
    simp
  refine ⟨hp,?_⟩; unfold fac boost; rw [ite_eq_right hj,rising_top (by norm_num) hp.le]

lemma commute (h : Step P.S P.f P.C) (v : Vec) (x) :
    mv (P.next n).S (P.next n).C (P.project n v) x =
        P.project n (mv P.S (P.D n) v) x := by
   let M:=P.p.M
   let a:=P.fac n (x/M) (x%M)
   have e (y) : ∑ j∈range M, P.newMat n x (radix M y j)*P.project n v (radix M y j)
                  =a*(P.D n (x/M) y * v y) := by
     let D:=P.D n (x/M) y
     let f (j) := share M j (D/P.f)
     refine Eq.trans (b:=∑ j∈range M,(a*(D*v y))*f j) (sum_congr rfl ?_) ?_
     · intro i hi
       have ht : i<P.p.M:=mem_range.1 hi
       rw [P.edge_w n _ _ ht]
       unfold project; dsimp only
       rw [(fromrad _ _ _ ht).1,(fromrad _ _ _ ht).2]
       change a*D*f i* (P.fac n y i * v y)=_
       by_cases he:f i=0
       · simp [he]
       have hp : P.fac n y i=1 := by
         by_cases hs:i=0
         · simp [fac,hs]
         exact (P.nonprimary n h (x/M) y i hs he).2
       rw [hp]; ring
     · rw [← mul_sum, show ∑ j ∈ range M,f j=1 from share_sum M P.mpos _,mul_one]
   change ∑ y∈copyZone M P.S,_=a*_
   rw [eval_copies]; change ∑ y∈P.S,_=a*∑ y∈P.S,_
   rw [mul_sum]; exact sum_congr rfl fun i _=> e i

end Stg
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma apply_add (S:Domain) (C:Mat) (f g : Vec) : mv S C (f+g)=mv S C f+mv S C g := by
  ext; simp [mv,mul_add,sum_add_distrib]
lemma add_apply (S:Domain) (C D:Mat) (f : Vec) : mv S (C+D) f=mv S C f+mv S D f := by
  ext; simp [mv,add_mul,sum_add_distrib]
lemma sub_apply (S:Domain) (C D:Mat) (f : Vec) : mv S (C-D) f=mv S C f-mv S D f := by
  ext; simp [mv,sub_mul,sum_sub_distrib]

namespace Prize

variable (n : ℕ) [Fact n.Prime]

lemma Correct.raise {H : Prize} (h: H.Correct) : (plus n H).Correct := by
  let P:=H.P
  let T:=P.S
  let F:=P.corr n P.p.T
  have he:=P.cbounds n h.step P.p.T
  constructor
  · exact P.newGood n h.step
  · intro x
    have ht: 0≤ (H.W+mv T F H.W) := fun i=> add_nonneg (h.Wnn i)
       (sum_nonneg fun j _=> mul_nonneg (he.nn i j) (h.Wnn j))
    exact mul_nonneg (P.fac_mem n _ _).1 (ht _)
  · intro i
    let x:=i/P.p.M
    change in01 (_*H.v _)
    exact ⟨mul_nonneg (P.fac_mem n x _).1 (h.v01 x).1,
     le_trans (mul_le_mul (P.fac_mem n x _).2 (h.v01 x).2 (h.v01 x).1 zero_le_one)
       (le_of_eq (one_mul _))⟩
  · ext x
    let W' := H.W+mv T F H.W
    change P.project n H.v x=P.project n W' x + _
    have e := P.commute n h.step H.v x
    change _=P.project n W' x+ mv (P.next n).S (P.next n).C (P.project n H.v) x
    rw [e]; unfold Stg.project; simp only []; rw [← mul_add]
    have heq : H.v=W'+mv T (P.D n) H.v := by
      change _=_+mv T ((P.C+mm T F P.C)-F) _
      rw [sub_apply,add_apply,mm_mv]
      have hf : mv T F H.v=mv T F H.W+mv T F (mv T P.C H.v) :=
         Eq.trans (congrArg (mv T F) h.eq) (apply_add T F ..)
      rw [hf]
      calc H.v = _ := h.eq
           _ = _ := by dsimp only [W',T,P,F]; abel
    have hu := congrFun heq (x/H.P.p.M)
    rw [show W' (x/P.p.M)+_ = H.v (x/P.p.M) from hu.symm]

lemma all {H : Prize} (h:H.Correct) (k) : (H.iterate n k).Correct := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact ih.raise n

lemma par (H : Prize) (k) : (H.iterate n k).P.p=H.P.p := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

lemma index (H : Prize) (k) : (H.iterate n k).P.i=H.P.i+k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change _ + 1=_
    rw [ih]
    omega

end Prize
end
end ExactDerandomization.Hie

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityAtoms
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy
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

lemma Frag.lipprod {c d : ℝ} {f g p q : ℝ}
    (he:|f| ≤ c) (hg:|q|≤d) :
    |f*p-g*q| ≤ c * |p-q| + d  * |f-g| := by
  have hv : f*p-g*q=f*(p-q)+q*(f-g) := by ring
  rw [hv]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hg (abs_nonneg _))

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma cut_low {x : ℝ} (h:x≤1/2) : cut x=0 := rising_bot (by norm_num) h
lemma cut_high {x : ℝ} (h:1≤x) : cut x=1 := rising_top (by norm_num) h

lemma high_mem (k) (x) : in01 (highcut k x) := by
  unfold highcut
  split
  · unfold in01; norm_num
  obtain ⟨h,h'⟩:= rising_mem (1/2:ℝ) 1 (x/16)
  unfold in01 cut; constructor <;> linarith
lemma sw_mem (k) (x) : in01 (sw k x) := by
  unfold sw
  have hh : in01 (cut x):=rising_mem ..; have hs:=high_mem k x
  exact ⟨mul_nonneg hh.1 hs.1,(mul_le_mul hh.2 hs.2 hs.1 zero_le_one).trans_eq (by norm_num)⟩
lemma bin_mem {x k} (h:0≤x) : 0 ≤ bin k x ∧ bin k x ≤ x := by
  obtain ⟨h1,h2⟩:=sw_mem k (x/rate k)
  exact ⟨mul_nonneg h h1,(mul_le_mul_of_nonneg_left h2 h).trans_eq (by ring)⟩

lemma sw_bot {x k} (h:x≤1/2) : sw k x=0 := by rw [sw,cut_low h]; ring
lemma sw_top {x k} (h:16≤x) (e:k≠0) : sw k x=0 := by
  rw [sw,highcut,ite_eq_right e,cut_high (show 1≤x/16 by linarith)]; ring

lemma sw_succ (k x) : sw (k+1) x=cut x-cut (x/16) := by
   rw [sw,highcut,ite_eq_right (by omega)]
   rcases le_total 1 x with h|h
   · rw [cut_high h]; ring
   · rw [cut_low (by linarith : x/16≤1/2)]; ring

lemma rate_step (k) : rate (k+1)=rate k/16 := by
  unfold rate; rw [pow_succ]; ring
lemma rate0 : rate 0=1 := by norm_num [rate]
lemma rate_small (k) : rate k≤1 := by
  induction k with
  | zero=>exact le_of_eq rate0
  | succ k ih=>rw [rate_step]; linarith

lemma telescope (x k) : ∑ j∈range (k+1), bin j x=x*cut (x/rate k) := by
  induction k with
  | zero=>simp [bin,sw,highcut]
  | succ k ih=>
    rw [sum_range_succ,ih,bin,sw_succ]
    rw [show x/rate (k+1)/16=x/rate k from by rw [rate_step]; ring]
    ring

lemma discarded {x k} (h:0≤x) :
    let r := x-∑ j∈range (k+1),bin j x
    0 ≤ r ∧ r ≤ rate k ∧ r ≤ x := by
  rw [telescope]
  have he : in01 (cut (x/rate k)) := rising_mem ..
  rcases le_total (rate k) x with hx|hx
  · rw [cut_high (by rw [le_div_iff₀ (rate_pos _)]; linarith)]
    simp [h,le_of_lt (rate_pos _)]
  · obtain ⟨h1,h2⟩:=he
    dsimp; exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma cap_hi (P) : 16 ≤ cap P := by unfold cap; linarith
lemma bfrag_low (P k l i) {d} (h:d≤1/2) :
    bfrag P k l i d=0 := by
  have e: tone P d=1/2:=by unfold tone clip; rw [max_eq_left h,min_eq_right (by linarith [cap_hi P])]
  rw [bfrag,e,sw_bot (le_refl _)]; ring
lemma bexact (P k l i) (x : ℝ) (h : x ≤ (P.T+1:ℝ)*rate l) :
    rate k*bfrag P k l i (x/rate k)=bin k x * dirShare P i (x/rate l) := by
  let d:=x/rate k
  rcases le_total d (1/2) with hd|hd
  · rw [bfrag_low _ _ _ _ hd,bin,sw_bot hd]; ring
  rcases le_total d (cap P) with he|he
  · have ee : tone P d=d := by unfold tone clip; rw [max_eq_right hd,min_eq_right he]
    change rate k*(tone P d*sw k (tone P d)* _)=_
    rw [ee]
    unfold bin; dsimp only [d]; field_simp [ne_of_gt (rate_pos k)]

  · have ht:P.T+1 < cap P := by unfold cap; linarith
    have hh : k≠0 := by
      intro h'
      have hu := rate_small l
      have hv : d=x := by unfold d; rw [h',rate0,div_one]
      nlinarith
    rw [bfrag,bin, sw_top (le_trans (cap_hi _) he) hh]
    have ee : tone P d=cap P := by unfold tone clip; rw [max_eq_right hd,min_eq_left he]
    change rate k*(tone P d * sw k (tone P d) * _) = _
    rw [ee,sw_top (cap_hi P) hh]; ring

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

lemma TS.comparison {z C f} (h : TS z C f) {x x' r r' q q' a : ℝ}
    (e1:|x-x'|≤a) (e2:|r-r'|≤a) (e3:|q-q'|≤a) :
    |fourth (f.eval x r q)-fourth (f.eval x' r' q')|≤ 3*C^3*a := by
  have hh:=h.start.one
  have e0 : 0≤ C := by linarith
  let root (g : ℝ→ℝ) (x : ℝ):=fourth (g x)
  have he (g : ℝ→ℝ) (h : Frag C g) (x): |root g x| ≤ C := by
    rw [abs_of_nonneg (fourth_nn _)]; exact h.ub x
  have he' (g : ℝ→ℝ) (h : Frag C g) (x y) (hi : |x-y|≤a):
      |root g x-root g y|≤ C*a := le_trans (h.lip y x) (mul_le_mul_of_nonneg_left hi e0)
  rw [h.base,h.base]
  have hu := Frag.lipprod (c:=C) (d:=C) (he _ h.start x) (he _ h.row r')
             (g:=root f.start x') (p:=root f.row r)
  have hv : |root f.start x * root f.row r-root f.start x'*root f.row r'| ≤ 2*C^2*a := by
    have h1:=mul_le_mul_of_nonneg_left (he' _ h.start x x' e1) e0
    have h2:=mul_le_mul_of_nonneg_left (he' _ h.row r r' e2) e0
    linarith
  have ht := Frag.lipprod (c:=C*C) (d:=C)
      (show |root f.start x*root f.row r| ≤ C*C from by
        rw [abs_mul]; exact mul_le_mul (he _ h.start _) (he _ h.row _) (abs_nonneg _) e0)
      (he _ h.quo q') (g:=root f.start x'*root f.row r') (p:=root f.quo q)
  unfold root at ht he' hv
  have hq := mul_le_mul_of_nonneg_left (he' _ h.quo q q' e3) (show 0≤C*C by positivity)
  have hp := mul_le_mul_of_nonneg_left hv e0
  linarith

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

lemma support_size {f : Trio} {t C} (h : TS t C f) (e:0<t)
     (u : Blob) (S : Domain) (K : ℕ) :
    (S.filter (fun i=>u.val S K f i≠0)).card ≤ K := by
  apply thin (u:=u) (b:=t/8) (c:=t/40) (filter_subset ..) (by linarith) (by linarith)
  intro i hk; have he: f.eval _ (u.rk S K) (u.ts i).2≠0:= (mem_filter.mp hk).2
  constructor
  · by_contra! hs; apply he
    unfold Trio.eval; rw [h.shut _ (le_of_lt hs)]; ring
  · by_contra! hs; apply he
    unfold Trio.eval; rw [h.off _ (le_of_lt hs)]; ring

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

end Blob
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma clim_bound (p : Const) : (1+32*limitJ p.J)*128 ≤ (clim p+1:ℝ) := by
  unfold limitJ clim; push_cast <;> linarith

lemma shutoff_mem (x) : in01 (shutoff x) := by
  obtain ⟨h,e⟩:=rising_mem (1/4) (1/2) x
  unfold shutoff in01; constructor <;> linarith
lemma shutoff_full {x} (h:x≤1/4) : shutoff x=1 := by
  unfold shutoff; rw [rising_bot (by norm_num) h]; norm_num
lemma shutoff_zero {x} (h:1/2≤x) : shutoff x=0 := by
  unfold shutoff; rw [rising_top (by norm_num) h]; norm_num

namespace Grid

variable (t : Grid) (g : ℕ → Blob)

lemma incG_bounds (y) : in01 (t.incG g y) := by
  unfold incG; split
  · apply shutoff_mem
  · unfold in01; norm_num

lemma pres_range {h x y b} (e : y∈t.present h b x) : x∈t.src ∧ y∈t.dst := by
  unfold present at e; split at e
  · refine ⟨by assumption, (Blob.expose_subset _ _ _ _) e⟩
  · simp at e

lemma protect {f} {x y b} (he:0<t.z) (h:t.Agree g f) (hg : y∈t.present f b x) :
   t.witness g b x y=1 := by
  obtain ⟨hs,hk⟩:= t.pres_range hg
  simp only [present,hs,ite_true, if_true] at hg
  simp only [witness,pre,hk,hs,true_or,true_and,ite_true, if_true]
  exact Blob.protects (h x hs) he hg

lemma has_main {f} (he : 0<t.z) (h:t.Agree g f)
    {mask v : Bool} {w : ℝ → ℝ} (hw:∀ x ≤ t.z/2,w x=0)
    {x y} (hi : t.pre g (mainT t.z w v) mask x y ≠ 0) :
    y ∈ t.present f false x := by
  unfold pre at hi; split at hi
  · next e=>
    obtain ⟨e,s,-⟩:=e; unfold present; rw [ite_eq_left e]
    exact Blob.exposed_main (h x e) he s v hw hi
  · exact (hi rfl).elim

lemma paired_sub (f x) : t.paired f x ⊆ t.present f false x := by
  unfold paired; split
  · apply filter_subset
  · rfl

lemma degree_in (f) (w) (h : t.sp=true) (S : Domain) :
   (S.filter fun x=> w∈t.paired f x).card ≤ clim t.p := by
  by_cases he:(t.inc f w).card ≤ clim t.p
  · apply le_trans (card_le_card ?_) he
    intro i hi
    have e := t.paired_sub f i (mem_filter.1 hi).2
    exact mem_filter.2 ⟨(t.pres_range e).1,e⟩
  have hh : S.filter (fun x=> w∈t.paired f x)= ∅ := by
    ext i; simp [paired,h,he]
  simp [hh]

lemma nonzero_present {f w x y v b col} (he:0<t.z) (h:t.Agree g f)
    (hw:∀ x ≤ t.z/2,w x=0)
    (hz:t.result g (mainT t.z w v) b col x y ≠ 0) :
    y∈ t.paired f x := by
  unfold result at hz
  have hi : y ∈ t.present f false x:= has_main t g he h hw (by intro e; apply hz; rw [e]; ring)
  unfold paired; split
  · next s=>
    apply mem_filter.mpr ⟨hi,?_⟩
    by_contra! hn
    have hh : 1 ≤ t.rankin g y := by
      apply (rank_ge (by norm_num)).mpr (lt_of_lt_of_le hn (card_le_card ?_))
      intro i hh
      obtain ⟨e,w⟩:=mem_filter.1 hh
      exact mem_filter.2 ⟨e,le_of_eq (Eq.symm (t.protect g he h w))⟩
    apply hz
    rw [incG,ite_eq_left s,shutoff_zero (by linarith : 1/2≤ t.rankin g y)]
    ring
  · exact hi

lemma pre_support {C f b} (_:TS t.z C f) (_ : 0<t.z) (x y)
    (hh:t.pre g f b x y≠0) : x∈t.src ∧ y∈t.dst := by
  unfold pre at hh; split at hh
  · next e=> exact ⟨e.1,e.2.1⟩
  exact (hh rfl).elim
lemma pre_count {C f b} (h:TS t.z C f) (he : 0<t.z) (x) (A : Domain) :
    (A.filter fun i=> t.pre g f b x i≠0).card≤t.p.K := by
  refine le_trans (card_le_card ?_) (Blob.support_size h he (g x) t.dst t.p.K)
  intro i hi; have hk:= (mem_filter.1 hi).2
  unfold pre at hk; split at hk
  · next e=> exact mem_filter.2 ⟨e.2.1,hk⟩
  exact (hk rfl).elim

end Grid
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

namespace Ask
variable (q : Ask)
variable {n : ℕ} [Fact n.Prime]

lemma hth (x) (s) (t : Channel n) :
    gate q.z ((q.raw x s).rk (retain q.a q.S t) q.p.K)= throttle q.S q.G q.a q.p.K x t q.z := by
    rw [Blob.rk,max_eq_left]; rfl; exact rank_nn _ _ _

lemma gate1 (s t : Channel n) (y) :
    (q.hand s t).incG (q.rawplus t) y=(q.hand s t).incG q.botRow y := by
  have hs x : (q.hand s t).witness (q.rawplus t) false x y=
          (q.hand s t).witness q.botRow false x y := by
     unfold Grid.witness Grid.pre; split
     · simp [Trio.eval, Blob.val,suppT,rawplus,raw,botRow,Blob.rk]
     · rfl
  unfold Grid.incG Grid.rankin; simp_rw [hs]

lemma base_bath (s t : Channel n) (x y) (h:x∈(q.hand s t).src) (e:y∈(q.hand s t).dst) :
    q.bath s t x y=prep q.z (q.d x y)*throttle q.S q.G q.a q.p.K x t q.z *
                       (q.hand s t).incG q.botRow y := by
    simp only [bath,Grid.result,Grid.pre,h,e,true_or,true_and,ite_true, if_true,mul_one,
      Blob.val,Trio.eval,prepT, mainT,Bool.false_eq_true,ite_false, if_false]
    dsimp only [hand,botRow]
    rw [q.hth]; rfl

lemma bath_mem (s t : Channel n) (x y : ℕ) :
    in01 (q.bath s t x y) := by
  by_cases h : x∈(q.hand s t).src ∧ y∈(q.hand s t).dst
  · rw [q.base_bath s t x y h.1 h.2]
    have H (x y) (h:in01 x) (e:in01 y) : in01 (x*y) :=
       ⟨mul_nonneg h.1 e.1,(mul_le_mul h.2 e.2 e.1 zero_le_one).trans_eq (one_mul _)⟩
    exact H _ _ (H _ _ (rising_mem ..) (gate_mem ..)) ((q.hand s t).incG_bounds ..)
  · have e : q.bath s t x y=0 := by unfold bath Grid.result Grid.pre; split <;> grind
    rw [e]; unfold in01; norm_num

lemma tooth_mem (x y) : in01 (q.tooth n x y) :=
    expect_mem fun _=>expect_mem fun _=>q.bath_mem ..

lemma two_mono {x y : ℕ} {f g : Channel n → Channel n→ℝ}
    (h:∀ s t, hit q.u (x:ZMod n) s → hit q.t (y:ZMod n) t → f s t ≤ g s t) :
    q.two x y f≤q.two x y g :=
     av_mono fun _=>av_mono fun _=>h _ _ (hit_open ..) (hit_open ..)

lemma two_rw {x y : ℕ} {f g : Channel n→Channel n→ℝ}
    (h:∀ s t, hit q.u (x:ZMod n) s → hit q.t (y:ZMod n) t → f s t = g s t) :
    q.two x y f=q.two x y g :=
  le_antisymm (q.two_mono fun s t he hi=>le_of_eq (h s t he hi))
              (q.two_mono fun s t he hi=>le_of_eq (Eq.symm (h s t he hi)))

lemma valid_broad (s t : Channel n) (x y) (ht : q.a≤q.t)
    (hx:x∈q.S) (hy:y∈q.S)
    (h : hit q.u (x:ZMod n) s) (e : hit q.t (y:ZMod n) t) :
    x∈(q.hand s t).src ∧ y∈(q.hand s t).dst ∧ y∈(q.hand s t).narrow :=
    ⟨mem_filter.2 ⟨hx,h⟩,mem_filter.2 ⟨hy,contained q.t q.a ht e⟩,
      mem_filter.2 ⟨hy,e⟩⟩

lemma premask (s t : Channel n) (x y) (f : ℝ→ℝ) (col : Vec)
    (h : x∈(q.hand s t).src) (e : y∈(q.hand s t).dst) (ht : y∈(q.hand s t).narrow) :
    q.atomTrue f col s t x y = f (q.d x y)*throttle q.S q.G q.a q.p.K x t q.z *
       divisor (zeta*q.tooth n x y)*(q.hand s t).incG q.botRow y*col y := by
    simp only [atomTrue,Grid.result,q.gate1,Grid.pre,h,e,ht,or_true,true_and,ite_true, if_true,
        Blob.val, Trio.eval,mainT]
    rw [show (q.rawplus t x).ts y=(q.d x y,zeta*q.tooth n x y) from (by
       simp [rawplus,raw,show y∈retain q.t q.S t from ht])]
    have he := q.hth x (fun y=>if y∈retain q.t q.S t then zeta*q.tooth n x y else 0) t
    change gate _ ((q.rawplus t x).rk _ _) = _ at he
    dsimp only [hand]; rw [he]

lemma tooth0 {x y} (hz:0<q.z) (h : q.d x y ≤ q.z/2) : q.tooth n x y=0 := by
  have e s t : q.bath (n:=n) s t x y=0 := by
    have e' : prep q.z (q.d x y)=0:=rising_bot (by linarith) h
    unfold bath Grid.result Grid.pre; split
    · simp only [prepT,mainT,Blob.val,Trio.eval,botRow,raw,e'] <;> ring
    · ring
  simp [tooth,two,atP,e,av_zero]

lemma row_fail {col} (h : Valid q col n) {x y : ℕ} (hy:y∈q.S) :
    atP q.t (↑y:ZMod n) (cost q.S q.G q.a q.p.K x q.z) ≤ 1/128 := by
  have ht := q.p.KOK
  have he:=h.lo
  apply gate_bound (lt_of_lt_of_le dp h.lo) h.entry h.nonneg h.row h.adm (mem_range.1 (h.adm hy))
  refine le_trans ?_ ht
  have h1 : 0< eta q.z := by have := dp; unfold eta; linarith
  have h2 : 0<eta delta:=by norm_num [eta,A,delta]
  gcongr; unfold eta; apply div_le_div_of_nonneg_right he; norm_num

lemma col_fail {col} (h : Valid q col n) {x y : ℕ} (hx:x∈q.S) (hy:y∈q.S)
    (e : col y ≠ 0) (t : Channel n) :
    atP q.u (↑x:ZMod n) (fun s=>q.lbad s t y) ≤ 1/128 := by
   by_cases he:q.sp=true
   · obtain ⟨h1,h2,H⟩:=h.sparse he
     let W:=rowhi q.S q.G q.a y
     have hm : (W.card:ℝ)*rate q.a ≤ limitJ q.p.J := H y hy e
     have hs (s) :
        (clim q.p+1:ℝ)*q.lbad s t y ≤ tally q.u W s := by
        unfold lbad; split
        · rw [mul_zero]; unfold tally; positivity
        · next hbad=>
           rw [mul_one]
           let g:=q.hand s t
           let f i:=g.witness q.botRow false i y
           have hn : 1/4 < rank g.src f (clim q.p) := by
              by_contra! hc
              apply hbad
              simp only [Grid.incG,hand,he,ite_true, if_true]
              exact shutoff_full hc
           have hk := (rank_gt (by norm_num)).1 hn
           have hw : (g.src.filter fun i=> 1/4 < f i) ⊆ retain q.u W s := by
              intro i hi; obtain ⟨hi,hv⟩:=mem_filter.1 hi
              obtain ⟨hi',hi''⟩:=mem_filter.1 (show i ∈ retain q.u q.S s from hi)
              refine mem_filter.2 ⟨mem_filter.2 ⟨hi',?_⟩,hi''⟩
              by_contra! hle
              have hz : q.d i y < 2*delta := (div_lt_iff₀ (rate_pos q.a)).2 hle
              refine ne_of_gt (lt_trans (show 0<(1/4:ℝ) by norm_num) hv) ?_
              unfold f Grid.witness Grid.pre; split
              · simp only [Blob.val,botRow,raw,Trio.eval,suppT,g,hand,h1,Bool.false_eq_true,
                   ite_false, if_false]
                rw [rising_bot (by norm_num [A]) (show q.d i y≤A/4 from by
                    unfold delta A at *; linarith)]
                ring
              · rfl
           have hu : clim q.p<(retain q.u W s).card := lt_of_lt_of_le hk (card_le_card hw)
           unfold tally
           exact_mod_cast hu
     have hp := tally_cond (S:=W) (fun i hi=>h.adm (mem_filter.1 hi).1) h.src
                     (j:=q.u) x (mem_range.1 (h.adm hx))
     have hu :
        (clim q.p+1:ℝ)*atP q.u (↑x:ZMod n) (fun s=>q.lbad s t y) ≤
          atP q.u (↑x:ZMod n) (tally q.u W) := by
        unfold atP; rw [← av_cmul]; exact av_mono (fun _=> hs _)
     have ha : rate q.u ≤ rate q.a := by unfold rate; gcongr; norm_num
     have H := clim_bound q.p
     have hq : 1+W.card*(32:ℝ)*rate q.u≤1+32*limitJ q.p.J := by
        nlinarith [mul_le_mul_of_nonneg_left ha (show 0≤(W.card:ℝ) by positivity)]
     apply le_of_mul_le_mul_left _ (show 0 < (clim q.p+1:ℝ) by positivity)
     linarith
   · simp [atP,lbad,hand,Grid.incG,he,av_zero]

set_option maxHeartbeats 1000000 in
lemma normalized_mean {col} (h : Valid q col n) {x y : ℕ} (hx:x∈q.S) (hy:y∈q.S)
    {f : ℝ→ℝ} (hf : ∀ x ≤ q.z,f x=0) :
    q.two x y (n:=n) (fun s t=> q.atomTrue f col s t x y) = f (q.d x y)*col y := by
   let b (s t : Channel n) := throttle q.S q.G q.a q.p.K x t q.z*(q.hand s t).incG q.botRow y
   let w := q.tooth n x y
   let p:=q.two x y b
   have ht : q.two x y (n:=n) (fun s t=> q.atomTrue f col s t x y)
        = p*(f (q.d x y)*col y*divisor (zeta*w)) := by
     unfold p two atP; rw [← av_mulc]
     simp_rw [← av_mulc]
     apply congrArg av; ext s; apply congrArg av; ext t
     let i := openP q.u (↑x:ZMod n) s
     let j := openP q.t (↑y:ZMod n) t
     obtain ⟨a,a',a''⟩:= q.valid_broad i j x y h.tok hx hy (hit_open ..) (hit_open ..)
     change q.atomTrue f col i j x y=b i j*_
     rw [q.premask i j x y f col a a' a'']
     unfold b w; ring
   rw [ht]
   by_cases hg:f (q.d x y)=0
   · rw [hg]; ring
   by_cases he:col y=0
   · rw [he]; ring
   have hh:w=p := by
     have he' : prep q.z (q.d x y)=1 := by
       have H := lt_of_not_ge (show ¬ q.d x y ≤ q.z from fun h=>hg (hf _ h))
       have e:=lt_of_lt_of_le dp h.lo
       exact rising_top (by linarith) (by linarith)
     apply two_rw
     intro s t hk ht
     obtain ⟨a,a',-⟩:= q.valid_broad s t x y h.tok hx hy hk ht
     rw [q.base_bath s t x y a a',he',one_mul]
   have hu : 1/2 ≤ p := by
     let v (t : Channel n) := cost q.S q.G q.a q.p.K x q.z t
     have hm s t : 1-v t-q.lbad s t y ≤ b s t := by
       obtain ⟨a1,a2⟩:= (q.hand s t).incG_bounds q.botRow y
       let w:=throttle q.S q.G q.a q.p.K x t q.z
       obtain ⟨a3,a4⟩:= (show in01 w from gate_mem ..)
       have hw : 0≤b s t:=mul_nonneg a3 a1
       unfold lbad v cost
       split <;> split <;> simp_all [b] <;> linarith
     let u:=q.two x y (fun s t=>1-v t-q.lbad s t y)
     have hz:u≤p:=q.two_mono fun s t _ _=>hm s t
     have hrv:= q.row_fail h (x:=x) hy
     have hcv (t) := q.col_fail h hx hy he t
     have hh : 1/2≤u := by
        unfold u two atP
        rw [av_swap]
        simp only [av_sub,av_const]
        have hl :
            av (fun t:pc n q.t=> atP q.u (↑x:ZMod n)
                 (fun s=>q.lbad s (openP q.t (↑y:ZMod n) t) y)) ≤ 1/128 := by
           refine le_trans (b:=av (fun _ :pc n q.t=>1/128)) (av_mono fun i=>hcv _) ?_
           rw [av_const]
        dsimp only [atP] at hl hrv; unfold v
        linarith
     linarith
   have hz:= q.tooth_mem (n:=n) x y |>.2
   change w≤1 at hz
   have hw : den (zeta*w)=p := by
      have h1:= mul_le_mul_of_nonneg_left hu (le_of_lt zp)
      have h2:= mul_le_mul_of_nonneg_left hz (le_of_lt zp)
      unfold den clip
      rw [max_eq_right (by rw [hh]; linarith),min_eq_right (by linarith),hh]
      field_simp [ne_of_gt zp]
   rw [divisor,hw]
   field_simp [ne_of_gt (show 0<p by linarith)]

end Ask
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
lemma ht_sub (v w c) : ht (v-w) ≤ c ↔ near c v w := by simp [ht,near]

lemma suit_rk {S b v w} (h:suit S b v w) (K : ℕ) :
    |v.rk S K-w.rk S K|≤b :=
   maxnear (rank_lip (le_trans (abs_nonneg _) h.1) (fun i hi=>(h.2 i hi).1)) h.1
lemma suit_val {t C f S b v w} (h:TS t C f) (e:suit S b v w) (K) {i} (hi:i∈S) :
   |fourth (v.val S K f i)-fourth (w.val S K f i)|≤3*C^3*b :=
   h.comparison (e.2 i hi).1 (suit_rk e K) (e.2 i hi).2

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

lemma perturb (v : Blob) (i) : near (6*p.U v) ((p.push v).ts i) (v.ts i) := by
   have h:=p.U_nn v; obtain ⟨h2,h3,h4⟩:=p.Z_w v
   rcases le_total (3*p.U v) (ht (v.ts i)) with hh|hh
   · rw [p.offbase hh]; exact near_self (by linarith)
   obtain ⟨a1,a2⟩:=max_le_iff.mp hh
   obtain ⟨a,b⟩:=p.middle (v:=v) (i:=i)
   unfold near Between at *
   rw [abs_le] at a1 a2; rw [abs_le,abs_le]
   grind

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

end
end ExactDerandomization.Buf

end

section

/-! Compression remaining stationary on a nearly nonnegative reference array. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

lemma smallp : 0<At.small := by norm_num [At.small,delta,A]
lemma mistp : 0< mist := by have :=smallp; unfold mist; linarith
lemma mist1 : mist<1 := by norm_num [mist,At.small,delta,A]
lemma mist_eta {theta} (h : delta≤theta) : mist < eta theta := by
  unfold mist At.small eta; unfold delta A at *; linarith
lemma mist_shut {theta} (h : delta≤theta) : 3*mist<theta/8 := by
  have := mist_eta h; have he:=dp; unfold eta at *; linarith

namespace Params
variable (p : Params)
lemma still_calm {v} (h : Calm p.S v) : Calm p.S (p.push v) := by
   refine ⟨p.Z_nn v,(p.Z_w v).2.2,fun i hi=>?_⟩
   obtain ⟨hl,ht⟩:= h.2.2 i hi
   obtain ⟨⟨hx,hy⟩,hg,hg'⟩:=p.middle (v:=v) (i:=i)
   have he := p.Z_nn v; have hp:=mistp
   rw [abs_le] at ht ⊢
   grind

lemma toprank {q : ℝ} {v} (he:0≤q) (hh:v.rk p.S p.K≤q) (hz:p.Z v ≤ q) :
    (p.push v).rk p.S p.K≤q := by
  have hc : rank p.S (fun i=>(v.ts i).1) p.K ≤ q :=
     le_trans (le_max_left ..) hh
  unfold Blob.rk
  apply max_le _ hz
  by_contra! h
  have ht := (rank_gt he).1 h
  have he1 := (rank_gt (K:=p.K) (f:=fun i=>(v.ts i).1) (s:=p.S) he).not.mpr
  have hi : (p.S.filter fun i=>q<((p.push v).ts i).1) ⊆ p.S.filter (fun i=>q<(v.ts i).1) := by
    intro i hg; obtain ⟨hj,hk⟩:=mem_filter.mp hg
    obtain ⟨hx,hy⟩:=(p.middle (i:=i) (v:=v)).1
    exact mem_filter.mpr ⟨hj,by grind⟩
  exact not_lt_of_ge hc ((rank_gt he).mpr (lt_of_lt_of_le ht (card_le_card hi)))

lemma hold_U {q v} (h: Calm p.S v) (hq: mist≤ q) (he:v.rk p.S p.K ≤ q)
    (hs : p.rho ≤ mist) (hk : p.K≤p.n) : p.U v ≤ q := by
   have hq0 : 0 ≤ q := by linarith [mistp]
   have hb : v.base ≤ q := le_trans (le_max_right ..) he
   have hp : rank p.S (fun i=>(v.ts i).1) p.K ≤ q := le_trans (le_max_left ..) he
   have hh : rank p.S (fun i=>ht (v.ts i)) p.n ≤ q := by
     by_contra! e
     have he := lt_of_le_of_lt hk ((rank_gt hq0).1 e)
     have ht : p.S.filter (fun i=>q<ht (v.ts i)) ⊆ p.S.filter (fun i=>q<(v.ts i).1) := by
       intro i hi; obtain ⟨h1,h2⟩:=mem_filter.1 hi
       obtain ⟨hy,hz⟩:=h.2.2 i h1
       apply mem_filter.2 ⟨h1,?_⟩; unfold ht at h2; grind
     exact not_lt_of_ge hp ((rank_gt hq0).2 (lt_of_lt_of_le he (card_le_card ht)))
   unfold U; grind
lemma hold_Z {q v} (h:v.rk p.S p.K ≤ q) (he:p.U v≤q) :
    p.Z v≤q := by unfold Z; grind

lemma raising_rank {q : ℝ} {v : Blob} (h:Calm p.S v) (hz:0<q)
    (he:q≤v.rk p.S p.K) (hq:q≤4) : q≤(p.push v).rk p.S p.K := by
   rcases le_total q (p.Z v) with hb|hb
   · exact le_trans hb (le_max_right ..)
   by_contra! hc
   have hh : p.Z v < q := lt_of_le_of_lt (le_max_right ..) hc
   have hh1 : 3*p.U v < q := by unfold Z at hh; grind
   have htt : v.base < q :=
      lt_of_le_of_lt ((p.U_old h.2.1).trans (p.Z_w v).1) hh
   have he1 : q ≤ rank p.S (fun i=>(v.ts i).1) p.K := by unfold Blob.rk at he; grind
   have hs := (rank_ge hz).1 he1
   have hx : p.S.filter (fun i=>q≤(v.ts i).1) ⊆ p.S.filter (fun i=>q≤((p.push v).ts i).1) := by
      intro i hi; obtain ⟨h1,h2⟩:=mem_filter.mp hi
      have h3 : 3*p.U v≤ht (v.ts i) := by unfold ht; grind
      apply mem_filter.mpr ⟨h1,?_⟩; rw [p.offbase h3]; exact h2
   have hu : q ≤ (p.push v).rk p.S p.K :=
     le_trans ((rank_ge hz).mpr (lt_of_lt_of_le hs (card_le_card hx))) (le_max_left ..)
   linarith

lemma same {theta C v f r} (h : TS theta C f) (ht:0<theta)
    (he : f.row (v.rk p.S p.K)=f.row ((p.push v).rk p.S p.K))
    (hs : 3*r ≤ theta/8) (hx : p.U v ≤ r) (i) :
    v.val p.S p.K f i = (p.push v).val p.S p.K f i := by
  rcases le_total (3*p.U v) (Buf.ht (v.ts i)) with h1|h1
  · unfold Blob.val Trio.eval; rw [p.offbase h1,he]
  have hp := (p.Z_w v).2.1
  have h2:= (p.middle (i:=i) (v:=v)).1.2
  have h3 : (v.ts i).1 ≤ theta/8 := by unfold Buf.ht at *; grind
  have h4 : ((p.push v).ts i).1 ≤ theta/8 := by grind
  unfold Blob.val Trio.eval
  rw [h.shut _ h3,h.shut _ h4]; ring

lemma motionless {theta C f} (h : TS theta C f) (ht:delta≤theta) (hc:theta≤1)
    {v} (hv:Calm p.S v) (hz:p.rho≤ mist) (hk:p.K≤p.n) (i) :
    (p.push v).val p.S p.K f i=v.val p.S p.K f i := by
  have ht0 : 0<theta := dp.trans_le ht
  let q := v.rk p.S p.K
  rcases le_total q mist with hq|hq
  · have hu:=p.hold_U hv le_rfl hq hz hk
    have hZ := p.toprank (le_of_lt mistp) hq (p.hold_Z hq hu)
    have H := le_of_lt (mist_eta ht)
    apply Eq.symm (p.same h ht0 _ (le_of_lt (mist_shut ht)) hu i)
    rw [h.full _ (le_trans hq H),h.full _ (le_trans hZ H)]
  rcases le_total q 4 with hh|hh
  · have hu := p.hold_U hv hq le_rfl hz hk
    have h0 : 0<q := lt_of_lt_of_le mistp hq
    have h1 : (p.push v).rk p.S p.K=q := le_antisymm
      (p.toprank h0.le le_rfl (p.hold_Z le_rfl hu)) (p.raising_rank hv h0 le_rfl hh)
    have hL : f.row (v.rk p.S p.K)=f.row ((p.push v).rk p.S p.K) := by rw [h1]
    rcases le_total (theta/40) q with h2|h2
    · unfold Blob.val Trio.eval; rw [h1,h.off _ h2]; ring
    · exact Eq.symm (p.same h ht0 hL (by linarith : 3*q ≤ theta/8) hu i)
  have h1 := p.raising_rank hv (by norm_num : (0:ℝ)<4) hh le_rfl
  unfold Blob.val Trio.eval
  have h2 : theta/40 ≤ 4 := by linarith
  rw [h.off _ (h2.trans h1),h.off (v.rk p.S p.K) (h2.trans hh)]; ring

end Params

/-- Positions with their first entry below mist are below sensitivity.
Drop them to compare only the other positions. -/
lemma trim_safe {theta C f} (h : TS theta C f) (ht: delta ≤ theta)
    (S F : Domain) {v:Blob} (he:v.base≤ mist)
    (hh : ∀ i∈S,i∉F → (v.ts i).1≤ mist) (K) {i} (hi:i∈S) :
    v.val S K f i=(trim F v).val S K f i := by
   let w:= trim F v
   have hu (q : ℝ) (hz:mist ≤ q) :
      q<v.rk S K ↔ q<w.rk S K := by
     have hg := lt_of_lt_of_le mistp hz
     have hs : (S.filter fun i=>q<(v.ts i).1) = S.filter (fun i=>q<(w.ts i).1) := by
        ext i; unfold w trim; by_cases hi:i∈F
        · simp [hi]
        by_cases he:i∈S
        · have hx : (v.ts i).1≤q:=(hh i he hi).trans hz; simp [hi,not_lt_of_ge hx,not_lt_of_ge hg.le]
        · simp [he]
     unfold Blob.rk
     have h1 : v.base ≤ q := he.trans hz
     have h2 : w.base ≤ q := hg.le
     rw [lt_max_iff,lt_max_iff,rank_gt hg.le,rank_gt hg.le,hs]
     grind
   have ht0 := le_of_lt (mist_eta ht)
   have hw : f.row (v.rk S K)=f.row (w.rk S K) := by
      by_cases hp: mist<v.rk S K
      · have hh1 := (hu mist le_rfl).1 hp
        have hr : v.rk S K=w.rk S K := by
          rcases lt_trichotomy (v.rk S K) (w.rk S K) with hs|hs|hs
          · exact False.elim (lt_irrefl _ ((hu _ hp.le).mpr hs))
          · exact hs
          · exact False.elim (lt_irrefl _ ((hu _ hh1.le).mp hs))
        rw [hr]
      have hh1 : w.rk S K≤ mist:=le_of_not_gt (fun e=> hp ((hu mist le_rfl).2 e))
      rw [h.full _ ((le_of_not_gt hp).trans ht0),h.full _ (hh1.trans ht0)]
   by_cases hb:i∈F
   · unfold Blob.val Trio.eval; rw [hw]
     simp only [w,trim,ite_eq_left hb]
   have hp : mist≤theta/8 := by linarith [mistp,mist_shut ht]
   unfold Blob.val Trio.eval
   rw [h.shut _ (le_trans (hh i hi hb) hp),h.shut _ (show ((trim F v).ts i).1≤theta/8 from ?_)]
   · ring
   simp only [trim,hb,ite_false, if_false]; change 0≤_
   linarith [mistp]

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
lemma total_enter (i x : ℕ) :
    (r.enter i).ts x=r.pile (i+1) x+r.loss i x := by
   simp only [enter,shifted,pile,loss,Pi.add_apply,Pi.sub_apply]
   abel
lemma iter_loss (i x) :
    r.loss (i+1) x=r.loss i x+((r.mid (i+1)).ts x-(r.enter i).ts x) := by
   rw [r.total_enter]; unfold loss; simp only [Pi.sub_apply]; abel

lemma epi_nn (i x) : 0 ≤ r.epi i x := le_min zero_le_one (le_trans (abs_nonneg _) (le_max_right ..))
lemma bad_epi (i) {x} (h:x∈r.S) : r.epi i x ≤ r.bad i := by
   obtain he|he:=(r.epi_nn i x).eq_or_lt
   · rw [← he]; apply rank_nn
   · apply (rank_ge he).2
     exact card_pos.mpr ⟨x,mem_filter.2 ⟨h,le_rfl⟩⟩
lemma bad_nn (i) : 0 ≤ r.bad i := rank_nn ..

lemma base_mid (i) : 0≤(r.mid i).base ∧ (r.mid i).base≤4 := by
  cases i with
  | zero=>simp [mid]
  | succ i=>exact ⟨Params.Z_nn ..,(Params.Z_w ..).2.2⟩
lemma dust_nn (h:r.Good) {i} (he:i ≤ r.L) : 0 ≤ r.dust i :=
   sum_nonneg fun j hj=>mul_nonneg (by norm_num) (le_of_lt (h.pos _ (lt_of_lt_of_le (mem_range.1 hj) he)))
lemma rain_nn (h:r.Good) {i} (he:i ≤ r.L) : 0 ≤ r.rain i :=
   sum_nonneg fun j hj=>by
      have ha:=h.pos _ (lt_of_lt_of_le (mem_range.1 hj) he)
      have he:=r.bad_nn j; have hs:=smallp
      positivity
lemma dust_le (h:r.Good) {i} (he:i ≤ r.L) : r.dust i≤ small := by
   apply le_trans _ h.tiny; unfold dust
   exact sum_le_sum_of_subset_of_nonneg (range_mono he) fun j hj _=>
      mul_nonneg (by norm_num) (h.pos _ (mem_range.1 hj)).le
lemma dust_next (i) : r.dust (i+1)=r.dust i+6*r.rho i := sum_range_succ ..
lemma rain_next (i) : r.rain (i+1)=r.rain i+24/small*r.rho i*r.bad i :=
   sum_range_succ ..

lemma rho_dust (h:r.Good) {i} (he:i < r.L) : 6*r.rho i≤ small := by
   have hh := r.dust_le h (i:=i+1) he
   have hl := r.dust_nn h he.le
   rw [r.dust_next] at hh; linarith
lemma rho_mist (h:r.Good) {i} (he:i < r.L) : r.rho i ≤ mist := by
  have ht:=h.pos i he; have hu := r.rho_dust h he
  unfold Buf.mist; linarith

lemma literal (h:r.Good) {i x} (he:x∈r.S) (hx:r.bad i < 1) :
   |(r.pile (i+1) x).1-(r.aim x).1|≤(1+(r.aim x).1)*r.bad i ∧
   |(r.pile (i+1) x).2-(r.aim x).2| ≤ r.bad i := by
   have hg:=r.bad_epi i he
   dsimp only [epi] at hg
   have hs: 0<1+(r.aim x).1 := by linarith [h.target_nn _ he]
   constructor
   · rw [mul_comm]; apply (div_le_iff₀ hs).1; grind
   · grind

/-- preloss biggest bound, until the first overflow -/
lemma pre_head (h:r.Good) {i} (hh:i ≤ r.L) (hp:r.pre i) :
   (r.mid i).base ≤ r.dust i ∧ ∀ x∈r.S, ht (r.loss i x) ≤ r.dust i := by
   induction i with
   | zero=>simp [mid,dust,ht,loss,pile]
   | succ i ih=>
     obtain ⟨hb,hx⟩:= ih (by omega) (fun j hj=>hp j (by omega))
     have he : (r.pm i).U (r.enter i) ≤ r.rho i :=
        le_of_not_gt (hp i (Nat.lt_add_one _))
     rw [r.dust_next]
     constructor
     · rw [r.mid_succ]; change (r.pm i).Z _≤_
       have hp : 0 ≤ r.rho i := (h.pos _ hh).le
       have hh1:= ((r.pm i).Z_w (r.enter i)).2.1
       have hh2:=r.dust_nn h (i:=i) (by omega)
       linarith
     · intro x hi
       have hp := hx x hi
       rw [r.iter_loss]
       apply (ht_add ..).trans
       apply add_le_add hp
       rw [r.mid_succ]
       apply (ht_sub ..).2
       exact near_le (Params.perturb ..) (by linarith)

/-- At a significant position changed during preloss, the prefix made
definite relative error. -/
lemma flag (h:r.Good) {i x} (hi:i < r.L) (hp:r.pre i) (hx:x∈r.S)
    (hs:¬r.overflow i) (hh:4*small≤(r.aim x).1)
    (he : (r.mid (i+1)).ts x ≠ (r.enter i).ts x) :
    small/4 ≤ r.bad i := by
  let p:=r.enter i
  let z:=r.aim x
  let w:=r.pile (i+1) x
  have hv : ht (p.ts x) <3*r.rho i := by
    by_contra! hl
    exact he ((r.pm i).offbase (v:=p) (by
      have e : (r.pm i).U p ≤ r.rho i:=le_of_not_gt hs
      linarith))
  have hl:= le_trans ((r.pre_head h hi.le hp).2 x hx) (r.dust_le h hi.le)
  have hk:= r.rho_dust h hi
  have h0 := (r.total_enter i x)
  have h1 : w.1≤ 2*small := by
    have hu : |(p.ts x).1|≤ht (p.ts x):=le_max_left ..
    have htt : p.ts x=w+r.loss i x:=h0
    obtain ⟨hy,hx'⟩ :=abs_le.1 (le_trans (show |(r.loss i x).1|≤Buf.ht (r.loss i x) from le_max_left ..) hl)
    rw [htt] at hu hv; simp only [Prod.fst_add] at hu
    have hf := le_abs_self (w.1+(r.loss i x).1)
    linarith [smallp]
  refine le_trans ?_ (r.bad_epi i hx)
  apply le_min
  · have :=mist1; unfold mist at *; linarith
  apply le_trans _ (le_max_left ..)
  change small/4≤ |w.1-z.1|/(1+z.1)
  have hz1: 4*small≤z.1:= hh
  have hp : 0< z.1 := by linarith [smallp]
  have hl1 : small ≤ 1 := by linarith [show 10*small<1 from mist1]
  rw [le_div_iff₀ (by linarith)]
  unfold small delta A at *; linarith [neg_le_abs (w.1-z.1)]

lemma pre_marks (h:r.Good) {i} (hh:i ≤ r.L) (hp:r.pre i) {x} (hx:x∈r.S)
    (he:4*small≤(r.aim x).1) :
    ht (r.loss i x) ≤ r.rain i := by
   induction i with
   | zero=>simp [ht,rain,loss,mid,pile]
   | succ i ih=>
     have hz : r.pre i:=fun j hj=>hp _ (by omega)
     have he1:=ih (by omega) hz
     have hs : ¬r.overflow i:=hp _ (by omega)
     rw [r.iter_loss,r.rain_next]
     apply le_trans (ht_add ..)
     apply add_le_add he1
     have h0:= h.pos i hh
     by_cases hn : (r.mid (i+1)).ts x=(r.enter i).ts x
     · rw [hn, sub_self]
       have hb := r.bad_nn i; have hh := smallp
       simp [ht] <;> positivity
     have hf:=r.flag h hh hz hx hs he hn
     have h2 : (r.pm i).U (r.enter i) ≤ r.rho i := le_of_not_gt hs
     apply le_trans (b:=6*r.rho i)
     · rw [r.mid_succ, ht_sub]; exact near_le (Params.perturb ..) (by linarith)
     · have hp:=smallp
       rw [div_mul_eq_mul_div,div_mul_eq_mul_div, le_div_iff₀ hp]
       have :=mul_le_mul_of_nonneg_left hf h0.le; unfold small delta A at *; linarith

lemma start_calm (h:r.Good) {i} (he : i ≤ r.L) (hp:r.pre i) :
    Calm r.S (r.corrected i) := by
   refine ⟨(r.base_mid i).1,(r.base_mid i).2,fun j hj=>?_⟩
   have hh := h.target_nn j hj; have hz := h.target_s j hj
   have hl := r.pre_head h he hp |>.2 j hj
   obtain ⟨h1,h2⟩:=max_le_iff.mp (le_trans hl (r.dust_le h he))
   simp only [corrected,Pi.add_apply,Prod.fst_add,Prod.snd_add]
   have hu:= (abs_le.mp h1).1
   have hp:=smallp
   constructor
   · unfold mist; linarith
   · refine le_trans (abs_add_le ..) ?_
     unfold zeta at hz; unfold mist; unfold small delta A at *; linarith

lemma rain_effect {theta C f} (h:r.Good) (he:TS theta C f) (hz:delta≤theta)
    {i} (hi : i ≤ r.L) (hp:r.pre i) {x} (hx:x∈r.S) :
    |fourth ((r.corrected i).val r.S r.K f x)-fourth (r.origin.val r.S r.K f x)| ≤
         3*C^3*r.rain i := by
   let F:=r.S.filter fun x=> 4*small≤(r.aim x).1
   have hh (x) (hx:x∈r.S) (he:x∉F) : (r.aim x).1< 4*small :=
         lt_of_not_ge fun hn=> he (mem_filter.2 ⟨hx,hn⟩)
   have hk := r.pre_head h hi hp
   have hv:=r.dust_le h hi; have hs:=smallp
   have he1 (j) (he:j∈r.S) : ht (r.loss i j)≤ small := le_trans (hk.2 _ he) hv
   have HF : suit r.S (r.rain i) (trim F (r.corrected i)) (trim F r.origin) := by
      have h0 :=r.rain_nn h hi
      refine ⟨by simp [trim,h0],fun j hj=>?_⟩
      by_cases hb:j∈F
      · simp only [trim,hb,ite_true, if_true,corrected,origin]
        rw [← ht_sub]; simp only [Pi.add_apply,add_sub_cancel_left]
        exact r.pre_marks h hi hp hj (mem_filter.1 hb).2
      simp only [trim,hb,ite_false, if_false]; exact near_self h0
   rw [trim_safe he hz _ F (v:=r.corrected i) ?_ ?_ _ hx,trim_safe he hz _ F (v:=r.origin) ?_ ?_ _ hx]
   · refine suit_val he HF _ hx
   · exact show 0≤ mist from mistp.le
   · intro i hj hi
     have := hh i hj hi; change (r.aim i).1≤ mist
     unfold mist; linarith
   · change (r.mid i).base≤ mist; unfold mist; linarith [hk.1]
   · intro j hj hi
     change ((r.aim+r.loss i) j).1≤ mist
     simp only [Pi.add_apply,Prod.fst_add]
     have h2 := le_trans (le_trans (le_abs_self _) (show |(r.loss i j).1|≤ht (r.loss i j) from le_max_left ..)) (he1 j hj)
     unfold mist; linarith [hh j hj hi]

end Run
end
end ExactDerandomization.Buf

end

section

namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

lemma Blobext {v w : Blob} (h:v.base=w.base) (g:∀ i,v.ts i=w.ts i) : v=w := by
   cases v; cases w
   simp only [Blob.mk.injEq]; exact ⟨h,funext g⟩

lemma tower_struck {F L v} (h:tall F L v) (hh:0≤L) :
    struck L (ears F L v)=struck L v := by
   refine Blobext (v:=struck L (ears F L v)) (w:=struck L v) rfl ?_
   intro i
   unfold struck ears
   by_cases hi:i∈F
   · have hv:=h i hi
     have h1 : -L ≤ (v.ts i).1 := by linarith
     have h2 : sat L (v.ts i).1=L:=by unfold sat clip; grind
     have hs : sat L L=L := sat_id (le_of_eq (abs_of_nonneg hh))
     simp [clp,h2,hi,hs]
   simp [hi]
lemma towering {F L v} (h:tall F L v) (hh : 12≤L) (p : Params)
    {i} (hi:i∈F) : (p.push v).ts i=v.ts i := by
  apply p.offbase
  have hu:=p.U_four v
  have hv := h i hi
  unfold ht; grind
lemma tower_push {F L v} (h:tall F L v) (hh:12≤L) (hv:v.base≤4) (p : Params) :
    p.push (ears F L v)=ears F L (p.push v) := by
   let u:=ears F L v
   have h0:=tower_struck h (by linarith)
   have hb : u.base ≤4:=hv
   have heZ : p.Z u=p.Z v := calc
      _ = _ := (strike_Z p u _ hh hb).symm
      _ = p.Z v := by change p.Z (struck L (ears F L v))=p.Z v; rw [h0,strike_Z p v _ hh hv]
   have heU : p.U u=p.U v := calc
      _ = _ := (strike_U p u L (by linarith)).symm
      _ = p.U v := by change p.U (struck L (ears F L v))=p.U v; rw [h0,strike_U p v L (by linarith)]
   have ht:tall F L u:= by intro i hi; simp [u,ears,hi]
   apply Blobext heZ
   intro i; change (p.push u).ts i=_
   by_cases hi:i∈F
   · rw [towering ht hh _ hi]
     simp only [u,ears,hi,ite_true, if_true,towering h hh _ hi]
   have hg : u.ts i=v.ts i:=by simp [u,ears,hi]
   change (p.push u).ts i = if _ then _ else _
   rw [ite_eq_right hi]
   dsimp only [Params.push]
   rw [heZ,heU,hg]
lemma tower_val {F L v theta C f} (h:tall F L v) (hh:12≤L)
    (hv:v.base≤4) (hs:TS theta C f) (he:C≤L) (S K i) :
    (ears F L v).val S K f i=v.val S K f i := by
   have hh1 : v.base≤L:= by linarith
   rw [← strike_val hs S K i L he (show (ears F L v).base≤L from hh1),tower_struck h (by linarith),
        strike_val hs S K i L he hh1]

namespace Run
variable (r : Run)
lemma steady_zero (j) : r.steady j j=r.corrected j := by cases j <;> simp [steady]
lemma steady_push {i j} (he : j≤ i) :
    r.steady j (i+1) = (r.pm i).push (r.steady j i) := by rw [steady,ite_eq_left he]

lemma still_here_c (h:r.Good) {i j} (hi : j≤ i) (hj:i ≤ r.L) (hp:r.pre j) :
    Calm r.S (r.steady j i) := by
   induction i,hi using Nat.le_induction with
   | base=> rw [r.steady_zero]; exact r.start_calm h hj hp
   | succ i hi ih=> rw [r.steady_push hi]; exact (r.pm i).still_calm (ih (by omega))

lemma still_here {theta C f} (h:r.Good) (ht:TS theta C f) (hs: delta≤theta)
    (hh:theta≤1) {j i} (hi:j≤ i) (he:i ≤ r.L) (hp:r.pre j) (x) :
    (r.steady j i).val r.S r.K f x=(r.corrected j).val r.S r.K f x := by
  induction i,hi using Nat.le_induction with
  | base=>rw [r.steady_zero]
  | succ i hi ih=>
    have ht1:=ih (by omega)
    rw [r.steady_push hi, ← ht1]
    exact (r.pm i).motionless ht hs hh (r.still_here_c h hi (by omega) hp)
             (r.rho_mist h he) (h.cap i he) x

lemma still_hi (h:r.Good) {j i B} (hi:j≤ i) (he:i ≤ r.L) (hp:r.pre j) (hh:12≤B) :
    tall (r.wide B) B (r.steady j i) := by
  induction i,hi using Nat.le_induction with
  | base=>
    rw [r.steady_zero]; intro i hi
    obtain ⟨ha,hb⟩:=mem_filter.1 hi
    have he1:= le_trans ((r.pre_head h he hp).2 i ha) (r.dust_le h he)
    have hp := show small ≤ 1 from by linarith [show 10*small<1 from mist1]
    have hs := (abs_le.1 (max_le_iff.mp he1).1).1
    simp only [corrected,Pi.add_apply,Prod.fst_add]
    linarith
  | succ i hi ih=>
    rw [r.steady_push hi]
    intro t ht; rw [towering (ih (by omega)) hh _ ht]
    exact ih (by omega) t ht

lemma enter_tall (h:r.Good) {j i B} (hi : j≤ i) (he:i < r.L) (hp:r.pre j)
    (hh:12 ≤ B) (hm:r.Mild j) :
    tall (r.wide B) B (r.enter i) ∧ ∀ x∈r.wide B,r.loss i x=r.loss j x := by
   have up (k) (hs:j≤k) (hi:k < r.L) {x} (hx:x∈r.wide B) (ht:r.loss k x=r.loss j x) :
       B ≤ ((r.enter k).ts x).1 := by
      obtain ⟨ha,hb⟩:=mem_filter.1 hx
      have hL := le_trans ((r.pre_head h (i:=j) (by omega) hp).2 x ha) (r.dust_le h (by omega))
      have h0 := hm k hs hi
      have hl:= r.literal h (i:=k) ha (by linarith)
      have h1 := show small≤1 from by linarith [show 10*small<1 from mist1]
      have hz := (abs_le.mp hl.1).1
      rw [r.total_enter,ht]
      have hv := (abs_le.mp (max_le_iff.mp hL).1).1
      simp only [Prod.fst_add]
      nlinarith [mul_le_mul_of_nonneg_left h0 (show 0≤(1+(r.aim x).1) from by linarith)]
   induction i,hi using Nat.le_induction with
   | base=> exact ⟨fun _ hx=> up j le_rfl he hx rfl,fun _ _=>rfl⟩
   | succ i hi ih=>
     obtain ⟨ha,hb⟩:=ih (by omega)
     have hc (x) (hx:x∈r.wide B) : r.loss (i+1) x=r.loss j x := by
        rw [r.iter_loss, r.mid_succ,towering ha hh _ hx,sub_self,add_zero,hb x hx]
     exact ⟨fun x hx=>up (i+1) (by omega) he hx (hc x hx),hc⟩

end Run
end
end ExactDerandomization.Buf

end

section

/-! Comparison using the relative prefix errors, beginning at group j. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

lemma blast_add (F i x y) : blast F i (x+y)=blast F i x+blast F i y := by
   by_cases h:i∈F <;> simp [blast,h]
lemma blast_sub (F i x y) : blast F i (x-y)=blast F i x-blast F i y := by
   by_cases h:i∈F <;> simp [blast,h]
lemma hooded {F L v w i} :
    (ears F L v).ts i - (ears F L w).ts i = blast F i (v.ts i-w.ts i) := by
   by_cases h:i∈F
   · simp [ears,h,blast]
   · simp [ears,h,blast]

namespace Run
variable (r : Run)

lemma hood_at (h:r.Good) {j B i} (he : j≤ i) (hi : i < r.L)
    (hh:12≤B) (hm:r.Mild j) {x} (hx:x∈r.S) :
    ht (blast (r.wide B) x (r.pile (i+1) x-r.aim x)) ≤ wideK B*r.bad i := by
   have hb:= hm i he hi
   obtain ⟨hp,hq⟩:= r.literal h (i:=i) hx (by linarith)
   have hr:=r.bad_nn i
   have ht1 : r.bad i ≤ wideK B*r.bad i := by unfold wideK; nlinarith
   by_cases hz:x∈r.wide B
   · unfold blast; rw [ite_eq_left hz]; change max |(0:ℝ)| |_-_| ≤ _
     rw [max_le_iff]
     exact ⟨by rw [abs_zero]; linarith,hq.trans ht1⟩
   have hu : (r.aim x).1≤4*B := le_of_not_gt fun e=>hz (mem_filter.2 ⟨hx,e⟩)
   unfold blast; rw [ite_eq_right hz,ht_sub]
   exact ⟨hp.trans (mul_le_mul_of_nonneg_right (by unfold wideK; grind) hr),hq.trans ht1⟩

lemma hood_prev (h:r.Good) {j B i} (he : j≤ i) (hi : i+1 < r.L)
    (hh:12≤B) (hm:r.Mild j) {x} (hx:x∈r.S) :
    ht (blast (r.wide B) x (r.inc (i+1) x)) ≤ wideK B*(r.bad i + r.bad (i+1)) := by
   have hd : r.inc (i+1) x=(r.pile (i+1+1) x-r.aim x)-(r.pile (i+1) x-r.aim x) := by

      rw [show r.pile (i+1+1) x=r.pile (i+1) x+r.inc (i+1) x from rfl]; abel
   have hp := r.hood_at h he (by omega) hh hm hx
   have hv := r.hood_at h (i:=i+1) (by omega) hi hh hm hx
   have hg := near_sub ((ht_near ..).1 hv) ((ht_near ..).1 hp)
   rw [hd, blast_sub,add_comm (r.bad i),mul_add]
   exact (ht_near ..).2 (by simpa only [sub_zero] using hg)

lemma hood_init (h:r.Good) {j B} (he : j < r.L) (hh:12≤B) (hm:r.Mild j) :
    suit r.S (wideK B*r.bad j)
      (ears (r.wide B) B (r.enter j))
      (ears (r.wide B) B (r.steady j j)) := by
   rw [r.steady_zero]; have hb:=r.bad_nn j
   have hK : 0<wideK B := by unfold wideK; linarith
   refine ⟨?_,fun x hx=>?_⟩
   · change |(r.mid j).base-(r.mid j).base| ≤ _
     simp <;> positivity
   · rw [← ht_sub,hooded,r.total_enter]
     simp only [corrected,Pi.add_apply,add_sub_add_right_eq_sub]
     exact r.hood_at h le_rfl he hh hm hx

lemma hood_link {j B v w b c i} (_:i=j)
    (h : suit r.S b (ears (r.wide B) B v) (ears (r.wide B) B w))
    (hc:0 ≤ c) (e : ∀ x∈r.S,ht (blast (r.wide B) x (r.inc i x)) ≤ c) :
    suit r.S (b+c) (ears (r.wide B) B (r.shifted i v))
                                  (ears (r.wide B) B w) := by
  refine ⟨le_trans h.1 (by linarith),fun x hx=>?_⟩
  have hs:= (ht_sub ..).mpr (h.2 x hx)
  rw [hooded] at hs
  rw [← ht_sub,hooded]
  simp only [shifted,Pi.add_apply]
  rw [show v.ts x+r.inc i x-w.ts x=(v.ts x-w.ts x)+r.inc i x by abel,blast_add]
  exact le_trans (ht_add ..) (add_le_add hs (e x hx))

lemma cloud_adj {i j} (_:j≤ i) :
   (∑ k ∈ Ico j (i+1),(32:ℝ)^(i+1-k)*r.bad k) = 32*r.cloud j i := by
  unfold cloud; rw [mul_sum]
  apply sum_congr rfl; intro k hk
  have he : i+1-k=i-k+1 := by obtain ⟨a,b⟩:=mem_Ico.mp hk; omega
  rw [he,pow_succ]; ring
lemma cloud0 (j) : r.cloud j j=r.bad j := by simp [cloud]
lemma cloud_step {j i} (h : j≤ i) : r.cloud j (i+1)=32*r.cloud j i+r.bad (i+1) := by
   rw [cloud,sum_Ico_succ_top (a:=j) (b:=i+1) (by omega),r.cloud_adj h]
   simp
lemma cloud_bad {j i} (he : j≤ i) : r.bad i ≤ r.cloud j i := by
   have ht : ∀ k : ℕ,0≤(32:ℝ)^(i-k)*r.bad k:=fun k=>mul_nonneg (by positivity) (r.bad_nn _)
   unfold cloud
   simpa using (single_le_sum (fun k (_ : k∈Ico j (i+1))=>ht k) (mem_Ico.mpr ⟨he,Nat.lt_succ_self i⟩))
lemma tail_bad {j i} (he:j≤ i) (hh:i < r.L) : r.bad i ≤ r.tail j := by
   have ht : ∀ k : ℕ,0≤(32:ℝ)^(r.L-k)*r.bad k:=fun k=>mul_nonneg (by positivity) (r.bad_nn _)
   have h0 : 1 ≤ (32:ℝ)^(r.L-i) := one_le_pow₀ (by norm_num)
   apply le_trans (b:=(32:ℝ)^(r.L-i)*r.bad i)
   · nlinarith [r.bad_nn i]
   exact single_le_sum (fun k hi=>ht k) (mem_Ico.mpr ⟨he,hh⟩)

lemma hood_cmp (h:r.Good) {i j B} (he:j≤ i) (hL:i < r.L)
    (hh:12≤B) (hp:r.pre j) (hm:r.Mild j) :
    suit r.S (wideK B*r.cloud j i) (ears (r.wide B) B (r.enter i))
          (ears (r.wide B) B (r.steady j i)) := by
   have hz : 0<wideK B:=by unfold wideK; linarith
   induction i,he using Nat.le_induction with
   | base=>rw [r.cloud0]; exact r.hood_init h hL hh hm
   | succ i hi ih=>

     have he1 : i < r.L := by omega
     have h1:=ih he1
     let p:=r.pm i; let u:=r.enter i; let v:=r.steady j i
     have h2:=Params.smooth_push p h1
     have ht0: u.base≤4 := r.base_mid i |>.2
     have ht1: v.base≤4 := r.still_here_c h hi he1.le hp |>.2.1
     rw [tower_push (r.enter_tall h hi he1 hp hh hm).1 hh ht0 p,
         tower_push (r.still_hi h hi he1.le hp hh) hh ht1 p] at h2
     rw [r.steady_push hi]; unfold enter
     rw [r.mid_succ]
     have hn := r.bad_nn i; have hn2 := r.bad_nn (i+1)
     have hb := r.hood_link (i:=i+1) rfl h2
             (show 0≤wideK B*(r.bad i+r.bad (i+1)) from by positivity)
             (fun x hx=> r.hood_prev h hi hL hh hm hx)
     have hz : 30*(wideK B*r.cloud j i)+wideK B*(r.bad i+r.bad (i+1))≤wideK B*r.cloud j (i+1) := by
        rw [r.cloud_step hi]
        nlinarith [mul_le_mul_of_nonneg_left (r.cloud_bad hi) hz.le]
     exact ⟨le_trans hb.1 hz,fun x hx=>near_le (hb.2 x hx) hz⟩

set_option maxHeartbeats 500000 in
lemma wave {theta C f} (h:r.Good) (ht:TS theta C f) (hz:delta≤theta)
    (hc:theta≤1) {j} (he:j < r.L) (hp:r.pre j) {x} (hx:x∈r.S) :
    |fourth ((r.mid r.L).val r.S r.K f x)-fourth (r.origin.val r.S r.K f x)| ≤
         charge C*(r.rain j+r.tail j) := by
   let B:=C+12
   have hC:= ht.start.one
   have h0 : 12≤B := by dsimp [B] <;> linarith
   have hC0 : C≤B := by dsimp [B] <;> linarith
   have hC3 : 0<C^3 := pow_pos (by linarith) _
   have hwp : 1 ≤ wideK B := by unfold wideK; linarith
   have hz0 : 4*C^3 ≤ charge C := by change 4*C^3 ≤ 16*C^3*wideK B; nlinarith
   have hRain :=r.rain_nn h he.le
   rcases le_total (r.tail j) (1/4) with hu|hu
   · have hm : r.Mild j:= fun i hi hh=>le_trans (r.tail_bad hi hh) hu
     let i:=r.L-1
     have he0 : r.L=i+1:=by unfold i; omega
     have hi0 : j≤ i:=by omega
     have hi : i < r.L:=by omega
     let p:=r.pm i
     have hh:=Params.smooth_push p (r.hood_cmp h hi0 hi h0 hp hm)
     obtain ⟨ha,_⟩:=r.enter_tall h hi0 hi hp h0 hm
     have hb:=r.still_hi h hi0 hi.le hp h0
     have hb1 := (r.still_here_c h hi0 hi.le hp).2.1
     rw [tower_push ha h0 (r.base_mid i).2 p, tower_push hb h0 hb1 p] at hh
     have Hg (v : Blob) (h:tall (r.wide B) B v) :
         (ears (r.wide B) B (p.push v)).val r.S r.K f x = (p.push v).val r.S r.K f x :=
        tower_val (fun i hi=>by rw [towering h h0 p hi]; apply h i hi)
                    h0 (p.Z_w v).2.2 ht hC0 _ _ _
     have h1:= suit_val ht hh r.K hx
     rw [Hg _ ha,Hg _ hb,show p.push (r.enter i)=r.mid (i+1) from (r.mid_succ i).symm,
           show p.push (r.steady j i)=r.steady j (i+1) from (r.steady_push hi0).symm,
           ← he0,r.still_here h ht hz hc he.le le_rfl hp] at h1
     have he2 : r.tail j=32*r.cloud j i := by
        unfold tail; conv_lhs => rw [he0]
        exact r.cloud_adj hi0
     have h2:= r.rain_effect h ht hz he.le hp hx
     have h3 := le_trans (abs_sub_le ((fourth ((r.mid r.L).val r.S r.K f x)))
                              (fourth ((r.corrected j).val r.S r.K f x))
                              (fourth (r.origin.val r.S r.K f x))) (add_le_add h1 h2)
     have hcn := le_trans (r.bad_nn i) (r.cloud_bad hi0)
     rw [he2]; apply le_trans h3
     rw [mul_add]
     change _≤16*C^3*wideK B*(r.rain j)+16*C^3*wideK B*(32*r.cloud j i)
     rw [add_comm (16*C^3*wideK B*(r.rain j))]
     apply add_le_add
     · have hx : 0≤C^3*wideK B*r.cloud j i := mul_nonneg (mul_nonneg hC3.le (by linarith)) hcn
       linarith
     · exact mul_le_mul_of_nonneg_right (by change _ ≤ charge C; linarith) hRain
   · have hl (v : Blob) : 0≤fourth (v.val r.S r.K f x) ∧ fourth (v.val r.S r.K f x)≤C^3 :=
          ⟨fourth_nn _, ht.rootub ..⟩
     obtain ⟨hl1,hl2⟩:=hl (r.mid r.L); obtain ⟨hh1,hh2⟩:=hl r.origin
     apply le_trans (b:=C^3)
     · rw [abs_le]; constructor <;> linarith
     nlinarith

end Run
end
end ExactDerandomization.Buf

end

section

namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Run
variable (r : Run)

lemma fake (h:r.Good) {j} (hi:j < r.L) (hp:r.hap j) (hh:¬r.binge j) :
    (r.n j:ℝ)/2*(r.rho j/8)^4 ≤ ∑ i∈r.S,(r.epi j i)^4 := by
   let u:=r.rho j
   have hu : 0<u := h.pos j hi
   have hu1 : u≤1 := le_trans (r.rho_mist h hi) mist1.le
   let v:=r.enter j
   obtain ⟨hp,hm⟩:=hp
   let F:=r.S.filter (fun x=>u<ht (v.ts x))
   let T:=F\r.fatties j
   obtain ⟨hs,hl⟩:=r.pre_head h hi.le hp
   have hq := h.ahead j hi
   have hx : v.base<u := by
      change (r.mid j).base < r.rho j
      change 0 < r.rho j at hu; linarith
   have hk : r.n j<F.card := by
      apply (rank_gt hu.le).1
      change u<(r.pm j).U v at hm
      unfold Params.U at hm
      change u< min 4 (max u (max v.base (rank r.S (fun x=>ht (v.ts x)) (r.n j)))) at hm
      grind
   have he : F ⊆ T ∪ r.fatties j := by
      intro i hi; by_cases he:i∈r.fatties j
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
   have he1 : r.n j ≤ 2*T.card := by
      have hd := (card_le_card he).trans (card_union_le ..)
      unfold binge at hh; omega
   have he2 : T⊆r.S:= fun i hi =>(mem_filter.mp (mem_sdiff.mp hi).1).1
   have hf {x} (hg:x∈T) : u/8 ≤ r.epi j x := by
     obtain ⟨hz1,hz2⟩:= mem_sdiff.1 hg
     obtain ⟨hv,hv'⟩:= mem_filter.mp hz1
     let d:=r.aim x
     let w:=r.pile (j+1) x
     have hs : d.1≤u/4 := le_of_not_gt fun he=> hz2 (mem_filter.2 ⟨hv,he⟩)
     have ht0 := r.rho_dust h hi
     have hz : u/4≤ small := by change 6*u≤ small at ht0; exact le_trans (by linarith : u/4≤6*u) ht0
     have hs1 : d.2=0 := h.target_flat _ hv (le_trans hs hz)
     have hs0 : 0≤d.1 := h.target_nn _ hv
     have hx1 : ht (v.ts x) ≤ ht w + u/100 := by
       change ht ((r.enter j).ts x) ≤_
       rw [r.total_enter]
       exact le_trans (ht_add ..) (add_le_add_right (le_trans (hl _ hv) hq) _)
     change u/8≤ min 1 (max (|w.1-d.1|/(1+d.1)) |w.2-d.2|)
     apply le_min (by linarith)
     by_contra! hn
     obtain ⟨ha,hb⟩:=max_lt_iff.mp hn
     change ht (v.ts x) ≤ max |w.1| |w.2| + u/100 at hx1
     rw [hs1,sub_zero] at hb
     rw [div_lt_iff₀ (by linarith)] at ha
     have he := (abs_add_le (w.1-d.1) d.1)
     rw [sub_add_cancel,abs_of_nonneg hs0] at he
     have hg : ht (v.ts x)>u := hv'
     have he2 : u/8*(1+d.1)≤u/4 := by nlinarith
     rcases le_total |w.1| |w.2| with hz|hz
     · rw [max_eq_right hz] at hx1; linarith
     · rw [max_eq_left hz] at hx1; linarith
   have huR : (r.n j:ℝ)≤2*(T.card:ℝ) := by exact_mod_cast he1
   calc _ ≤ (T.card:ℝ)*(u/8)^4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ∑ i∈T,(u/8)^4 := by simp
        _ ≤ ∑ i∈T,r.epi j i^4 :=
            sum_le_sum fun i hi=>pow_le_pow_left₀ (by linarith) (hf hi) 4
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg he2 (fun _ _ _=>by positivity)

lemma earliest (h:0 < r.L) : ∃ j < r.L,r.pre j∧(r.L=j+1 ∨ r.overflow j) := by
   classical
   by_cases he:∃ j < r.L,r.overflow j
   · obtain ⟨ha,hb⟩:=Nat.find_spec he
     exact ⟨_,ha,fun j hj hs=>Nat.find_min he hj ⟨hj.trans ha,hs⟩,Or.inr hb⟩
   refine ⟨r.L-1,by omega,fun i hi h=>he ⟨i,by omega,h⟩,Or.inl (by omega)⟩

end Run
end
end ExactDerandomization.Buf

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorBounds
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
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
lemma dryM (i j) : dry (i*j)=(dry i)^j := by simp only [dry,boxM,inv_pow]
lemma unify (i) : box i * dry i=1 := by unfold dry; rw [mul_inv_cancel₀ (box0 i).ne']
lemma reunite (i) : dry i*box i=1 := by rw [mul_comm,unify]
lemma box_mono : Monotone box := by
   intro a b e; unfold box; gcongr; linarith
lemma dry_mono : Antitone dry := by
   intro a b e; unfold dry; exact inv_anti₀ (box0 a) (box_mono e)

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega
lemma box_big (n : ℕ) : (n:ℝ)+1≤box n := by unfold box; exact_mod_cast exp_big n

lemma invsum (n : ℕ) : ∑ i∈ range n,dry i = 2-2*dry n := by
   induction n with
   | zero=> norm_num [dry,box]
   | succ n ih=> rw [sum_range_succ,ih,dryP]
                 norm_num [dry,box] <;> ring
lemma thinSum (F : Domain) : ∑ i∈F,dry i ≤2 := by
   let n:=1+∑ i∈F,i
   have he : F⊆range n := by
      intro i hi; have hs:i ≤ ∑ i∈F,i:=single_le_sum (f:=fun i=>i) (fun _ _=> Nat.zero_le _) hi
      apply mem_range.mpr; dsimp only [n]; omega
   apply le_trans (sum_le_sum_of_subset_of_nonneg he (fun i hi _=>(dry0 i).le))
   rw [invsum]; linarith [dry0 n]

lemma gap_end (L : ℕ) : gapD L (L-1)=1 := by simp [gapD]
lemma gapD_pos (L i) : 1≤gapD L i :=  show 0<gapD L i from pow_pos (by omega) _
lemma gapD_succ {L i} (hi : i+1<L) : gapD L i=gapD L (i+1)*2 := by
   unfold gapD
   rw [show L-1-i=L-1-(i+1)+1 by omega,pow_succ]
lemma gapD_mono {L} : Antitone (gapD L) := by
   intro i j h; unfold gapD
   exact Nat.pow_le_pow_right (by omega) (by omega)
lemma gapD_tail {L i} (hi : i<L) : L-i ≤ gapD L i := by
   apply le_trans _ (exp_big (L-1-i)); omega

lemma binsum (L : ℕ) : ∑ i ∈ range L, dry (gapD L i) ≤2 := by
   rw [← sum_image (f:=dry)]
   · apply thinSum
   · intro i hi j hj e; replace hi:=mem_range.1 hi; replace hj:=mem_range.1 hj
     rcases lt_trichotomy i j with hs|hs|hs
     · have h := gapD_succ (L:=L) (i:=i) (by omega)
       have h1 : gapD L j ≤gapD L (i+1) := gapD_mono (by omega)
       have hh:=gapD_pos L i; omega
     · exact hs
     · have h := gapD_succ (L:=L) (i:=j) (by omega)
       have h1 : gapD L i ≤gapD L (j+1) := gapD_mono (by omega)
       have hh:=gapD_pos L j; omega
lemma cyclo {L i} (hi:i<L) : (32:ℝ)^(L-i) ≤ box (5*gapD L i) := by
   have hs:=gapD_tail hi
   unfold box; rw [pow_mul]
   norm_num; gcongr; norm_num

lemma floor_pos (b L i) : 0<floorR b L i := dry0 _
lemma lift_one (b L i) : 1≤liftB b L i := box_one _
lemma decay_le (b L i) : decay L i≤ liftB b L i := le_trans (dry_one _) (lift_one ..)
lemma cap_pos (b K L i) : 0 < capacity b K L i := pow_pos (by omega) _
lemma cap_K (b K L i) : K ≤ capacity b K L i := by
   apply le_trans _ (exp_big (cexpo b K*gapD L i*4))
   have he := gapD_pos L i; have ht : K≤ cexpo b K := by unfold cexpo; omega
   nlinarith
lemma cap_box (b K L i) : (capacity b K L i:ℝ)=box (cexpo b K*gapD L i)^4 := by
   simp only [capacity,box,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

lemma forfeit (b K L i) :
   1≤ (capacity b K L i:ℝ)*(floorR b L i)^4*(firm b K L i)^4 := by
   rw [cap_box,← mul_pow,← mul_pow]
   apply one_le_pow₀
   let d:=gapD L i
   let s:=fexpo b*d+(b+10)*d
   have h : s ≤ cexpo b K*d:=by unfold s cexpo; grind
   unfold floorR firm
   rw [mul_assoc,← dryP]; change 1≤box _*dry s
   conv_lhs=> rw [← unify s]
   exact mul_le_mul_of_nonneg_right (box_mono h) (dry0 _).le
lemma feed_power (b K L i) :
   1 ≤ (capacity b K L i:ℝ)*floorR b L i*(firm b K L i)^4 := by
   have hs:= forfeit b K L i; apply le_trans hs
   gcongr
   exact le_trans (pow_le_pow_of_le_one (floor_pos ..).le (dry_one _)
                         (show 1≤ (4:ℕ) by omega)) (by rw [pow_one])

lemma floor_lift (b L i) : floorR b L i*liftB b L i ≤ dry (gapD L i) := by
   let d:=gapD L i
   unfold floorR liftB; rw [fexpo,add_mul,dryP,mul_right_comm, reunite, one_mul]
   apply dry_mono; omega
lemma firm_plain (b K L i) : firm b K L i*liftB b L i≤dry (gapD L i) := by
   unfold firm liftB; rw [add_mul,dryP,mul_right_comm,reunite,one_mul]
   apply dry_mono; omega
lemma firm_big (b K L i) : firm b K L i*box ((b+6)*gapD L i) ≤ dry (gapD L i) := by
   unfold firm; rw [show b+10=b+6+4 by omega, add_mul (b+6),dryP,mul_right_comm,reunite,one_mul]
   apply dry_mono; omega
lemma cyclone {L i} (hi : i<L) : (32:ℝ)^(L-i)*decay L i≤dry (gapD L i) := by
   apply le_trans (mul_le_mul_of_nonneg_right (cyclo hi) (dry0 _).le)
   change box _*dry (8*gapD L i)≤_
   let d:=gapD L i
   rw [show 8*gapD L i=5*gapD L i+3*gapD L i by omega,dryP,← mul_assoc,unify,one_mul]
   apply dry_mono; omega
lemma firm_tail (b K L i) (hi:i<L) :
    firm b K L i * ∑ j∈ Ico i L, (32:ℝ)^(L-j)*liftB b L j ≤ dry (gapD L i) := by
   let d := gapD L i; let C:=box ((b+5)*d)
   apply le_trans _ (firm_big b K L i)
   apply mul_le_mul_of_nonneg_left _ (dry0 _).le
   have he : ∀ j∈Ico i L,(32:ℝ)^(L-j)*liftB b L j ≤ C := by
      intro j hj
      obtain ⟨he,hj⟩:=mem_Ico.mp hj
      have hz : gapD L j ≤ d := gapD_mono he
      unfold C liftB; rw [add_mul,boxP,mul_comm (box (b*d))]
      exact mul_le_mul ((cyclo hj).trans (box_mono (by gcongr))) (box_mono (by gcongr))
             (box0 _).le (box0 _).le
   have hz : (L-i:ℕ) ≤ d:=gapD_tail hi
   have hn : ((L-i:ℕ):ℝ)≤box d :=
      le_trans (b:=(d:ℝ)) (by exact_mod_cast hz) (by linarith [box_big d])
   calc _ ≤ _ := sum_le_sum he
        _ = ((L-i:ℕ):ℝ)*C := by simp
        _ ≤ box d*C := mul_le_mul_of_nonneg_right hn (box0 _).le
        _ = _ := by unfold C; rw [← boxP]; dsimp [d]; congr 1; ring

lemma min_chill (b L i) : floorR b L i ≤dry (gapD L i)* dry 80 := by
   rw [← dryP]; apply dry_mono
   have hv := gapD_pos L i
   unfold fexpo; nlinarith
lemma first_bound (b L i) : floorR b L i ≤ 1/1024 := by
   have hg:= le_trans (min_chill b L i) (mul_le_mul_of_nonneg_right (dry_one _) (dry0 _).le)
   norm_num [dry,box] at hg <;> linarith
lemma totaldust (b L) : ∑ i∈range L,6*floorR b L i≤ At.small := by
   apply le_trans (b:=6*(∑ i∈range L,dry (gapD L i))*dry 80)
   · rw [mul_sum,sum_mul]; exact sum_le_sum fun i hi=>by rw [mul_assoc]; gcongr; apply min_chill
   have h := mul_le_mul_of_nonneg_right (binsum L) (dry0 80).le
   norm_num [dry,box,small,delta,A] at * <;> linarith

lemma freezeD (b L i : ℕ) (h : i+1<L) :
   floorR b L i=floorR b L (i+1)*floorR b L (i+1) := by
   simp only [floorR,gapD_succ h]
   rw [← dryP]; congr 1; ring

lemma lead_dust (b L i : ℕ) (hi:i<L) :
   ∑ j∈ range i,6*floorR b L j ≤floorR b L i/100 := by
   induction i with
   | zero=>simp; linarith [floor_pos b L 0]
   | succ i ih=>
     have hs := ih (by omega)
     rw [sum_range_succ]
     apply le_trans (add_le_add_left hs _)
     rw [freezeD b L i hi]
     nlinarith [first_bound b L (i+1),floor_pos b L (i+1)]

end
end ExactDerandomization.Est

end

section

/-! Measures used in the uncompressed and compressed comparisons. -/
set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n w : ℕ} [Fact n.Prime]

namespace Axis
variable (d : Axis)

lemma vi_apply (f : Vertex n w) :
    d.vi f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u s,f s i) := rfl
lemma ti_apply (f : TableF n w) :
    d.ti f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u s,
        ∑ j∈dst d.S d.a s,f s i j) := rfl

lemma vi_mono {f g : Vertex n w} (e : ∀ s i, i∈src d.S d.u s → f s i≤g s i) :
    d.vi f≤d.vi g := by
  rw [vi_apply,vi_apply]
  exact mul_le_mul_of_nonneg_left (av_mono (fun i=>sum_le_sum (e i))) (scaleM_nn ..)
lemma ti_mono {f g : TableF n w} (e : ∀ s i j, i∈src d.S d.u s → j∈dst d.S d.a s →
                                     f s i j≤ g s i j) : d.ti f≤ d.ti g :=
   d.vi_mono fun s i hi=>sum_le_sum fun j hj=>e s i j hi hj

lemma conditional (f : TableF n w) :
    d.ti f=
      scaleM d.N d.u*∑ i∈d.S,∑ j∈d.S,
            pct n d.u*pct n d.a*Env.cond d.u d.a (↑i:ZMod n) (↑j:ZMod n)
                                   (fun s=>f s i j) := by
  have he (s:X n w) :
      ∑ i∈src d.S d.u s,∑ j∈dst d.S d.a s,f s i j=∑ i∈d.S,∑ j∈d.S,
       (if Env.mask d.u d.a (↑i:ZMod n) (↑j:ZMod n) s then f s i j else 0) := by
    unfold src dst retain Env.mask
    rw [sum_filter]
    apply sum_congr rfl; intro i hi
    rw [sum_filter]; split
    · next e=>simp [e]
    · next e=>simp [e]
  rw [ti_apply]; simp_rw [he, av_sum]
  congr! 2
  apply sum_congr rfl; intro j _
  apply Env.two_cond

lemma vi_const {S : Domain} (l : ℕ) :
    av (fun s:X n w=> (#(src S l s) : ℝ)) = #S*pct n l := by
  rw [av_prod]
  simp_rw [src,av_const]
  exact tally_av ..
lemma vi_one (hl:2^d.u ≤ n) (hc : d.S.card≤d.N) :
    d.vi (fun (_:X n w) _=> (1:ℝ)) ≤ 16 := by
  rw [vi_apply]
  simp only [sum_const,nsmul_eq_mul,mul_one,vi_const]
  obtain e|e:=Nat.eq_zero_or_pos d.N
  · simp [scaleM,e]
  have he:= (pct_bounds hl).2
  have hz : (0:ℝ)<d.N := by exact_mod_cast e
  have hv : (d.S.card:ℝ)≤d.N := by exact_mod_cast hc
  unfold scaleM
  rw [← div_eq_inv_mul, div_le_iff₀ (mul_pos hz (rate_pos _))]
  have hp := pct_pos (NeZero.pos n) d.u
  nlinarith [mul_le_mul_of_nonneg_left he (show 0≤(d.N:ℝ) by linarith)]

lemma von_four (f : Vertex n w) : d.von f^4=d.vi (fun i j=>f i j^4) := by rw [von,Meter.L4]; rfl
lemma ton_four (f : TableF n w) : d.ton f^4=d.ti (fun i j k=>f i j k^4) := by rw [ton,Meter.L4]; rfl

end Axis

lemma panel_const (k l) (x y : ℕ) (f : Analysis.Channel n→Analysis.Channel n→ℝ) :
  @Env.cond n w _ k l (↑x:ZMod n) (↑y:ZMod n) (fun s=> f s.1 s.2.1) =
    atP k (↑x:ZMod n) (fun i=>atP l (↑y:ZMod n) (fun j=>f i j)) := by
  unfold Env.cond atP; simp only [av_prod,Env.outward,av_const]

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n w : ℕ} [Fact n.Prime]

namespace Axis
variable (d : Axis)
lemma tn0 (f : TableF n w) : 0 ≤ d.ton f := Meter.Lnn ..
lemma vn0 (f : Vertex n w) : 0 ≤ d.von f := Meter.Lnn ..
lemma tscale (f : TableF n w) (c) :
    d.ton (fun i j x=>c*f i j x) = |c| *d.ton f := Meter.Lmul ..
lemma vscale (f : Vertex n w) (c) :
    d.von (fun i j=>c*f i j) = |c| *d.von f := Meter.Lmul ..
lemma tplus (f g : TableF n w) :
    d.ton (fun i j x=>f i j x+g i j x) ≤ d.ton f+d.ton g := Meter.mink ..
lemma vplus (f g : Vertex n w) :
    d.von (fun i j=>f i j+g i j) ≤d.von f+d.von g := Meter.mink ..
lemma tseries {A : Type} (f : A → TableF n w) (S : Finset A) :
    d.ton (fun i j x=>∑ s∈S,f s i j x) ≤∑ s∈S,d.ton (f s) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp [ton,Meter.L,Meter.m4,Meter.I0,fourth]
    | @insert a S ha h=>
      simp only [sum_insert ha]
      exact le_trans (d.tplus (f a) _) (add_le_add_right h _)
lemma vseries {A : Type} (f : A → Vertex n w) (S : Finset A) :
    d.von (fun i j=>∑ s∈S,f s i j) ≤∑ s∈S,d.von (f s) := by
    classical
    induction S using Finset.induction_on with
    | empty=>simp [von,Meter.L,Meter.m4,Meter.I0,fourth]
    | @insert a S ha h=>
      simp only [sum_insert ha]
      exact le_trans (d.vplus (f a) _) (add_le_add_right h _)

lemma tm_le {f : TableF n w} {c} (h:0 ≤ c) :
    d.ton f ≤ c ↔ d.ti (fun i j x=> f i j x^4) ≤ c^4 := Meter.LP _ h
lemma vm_le {f : Vertex n w} {c} (h:0 ≤ c) :
    d.von f ≤ c↔ d.vi (fun i j=> f i j^4) ≤ c^4 := Meter.LP _ h

lemma torder {f g : TableF n w}
    (h:∀ s i j,i∈src d.S d.u s→ j∈dst d.S d.a s→ |f s i j| ≤ g s i j) :
    d.ton f ≤ d.ton g := by
  apply (d.tm_le (d.tn0 g)).2
  rw [d.ton_four]
  exact d.ti_mono fun s i j he hh=>by
    rw [← Meter.abs4 (f s i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (h s i j he hh) 4
lemma vorder {f g : Vertex n w} (h:∀ s i,i∈src d.S d.u s→|f s i| ≤ g s i) :
    d.von f≤ d.von g := by
  apply (d.vm_le (d.vn0 g)).2
  rw [d.von_four]
  exact d.vi_mono fun s i he=>by rw [← Meter.abs4 (f s i)]; exact pow_le_pow_left₀ (abs_nonneg _) (h s i he) 4
lemma vi_nn {f : Vertex n w} (h:∀ s i,i∈src d.S d.u s → 0≤ f s i) : 0≤ d.vi f := by
  rw [d.vi_apply]
  exact mul_nonneg (scaleM_nn ..) (av_nonneg _ fun s=>sum_nonneg (h s))
lemma ti_nn {f : TableF n w} (h: ∀ s i j,i∈src d.S d.u s → j∈dst d.S d.a s →
                                 0≤f s i j) : 0≤d.ti f :=
    d.vi_nn (f:=fun s i=> ∑ j∈dst d.S d.a s,f s i j)
                         fun s i hi=>sum_nonneg fun j hj=>h s i j hi hj
lemma tmul (f : TableF n w) (c:ℝ) : d.ti (fun i j k=>c*f i j k)=c*d.ti f := Meter.scl ..
lemma vmul (f : Vertex n w) (c:ℝ) : d.vi (fun i j=>c*f i j)=c*d.vi f := Meter.scl ..

lemma head_nn (f : TableF n w) s i : 0≤ d.head f s i := Meter.Lnn ..
lemma head_ge (f : TableF n w) s i {y} (hy:y∈dst d.S d.a s) :
    |f s i y| ≤d.head f s i := by
   have hs : (f s i y)^4≤∑ k∈dst d.S d.a s,(f s i k)^4 :=
      single_le_sum (f:=fun k=>f s i k^4) (fun k _=>by positivity) hy
   unfold head Meter.L Meter.m4
   conv_lhs=>rw [← four_fourth (abs_nonneg (f s i y))]
   rw [Meter.abs4]
   exact fourth_mono hs
lemma head_e (f : TableF n w) : d.von (d.head f)=d.ton f := by
   unfold von ton Meter.L Meter.m4
   unfold Meter.I VM TM Meter.Along Meter.Sum Meter.Scale Meter.Avg
   simp_rw [head, Meter.L4]
   rfl
lemma head_mask (P : X n w → ℕ→Prop) [∀ s i, Decidable (P s i)] (f : TableF n w) s i :
    d.head (fun s i j=>if P s i then f s i j else 0) s i =
    (if P s i then d.head f s i else 0) := by
   by_cases he:P s i <;> simp [head,he,Meter.Lzero]

lemma ti_mask (a : ℕ) (h:d.a≤a) (f : TableF n w) :
    d.ti (d.wmask a f)=(d.narrowed a).ti f := by
   unfold ti
   have hg (s:X n w) (j) : j∈dst d.S a s→ j∈dst d.S d.a s :=
      fun e=> mem_filter.2 ⟨(mem_filter.1 e).1,contained a d.a h (mem_filter.1 e).2⟩
   have he (s:X n w) (i) :
     ∑ j∈dst d.S d.a s,d.wmask a f s i j=∑ j∈dst d.S a s,f s i j := by
      unfold wmask
      rw [← sum_filter]
      congr 1; ext j; simp only [mem_filter]; exact ⟨fun e=>e.2,fun e=>⟨hg s j e,e⟩⟩
   change scaleM _ _ * av (fun s=>∑ i∈src d.S d.u s,∑ j∈dst d.S d.a s,_) =
          scaleM _ _ * av (fun s=>∑ i∈src d.S d.u s,∑ j∈dst d.S a s,_)
   simp_rw [he]

lemma tmask_power (a : ℕ) (h:d.a≤a) (f : TableF n w) :
    d.ton (d.wmask a f)^4=(d.narrowed a).ton f^4 := by
   rw [d.ton_four,ton_four]
   have he : (fun s i j=> d.wmask a f s i j^4)=d.wmask a (fun s i j=> f s i j^4) := by
      ext s i j; unfold wmask; split <;> simp_all
   rw [he,ti_mask d a h]

lemma tmask (a : ℕ) (h:d.a≤a) (f : TableF n w) :
    d.ton (d.wmask a f)=(d.narrowed a).ton f := by
   conv_lhs=>rw [← four_fourth (d.tn0 _)]
   rw [tmask_power d a h,four_fourth ((d.narrowed a).tn0 _)]

end Axis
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

namespace Axis
variable (d : Axis)

lemma fdet (f : Mat) : d.fm (n:=n) (fun _=>f)=f := by ext; simp [fm,Env.cond,av_const]
lemma fscalar (c : ℝ) (f : Pics n) i j :
    d.fm (fun s i j=> c*f s i j) i j = c*d.fm f i j := by rw [fm,fm,Env.cond,Env.cond]; rw [av_cmul]
lemma fmean_sub (f g : Pics n) i j :
    d.fm (fun s i j=> f s i j-g s i j) i j=d.fm f i j-d.fm g i j := by
   rw [fm,fm,fm,Env.cond,Env.cond,Env.cond,av_sub]
lemma goodfm {f : Pics n} {i j:ℕ} {c:ℝ} (h1:∀ s,
    hit d.u (↑i:ZMod n) s.1 → hit d.a (↑j:ZMod n) s.2.1 → 0≤f s i j∧ f s i j ≤ c) :
    0≤d.fm f i j ∧ d.fm f i j ≤ c := by
   unfold fm Env.cond
   let g (x:Env.Slice n d.u d.a 0) :=
      f (Env.outward d.u d.a (i:ZMod n) (j:ZMod n) x) i j
   have he (x) : 0≤g x∧g x ≤ c:= h1 _ (Env.hits ..).1 (Env.hits ..).2
   refine ⟨av_nonneg g (fun i=>(he i).1),le_trans ?_ (le_of_eq (@av_const (Env.Slice n d.u d.a 0) _ _ _))⟩
   exact av_mono (g:=fun _=>c) fun i=>(he i).2

lemma eqfm {f g : Pics n} {i j:ℕ} (h:∀ s,
    hit d.u (↑i:ZMod n) s.1 → hit d.a (↑j:ZMod n) s.2.1 → f s i j=g s i j) :
    d.fm f i j=d.fm g i j := by
   unfold fm Env.cond
   apply congrArg av; ext x
   exact h _ (Env.hits ..).1 (Env.hits ..).2

lemma ite_wmask {a} {i j} (h:d.a≤a) (f : Pics n) (he:j∈d.S) :
    pct n d.a*d.fm (d.wmask a f) i j = pct n a * (d.narrowed a).fm f i j := by
   apply mul_left_cancel₀ (pct_pos (NeZero.pos n) d.u).ne'
   rw [← mul_assoc,← mul_assoc]; unfold fm narrowed
   rw [← Env.two_cond,← Env.two_cond]; congr 1; ext s
   unfold wmask dst retain Env.mask
   simp only [mem_filter,he,true_and]
   by_cases hz:hit d.u (↑i:ZMod n) s.1
   · by_cases hs : hit a (↑j:ZMod n) s.2.1
     · simp [hs,contained a d.a h hs,hz]
     simp [hs,hz]
   simp [hz]

lemma fpivot (f : Pics n) :
    d.ti f=scaleM d.N d.u*∑ i∈d.S,∑ j∈d.S, pct n d.u*pct n d.a*d.fm f i j :=
    d.conditional f

lemma ftest {f g : Pics n} (h:∀ i∈d.S,∀ j∈d.S,d.fm f i j≤ d.fm g i j) :
    d.ti f ≤ d.ti g := by
   rw [d.fpivot,d.fpivot]
   refine mul_le_mul_of_nonneg_left ?_ (scaleM_nn ..)
   exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (h i hi j hj)
                         (mul_nonneg (pct_pos (NeZero.pos _) _).le (pct_pos (NeZero.pos _) _).le)

lemma fnorm (f : Pics n) : d.ton (n:=n) (w:=0) (fun _=> d.fm f) ≤ d.ton f := by
   apply (d.tm_le (d.tn0 _)).mpr
   rw [d.ton_four]
   apply d.ftest; intro i hi j hj
   unfold fm Env.cond
   rw [av_const]; apply av_four_le

lemma froot {f g : Pics n} (hf:∀ s i j,0≤f s i j) (hg:∀ s i j,0≤g s i j) :
    d.terr (n:=n) (w:=0) (fun _=>d.fm f) (fun _=>d.fm g) ≤ d.terr f g := by
   unfold Axis.terr
   apply (d.tm_le (d.tn0 _)).2
   rw [d.ton_four]; apply d.ftest; intro i hi j hj
   unfold fm Env.cond
   rw [av_const]
   exact mixtures Meter.Avg _ _ (fun _=>hf ..) (fun _=>hg ..)

lemma fswap_det (f : Mat) (a : ℕ) :
    pct n a * d.ti (n:=n) (w:=0) (fun _=>f) = pct n d.a *
                         (d.narrowed a).ti (n:=n) (w:=0) (fun _=>f) := by
   rw [d.fpivot,fpivot,d.fdet,fdet]
   dsimp only [narrowed]
   rw [mul_left_comm (pct n a),mul_left_comm (pct n d.a)]
   congr 1
   rw [mul_sum,mul_sum]
   apply sum_congr rfl; intro i hi
   rw [mul_sum,mul_sum]; apply sum_congr rfl; intro j hj; ring

end Axis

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
lemma odds {a b n} (hp: 2^b≤n) (h:a≤b) :
    pct n a / pct n b ≤ (2*box (b-a))^4 := by
   have he:= (pct_bounds hp).1
   have ha:= (pct_bounds (k:=a) (le_trans (Nat.pow_le_pow_right (by omega) h) hp)).2
   calc _ ≤ (16*rate a)/rate b := by
             gcongr
             · have hh:= rate_pos a
               positivity
             · exact rate_pos _
        _ = _:= by rw [mul_div_assoc,swell h]; ring

lemma paypos (a k) : 0 < salary a k := by
   unfold salary; split
   · exact box0 _
   exact pow_pos (dry0 _) _
lemma coarse_pay {a k} (h:k≤a) :
    loaded n a k=box (a-k)^4 := by
   unfold loaded nar; rw [max_eq_left h,swell h,div_self (pct_pos (NeZero.pos _) _).ne',mul_one]
lemma cost_pos (n : ℕ) [Fact n.Prime] (a k) : 0<loaded n a k :=
   mul_pos (div_pos (rate_pos _) (rate_pos _))
           (div_pos (pct_pos (NeZero.pos _) _) (pct_pos (NeZero.pos _) _))

lemma burden {k a} (hp: 2^(nar a k)≤n) :
    loaded n a k ≤ 16 * box (4*distn a k) := by
   let l:=nar a k
   rcases le_total k a with h|h
   · rw [coarse_pay h,distn, Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.mul_comm,boxM]
     have := box_one (a-k)
     nlinarith [show 0≤box (a-k)^4 by positivity]
   unfold loaded
   rw [show nar a k=k from max_eq_right h,shrink h]
   have hh : 2^k≤n:= by rwa [nar,max_eq_right h] at hp
   refine le_trans (mul_le_mul_of_nonneg_left (odds hh h) (by positivity)) ?_
   have hu:=box_one (4*distn a k)
   rw [← mul_pow,show dry (k-a)*(2*box (k-a))=2 from ?_]
   · linarith
   rw [mul_left_comm,reunite,mul_one]

omit [Fact (Nat.Prime n)] in
lemma from_cap {K : ℝ} {f : Pics n} (h:RCap K f) s i j :
    0≤f s i j ∧ f s i j≤K^4 := by
   obtain ⟨hh,he⟩:=h s i j
   exact ⟨hh,le_trans (le_of_eq (fourth_four hh).symm) (pow_le_pow_left₀ (fourth_nn _) he _)⟩

namespace Axis
variable (d : Axis)

lemma ton_subnorm (f : Pics n) : d.ton (fun s i j=> |f s i j|)=d.ton f := Meter.Labs ..
lemma ton_ext {f g : Pics n}
    (h:∀ s i j, i∈src d.S d.u s → j∈dst d.S d.a s → f s i j=g s i j) :
    d.ton f=d.ton g := by
   have he1 : d.ton f ≤ d.ton g := by
     rw [← d.ton_subnorm g]; exact d.torder fun s i j he hg=>by rw [h s i j he hg]
   have he2 : d.ton g≤d.ton f := by
     rw [← d.ton_subnorm f]; exact d.torder fun s i j he hg=>by rw [h s i j he hg]
   exact le_antisymm he1 he2

lemma root_fee {f g : Pics n} {K} (h:RCap K f) (e:RCap K g) (hp : 1≤K) :
    d.ton (fun s i j=> f s i j-g s i j) ≤4*K^3*d.terr f g := by
   let a : Pics n := fun s i j=> fourth (f s i j)-fourth (g s i j)
   have hz : 0≤4*K^3 := by positivity
   change _≤4*K^3*d.ton a
   rw [← d.ton_subnorm a,← abs_of_nonneg hz,← d.tscale]
   refine d.torder fun s i j hv hh=>?_
   obtain ⟨h1,h2⟩:=h s i j; obtain ⟨h3,h4⟩:=e s i j
   exact ordinary h1 h3 h2 h4

lemma unit_change {a : ℕ} (h : d.a≤a) (hp : 2^a≤n) (f : Mat) :
   d.ton (n:=n) (w:=0) (fun _=>f) ≤
             2*box (a-d.a) * (narrowed d a).ton (n:=n) (w:=0) (fun _=>f) := by
   let K:= 2*box (a-d.a)
   have he : 0≤K := mul_nonneg (by norm_num) (box0 _).le
   change _ ≤ K * _
   apply (d.tm_le (mul_nonneg he ((d.narrowed a).tn0 _))).2
   rw [mul_pow, ton_four]
   exact le_of_mul_le_mul_left (a:= pct n a) (by
      let g:Mat:=fun i j=> f i j^4
      have hz := d.fswap_det (n:=n) g a
      change pct n a*d.ti (n:=n) (w:=0) (fun _=>g) ≤ pct n a*(K^4*(narrowed d a).ti (n:=n) (w:=0) (fun _=>g))
      rw [hz,← mul_assoc]
      have ho:pct n d.a ≤ pct n a *K^4 := by rw [mul_comm]; exact (div_le_iff₀ (pct_pos (NeZero.pos n) _)).1 (odds hp h)
      exact mul_le_mul_of_nonneg_right ho ((d.narrowed a).ti_nn (fun _ _ _ _ _=>by unfold g; positivity)))
              (pct_pos (NeZero.pos n) _)

lemma mean_move {a : ℕ} (h : d.a≤a) {f : Pics n} (e:d.pinned a f) i {j} (hj:j∈d.S) :
    (pct n d.a/pct n a) * d.fm f i j = (d.narrowed a).fm f i j := by
   have hp:= d.ite_wmask h f hj (i:=i); unfold pinned at e; rw [e] at hp
   field_simp [(pct_pos (NeZero.pos n) a).ne']
   linarith

lemma carry_change (k) {f:Pics n} (h:d.pinned (nar d.a k) f) (i) {j}
    (hj:j∈d.S) :
    d.fm (d.carry k f) i j=rate k/rate d.a*(d.narrowed (nar d.a k)).fm f i j := by
   unfold carry
   rw [d.fscalar,loaded,mul_assoc,d.mean_move (le_max_left ..) h i hj]

set_option maxHeartbeats 700000 in
/-- Comparison of one conditioned first-channel contribution. -/
lemma stream_fee {k : ℕ} (hp: 2^(nar d.a k)≤n) {K : ℝ} (hK:1≤K) {f g : Pics n}
    (hf:RCap K f) (hg:RCap K g)
    (hf':d.pinned (nar d.a k) f) (hg':d.pinned (nar d.a k) g)
    {D : Mat} (hD:∀ i∈d.S,∀ j∈d.S, 0≤D i j)
    (hb:∀ i∈d.S,∀ j∈d.S,d.fm (d.carry k f) i j≤K*D i j) :
    d.ton (n:=n) (w:=0) (fun _ i j=> rel (d.fm (d.carry k f) i j-
                                d.fm (d.carry k g) i j) (D i j))
        ≤ paycheck K * salary d.a k * (d.narrowed (nar d.a k)).terr f g := by
   let v (i j) := d.fm (d.carry k f) i j-d.fm (d.carry k g) i j
   have hl (i) (hi : i∈d.S) (j) (hj:j∈d.S) : 0 ≤ rel (v i j) (D i j) := by
       unfold rel; have h:=hD i hi j hj; positivity
   have hk : 0<K := by linarith
   by_cases hu : k≤d.a
   · rw [nar,max_eq_left hu,salary,ite_eq_left hu]
     let p:= box (d.a-k)
     let e (i j):= fourth (d.fm f i j)-fourth (d.fm g i j)
     let a :=32*K*p
     have hp': 0<p:=box0 _
     have hA : 0≤a:=by unfold a; positivity
     have he (s i j) (h: i∈src d.S d.u (s:Pool n)) (h1:j∈dst d.S d.a s) :
         |rel (v i j) (D i j)|≤ a * |e i j| := by
       have he2:= (mem_filter.1 h).1; have he3:= (mem_filter.1 h1).1
       rw [abs_of_nonneg (hl _ he2 _ he3)]
       have Hv (g:Pics n): d.fm (d.carry k g) i j=p^4*d.fm g i j := by
          unfold carry; rw [d.fscalar,coarse_pay hu]
       have Ha : 0 ≤ d.fm f i j := (d.goodfm (fun s h h'=>from_cap hf s i j)).1
       have Hb : 0 ≤ d.fm g i j := (d.goodfm (fun s h h'=>from_cap hg s i j)).1
       have H2 := hb i he2 j he3
       unfold v; rw [Hv,Hv]; rw [Hv] at H2
       have hw : 0≤p^4:=by positivity
       apply le_trans (fidelity (mul_nonneg hw Ha) (mul_nonneg hw Hb) (hD i he2 j he3) H2 hK)
       rw [fourth_mul hw,fourth_mul hw,four_fourth hp'.le,← mul_sub,abs_mul,abs_of_nonneg hp'.le]
       unfold a e; exact le_of_eq (by ring)
     refine (d.torder he).trans ?_

     rw [d.tscale,d.ton_subnorm (f:=fun s i j=> e i j), abs_of_nonneg hA]
     have hs : d.narrowed d.a=d := rfl
     rw [hs]
     have hd: d.ton (n:=n) (w:=0) (fun _ i j=> e i j)≤ d.terr f g :=
         d.froot (fun s i j=>(hf s i j).1) (fun s i j=>(hg s i j).1)
     refine mul_le_mul (by
       change 32*K*p ≤ 64*K^4*p
       have hC : K≤K^4 := by simpa using pow_le_pow_right₀ hK (show 1≤ (4:ℕ) by omega)
       exact mul_le_mul_of_nonneg_right (by linarith) hp'.le) hd (d.tn0 _)
       (by unfold paycheck; have h:=box0 (d.a-k); positivity)
   have ht:=lt_of_not_ge hu
   have ha := show nar d.a k=k from max_eq_right ht.le
   let p:=dry (k-d.a)
   have hv (i j) (hj:j∈d.S) :
        v i j=p^4*(d.narrowed k).fm (fun s i j=>f s i j-g s i j) i j := by
     unfold v; rw [carry_change _ k hf' _ hj,carry_change _ k hg' _ hj,ha,←mul_sub,fmean_sub,shrink ht.le]
   let A : Mat := fun i j=> (d.narrowed k).fm (fun s i j=> f s i j-g s i j) i j
   have he (s i j) (hi:i∈src d.S d.u (s:Pool n)) (hj:j∈dst d.S d.a s) :
       |rel (v i j) (D i j)| ≤ p^4 * |A i j| := by
       have hx := (mem_filter.1 hi).1; have hy:=(mem_filter.1 hj).1
       have h0:=hD i hx j hy
       rw [abs_of_nonneg (hl _ hx _ hy)]
       unfold rel
       apply le_trans (min_le_right ..)
       have hh : 0≤ p^4:=by positivity
       rw [div_le_iff₀ (by linarith)]
       rw [hv i j hy,abs_mul,abs_of_nonneg hh]
       change p^4* |A i j| ≤ _
       nlinarith [show 0 ≤ p^4 * |A i j| from by positivity]
   apply (d.torder he).trans
   rw [d.tscale,d.ton_subnorm (f:=fun s i j=> A i j),abs_of_nonneg (by positivity)]
   rw [ha] at hp ⊢
   have hd := (d.narrowed k).fnorm (fun s i j=> f s i j-g s i j)
   have hx := (d.narrowed k).root_fee hf hg hK
   change (d.narrowed k).ton (w:=0) (n:=n) (fun _=> A) ≤ _ at hd
   have hf1 := le_trans hd hx
   apply le_trans (mul_le_mul_of_nonneg_left (d.unit_change (n:=n) ht.le hp A) (by positivity))
   apply le_trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hf1 (show 0≤2*box (k-d.a) from mul_nonneg (by norm_num) (box0 _).le))
                 (by positivity))
   rw [salary,ite_eq_right hu]
   have hg : p*box (k-d.a)=1:=reunite _
   let w:=(d.narrowed k).terr f g
   change p^4 * (2 * box (k-d.a) * (4*K^3*w)) ≤ _*p^3*w
   unfold paycheck
   have he : K^3≤K^4:=pow_le_pow_right₀ hK (by omega)
   have hp0 : 0 ≤ p:= (dry0 _).le
   have hw : 0≤w:= (d.narrowed k).tn0 _
   calc _ = 8*K^3*p^3*w*(p*box (k-d.a)) := by ring
        _ ≤ _ := by
          rw [hg,mul_one]
          have hk:=mul_le_mul_of_nonneg_right (show 8*K^3≤64*K^4 from by linarith [show 0≤K^4 by positivity])
                          (show 0 ≤ p^3*w by positivity)
          linarith

lemma realize_pin {a : ℕ} {f : Pics n}
    (h:∀ s i j,f s i j≠0 → j∈dst d.S a s) : d.pinned a f := by
   unfold pinned wmask; ext s i j; split
   · rfl
   · next he=> exact Eq.symm (not_not.mp (fun e=>he (h _ _ _ e)))

lemma raw_fee {k : ℕ} (hp: 2^(nar d.a k)≤n) {K : ℝ} (hK:1≤K) {f g : Pics n}
    (hf:RCap K f) (hg:RCap K g) (hf':d.pinned (nar d.a k) f) (hg':d.pinned (nar d.a k) g) :
    d.ton (fun s i j=> d.carry k f s i j-d.carry k g s i j) ≤
       paycheck K*box (4*distn d.a k)*(d.narrowed (nar d.a k)).terr f g := by
   let c:=loaded n d.a k; let a:=nar d.a k
   let z:Pics n:=fun s i j=>f s i j-g s i j
   have he : d.pinned a z:= by
      have ht:d.wmask a z= fun s i j=> d.wmask a f s i j-d.wmask a g s i j := by
         unfold wmask z; ext s i j; split <;> simp_all
      unfold pinned; rw [ht,show d.wmask a f=f from hf',show d.wmask a g=g from hg']
   have hw : d.ton z=(d.narrowed a).ton z := by conv_lhs=>rw [← show d.wmask a z=z from he]
                                                exact d.tmask a (le_max_left ..) z
   have hx := (d.narrowed a).root_fee hf hg hK
   change d.ton (fun s i j=> c*f s i j-c*g s i j) ≤ _
   simp_rw [← mul_sub]; rw [d.tscale]; change |c| * d.ton z ≤ _
   have hc : 0 ≤ c := (cost_pos n _ _).le
   rw [abs_of_nonneg hc,hw]
   refine le_trans (mul_le_mul_of_nonneg_left hx hc) ?_
   let b:=box (4*distn d.a k)
   have hu : c≤16*b := burden hp
   have hk : 0≤K := by linarith
   have hv :=(d.narrowed a).tn0 (n:=n) (w:=0) (fun s i j=>fourth (f s i j)-fourth (g s i j))
   have hb : 0≤b := (box0 _).le
   rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hv
   apply le_trans (mul_le_mul_of_nonneg_right hu (show 0≤4*K^3 by positivity))
   unfold paycheck
   change _ ≤ _ * b
   have hz : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by omega)
   nlinarith

set_option maxHeartbeats 600000 in
/-- One collective loss of a wholly fine tail. X/rate d.a are the raw units. -/
lemma fine_tail {X0 : Mat} {K : ℝ} {m : ℕ}
    (hK:1≤K) (hp : 2^d.a ≤ n) (hv : 2^d.u ≤ n)
    (hC:d.S.card≤d.N)
    (he:∀ i∈d.S,∀ j∈d.S,0≤X0 i j ∧ X0 i j ≤ K*rate (d.a+m))
    (hr:∀ i∈d.S,∑ j∈d.S,X0 i j ≤ K) :
    d.ton (n:=n) (w:=0) (fun _ i j=> X0 i j / rate d.a) ≤ 4*K*dry m^3 := by
   let f:=rate d.a; let g:=rate d.u; let a:=dry m
   have hf : 0<f:=rate_pos _
   have hg : 0<g:=rate_pos _
   have ha : 0≤a:= (dry0 _).le
   have hk : 0≤K:=by linarith
   have he2 : rate (d.a+m) = a^4*f := by rw [rr,dryP,mul_pow,mul_comm]; rfl
   let T:Mat:=fun i j=> (X0 i j/f)^4
   have H (i) (h:i∈d.S) :
      (∑ j∈d.S,T i j) ≤ K^4*(a^3)^4/f := by
     have hl (j) (hj:j∈d.S) :
        T i j≤ (K*a^4)^3 * (X0 i j/f) := by
       obtain ⟨h1,h2⟩:= he i h j hj
       have hh : X0 i j/f ≤ K*a^4 := by
          rw [div_le_iff₀ hf]
          rw [he2] at h2; linarith
       have he : 0≤X0 i j/f := div_nonneg h1 hf.le
       unfold T
       rw [pow_succ]
       exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hh 3) he
     apply le_trans (sum_le_sum hl)
     rw [← mul_sum, ← sum_div]
     apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hr i h) hf.le)
                            (show 0≤(K*a^4)^3 by positivity))
     exact le_of_eq (by ring)
   apply (d.tm_le (n:=n) (w:=0) (c:=4*K*a^3) (by positivity)).mpr
   change d.ti (fun (_:Pool n)=> T) ≤ (4*K*a^3)^4
   rw [d.fpivot,d.fdet]
   have hz : 0 ≤ pct n d.u*pct n d.a := mul_nonneg (pct_pos (NeZero.pos _) _).le (pct_pos (NeZero.pos _) _).le
   have hz' : pct n d.u*pct n d.a ≤16*g*(16*f) :=
      mul_le_mul (pct_bounds hv).2 (pct_bounds hp).2 (pct_pos (NeZero.pos _) _).le (by positivity)
   have h1 (i) (hi:i∈d.S) :
      ∑ j∈d.S,pct n d.u*pct n d.a*T i j ≤ (4*K*a^3)^4 *g := by
        rw [← mul_sum]
        have hT := H i hi
        apply le_trans (mul_le_mul hz' hT (by unfold T; apply sum_nonneg; intros; positivity) (by positivity))
        exact le_of_eq (by field_simp <;> ring)
   apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum h1) (scaleM_nn _ _))
   simp only [sum_const,nsmul_eq_mul]
   obtain hn|hn:=Nat.eq_zero_or_pos d.N
   · unfold scaleM; rw [hn]; simp <;> positivity
   unfold scaleM; change ((d.N:ℝ)*g)⁻¹ * _ ≤_
   have he0 : 0 < (d.N:ℝ)*g:=mul_pos (by exact_mod_cast hn) hg
   have he1 : (d.S.card:ℝ)≤ d.N:=by exact_mod_cast hC
   rw [← div_eq_inv_mul,div_le_iff₀ he0]
   have hl := mul_le_mul_of_nonneg_right he1 (show 0≤(4*K*a^3)^4*g by positivity)
   linarith

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset Affine Square

variable {n : ℕ} [Fact n.Prime]

private lemma empty_seam (x y : ZMod n) (k j) (s : Env.Slice n k j 0) :
    (@Env.exportP n 0 0 _ k j x y le_rfl 0 s) = Env.outward k j x y s := by
   unfold Env.exportP; congr 1
   cases s with
   | mk a s =>
   cases s with
   | mk b s=>
   cases s with
   | mk c p=>
   apply Prod.ext
   · rfl
   apply Prod.ext
   · rfl
   apply Prod.ext
   · rfl
   exact Subsingleton.elim ..

lemma ebb_nn : 0<ebb ∧ ebb<1 := by
   have h : 1≤10*gap0 := by linarith [gapFuel_pos]
   obtain ⟨h,h1⟩ := loss_bounds (γ:=Env.Choice) h
   unfold ebb; constructor <;> linarith
lemma blow {e lam} (h:Wind e lam) {a : ℕ} (he:0<a) :
    ebb^(lam*a)*16 ≤dry (e*a)^4 := by
   have hz := pow_le_pow_left₀ (show 0≤ebb^lam*16 by have :=ebb_nn.1; positivity) h a
   rw [pow_mul,dryM]
   unfold Wind at h
   apply le_trans (b:=(ebb^lam*16)^a) ?_
   · exact hz.trans_eq (by rw [← pow_mul,← pow_mul,mul_comm a])
   · rw [mul_pow]
     have hx : (16:ℝ)≤16^a := calc
        _ = (16:ℝ)^1 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
     exact mul_le_mul_of_nonneg_left hx (pow_nonneg (pow_nonneg ebb_nn.1.le _) _)

lemma blows {e lam} (h:Wind e lam) {a : ℕ} (he:0<a) (k j) (x y : ZMod n) (f : Pool n→ℝ) :
   Env.cond k j x y (fun s=> (Env.sampling k j x y (d:=0) (w:=0) le_rfl (lam*a) f s-
                           Env.cond k j x y f)^4) ≤
        dry (e*a)^4 * Env.cond k j x y (fun s=>f s^4) := by
   have hx:= @Env.sampler_est n 0 0 _ k j x y le_rfl 0 (lam*a) f
   let o:= Env.outward k j x y (w:=0)
   have hs (s:Env.Slice n k j 0) :
         @Env.panel n 0 0 _ k j x y le_rfl 0 f s=f (o s) := by
      change f (_:_)=_
      exact congrArg f (empty_seam x y k j s)
   dsimp only at hx
   unfold mass4 at hx
   simp_rw [hs,empty_seam x y k j] at hx
   rw [show @Env.panel n 0 0 _ _ _ x y le_rfl 0 f=(fun i=>f (o i)) from funext hs] at hx
   unfold Env.cond
   apply le_trans hx
   have hv : 0≤ av (fun s:Env.Slice n k j 0=> f (o s)^4) := av_nonneg _ fun _ => by positivity
   rw [← mul_assoc]
   exact mul_le_mul_of_nonneg_right (blow h he) hv

namespace Axis
variable (d:Axis)

lemma windF {e lam} (h:Wind e lam) {a:ℕ} (he:0<a) (f:Pics n) :
   d.ton (d.fluke (lam*a) f) ≤ dry (e*a)*d.ton f := by
   apply (d.tm_le (mul_nonneg (dry0 _).le (d.tn0 f))).2
   rw [mul_pow,d.ton_four,← d.tmul]
   apply d.ftest; intro i hi j hj
   rw [d.fscalar]
   exact blows h he _ _ _ _ (fun s=> f s i j)

end Axis

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

namespace StepKey
variable (t : StepKey)

lemma allow_p (A M) : 0< allowance A M t := mul_pos (dry0 _) (box0 _)
lemma token_p (A M) : 0<t.token A M:=mul_pos (t.allow_p ..) (dry0 _)

lemma inactive {A M} (h:¬active A M t) : 1 ≤ allowance A M t := by
   unfold allowance
   have he := reunite (M/8)
   apply he.symm.le.trans (mul_le_mul_of_nonneg_left (box_mono (le_of_not_gt h)) (dry0 _).le)

lemma lower (k : ℕ) {v : StepKey} {B : ℕ} (hv : v.r<t.r) (ha:v.a≤ k+B)
    (hu:v.u≤t.u) (A m) :
    box (t.u-v.u)*allowance A m v ≤ box (2*B)*t.allowanceStep A m k := by
   unfold allowance allowanceStep allowance
   rw [mul_left_comm (box (t.u-v.u)),mul_left_comm (box (2*B)),← boxP,← boxP]
   apply mul_le_mul_of_nonneg_left (box_mono ?_) (dry0 _).le
   simp only
   have he:=Nat.mul_le_mul_left A (show v.r≤ t.r-1 by omega)
   omega

lemma budget_gap {M m} (h:m≤M) : dry (m/8)=dry (M/8)*box (M/8-m/8) := by
   let a:=m/8; let b:=M/8
   have hz:b=b-a+a:=by dsimp [a,b]; omega
   calc _ = dry (b-a+a)*box (b-a) := by
          rw [dryP,mul_comm (dry _*_),← mul_assoc,unify, one_mul]
        _ = _ := by change dry (b-a+a)*_=dry b*box _; congr 2; omega

lemma transfer {M m} (A k) (h:m≤M) (hp:0<t.r) :
    t.allowanceStep A m k=box (M/8-m/8) * ({t with a:=k}:StepKey).token A M := by
   unfold allowanceStep token allowance
   let a:=A*(t.r-1)
   have hv: A*t.r=a+A := by dsimp only [a]; rw [← Nat.mul_succ]; congr 1; omega
   dsimp only
   rw [budget_gap h,hv,← add_assoc,boxP (2*k+2*t.u+a) A]; change _ * box (2*k+2*t.u+a) = _
   rw [mul_assoc (dry _) (box _*box _) (dry A),mul_assoc (box _),unify,mul_one]; ring

lemma adjust (a k v) :
    salary a k * box (2*k+v) = dry (distn a k)*box (2*a+v) := by
   unfold salary distn; split
   · next h=>
      rw [show k-a=0 by omega,add_zero,← boxP]
      let d:=a-k
      have hh : 2*a+v=d+(d+(2*k+v)) := by dsimp [d]; omega
      rw [hh,boxP d (d+(2*k+v)),← mul_assoc,reunite,one_mul]
   · next h=>
      rw [show a-k=0 by omega,zero_add]
      let d:=k-a
      change dry d^3*_=dry d*_
      have hs : 2*k+v=d+d+(2*a+v):=by dsimp [d]; omega
      rw [hs,boxP,boxP]; rw [show dry d^3*(box d * box d * box (2*a+v))=
        dry d*box (2*a+v)*(dry d*box d)*(dry d*box d) from by ring,reunite]; ring

lemma divide {m M A} {k d} (h:m≤M) (he:M-m ≤ d+distn t.a k+1) (hp:1≤d) (hr:0<t.r) :
    salary t.a k*t.allowanceStep A m k ≤
       t.token A M * box (2*d) * dry (distn t.a k/2) := by
   rw [transfer t A _ h hr]
   have hz := adjust t.a k (2*t.u+A*t.r)
   simp only [← add_assoc] at hz
   let e:=distn t.a k
   change salary _ _ *_ ≤ t.token A M * box (2*d)*dry (e/2)
   calc
     _ = t.token A M * (box (M/8-m/8)*dry e) := by
       unfold token allowance
       dsimp only
       unfold e
       have he := congrArg (fun x=> (dry (M/8)*box (M/8-m/8)*dry A)*x) hz
       linear_combination he
     _ ≤ _ := by
       rw [mul_assoc]
       apply mul_le_mul_of_nonneg_left _ (t.token_p ..).le
       have he : M/8 - m/8 + e/2 ≤ 2*d + e := by dsimp [e]; omega
       have ht :=box_mono he
       rw [boxP,boxP] at ht
       let b:=box e; let c:=box (e/2)
       unfold dry
       rw [← div_eq_mul_inv,← div_eq_mul_inv, div_le_div_iff₀ (box0 _) (box0 _)]
       exact ht

lemma raw_pay {m M A} {k s} (h:m≤M) (he1:distn t.a k < s) (he:M-m≤ s+1) (hp:0<t.r) :
    box (4*distn t.a k)*t.allowanceStep A m k ≤
          t.token A M*box (8*s)*dry (distn t.a k/2) := by
    rw [transfer t A _ h hp]
    unfold token allowance
    dsimp only
    let d:=distn t.a k
    have hz : 4*d+(M/8-m/8)+(2*k+2*t.u+A*t.r)+d/2 ≤
                    8*s + (2*t.a+2*t.u+A*t.r) := by
       dsimp only [d] at *
       unfold distn at *
       omega
    have ht:= box_mono hz
    rw [boxP _ (d/2),boxP _ (2*k+2*t.u+A*t.r),boxP _ (2*t.a+2*t.u+A*t.r),
             boxP (4*d)] at ht
    have hk:=mul_le_mul_of_nonneg_right ht (show 0≤dry (d/2) from (dry0 _).le)
    have hh : box (4*d)*box (M/8-m/8) * box (2*k+2*t.u+A*t.r) ≤
       box (8*s)*box (2*t.a+2*t.u+A*t.r)*dry (d/2) := by
        simpa only [mul_assoc,unify,mul_one] using hk
    have he:=mul_le_mul_of_nonneg_right hh (mul_nonneg (dry0 (M/8)).le (dry0 A).le)
    unfold d at he; linear_combination he

lemma unbias (A M) (h:0<t.r) : dry M ^3 ≤ t.token A M := by
   have he:dry M≤dry (M/8) := dry_mono (by omega)
   calc
     _ ≤ dry M := by
       have h1:= dry_one M; have h2:=dry0 M
       exact le_trans (pow_le_pow_of_le_one h2.le h1 (show 1≤ (3:ℕ) by omega)) (by rw [pow_one])
     _ ≤ _ := he
     _ ≤ _ := by
        unfold token allowance
        have hh : A≤2*t.a+2*t.u+A*t.r := by nlinarith
        rw [mul_assoc]
        have ht := mul_le_mul_of_nonneg_right (box_mono hh) (dry0 A).le
        rw [unify] at ht
        exact le_trans (le_of_eq (mul_one _).symm) (mul_le_mul_of_nonneg_left ht (dry0 _).le)
end StepKey

/-- coefficient remainders when summing all scale offsets/slack levels -/
lemma breeze_charge (s d : ℕ) (h : d≤ s) :
    box (8*s)* dry (18*s) ≤ dry (8*d)*dry s := by
   rw [show 18*s=8*s+10*s by omega,dryP,← mul_assoc, unify,one_mul,← dryP]
   exact dry_mono (by omega)

lemma low_total (_ w : ℕ) : ∑ k∈range w,dry (k/2)≤4 := by
   let p (k : ℕ) := ∑ i∈range k,dry (i/2)
   have he (k : ℕ) : p (2*k)=2*∑ i∈range k,dry i := by
      induction k with
      | zero=>simp [p]
      | succ k ih=>
        unfold p
        rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ (n:=k)]
        change p (2*k)+_+_ = _
        rw [ih,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]; ring
   apply le_trans (b:=p (2*w))
   · unfold p
     exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _=>(dry0 _).le
   · rw [he]; linarith [thinSum (range w)]

lemma scale_total (F : Domain) (a) : ∑ k∈F,lull a k≤8 := by
   classical
   let T:=1+a+∑ k∈F,k
   let p (k:ℕ) :=dry (k/2)
   have ht (i) (h:i∈F) : i≤T := by
      have he :=single_le_sum (f:=fun i:ℕ=>i) (fun _ _=>Nat.zero_le _) h
      unfold T; omega
   let U:=F.filter (fun i=>i≤a)
   let V:=F.filter (fun i=>¬i≤a)
   have H (F : Finset ℕ) (f : ℕ→ℕ) (he:∀ i∈F,f i≤T)
       (hk:∀ i∈F,∀ j∈F,f i=f j → i=j) :
       ∑ i∈F,p (f i)≤4 := by
      rw [← sum_image (f:=p) (by intros i hi j hj; exact hk i hi j hj)]
      apply le_trans (b:=∑ i∈range (T+1),p i)
      · refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>(dry0 _).le)
        intro i hi
        obtain ⟨j,hj,rfl⟩:=mem_image.mp hi
        exact mem_range.2 (by have := he j hj; omega)
      exact low_total 0 _
   have h1 : ∑ i∈U, lull a i ≤4 := by
      apply le_trans (b:=∑ i∈U,p (a-i))
      · apply sum_le_sum
        intro i hi; unfold p lull distn; rw [Nat.sub_eq_zero_of_le (mem_filter.1 hi).2,add_zero]
      apply H
      · intro i hi; unfold T; omega
      intro i hi j hj e; obtain ⟨h1,h2⟩:=mem_filter.mp hi
      obtain ⟨h3,h4⟩:=mem_filter.mp hj; omega
   have h2 : ∑ i∈V, lull a i ≤4 := by
      apply le_trans (b:=∑ i∈V,p (i-a))
      · apply sum_le_sum
        intro i hi; unfold p lull distn; rw [Nat.sub_eq_zero_of_le (not_le.mp (mem_filter.1 hi).2).le,zero_add]
      apply H
      · intro i hi; exact le_trans (Nat.sub_le i a) (ht i (mem_filter.1 hi).1)
      intro i hi j hj e; obtain ⟨h1,h2⟩:=mem_filter.mp hi; obtain ⟨h3,h4⟩:=mem_filter.mp hj
      omega
   have e := sum_filter_add_sum_filter_not F (fun i=>i≤a) (lull a)
   rw [←e]; linarith

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Stair

variable (s : Stair)
lemma length_pos : 0< s.L:= by unfold L; omega

lemma wide_nn : 0 ≤ s.wide := (s.key.token_p ..).le
lemma theta_nn (m k) : 0 ≤ s.theta m k := (StepKey.allow_p ..).le
lemma reach_le (k i) : s.reach k i≤ s.M - s.cut k := by
   unfold reach; omega
lemma reach_M (k i) : s.reach k i ≤ s.M := Nat.sub_le _ _
lemma reach_loss (k i) : s.M-s.reach k i ≤ s.gap i+s.cut k := by unfold reach; omega
lemma under (k i) : s.yoke k i ≤ s.reach k i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i=>
    rw [yoke]; unfold reach
    have he : s.gap (i+1) ≤ s.gap i := gapD_mono (show i≤ i+1 by omega)
    omega

lemma precision (h : 0 < s.key.r) (k i) :
    salary s.key.a k*s.theta (s.reach k i) k ≤
       s.wide*box (2*s.gap i)*lull s.key.a k := by
   apply s.key.divide (s.reach_M k i) _ (gapD_pos ..) h
   simpa only [gap,cut,← add_assoc] using s.reach_loss k i

lemma cheap {m k i} (he:m< s.reach k i) :
    s.gap i ≤ s.slack m ∧ s.cut k ≤ s.slack m ∧ m+1< s.M := by
  have hh : 1 ≤ s.gap i:= gapD_pos ..
  unfold reach at he
  unfold slack; omega

lemma pegged {m k i} (h:0< s.key.r) (he:m< s.reach k i) {x} (hx:x=m ∨ x=m+1) :
    box (4*distn s.key.a k)*s.theta x k ≤
       s.wide*box (8*s.slack m)*lull s.key.a k := by
   obtain ⟨hc,hd,hm⟩:=s.cheap he
   apply s.key.raw_pay (by omega)
   · unfold cut at hd; omega
   · unfold slack; omega
   exact h

lemma slack_plan (i k) :
    ∑ j∈range (s.reach k i),dry (s.slack j) ≤2 := by
   rw [← sum_image (f:=dry)]
   · apply thinSum
   intro a ha b hb h; unfold slack at h
   replace ha:=mem_range.1 ha; replace hb:=mem_range.1 hb
   have he: a+1< s.M:=(s.cheap ha).2.2
   have hz: b+1< s.M:=(s.cheap hb).2.2
   omega

lemma union_sum (i k : ℕ) (f : ℕ→ℝ) :
    ∑ j∈range (s.yoke k i),f j + ∑ j∈s.layers k i,f j =
        ∑ j∈range (s.yoke k (i+1)),f j := by
   change _ + ∑ j∈Ico (s.yoke k i) (s.reach k i),f j= ∑ j∈range (s.reach k i), f j
   rw [sum_Ico_eq_sub f (s.under k i)]; ring

end Stair
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]
lemma rel_nn {x d : ℝ} (h:0≤d) : 0≤ rel x d := by unfold rel; positivity
lemma toll_nn {b x d} (h:0≤d) : 0≤toll b x d := by unfold toll; split; exact rel_nn h; positivity
lemma rel_tip {x d:ℝ} (h:0≤d) : rel x d≤ |x| := by
   apply le_trans (min_le_right ..)
   rw [div_le_iff₀ (by linarith)]
   nlinarith [abs_nonneg x]
lemma toll_tip {b x d} (h:0≤d) : toll b x d≤|x| := by unfold toll; split; exact rel_tip h; rfl
lemma rel_subadd {x y d : ℝ} (h:0≤d) : rel (x+y) d ≤ rel x d+rel y d := by
   obtain h0:0<1+d:=by linarith
   unfold rel
   have hx : 0≤|x|/(1+d):=by positivity
   have hy : 0≤|y|/(1+d):=by positivity
   have hh := div_le_div_of_nonneg_right (abs_add_le x y) h0.le
   rw [add_div] at hh; grind
lemma toll_add {b x y d} (h:0≤d) : toll b (x+y) d≤toll b x d+toll b y d := by
   cases b
   · exact abs_add_le _ _
   exact rel_subadd h
lemma toll_minus (b) (x d:ℝ) : toll b (-x) d=toll b x d := by simp [toll,rel]
lemma toll_sum {d : ℝ} {α : Type} (S : Finset α) (b : Bool) (h : 0≤d) (f : α→ℝ) :
   toll b (∑ i∈S,f i) d≤∑ i∈S,toll b (f i) d := by
   classical
   induction S using Finset.induction_on with
   | empty=>simp [toll,rel]
   | @insert i S hi ih=>
     rw [sum_insert hi,sum_insert hi]; exact le_trans (toll_add h) (add_le_add_right ih _)

namespace Line

variable (f : Line n)
lemma runoff (s : Stair) (d:Axis) (k i : ℕ) (hi:f.seq 0=fun _ _ _=>0)
   (u x y) :
   ∑ m∈range (s.yoke k i),f.pick s d m u x y=
       f.weatherR s d k i u x y+d.fm (f.seq (s.yoke k i)) x y := by
   have he (t) : ∑ m∈ range t,f.pick s d m u x y=
       ∑ m∈range t,f.wear s d m u x y+d.fm (f.seq t) x y := by
     induction t with
     | zero=> rw [hi]; simp only [range_zero,sum_empty,zero_add]
              simp [Axis.fm, Env.cond,av_zero]
     | succ t ih=>
       rw [sum_range_succ,sum_range_succ,ih,wear]
       have hm : d.fm (f.shake t) x y=d.fm (f.seq (t+1)) x y-d.fm (f.seq t) x y:=d.fmean_sub ..
       unfold Axis.fluke
       rw [hm]; unfold pick; ring
   exact he _

lemma Due.enlarge {s : Stair} {k d D b c c'} {f:Line n} (h:Due s k d D b c f)
     (he:c ≤ c') : Due s k d D b c' f := by
   refine ⟨h.pos.trans he,h.eve,fun m e=>(h.accuracy _ e).trans ?_,
      fun m e=>(h.progress _ e).trans ?_⟩
   · exact mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right he (paypos ..).le) (s.theta_nn ..)
   exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right he (box0 _).le)
                 (add_nonneg (s.theta_nn ..) (s.theta_nn ..))

lemma winning {s k d D b c} (h : Due s k d D b c f) (hr : 0< s.key.r) (i) :
   d.ton (n:=n) (w:=0)
        (fun _ x y=>toll b (d.fm (f.seq (s.reach k i)) x y-f.account x y) (D x y)) ≤
            c * s.wide * liftB 2 s.L i * lull s.key.a k := by
   apply (h.accuracy _ (s.reach_le k i)).trans
   have he := mul_le_mul_of_nonneg_left (s.precision hr k i) h.pos
   unfold liftB; unfold Stair.gap at he; linarith

lemma foggy {s k d D b c} (h : Due s k d D b c f) (hw:Wind 18 s.lam) (hr:0< s.key.r)
    (i) :
    d.ton (f.weatherR s d k (i+1)) ≤ 4*c*s.wide*decay s.L i*lull s.key.a k := by
   unfold weatherR
   apply le_trans (d.tseries (fun m=>f.wear s d m) _)
   let C:=2*c*s.wide *decay s.L i*lull s.key.a k
   have h0:=h.pos
   let u:=lull s.key.a k
   have hu : 0≤u:=(dry0 _).le
   have heC:0≤ C := by
     have :=s.wide_nn
     change 0≤2*c*s.wide*dry _*u; have hv:0≤dry (8*gapD s.L i):= (dry0 _).le
     positivity
   have he (m) (e:m< s.reach k i) :
      d.ton (f.wear s d m) ≤ C*dry (s.slack m) := by
     obtain ⟨h1,h2,h3⟩:= s.cheap e
     let r:=s.slack m
     have hs : 0 < r:=lt_of_lt_of_le (gapD_pos ..) h1
     apply (d.windF hw hs _).trans
     have hf:=h.progress _ (le_trans (show m+1 ≤ s.reach k i from e) (s.reach_le ..))
     have ht:=s.pegged (k:=k) hr e (Or.inl rfl)
     have hx:=s.pegged (k:=k) hr e (Or.inr (Eq.refl (m+1)))
     have ha : d.ton (f.shake m) ≤ 2*c*(s.wide*box (8*r)*lull s.key.a k) := by
        apply hf.trans
        rw [mul_assoc c,mul_add (box _)]
        linarith [mul_le_mul_of_nonneg_left (add_le_add ht hx) h0]
     let K:= 2*c*s.wide*lull s.key.a k
     have hz:=mul_le_mul_of_nonneg_left ha (dry0 (18*r)).le
     have hj : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) s.wide_nn) hu
     have h' : box (8*r)*dry (18*r) ≤ decay s.L i*dry r:= breeze_charge r (s.gap i) h1
     have hy:=mul_le_mul_of_nonneg_left h' hj
     apply hz.trans
     unfold K at hy; unfold C; change _ ≤ _ * dry r
     linarith
   change ∑ x∈range (s.reach k i),_ ≤ _
   apply le_trans (sum_le_sum (fun j (hj:j∈range (s.reach k i))=> he j (mem_range.1 hj)))
   rw [←mul_sum]
   have hx := s.slack_plan i k
   apply le_trans (mul_le_mul_of_nonneg_left hx heC)
   exact le_of_eq (by dsimp [C] <;> ring)

end Line
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma opposing (d:Axis) (f g : Pics n) :
    d.ton (fun s i j=> f s i j-g s i j)=d.ton (fun s i j=> g s i j-f s i j) := by
   rw [← d.ton_subnorm, ← d.ton_subnorm (f:=fun s i j=> g s i j-f s i j)]
   congr! 2
   ext; rw [abs_sub_comm]
lemma joint (d : Axis) (f g a : Pics n) :
    d.ton (fun s i j=> f s i j-g s i j) ≤ d.ton (fun s i j=>a s i j-f s i j)+
                        d.ton (fun s i j=>a s i j-g s i j) := by
   rw [opposing d a f]
   have he := d.tplus (fun s i j=> f s i j-a s i j) (fun s i j=> a s i j-g s i j)
   simp only [sub_add_sub_cancel] at he; exact he

namespace Line

lemma Due.negR {f:Line n} {s k d D b c} (h : Due s k d D b c f) :
    Due s k d D b c ⟨fun m u i j=> -f.seq m u i j,fun i j=> -f.account i j⟩ := by
   have hs:= h.eve
   refine ⟨h.pos,by ext; simp [hs],fun m hi=>?_,fun m hi=>?_⟩
   · dsimp only
     have he (i j) : d.fm (fun u i j=> -f.seq m u i j) i j= -d.fm (f.seq m) i j := by
        simpa only [neg_mul,one_mul] using (d.fscalar (-1) (f.seq m) i j)
     simp_rw [he,show ∀ x y:ℝ, -x - -y = -(x-y) from by intros; ring,toll_minus]
     exact h.accuracy m hi
   · unfold shake; simp_rw [show ∀ x y:ℝ,-x - -y = y-x from by intros; ring]
     rw [opposing]; exact h.progress m hi

/-- Build unscaled strand, including a column rank or vector mean, from
ordinary discrepancy of its full estimates to true pre-mean inputs. -/
lemma plain {s : Stair} {f:Line n} {d : Axis} {D b c}
    (h:0 ≤ c) {g:Pics n} (hd:∀ i∈d.S,∀ j∈d.S,0≤D i j)
    (hs:f.seq 0 = fun _ _ _=>0) (ht:∀ i∈d.S,∀ j∈d.S,d.fm g i j=f.account i j)
    (he:∀ m ≤ s.M-s.cut s.key.a,d.ton (fun u i j=>g u i j-f.seq m u i j) ≤
                  c*s.theta m s.key.a) : Due s s.key.a d D b c f := by
   let k:=s.key.a
   refine ⟨h,hs,fun m hm=>?_,fun m hm=>?_⟩
   · let w:Pics n:=fun u i j=>f.seq m u i j-g u i j
     have hh := he _ hm
     have hg (u:Pool n) (i j) (hi:i∈src d.S d.u u) (hj:j∈dst d.S d.a u) :
        |toll b (d.fm (f.seq m) i j-f.account i j) (D i j)| ≤ |d.fm w i j| := by
          have hx := hd i (mem_filter.1 hi).1 j (mem_filter.1 hj).1
          rw [← ht i (mem_filter.1 hi).1 j (mem_filter.1 hj).1, show d.fm w i j=_ from d.fmean_sub ..,abs_of_nonneg (toll_nn hx)]
          exact toll_tip hx
     have hw := d.torder hg
     refine hw.trans ?_
     rw [d.ton_subnorm (f:=fun s i j=> d.fm w i j)]
     apply (d.fnorm w).trans
     unfold w
     rw [opposing]
     simpa [salary,box] using hh
   · have ht1:= joint d (f.seq (m+1)) (f.seq m) g
     apply ht1.trans
     have h1:= he (m+1) hm; have h2:=he m (by omega)
     simp only [distn,Nat.sub_self,Nat.zero_add,Nat.mul_zero,box,pow_zero,mul_one]
     linarith

lemma principal {s : Stair} {k : ℕ} {d : Axis} {D : Mat} {c K : ℝ} {f:Line n}
    (h0 : d.a=s.key.a)
    {a : ℕ→ Pics n} {g : Pics n}
    (hs:f.seq=fun m=> d.carry k (a m)) (ha:a 0=fun _ _ _=>0)
    (he : ∀ i∈d.S,∀ j∈d.S,d.fm (d.carry k g) i j=f.account i j)
    (hh : ∀ i∈d.S,∀ j∈d.S,f.account i j≤K*D i j)
    (hd : ∀ i∈d.S,∀ j∈d.S,0≤D i j) (hu:1≤K) (hc:0 ≤ c)
    (hn:2^nar d.a k≤n)
    (hp : RCap K g) (hr:d.pinned (nar d.a k) g)
    (h:∀ m ≤ s.M-s.cut k,RCap K (a m) ∧ d.pinned (nar d.a k) (a m) ∧
           (d.narrowed (nar d.a k)).terr g (a m) ≤ c*s.theta m k) :
    Due s k d D true (Axis.paycheck K*c) f := by
   have hhk:0≤K:=by linarith
   have hv : 0≤Axis.paycheck K:=by unfold Axis.paycheck; positivity
   refine ⟨by positivity,?_,fun m hm=>?_,fun m hm=>?_⟩
   · rw [hs]; ext; simp only [ha,Axis.carry,mul_zero]
   · replace hh (i) (hi:i∈d.S) (j) (hj:j∈d.S) :
         d.fm (d.carry k g) i j≤K*D i j := by rw [he _ hi _ hj]; exact hh _ hi _ hj
     obtain ⟨h1,h2,h3⟩:=h m hm
     have ht := d.stream_fee hn hu hp h1 hr h2 hd hh
     have hy (i j) (hi:i∈d.S) (hj:j∈d.S) : toll true (d.fm (f.seq m) i j-f.account i j) (D i j)=
           rel (d.fm (d.carry k g) i j-d.fm (d.carry k (a m)) i j) (D i j) := by
        rw [hs,← he i hi j hj]; unfold toll rel; rw [abs_sub_comm]; rfl
     rw [d.ton_ext (f:=fun (_:Pool n) i j=> _) (g:=fun u i j=>
          rel (d.fm (d.carry k g) i j-d.fm (d.carry k (a m)) i j) (D i j))
                              (fun _ _ _ hi hj=>hy _ _ (mem_filter.1 hi).1 (mem_filter.1 hj).1)]
     have hx :=mul_le_mul_of_nonneg_left h3
         (show 0 ≤ Axis.paycheck K * salary d.a k from mul_nonneg hv (paypos _ _).le)
     apply (ht.trans hx).trans; rw [h0]; exact le_of_eq (by ring)
   · have hu (j : ℕ) (hj:j≤ s.M-s.cut k) :
       d.ton (fun u i t=>d.carry k g u i t-f.seq j u i t)≤
             Axis.paycheck K*c*box (4*distn s.key.a k)*s.theta j k := by
        obtain ⟨h1,h2,h3⟩:=h j hj
        rw [hs]
        have ht:= d.raw_fee hn hu hp h1 hr h2
        apply ht.trans
        apply le_trans (mul_le_mul_of_nonneg_left h3
          (show 0≤Axis.paycheck K*box (4*distn d.a k) from mul_nonneg hv (box0 _).le))
        rw [h0]; exact le_of_eq (by ring)
     unfold shake
     apply (joint d _ _ (d.carry k g)).trans
     linarith [hu (m+1) hm,hu m (by omega)]

end Line
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Flame
variable {n : ℕ} [Fact n.Prime]
variable (f : Flame n)

lemma prefix0 (s d u x y) : f.prefixR s d 0 u x y=0 := by simp [prefixR,first, Stair.yoke]
lemma next (s d i u x y) :
    f.prefixR s d i u x y+f.portion s d i u x y=f.prefixR s d (i+1) u x y := by
   unfold prefixR portion
   let p (j : ℕ) (t:Ray) := ∑ m ∈ range (s.yoke t.1 j),(f.lines (t:Ray)).pick s d m u x y
   have H (t:Ray) : p i t+(f.lines t).waveR s d t.1 i u x y = p (i+1) t :=
      s.union_sum i _ _
   have he : f.first i x y + (if i=0 then f.base x y else 0)=f.first (i+1) x y := by
      unfold first; by_cases hi:i=0 <;> simp [hi]
   have ht := sum_congr rfl (s₁:=f.rays) fun t _=> H t
   rw [sum_add_distrib] at ht
   change ∑ t∈f.rays,p i t+f.first i x y+(∑ t∈f.rays,_ +_) =
                ∑ t∈f.rays,p (i+1) t+ _
   linarith

lemma coupling {s d b c} (h:Owes s d b c f) (i u x y) :
    f.prefixR s d i u x y=f.central s d i x y+f.smoke s d i u x y := by
  unfold prefixR central smoke
  have hx := sum_congr (s₁:=f.rays) rfl fun j hj=>
                        (f.lines j).runoff s d j.1 i (h.due j hj).eve u x y
  rw [sum_add_distrib] at hx; rw [hx]; ring

lemma protocol {s : Stair} {c : ℝ} : 0 ≤ contract s c :=
   mul_nonneg (by positivity) (s.wide_nn)

lemma fumes {s d b c} (h:Owes s d b c f) (i : ℕ) :
    d.ton (f.smoke s d (i+1)) ≤ contract s c*decay s.L i := by
   apply le_trans (d.tseries (fun j=> (f.lines j).weatherR s d j.1 (i+1)) _)
   apply le_trans (sum_le_sum (fun j hj=>(f.lines j).foggy (h.due j hj) h.breeze h.on i))
   rw [← mul_sum]
   have hp:= s.wide_nn; have hc:0 ≤ c:= le_trans zero_le_one h.coef
   have hs : 0≤ decay s.L i:=(dry0 _).le
   apply le_trans (mul_le_mul_of_nonneg_left h.heat (by positivity))
   exact le_of_eq (by unfold contract; ring)

lemma pink {s d b c} (h:Owes s d b c f) (i : ℕ) :
    d.ton (n:=n) (w:=0) (fun _=>f.picture s d b i) ≤ contract s c*liftB 2 s.L i := by
   let p (j:Ray) : Mat:= fun x y=> d.fm ((f.lines j).seq (s.reach j.1 i)) x y-
                                         (f.lines j).account x y
   let m (j:Ray) : Pics n:= fun _ x y=> toll b (p j x y) (f.lamp x y)
   let v : Pics n := fun u x y=> ∑ j∈f.rays,m j u x y
   let z : Pics n:= fun _ x y=> |f.tail x y|
   have he (u:Pool n) (x y:ℕ) (hx:x∈ src d.S d.u u) (hy:y∈dst d.S d.a u) :
      |f.picture s d b i x y|≤ v u x y+z u x y := by
       have hl := h.positive x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
       have hz : f.central s d (i+1) x y - f.lamp x y =
                       ∑ j∈f.rays,p j x y+ -(f.tail x y) := by
          simp only [central,first,p,tail,sum_sub_distrib,show i+1≠0 by omega, ↓reduceIte,
            Stair.yoke]
          ring
       unfold picture; rw [abs_of_nonneg (toll_nn hl),hz]
       apply (toll_add hl).trans
       refine add_le_add (toll_sum _ _ hl _) (by rw [toll_minus]; exact toll_tip hl)
   have hs := d.torder he
   apply hs.trans
   apply (d.tplus v z).trans
   have h1 : d.ton z ≤ c*s.wide := by
      unfold z; rw [d.ton_subnorm]; exact h.gone
   let u:=liftB 2 s.L i
   have h0 := h.coef; have hp:=s.wide_nn
   have hu:1 ≤ u:=lift_one ..
   have h2 : d.ton v ≤ c^2*s.wide*u := by
      apply le_trans (d.tseries m _)
      apply le_trans (sum_le_sum (fun j hj=> show d.ton (m j) ≤ c*s.wide*u*lull s.key.a j.1 from
                          (f.lines j).winning (h.due j hj) h.on i))
      rw [← mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left h.heat (by positivity))
      exact le_of_eq (by ring)
   unfold contract; change _ ≤ _ * u
   have hh : c*s.wide ≤ c^2*s.wide*u :=
       le_trans (mul_le_mul_of_nonneg_right (by nlinarith : c ≤ c^2) hp)
                  (by nlinarith [show 0 ≤ c^2*s.wide from by positivity])
   have hk : 0 ≤ c^2*s.wide*u := by positivity
   linarith

lemma tip_noise {s d b c} (h:Owes s d b c f) (i u) {x y}
   (hx:x∈d.S) (hy:y∈d.S) :
   toll b (f.prefixR s d (i+1) u x y-f.lamp x y) (f.lamp x y) ≤
            f.picture s d b i x y + |f.smoke s d (i+1) u x y| := by
   rw [f.coupling h,show f.central s d (i+1) x y+ f.smoke s d (i+1) u x y-f.lamp x y=
           f.central s d (i+1) x y-f.lamp x y+ f.smoke s d (i+1) u x y by ring]
   have he := h.positive _ hx _ hy
   exact (toll_add he).trans (add_le_add_right (toll_tip he) _)

end Flame
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie Buf At Finset

variable {n w : ℕ} [Fact n.Prime]

namespace Spray
variable (s : Spray n w)

lemma ok {p M} (h:s.Works p M) {u i} (he:i∈s.src0 u) : (s.go u i).Good := by
    have H (j) (hj : j∈s.dst0 u) := h.side i (mem_filter.1 he).1 j (mem_filter.1 hj).1
    exact ⟨fun j _=>floor_pos ..,totaldust ..,fun i hi=>lead_dust _ _ _ hi,fun i _=>cap_K ..,
        fun j hj=>(H j hj).1,fun j hj=>by
         have := (H j hj).2.1
         by_cases h:j∈s.dst1 u <;> simp only [go,h,ite_true, if_true,ite_false, if_false]
         · exact this
         simp [zeta]; have :=smallp; positivity,
        fun j hj hx=> by
         have h := (H _ hj).2.2 hx
         simp [go,h]⟩

lemma pay_pub {p M} (h:s.Works p M) {i} (hi:i < s.L) :
    s.d.ton (s.pay i) ≤ 3*p*liftB s.b s.L i := by
   apply le_trans (s.d.tplus _ (s.fog i))
   have he := s.d.tplus (s.s1 i) (s.s2 i)
   have hv:=mul_le_mul_of_nonneg_left (decay_le s.b s.L i) h.pos
   linarith [h.noise i hi,h.h1 i hi,h.h2 i hi]

lemma binge_bits (j : ℕ) u i :
    (s.go u i).fatties j = retain s.d.a (s.heavy j i) u.2.1 := by
   ext x; simp only [go,Run.fatties,dst0,dst,retain,heavy,mem_filter]; tauto
lemma wrapped (j) u i : (s.go u i).binge j ↔ s.busy j i u.2.1 := by
   rw [Run.binge, binge_bits]; rfl

lemma cut_belly {p M} (h:s.Works p M) (j) {x} (hx:x∈s.d.S) :
   ((s.heavy j x).card:ℝ)*floorR s.b s.L j*rate s.d.a ≤ 4*M := by
   let u:=floorR s.b s.L j
   have he : (s.heavy j x).card * (u/4) ≤ ∑ k∈s.d.S,s.a x k := calc
      _ = ∑ i∈s.heavy j x, u/4 := by simp
      _ ≤ ∑ i∈s.heavy j x, s.a x i := sum_le_sum fun i hi=> le_of_lt (mem_filter.1 hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
                          fun i hi _=>(h.side _ hx _ hi).1
   have ht:= h.row x hx
   have hk := le_trans (mul_le_mul_of_nonneg_right he (rate_pos _).le) ht
   change _*u*_ ≤ _
   linarith

lemma raid {p M} (h:s.Works p M) (t i) {x y : ℕ} (hx:x∈s.d.S) (hy:y∈s.d.S) :
  atP t (↑y:ZMod n) (fun c:Channel n=> if s.busy i x c then (1:ℝ) else 0)
   ≤ (hefty M * firm s.b s.K s.L i)^4 := by
   let N : ℝ := capacity s.b s.K s.L i
   let z := floorR s.b s.L i
   let l:= s.heavy i x
   let R :=rate s.d.a
   let m := atP t (↑y:ZMod n) (fun c:Channel n=>if s.busy i x c then (1:ℝ) else 0)
   have hh : N*m ≤ 2*atP t (↑y:ZMod n) (tally s.d.a l) := by
      unfold m atP; rw [← av_cmul,← av_cmul]
      apply av_mono
      intro c; dsimp only; split
      · next e=>
        rw [mul_one]
        unfold busy at e; unfold N tally l
        exact_mod_cast e
      · rw [mul_zero]; unfold tally; positivity
   have hcap:=feed_power s.b s.K s.L i
   have hT : atP t (↑y:ZMod n) (tally s.d.a l)≤ 1+(l.card:ℝ)*(32*R):=
     tally_cond (S:=l) (fun i hi=>h.legal ((filter_subset _ _) hi)) h.window _ (mem_range.1 (h.legal hy))
   have hl:=s.cut_belly h i hx
   have hM:=h.mass
   have hz : 0<z:= floor_pos ..
   have hz' : z≤1:=dry_one _
   have hN : 0<N := by unfold N; exact_mod_cast cap_pos s.b s.K s.L i
   change (l.card:ℝ)*z*R≤4*M at hl
   change 1≤ N*z*(firm s.b s.K s.L i)^4 at hcap
   change m≤_
   apply le_of_mul_le_mul_left _ (show 0<N*z by positivity)
   have he2 : N*z*m ≤260*M := by
      have ht : N*m ≤2*(1+l.card*32*R) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left ht hz.le]
   apply le_trans he2 _
   have hE0 : hefty M ≥ 1024 := by unfold hefty; linarith
   have hE : 260*M ≤ (hefty M)^4 := by unfold hefty at *; nlinarith [sq_nonneg (M^2-1)]
   have hk:=mul_le_mul_of_nonneg_left hcap (show 0≤ (hefty M)^4 by positivity)
   rw [mul_pow]; linarith

end Spray
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

namespace Spray
variable {n w : ℕ} [Fact n.Prime]
variable (s : Spray n w)

lemma mnn (j) u i : 0≤ s.mh j u i:=add_nonneg (Axis.head_nn ..) (Axis.head_nn ..)
lemma nnn (j) u i : 0≤ s.nh j u i:=Axis.head_nn ..
lemma bnn (j) u i : 0≤ s.both j u i:=add_nonneg (s.mnn j u i) (s.nnn j u i)
lemma pointed {j p M} (h:s.Works p M) (hz:j < s.L) {u i} (hi:i∈s.src0 u) :
    (s.go u i).bad j ≤ s.both j u i := by
   apply rank_le (s.bnn ..)
   intro k hk
   apply le_trans (h.error j hz u i hi k hk)
   have hu (f : TableF n w) : f u i k ≤ s.d.head f u i :=
      le_trans (le_abs_self _) (s.d.head_ge f u i hk)
   exact add_le_add (add_le_add (hu ..) (hu ..)) (hu ..)

lemma nh_ub {p M} (h:s.Works p M) {j} (hi : j < s.L) :
    s.d.von (s.nh j) ≤ p*decay s.L j := by rw [nh,s.d.head_e]; exact h.noise _ hi
lemma mh_ub {p M} (h:s.Works p M) {j} (hi:j < s.L) :
    s.d.von (s.mh j) ≤ 2*p*liftB s.b s.L j := by
   apply le_trans (s.d.vplus (s.d.head (s.s1 j)) (s.d.head (s.s2 j)))
   rw [s.d.head_e,s.d.head_e]; linarith [h.h1 j hi,h.h2 j hi]
lemma both_ub {p M} (h:s.Works p M) {j} (hi:j < s.L) :
    s.d.von (s.both j) ≤3*p*liftB s.b s.L j := by
   apply le_trans (s.d.vplus (s.mh j) (s.nh j))
   have he := s.mh_ub h hi; have hn := s.nh_ub h hi
   linarith [mul_le_mul_of_nonneg_left (decay_le s.b s.L j) h.pos]

lemma false_nn (j) u i : 0≤ s.phantom j u i := by unfold phantom; split <;> norm_num
set_option maxHeartbeats 500000 in
lemma false_ub {p M} (h:s.Works p M) {j} (hi:j < s.L) :
    s.d.von (s.phantom j) ≤ 64*s.fc j*p*liftB s.b s.L j := by
   let N:ℝ:=capacity s.b s.K s.L j
   let R:=floorR s.b s.L j
   let A:= N/2*(R/8)^4
   let b:=liftB s.b s.L j
   let e:=s.fc j
   let f:=s.pay j
   have he (u) (i) (hx:i∈s.src0 u) :
       A*(s.phantom j u i)^4 ≤ ∑ k∈s.dst0 u,(f u i k)^4 := by
     unfold phantom; split
     · next hn=>
       simp only [one_pow,mul_one]
       apply le_trans (Run.fake (s.go u i) (s.ok h hx) hi hn.1 hn.2)
       apply sum_le_sum; intro k hk
       exact pow_le_pow_left₀ (Run.epi_nn ..) (h.error j hi u i hx k hk) 4
     · simp only [zero_pow ((show (4:ℕ) ≠ 0 by omega)),mul_zero]
       exact sum_nonneg fun _ _ => by positivity
   have ht : A * s.d.von (s.phantom j)^4≤ (3*p*b)^4 := calc
     _ = s.d.vi (fun u i=>A*s.phantom j u i^4) := by rw [s.d.von_four,s.d.vmul]
     _ ≤ _ := s.d.vi_mono he
     _ = s.d.ton (s.pay j)^4 := (s.d.ton_four _).symm
     _ ≤ _ := pow_le_pow_left₀ (s.d.tn0 _) (s.pay_pub h hi) _
   have hp:=h.pos; have hN : 0<N := by unfold N; exact_mod_cast cap_pos s.b s.K s.L j
   have hR : 0 < R:= floor_pos ..
   have hz : 0<e:= dry0 _
   have hb : 0<b:= box0 _
   have hu : 1 ≤ N*R^4*e^4 := forfeit s.b s.K s.L j
   change _ ≤ 64*e*p*b
   apply (s.d.vm_le (by positivity)).mpr
   rw [← s.d.von_four]
   apply le_of_mul_le_mul_left _ (show 0<A by unfold A; positivity)
   apply ht.trans
   let d:=p*b
   have hg : d^4 ≤ N*R^4*e^4*d^4 := by
      simpa using mul_le_mul_of_nonneg_right hu (show 0 ≤ d^4 by positivity)
   rw [show 3*p*b=3*d by dsimp [d]; ring, show 64*e*p*b=64*e*d by dsimp [d]; ring]
   unfold A
   nlinarith [show 0≤d^4 by positivity]

lemma chipH (j : ℕ) (f : TableF n w) :
    s.chipV j (s.d.head f)=s.d.head (s.chip j f) := by
   ext u i; exact (s.d.head_mask (fun u i=>s.busy j i u.2.1) f u i).symm

lemma busy_avg {p M} (h:s.Works p M) (j l) {x y : ℕ}
    (hx:x∈s.d.S) (hy:y∈s.d.S) (u : ℝ) :
      @Env.cond n w _ s.d.u l (↑x:ZMod n) (↑y:ZMod n)
          (fun c=> (if s.busy j x c.2.1 then u else 0)^4)
        ≤ (hefty M*s.fc j)^4*
             @Env.cond n w _ s.d.u l (↑x:ZMod n) (↑y:ZMod n) (fun _ => u^4) := by
   let F (c : Channel n) := (if s.busy j x c then u else 0)^4
   have he1 : @Env.cond n w _ s.d.u l (↑x:ZMod n) (↑y:ZMod n) (fun c=> F c.2.1)=
                   atP l (↑y:ZMod n) F := by
      unfold Env.cond atP
      simp only [av_prod,Env.outward,av_const]
   have hA (c:Channel n) : F c=u^4*(if s.busy j x c then (1:ℝ) else 0) := by
        unfold F; split <;> norm_num
   change @Env.cond n w _ _ _ _ _ (fun c=> F c.2.1) ≤ _
   rw [he1]
   simp only [Env.cond,atP,hA,av_const,av_cmul]
   have hv:=s.raid h l j hx hy
   conv_rhs => rw [mul_comm]
   exact mul_le_mul_of_nonneg_left hv (show 0≤u^4 by positivity)

set_option maxHeartbeats 500000 in
lemma slice_costa {p M} (h:s.Works p M) (j l) (f : Mat) :
    (s.d.narrowed l).ton (s.chip j (fun _=> f)) ≤
       hefty M*s.fc j*(s.d.narrowed l).ton (fun (_:X n w)=> f) := by
   let d:=s.d.narrowed l
   let c:=hefty M*s.fc j
   have hc:0 < c := mul_pos (show 0<hefty M by unfold hefty; linarith [h.mass]) (dry0 _)
   change d.ton _ ≤ c*d.ton _
   apply (d.tm_le (mul_nonneg hc.le (d.tn0 _))).mpr
   rw [mul_pow,d.ton_four, d.conditional,d.conditional]
   rw [mul_left_comm (c^4)]
   apply mul_le_mul_of_nonneg_left _ (scaleM_nn ..)
   rw [mul_sum]
   apply sum_le_sum; intro x hx
   rw [mul_sum]
   apply sum_le_sum; intro y hy
   rw [mul_left_comm (c^4)]
   refine mul_le_mul_of_nonneg_left (busy_avg s h j _ hx hy _) ?_
   exact mul_nonneg (pct_pos (NeZero.pos n) _).le (pct_pos (NeZero.pos n) _).le

lemma masked_leaf {p M} (h:s.Works p M) (i j) :
    s.d.von (s.chipV i (s.mh j)) ≤
      hefty M*s.fc i*(s.d.ton (s.s1 j)+s.d.ton (s.s2 j)) := by
   let w1:=s.d.head (s.s1 j)
   let w2:=s.d.head (s.s2 j)
   have he : s.chipV i (s.mh j)=fun u x=>s.chipV i w1 u x+s.chipV i w2 u x := by
      ext u x; unfold chipV; split
      · rfl
      · norm_num
   rw [he,mul_add]
   apply (s.d.vplus (s.chipV i w1) (s.chipV i w2)).trans (add_le_add ?_ ?_)
   · unfold w1
     rw [chipH,s.d.head_e]
     exact s.slice_costa h i s.d.a (s.lead j)
   unfold w2; rw [chipH,s.d.head_e]; unfold s2
   have hv (f : TableF n w) : s.chip i (s.d.wmask s.t f)=s.d.wmask s.t (s.chip i f) := by
      ext u x y; unfold chip Axis.wmask; grind
   rw [hv,s.d.tmask s.t h.kind,s.d.tmask s.t h.kind]
   exact s.slice_costa h i s.t (s.seedB j)
lemma masked_ub {p M} (h:s.Works p M) (i j) (he:j < s.L) :
    s.d.von (s.chipV i (s.mh j)) ≤
               hefty M*s.fc i*(2*p*liftB s.b s.L j) := by
   have ht : 0≤ hefty M := by unfold hefty; linarith [h.mass]
   apply (s.masked_leaf h i j).trans (mul_le_mul_of_nonneg_left _ (mul_nonneg ht (dry0 _).le))
   linarith [h.h1 j he,h.h2 j he]

end Spray
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

namespace Spray
variable {n w : ℕ} [Fact n.Prime]
variable (s : Spray n w)

lemma sky_nn (j) u i : 0≤ s.sky j u i := mul_nonneg
    (mul_nonneg (div_nonneg (by norm_num) smallp.le) (floor_pos ..).le) (s.bnn ..)
lemma clouds_nn u i : 0≤ s.clouds u i:=sum_nonneg fun _ _=> s.sky_nn ..
lemma trail_nn (j) u i : 0≤ s.trail j u i :=
    sum_nonneg fun k _=>mul_nonneg (by positivity) (by unfold chipV; split; apply s.mnn; norm_num)
lemma march_nn u i : 0≤ s.march u i:=sum_nonneg fun _ _=>s.trail_nn ..
lemma rim_nn u i : 0≤ s.rim u i:=mul_nonneg (by norm_num) (s.mnn ..)
lemma thunder_nn u i : 0≤ s.thunder u i:=
    sum_nonneg fun k _=>mul_nonneg (by positivity) (s.nnn ..)
lemma beasts_nn u i : 0≤ s.beasts u i:=sum_nonneg fun _ _=>s.false_nn ..
lemma sumB_nn u i : 0 ≤ s.sumB u i := by
   unfold sumB; linarith [s.clouds_nn u i,s.march_nn u i,s.rim_nn u i,s.thunder_nn u i,
                      s.beasts_nn u i]

lemma cloud_plan {p M} (h:s.Works p M) {u i} (hs:i∈s.src0 u) {j} (hj:j < s.L) :
    (s.go u i).rain j ≤ s.clouds u i := by
   unfold Run.rain clouds
   refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hj.le) (fun x hx _=>s.sky_nn x u i))
   apply sum_le_sum; intro k hk
   exact mul_le_mul_of_nonneg_left (s.pointed h ((mem_range.1 hk).trans hj) hs)
     (mul_nonneg (div_nonneg (by norm_num) smallp.le) (floor_pos ..).le)

lemma tail_route {p M} (h:s.Works p M) {u i} (hs:i∈s.src0 u) {j} (hi:j < s.L)
    (hh : s.L=j+1 ∨ (s.go u i).binge j) :
    (s.go u i).tail j ≤ s.march u i+s.rim u i+s.thunder u i := by
   let a:= (∑ k∈Ico j s.L,(32:ℝ)^(s.L-k)*s.mh k u i)
   let b:= (∑ k∈Ico j s.L,(32:ℝ)^(s.L-k)*s.nh k u i)
   have hz : (s.go u i).tail j≤a+b := by
      unfold Run.tail a b; rw [← sum_add_distrib]; apply sum_le_sum
      intro k hk; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (s.pointed h (mem_Ico.1 hk).2 hs) (by positivity)
   have hb : b≤ s.thunder u i := by
      apply sum_le_sum_of_subset_of_nonneg (fun k hi=>mem_range.2 (mem_Ico.1 hi).2)
                (fun k hk _=>mul_nonneg (by positivity) (s.nnn ..))
   apply hz.trans (add_le_add _ hb)
   obtain hl|hl:=hh
   · have hs0 : s.L-1=j := by omega
     have he : a=s.rim u i := by
       dsimp only [a,rim]
       rw [hl]
       simp
     rw [he]; linarith [s.march_nn u i]
   have ha : a=s.trail j u i := by simp [a,trail,chipV,(s.wrapped j u i).1 hl]
   have he : s.trail j u i ≤ s.march u i := by
      unfold march; exact single_le_sum (f:=fun k=> s.trail k u i) (fun k _=>s.trail_nn k u i) (mem_range.mpr hi)
   rw [ha]; linarith [s.rim_nn u i]

lemma receipt {theta C f p M} (h:s.Works p M) (hf:TS theta C f) (hz:delta≤theta)
    (hc:theta≤1) {u i k} (hi:i∈s.src0 u) (hk:k∈s.dst0 u) :
       |s.diff f u i k| ≤ Run.charge C*s.sumB u i := by
   let r:=s.go u i
   obtain ⟨j,hj,hl,hp⟩:=r.earliest h.len
   have hC := hf.start.one
   have h1 : 0<C^3 := pow_pos (by linarith) _
   have he1 : 1 ≤ Run.wideK (C+12) := by unfold Run.wideK; linarith
   have hu : C^3 ≤ Run.charge C := by unfold Run.charge; nlinarith
   by_cases he : r.L=j+1 ∨ r.binge j
   · have hT := s.tail_route h hi hj he
     have hD := s.cloud_plan h hi hj
     apply (r.wave (s.ok h hi) hf hz hc hj hl hk).trans (mul_le_mul_of_nonneg_left _ (by linarith))
     unfold sumB r; linarith [s.beasts_nn u i]
   obtain hl1 : r.overflow j:=hp.resolve_left (fun e=> he (Or.inl e))
   have hb : s.phantom j u i=1 := ite_eq_left ⟨⟨hl,hl1⟩,fun e=>he (Or.inr e)⟩
   have hp : 1≤ s.beasts u i := by
      unfold beasts
      exact le_trans (le_of_eq hb.symm) (single_le_sum (f:=fun k=>s.phantom k u i)
                        (fun k _=>s.false_nn k u i) (mem_range.2 hj))
   have hs : 1 ≤ s.sumB u i := by unfold sumB; linarith [s.clouds_nn u i,s.march_nn u i,s.rim_nn u i,s.thunder_nn u i]
   have hC0 (v : Blob) : 0≤fourth (v.val r.S r.K f k) ∧ fourth (v.val r.S r.K f k)≤C^3 :=
      ⟨fourth_nn _,hf.rootub ..⟩
   change |fourth ((r.mid s.L).val r.S r.K f k)-fourth (r.origin.val r.S r.K f k)| ≤ _
   obtain ⟨ha,hb⟩:=hC0 (r.mid s.L)
   obtain ⟨he,hk2⟩:=hC0 r.origin
   refine le_trans (b:=C^3) ?_ ?_
   · rw [abs_le]; constructor <;> linarith
   nlinarith

end Spray
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

namespace Spray
variable {n w : ℕ} [Fact n.Prime]
variable (s : Spray n w)

lemma vgeo {c : ℝ} (he:0 ≤ c) {f : ℕ→ Vertex n w}
    (h : ∀ i < s.L,s.d.von (f i) ≤ c*dry (gapD s.L i)) :
    s.d.von (fun u i=>∑ j∈range s.L,f j u i) ≤ c*2 := by
   apply le_trans (s.d.vseries f (range s.L))
   have hd := sum_le_sum (s:=range s.L) fun i hi=> h i (mem_range.1 hi)
   apply hd.trans
   rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (binsum s.L) he

lemma droplets_ub {p M} (h:s.Works p M) :
    s.d.von s.clouds ≤ droplets*p*2 := by
   let a:=24/small
   have hp:=h.pos; have ha : 0≤a:=div_nonneg (by norm_num) smallp.le
   apply s.vgeo (by change 0≤a*3*p; positivity) (f:=s.sky)
   intro j hi
   let r:=floorR s.b s.L j
   have hr : 0≤ r:= (floor_pos ..).le
   change s.d.von (fun u i=>a*r*s.both j u i) ≤ _
   rw [s.d.vscale,abs_of_nonneg (by positivity)]
   have he:=floor_lift s.b s.L j
   have ht:=mul_le_mul_of_nonneg_left (s.both_ub h hi) (show 0 ≤ a*r by positivity)
   refine ht.trans ?_
   change a*r*_ ≤ a*3*p*_
   change r*_ ≤ _ at he
   have hd:=mul_le_mul_of_nonneg_left he (show 0≤ a*3*p by positivity)
   linarith

lemma beasts_ub {p M} (h:s.Works p M) :
    s.d.von s.beasts ≤ 64*p*2 := by
   have hp:=h.pos
   apply s.vgeo (by positivity) (f:=s.phantom)
   intro j hi
   apply (s.false_ub h hi).trans
   have hh:= mul_le_mul_of_nonneg_left (firm_plain s.b s.K s.L j) (show 0≤64*p by positivity)
   unfold fc; linarith

lemma thunder_ub {p M} (h:s.Works p M) :
    s.d.von s.thunder ≤ p*2 := by
   apply s.vgeo h.pos (f:=fun j u i=>(32:ℝ)^(s.L-j)*s.nh j u i)
   intro j hi
   rw [s.d.vscale,abs_of_nonneg (by positivity)]
   calc _ ≤ _ := mul_le_mul_of_nonneg_left (s.nh_ub h hi) (by positivity)
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (cyclone hi) h.pos]

lemma rim_ub {p M} (h:s.Works p M) :
    s.d.von s.rim ≤32*2*p*box s.b := by
   have hl : s.L-1 < s.L := by have := h.len; omega
   unfold rim; rw [s.d.vscale]; norm_num
   have ht := s.mh_ub h hl
   have he : liftB s.b s.L (s.L-1)=box s.b := by unfold liftB; rw [gap_end,mul_one]
   rw [he] at ht; linarith

lemma march_ub {p M} (h:s.Works p M) :
    s.d.von s.march ≤ hefty M*2*p*2 := by
   have hp:=h.pos; have hM : 0 ≤ hefty M := by unfold hefty; linarith [h.mass]
   apply s.vgeo (by positivity) (f:=s.trail)
   intro i hi
   unfold trail
   apply le_trans (s.d.vseries (fun k u j=>(32:ℝ)^(s.L-k)*s.chipV i (s.mh k) u j) (Ico i s.L))
   let W (k : ℕ) := (32:ℝ)^(s.L-k)
   have hh (k) (hk:k∈Ico i s.L) :
     s.d.von (fun u j=>W k*s.chipV i (s.mh k) u j) ≤
        (hefty M*2*p)*(s.fc i)*(W k*liftB s.b s.L k) := by
      have h0 : 0≤W k := by unfold W; positivity
      rw [s.d.vscale,abs_of_nonneg h0]
      apply le_trans (mul_le_mul_of_nonneg_left (s.masked_ub h i k (mem_Ico.1 hk).2) h0)
      exact le_of_eq (by ring)
   apply (sum_le_sum hh).trans
   rw [← mul_sum, mul_assoc]
   exact mul_le_mul_of_nonneg_left (firm_tail s.b s.K s.L i hi) (by positivity)

lemma bprice_pos {M : ℝ} (h:1≤M) (b) : 0 < Bprice b M := by
   have hs:=smallp; have hb:=box0 b
   unfold Bprice droplets hefty
   have :0<M := by linarith
   positivity
lemma subtotal {p M} (h:s.Works p M) :
    s.d.von s.sumB ≤ Bprice s.b M*p := by
   let c : Vertex n w :=fun u i=> s.clouds u i+s.march u i
   let a : Vertex n w :=fun u i=> c u i+s.rim u i
   let b : Vertex n w :=fun u i=> a u i+s.thunder u i
   apply le_trans (s.d.vplus b s.beasts)
   have h1 : s.d.von b ≤ s.d.von a+s.d.von s.thunder:= s.d.vplus a s.thunder
   have h2 : s.d.von a ≤ s.d.von c+s.d.von s.rim:=s.d.vplus c s.rim
   have h3 : s.d.von c ≤ s.d.von s.clouds+s.d.von s.march:=s.d.vplus s.clouds s.march
   have h4:=s.thunder_ub h; have h5:=s.march_ub h; have h6:=s.droplets_ub h
   have h7:=s.rim_ub h; have h8:=s.beasts_ub h
   unfold Bprice; linarith

lemma charge_pos (C : ℝ) (h:1≤C) : 0≤Run.charge C := by
   unfold Run.charge Run.wideK
   have :0≤C:=by linarith
   positivity

set_option maxHeartbeats 500000 in
/-- Integrated buffered row estimate. -/
theorem compress {p M theta C f} (h:s.Works p M) (hf:TS theta C f)
    (hz:delta≤theta) (hc:theta≤1) :
    s.d.ton (s.diff f) ≤localP s.K s.b C M*p := by
   let g:= s.diff f
   let c:=Run.charge C
   let u:Vertex n w:=fun s' i=> (1+2*s.K:ℝ)*c*s.sumB s' i
   have hcp : 0 ≤ c := charge_pos C hf.start.one
   have hd (u i k : ℝ) (hi:0≤k) : u≤ i → k*u≤k*i := fun e => mul_le_mul_of_nonneg_left e hi
   have hv := s.sumB_nn
   have hh (w' i) (hi:i∈s.src0 w') :
       ∑ j∈s.dst0 w',g w' i j^4≤u w' i^4 := by
      let b:= c*s.sumB w' i
      let r:=s.go w' i
      let F (v : Blob) := r.S.filter fun j=>v.val r.S r.K f j≠0
      let t:=(F (r.mid r.L) ∪ F r.origin)
      have hs: t⊆s.dst0 w':= union_subset (filter_subset ..) (filter_subset ..)
      have he : ∑ j∈s.dst0 w',g w' i j^4=∑ j∈t,g w' i j^4 := by
         symm; apply sum_subset hs
         intro j hj hz
         have h1 : j ∈ r.S :=hj
         have ha : (r.mid r.L).val r.S r.K f j=0 := by
            by_contra e; exact hz (mem_union_left _ (mem_filter.mpr ⟨h1,e⟩))
         have hb : r.origin.val r.S r.K f j=0 := by
            by_contra e; exact hz (mem_union_right _ (mem_filter.mpr ⟨h1,e⟩))
         change (fourth ((r.mid r.L).val r.S r.K f j)-fourth (r.origin.val r.S r.K f j))^4=0
         rw [ha,hb]; norm_num
      have hk (v) : (F v).card≤ s.K:=Blob.support_size hf (lt_of_lt_of_le dp hz) _ _ _
      have hcard : t.card≤2*s.K :=
         le_trans (card_union_le ..) (by linarith [hk (r.mid r.L),hk r.origin])
      have hc1 : (t.card:ℝ)≤2*(s.K:ℝ) := by exact_mod_cast hcard
      have hc2 : (t.card:ℝ) ≤ (1+2*s.K:ℝ)^4 := by
         let v:ℝ:=2*s.K
         change (t.card:ℝ) ≤ (1+v)^4
         change (t.card:ℝ)≤v at hc1
         have hz : 0≤v:=by dsimp only [v] <;> positivity
         nlinarith [sq_nonneg v]
      calc _ = _:=he
           _ ≤ ∑ j∈t,b^4 :=
               sum_le_sum fun j hj=> by rw [← Meter.abs4];
                                        exact pow_le_pow_left₀ (abs_nonneg _) (s.receipt h hf hz hc hi (hs hj)) _
           _ = (t.card:ℝ)*b^4 := by simp
           _ ≤ (1+2*s.K:ℝ)^4*b^4 := mul_le_mul_of_nonneg_right hc2 (by positivity)
           _ = _ := by unfold b u; ring
   have hg : s.d.ton g ≤ s.d.von u :=
      (s.d.tm_le (s.d.vn0 _)).2 (by rw [s.d.von_four]; exact s.d.vi_mono hh)
   apply hg.trans
   unfold u; rw [s.d.vscale,abs_of_nonneg (by positivity)]
   have hl:= hd _ _ ((1+2*s.K:ℝ)*Run.charge C) (by change 0≤(1+2*s.K:ℝ)*c; positivity)
                         (s.subtotal h)
   unfold localP c; linarith

end Spray
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Flame
variable {n : ℕ} [Fact n.Prime]

lemma exact1 (s d a K) (v w : Flame n) (i q x y)
   (hx:x∈src d.S d.u q) (hy:y∈dst d.S d.a q) :
   (((spill s d a K v w).go q x).pile i y).1=v.prefixR s d i q x y := by
   induction i with
   | zero=>rw [v.prefix0]; rfl
   | succ i ih=>
     rw [← v.next s d]; rw [Run.pile]; rw [Pi.add_apply,Prod.fst_add,ih]
     congr 1
     change v.bundle _ _ _ _ _ _=_
     unfold bundle; rw [ite_eq_left ⟨hx,hy⟩]

lemma exact2 (s d a K) (v w : Flame n) (i q x y) (hx:x∈src d.S d.u q) :
   (((spill s d a K v w).go q x).pile i y).2=
               d.wmask a (w.prefixR s (d.narrowed a) i) q x y := by
   induction i with
   | zero=> rw [Axis.wmask, w.prefix0]; split <;> rfl
   | succ i ih=>
     rw [Run.pile,Pi.add_apply,Prod.snd_add,ih]
     change _+w.bundle s (d.narrowed a) i q x y=_
     unfold bundle Axis.wmask
     by_cases h:y∈dst d.S a q
     · simp only [Axis.narrowed,hx,h,and_self,ite_true, if_true]
       exact w.next s (d.narrowed a) i q x y
     · simp [h]

lemma outputcard (p q : ℝ) : min 1 (max p q) = max (min 1 p) (min 1 q) := by grind

set_option maxHeartbeats 500000 in
lemma earliestCost {s d a K c} {v w : Flame n} (h1:Owes s d true c v) (h2:Owes s (d.narrowed a) false c w)
    (j) (q x y) (hx:x∈src d.S d.u q) (hy:y∈dst d.S d.a q) :
        ((spill s d a K v w).go q x).epi j y≤(spill s d a K v w).pay j q x y := by
   have hi : x∈d.S := (mem_filter.mp hx).1
   have hh : y∈d.S := (mem_filter.mp hy).1
   let r:=d.narrowed a
   let C (f:Flame n) (d : Axis) := f.prefixR s d (j+1) q x y-f.lamp x y
   have e1:v.picture s d true j x y+|v.smoke s d (j+1) q x y|≥ rel (C v d) (v.lamp x y) :=
         v.tip_noise h1 j q hi hh
   have e2:w.picture s r false j x y+|w.smoke s r (j+1) q x y|≥ |C w r| :=
         w.tip_noise h2 j q hi hh
   have he : 0≤ rel (C v d) (v.lamp x y) := rel_nn (h1.positive x hi y hh)
   simp only [Run.epi,outputcard,exact1 s d a K v w _ q x y hx hy,exact2 s d a K v w _ q x y hx]
   simp only [Spray.pay,Spray.s1,Spray.s2,spill,Spray.go,Spray.dst1,Axis.wmask]
   by_cases hz:y∈dst d.S a q
   · simp only [hz,ite_true, if_true]; unfold C r at *; unfold rel at *
     grind
   · simp only [hz,ite_false, if_false,sub_self,abs_zero]
     unfold C r at *; unfold rel at *; grind

lemma ready {s : Stair} {d K a c M} {v w : Flame n}
   (hv : Owes s d true c v) (hw : Owes s (d.narrowed a) false c w)
   (hm:1≤M) (hl : legal n d.S) (hq : d.a≤a) (hz:2^d.a≤n)
   (hs : ∀ i∈d.S,∀ j∈d.S, |w.lamp i j|≤zeta ∧ (v.lamp i j ≤ At.small → w.lamp i j=0))
   (ht : ∀ i∈d.S,(∑ j∈d.S,v.lamp i j)*rate d.a≤ M) :
     (spill s d a K v w).Works (2*contract s c) M := by
   let z:=contract s c
   have hh : 0≤ z:=protocol
   have he (j) : z*liftB 2 s.L j≤2*contract s c*liftB 2 s.L j := by
       apply mul_le_mul_of_nonneg_right (show z≤2*z by linarith) (le_trans zero_le_one (lift_one ..))
   refine ⟨show 0≤2*z by positivity,hm,s.length_pos,hl,hq,hz,
      fun i hi j hj=> ⟨hv.positive i hi j hj,hs i hi j hj⟩,ht,
      fun i _ u j hj k hk=> earliestCost hv hw i _ _ _ hj hk,?_,?_,?_⟩
   · intro j _
     exact le_trans (v.pink hv j) (he j)
   · intro j _
     change d.ton (d.wmask a _)≤_
     rw [d.tmask _ hq]
     exact le_trans (w.pink hw j) (he j)
   · intro j _
     let f:Pics n:=fun u x y=> |v.smoke s d (j+1) u x y|
     let g:Pics n:=fun u x y=> |w.smoke s (d.narrowed a) (j+1) u x y|
     apply le_trans (d.tplus f (d.wmask a g))
     unfold f g; rw [d.ton_subnorm,d.tmask a hq, Axis.ton_subnorm]
     change _≤ _*decay s.L j
     linarith [v.fumes hv j,w.fumes hw j]

end Flame
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorOperations
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Error bounds for products, rank queries, and transported estimator values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Bounded row atoms in the common environment. -/
set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie Buf At Finset

variable {n : ℕ} [Fact n.Prime]
lemma upper_flip {k l : ℕ} (h:l≤k) (N) :
   scaleM N k = ratioN k l^4*scaleM N l := by
   unfold ratioN
   rw [← swell h]
   unfold scaleM
   obtain hn|hn:=Nat.eq_zero_or_pos N
   · simp [hn]
   have hK := (rate_pos k).ne'; have hL := (rate_pos l).ne'
   field_simp

lemma tile_zero (d : Axis) {K : ℝ} (h:0≤K) (D) : Tile d K D (n:=n) (fun _ _ _=>0) :=
   ⟨fun _ _ _ =>by simp [fourth,h], fun s x y =>by simp,fun s x S=>by simp⟩
omit [Fact (Nat.Prime n)] in
lemma shelf_zero (D) : Shelf D (n:=n) (fun _ _ _=>0):=by unfold Shelf; simp
lemma Tile.extend {d : Axis} {K L : ℝ} {u p} {f:Pics n} (h:Tile d K u f) (he:K≤L)
    (hp:u≤p) : Tile d L p f :=
       ⟨fun x i j=> ⟨(h.cap x i j).1,(h.cap x i j).2.trans he⟩,h.falls,
         fun s x S=> (h.rows s x S).trans hp⟩

namespace Axis
variable (d : Axis)

lemma vsmall (u : ℕ) (h:u≤d.u) (f : Paint n) :
    d.von f ≤ ratioN d.u u * (d.startd u).von f := by
   let c:=ratioN d.u u
   have ht : 0 ≤ c:= (box0 _).le
   change _ ≤ c*_
   apply (d.vm_le (mul_nonneg ht ((d.startd u).vn0 _))).2
   rw [mul_pow,Axis.von_four,d.vi_apply,vi_apply,upper_flip h _]
   rw [mul_assoc]
   refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono ?_) (scaleM_nn ..)) (by positivity)
   intro i; apply sum_le_sum_of_subset_of_nonneg (fun j hj=>?_) (fun j _ _=>by positivity)
   obtain ⟨he,hj⟩ := mem_filter.1 hj; exact mem_filter.2 ⟨he,contained _ u h hj⟩
lemma tsmall (u : ℕ) (h : d.a ≤ u) (f : Pics n) :
    (d.narrowed u).ton f≤d.ton f := by
   apply ((d.narrowed u).tm_le (d.tn0 _)).2
   rw [d.ton_four]
   apply d.vi_mono
   intro i j hi
   apply sum_le_sum_of_subset_of_nonneg (fun j hj=> ?_) (fun j _ _=>by positivity)
   obtain ⟨he,hj⟩:=mem_filter.1 hj; exact mem_filter.2 ⟨he,contained _ _ h hj⟩

lemma tperm (e:Equiv.Perm (Pool n)) (f : Pics n) :
   d.ti f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u (e s),
                              ∑ j∈dst d.S d.a (e s), f (e s) i j) := by
   rw [ti_apply]
   congr 1; exact (av_perm e (fun s=>∑ i∈src d.S d.u s,∑ j∈dst d.S d.a s,f s i j)).symm

lemma vperm (e:Equiv.Perm (Pool n)) (f : Paint n) :
   d.vi f=scaleM d.N d.u * av (fun s=>∑ i∈src d.S d.u (e s),f (e s) i) := by
   rw [vi_apply]; congr 1; exact (av_perm e _).symm

lemma ti_add (f g : Pics n) : d.ti (fun s i j=>f s i j+g s i j)=d.ti f+d.ti g :=
    Meter.add ..

/-- trivial root error against zero -/
lemma zero_root {K : ℝ} {D : ℕ} (h:2^d.u≤n) (he:d.S.card≤d.N)
    {f : Pics n} (hv:Tile d K D f) (hp:1≤K) :
     d.terr f (fun _ _ _=>0) ≤ 2*K*(D+1:ℝ) := by
   unfold terr
   apply (d.tm_le (by positivity)).2
   let g u i j := f u i j
   have hz (u) (i) :
      ∑ j∈dst d.S d.a u,(fourth (g u i j)-fourth 0)^4 ≤ (D:ℝ)*K^4 := by
     let T:=dst d.S d.a u
     let S:= T.filter (fun j=>f u i j≠0)
     rw [← sum_subset (s₁:= S) (s₂:=T) (filter_subset ..)]
     · have hi:S.card≤ D:=hv.rows ..
       calc
        _ ≤ ∑ j∈S,K^4 := sum_le_sum fun j _=>by
                  rw [show fourth 0=0 by simp [fourth],sub_zero]
                  exact pow_le_pow_left₀ (fourth_nn _) ((hv.cap u i j).2) _
        _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) (by positivity)
     · intro j hj hh
       have he : g u i j=0:=by unfold S g at *; by_contra he; exact hh (mem_filter.2 ⟨hj,he⟩)
       rw [he]; norm_num
   let u:= (D:ℝ)*K^4
   apply le_trans (d.vi_mono (fun s i _=> hz s i))
   change d.vi (fun _ _=>u)≤_
   have he1 : d.vi (n:=n) (w:=0) (fun _ _=>u)=u*(d.vi (n:=n) (w:=0) fun _ _=>1):= by
      simpa only [mul_one] using d.vmul (n:=n) (w:=0) (fun _ _=> 1) u
   rw [he1]; apply le_trans (mul_le_mul_of_nonneg_left (d.vi_one h he) (by dsimp only [u] <;> positivity))
   have hh1 : 0≤ (D:ℝ) := by positivity
   have hh2 : (D:ℝ)≤ (D+1:ℝ)^4 := by nlinarith [sq_nonneg ((D:ℝ)^2)]
   unfold u; linarith [mul_le_mul_of_nonneg_right hh2 (show 0≤K^4 by positivity)]

end Axis

namespace Builder
variable {d : Axis} (f : Builder d)

lemma tiling {C v} (g:Block n) (hb: TS f.tau C v) (ht:0<f.tau) (b : Bool) :
    Tile d (C^3) f.p.K (f.coins g v b) := by
    refine ⟨fun s i j=>?_,fun s i j e=>(Grid.pre_support _ _ hb ht _ _ e),
                       fun s x S=>(f.sess s).pre_count (g s) hb ht x S⟩
    unfold coins Grid.pre; split
    · exact ⟨hb.nn ..,hb.rootub ..⟩
    have he:0≤C^3:=pow_nonneg (by linarith [hb.start.one]) _
    norm_num [fourth,he]
lemma tiling_out {C v} (g:Block n) (hb:TS f.tau C v) (ht:0<f.tau)
    (b : Bool) (w : Paint n) (h : ∀ s i,in01 (w s i)) :
    Tile d (C^3) f.p.K (f.wrapped g v b w) := by
   have he:= f.tiling g hb ht b
   have hh (s i j) : f.wrapped g v b w s i j≠0 → f.coins g v b s i j≠0 :=
      fun e hi=> e (show f.coins g v b s i j*_ *_=0 from by rw [hi]; ring)
   refine ⟨fun s i j=>?_,fun s i j e=>he.falls s i j (hh s i j e),fun s i S=>le_trans
      (card_le_card ?_) (he.rows s i S)⟩
   · obtain ⟨h1,h2⟩:=he.cap s i j
     let a:=f.coins g v b s i j
     let c:=(f.sess s).incG (g s) j
     let r:=w (crossP s) j
     change 0≤a*c*r ∧ fourth (a*c*r)≤_
     have hh:in01 c:= Grid.incG_bounds ..
     have hv:in01 r:=h _ _
     obtain ⟨hs1,hs2⟩:=hh; obtain ⟨hx1,hx2⟩:=hv
     have hA:0≤a:=h1
     refine ⟨by positivity,(fourth_mono (b:=a) ?_).trans h2⟩
     have he : a*c≤a:=by nlinarith
     nlinarith [show 0≤a*c by positivity]
   intro x hi
   exact mem_filter.mpr ⟨(mem_filter.1 hi).1,hh s i x (mem_filter.1 hi).2⟩

lemma fromshelf (g:Block n) {v} (ht:0<f.tau) (h:f.c=true)
    (b B : Bool) (w: Paint n)
    (hw : ∀ x≤f.tau/2,v x=0) :
    Shelf (clim f.p) (f.wrapped g (mainT f.tau v B) b w) := by
   intro s j S
   let p:=f.sess s
   let G : ℕ→Blob.Guess:=fun x=>⟨fun y=> ((g s x).ts y).1,(g s x).rk p.dst p.p.K⟩
   have he : p.Agree (g s) G := by
      intro x _
      change Blob.acc _ _ _ _ f.tau
      simp [G,Blob.acc,show 0≤f.tau/10000 by positivity]
   apply le_trans (card_le_card ?_) (p.degree_in G j h S)
   intro x hx; obtain ⟨h1,h2⟩:=mem_filter.1 hx
   exact mem_filter.2 ⟨h1,p.nonzero_present (g s) ht he hw h2⟩

lemma bolts {g:Block n} {v} {w : Paint n} :
    d.pinned f.t (f.wrapped g v true w) := by
   apply d.realize_pin; intro s i j
   unfold wrapped Grid.result Grid.pre
   split
   · next he=>
     intro _
     obtain ⟨ha,hb,hc⟩:=he
     exact hc.resolve_left (by simp)
   · intro h; exact False.elim (h (by ring))

end Builder

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma spins {k : ℕ} (h : 2^k≤n) : in01 (peeler n k) :=
   ⟨(div_pos (rate_pos _) (pct_pos (NeZero.pos _) _)).le,
     (div_le_one (pct_pos (NeZero.pos _) _)).mpr (pct_bounds h).1⟩

lemma spliff (x y : ℝ) : (x+y)^4≤8*(x^4+y^4) := by
   have e := Analysis.even4 x y
   linarith [show 0≤(x-y)^4 by positivity]

/-- Product split using final support of F and initial support of G.
For a product-stochastic pair use mixture contraction individually per path. -/
lemma split_product {K x y p q : ℝ} (hx:0≤x) (_:0≤y)
    (hp:0≤ p) (_:0≤ q) (hb:fourth p ≤ K) (he:fourth y≤K) :
    (fourth (x*y)- fourth (p*q))^4 ≤
      8*K^4*((if y≠0 then (fourth x-fourth p)^4 else 0)
                     +(if p≠0 then (fourth y-fourth q)^4 else 0)) := by
   let a:=fourth x; let b:=fourth y; let c:=fourth p; let d:=fourth q
   rw [fourth_mul hx,fourth_mul hp]
   change (a*b-c*d)^4≤ _
   have hu {v : ℝ} (h:fourth v≤K) (x : ℝ) :
         (fourth v*x)^4 ≤ K^4*(if v≠0 then x^4 else 0) := by
      by_cases he:v=0
      · simp [he,fourth]
      · rw [ite_eq_left he, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fourth_nn _) h _) (by positivity)
   rw [show a*b-c*d=b*(a-c)+c*(b-d) by ring]
   apply le_trans (spliff ..)
   have e1:= hu he (a-c); have e2:=hu hb (b-d)
   dsimp only [a,b,c,d] at e1 e2 ⊢
   linarith

lemma combine4 {a b : ℝ} (h:0≤a) (e:0≤b) : a^4+b^4≤ (a+b)^4 := by
   nlinarith [show 0≤a^2*b^2 by positivity,show 0≤a*b^3 by positivity,show 0≤a^3*b by positivity]

lemma slots (b : ℝ) (h:0≤b) {K : ℕ} (S : Domain) (f : ℕ→ℝ)
    (hr:(S.filter fun i=> f i≠0).card≤ K) :
    ∑ j∈S,(if f j≠0 then b else 0)≤K*b := by
   rw [←sum_filter]
   simp only [sum_const,nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) h

namespace Axis
variable (d : Axis)

/-- terminal sum eliminated by right row support -/
lemma spotL_on (k : ℕ) (f g : Pics n) (D : ℕ) (h:∀ s x (S:Domain),
    (S.filter fun i=> g s x i≠0).card ≤ D) :
    d.ti (d.spotL k f g) ≤ D * (d.deckX k).ton f ^4 := by
   rw [ton_four,d.ti_apply, (deckX d k).tperm leftP]
   rw [mul_left_comm (D:ℝ), ← av_cmul (↑D:ℝ)]
   apply mul_le_mul_of_nonneg_left (av_mono _) (scaleM_nn ..)
   intro s
   unfold spotL
   dsimp only [deckX,narrowed]
   rw [mul_sum]
   apply sum_le_sum; intro i hi
   rw [sum_comm,mul_sum]
   apply sum_le_sum; intro j hj
   exact slots _ (by positivity) _ _ (h _ _ _)

/-- release old source to charge right discrepancies -/
lemma spotR_on (k l : ℕ) (f g : Pics n) (D : ℕ) (h:Shelf D f) (hl:l ≤ d.a) (hk:k≤d.u) :
    d.ti (d.spotR k f g) ≤ ratioN d.u k ^4 * (D * (d.deckY k l).ton g^4) := by
   rw [ton_four,d.ti_apply, (deckY d k l).tperm rightP]
   rw [mul_left_comm (D:ℝ),← av_cmul (↑D:ℝ), upper_flip hk _,mul_assoc]
   have hp:0 ≤ ratioN d.u k ^4:=by positivity
   apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono _) (scaleM_nn ..)) hp
   intro s
   dsimp only [deckY,narrowed,startd]
   unfold spotR
   let X0:=src d.S d.u s; let Y:=dst d.S d.a s; let Z:=d.midpoint k s
   let W:=dst d.S l (rightP s)
   change ∑ i∈ X0,∑ j∈Y,∑ x∈Z,_ ≤ (D:ℝ)*∑ x∈Z,∑ j∈ W, _
   have hz : Y ⊆ W := by
      intro i hi; obtain ⟨hh,he⟩:= mem_filter.1 hi
      exact mem_filter.2 ⟨hh,contained _ _ hl he⟩
   rw [sum_comm]
   calc _ ≤ ∑ j∈Y,∑ x∈Z,(D:ℝ)*g (rightP s) x j ^4 := by
             apply sum_le_sum; intro j hj; rw [sum_comm]
             apply sum_le_sum; intro x hx
             exact slots _ (by positivity) _ _ (h _ _ _)
        _ ≤ _ := by
            rw [sum_comm (s:=Y),mul_sum]
            apply sum_le_sum; intro x hx
            rw [mul_sum]; exact sum_le_sum_of_subset_of_nonneg hz (fun _ _ _=>by positivity)

lemma swaying {k} (h:2^k≤n) {K : ℝ} {f g p q : Pics n}
    (hf:RCap K f) (hg:RCap K g) (hp:RCap K p) (hq:RCap K q) (s x y) :
    (flaw (d.pass k f g) (d.pass k p q) s x y)^4 ≤
       8*K^4*(d.spotL k (flaw f p) g s x y+d.spotR k p (flaw g q) s x y) := by
   let a:= peeler n k
   have hm : in01 a:=spins h
   let F:=fun i=>f (leftP s) x i; let G:=fun i=>g (rightP s) i y
   let P:=fun i=>p (leftP s) x i; let Q:=fun i=>q (rightP s) i y
   let T:=d.midpoint k s; let m:=Meter.Sum T
   unfold flaw pass
   rw [fourth_mul hm.1, fourth_mul hm.1,←mul_sub,mul_pow,fourth_four hm.1]
   have hh := mixtures m (fun i=> F i * G i) (fun i=> P i * Q i)
                  (fun i=>mul_nonneg (hf ..).1 (hg ..).1) (fun i=>mul_nonneg (hp ..).1 (hq ..).1)
   change a* (fourth (m.I _) - fourth (m.I _))^4 ≤ _
   apply le_trans (b:= (fourth (m.I fun i=> F i* G i)-fourth (m.I fun i=>P i*Q i))^4)
   · exact le_trans (mul_le_mul_of_nonneg_right hm.2 (by positivity)) (le_of_eq (one_mul _))
   apply hh.trans
   unfold spotL spotR
   rw [← sum_add_distrib,mul_sum]
   apply sum_le_sum; intro i hi
   exact split_product (hf ..).1 (hg ..).1 (hp ..).1 (hq ..).1 (hp ..).2 (hg ..).2

set_option maxHeartbeats 600000 in
lemma cost_pass {k l} (hz:2^k≤n) (hl:l ≤ d.a) (hk:k≤d.u) {f g p q : Pics n} {K : ℝ} {D : ℕ}
    (hf:RCap K f) (hg:Tile (d.deckY k l) K D g) (hp:RCap K p) (ht:Shelf D p)
    (hq:RCap K q) (hK:1≤K) :
    d.terr (d.pass k f g) (d.pass k p q)
      ≤ fare K D * ((d.deckX k).terr f p+ratioN d.u k*(d.deckY k l).terr g q) := by
   let A:=(d.deckX k).terr f p
   let B:=(d.deckY k l).terr g q
   let c:=ratioN d.u k
   have hK : 0<K := by linarith
   have ha : 0≤ A:= Axis.tn0 ..
   have hb : 0≤ B:= Axis.tn0 ..
   have hc : 0≤ c:= (box0 _).le
   change _≤fare K D*(A+c*B)
   apply (d.tm_le (by unfold fare; positivity)).2
   have he:= d.ti_mono (fun s i j _ _=> d.swaying hz hf hg.cap hp hq s i j)
   apply he.trans
   rw [d.tmul, d.ti_add (d.spotL k (flaw f p) g) (d.spotR k p (flaw g q))]
   have h1:=d.spotL_on k (flaw f p) g D hg.rows
   have h2:=d.spotR_on k l p (flaw g q) D ht hl hk
   apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0≤8*K^4 by positivity))
   change 8*K^4*(D*A^4+c^4*(D*B^4)) ≤ _
   have h3 := combine4 ha (mul_nonneg hc hb)
   have hd : (0:ℝ)≤D:=by positivity
   have he1 : (D:ℝ)≤(1+D:ℝ)^4 := by nlinarith [sq_nonneg ((D:ℝ)^2)]
   calc _ = 8*K^4*D*(A^4+(c*B)^4) := by ring
        _ ≤ (fare K D)^4 * (A+c*B)^4 := by
          have h4 : 8*(D:ℝ) ≤ 16*(1+D:ℝ)^4:=by linarith
          refine mul_le_mul ?_ h3 (by positivity) (by positivity)
          have h5 := mul_le_mul_of_nonneg_right h4 (show 0≤ K^4 by positivity)
          unfold fare; linarith
        _ = _ := by ring

lemma pass_range {l k K D} {f g:Pics n} (h:2^k≤n) (hK:1≤K)
    (hf : Tile (d.deckX k) K D f) (hg : Tile (d.deckY k l) K D g) :
    RCap ((D+1:ℝ)*K^2) (d.pass k f g) := by
   intro s x y
   let a:=peeler n k
   let T:=d.midpoint k s
   let p:=fun i=>f (leftP s) x i; let q:=fun i=>g (rightP s) i y
   let S:= ∑ i∈T,p i*q i
   have ha:in01 a:=spins h
   have hs : 0≤S:=sum_nonneg fun i hi=>mul_nonneg (hf.cap ..).1 (hg.cap ..).1
   change 0≤a*S ∧ fourth (a*S)≤_
   refine ⟨mul_nonneg ha.1 hs,?_⟩
   have hv : S≤ K^4*K^4*D := by
      apply le_trans (b:=∑ i∈T, if p i≠0 then K^4*K^4 else 0)
      · apply sum_le_sum; intro i hi; split
        · exact mul_le_mul ((from_cap hf.cap _ _ _).2)
                 ((from_cap hg.cap _ _ _).2) (hg.cap ..).1 (by positivity)
        · next h=> rw [not_not] at h; rw [h,zero_mul]
      conv_rhs=>rw [mul_comm]
      exact slots _ (show 0≤K^4*K^4 by positivity) T p (hf.rows ..)
   let z:ℝ:=D+1
   have h0 : 0≤z*K^2:= by unfold z; positivity
   apply le_trans _ (le_of_eq (four_fourth h0))
   apply fourth_mono
   have hz : (D:ℝ) ≤ z^4 := by
      have he : 0≤ (D:ℝ):=by positivity
      unfold z; nlinarith [sq_nonneg ((D:ℝ)^2)]
   have hA:=mul_le_mul_of_nonneg_right ha.2 hs
   linarith [mul_le_mul_of_nonneg_left hz (show 0≤K^4*K^4 by positivity)]

lemma pass_pin {l k} {f g : Pics n} (h: (d.deckY k l).pinned d.a g) :
    d.pinned d.a (d.pass k f g) := by
   apply d.realize_pin
   intro s x y he
   by_contra! hv
   apply he
   have hz (i : ℕ) : g (rightP s) i y=0 := by
       conv_lhs=>rw [← show (d.deckY k l).wmask d.a g=g from h]
       exact ite_eq_right hv
   unfold pass; simp_rw [hz] <;> simp

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

namespace Axis
variable (d:Axis)

lemma marginalization (k : ℕ) (p : Channel n→Channel n→ℝ) (v : Channel n→ℝ)
    (x y z : ZMod n) :
      @Env.cond n 0 _ d.u d.a x y
        (fun s=> if hit k z s.2.2.1 then p s.1 s.2.2.1*v s.2.1 else 0) =
          pct n k * atP d.u x (fun s=> atP k z (p s)) * atP d.a y v := by
   let H (a : pc n d.u) := openP d.u x a
   let V (b : pc n d.a) := openP d.a y b
   have he (s t : Channel n) :
     av (fun c: Channel n=> if hit k z c then p s c*v t else 0) =
          pct n k * (atP k z (p s)*v t) := by
       rw [conditionP]
       unfold atP; rw [av_mulc]
   let w : ℝ:= av (fun a=>av (fun b=>av (fun c:Channel n=> if hit k z c then p (H a) c*v (V b) else 0)))
   refine Eq.trans (b:=w) ?_ ?_
   · unfold Env.cond w
     simp only [Env.outward]
     rw [av_prod]
     congr 1
     funext a
     rw [av_prod]
     congr 1
     funext b
     rw [av_prod]
     congr 1
     funext c
     exact av_const (α := Salt 0) _
   unfold w
   simp_rw [he,av_cmul]
   unfold atP
   rw [av_mulc]; dsimp only [H,V] <;> ring

set_option maxHeartbeats 500000 in
lemma through_mean (k) (f g : Pics n) {i x y}
    (hx:x∈d.S) (hy:y∈d.S) (hi:i∈d.S)
    (hp:(d.deckX k).BothPin f) (hv:(d.startd k).SinglePin g) :
   d.fm (through k i f g) x y =
     pct n k * (d.deckX k).fm f x i * (d.startd k).fm g i y := by
   obtain ⟨p,hp⟩:=hp x hx i hi
   obtain ⟨v,hv⟩:=hv i hi y hy
   let F :Pics n:=fun s _ _=> p s.1 s.2.1
   let G :Pics n:=fun s _ _=> v s.2.1
   have he : d.fm (through k i f g) x y=d.fm (through k i F G) x y := by
       apply d.eqfm; intro s hs ht
       unfold through; split
       · next eh=>
         exact congrArg₂ (·*·) (hp (leftP s) ⟨hs,eh⟩) (hv (rightP s) ⟨eh,ht⟩)
       rfl
   have heL : (deckX d k).fm f x i = (deckX d k).fm F x i :=
      (deckX d k).eqfm fun s hx hj=>hp s ⟨hx,hj⟩
   have heG : (startd d k).fm g i y = (startd d k).fm G i y :=
      (startd d k).eqfm fun s hx hj=>hv s ⟨hx,hj⟩
   rw [he,heL,heG]
   change Env.cond d.u d.a (x:ZMod n) (y:ZMod n) (w:=0) _=_
   have hh := d.marginalization k p v (x:ZMod n) (y:ZMod n) (i:ZMod n)
   have hl : (d.deckX k).fm F x i =
       atP d.u (x:ZMod n) (fun s=>atP k (i:ZMod n) (p s)):=panel_const _ _ _ _ _
   have hr : (d.startd k).fm G i y=atP d.a (y:ZMod n) v:= by
       unfold fm Env.cond G atP; simp only [av_prod,av_const,Env.outward,startd]
   rw [hl,hr]
   exact hh

lemma pass_id (k) (f g :Pics n) (hp:(deckX d k).BothPin f) (hg:(startd d k).SinglePin g)
    {x y} (hx:x∈d.S) (hy:y∈d.S) :
    d.fm (d.pass k f g) x y=rate k * mm d.S ((deckX d k).fm f) ((d.startd k).fm g) x y := by
   let P :Pics n:=fun s x y=>∑ i∈d.S,through k i f g s x y
   have he : d.pass k f g=fun s x y=> peeler n k * P s x y := by
      ext s x y
      unfold pass midpoint dst retain P; rw [sum_filter]
      rfl
   have hp0 : d.fm P x y= ∑ i∈d.S,d.fm (through k i f g) x y := by
      unfold fm Env.cond P; rw [av_sum]
   rw [he,d.fscalar, hp0]
   have he := sum_congr (s₁:=d.S) rfl (fun i hi=> d.through_mean k f g hx hy hi hp hg)
   rw [he]; unfold mm
   rw [mul_sum,mul_sum]
   apply sum_congr rfl; intro i hi
   unfold peeler
   field_simp [(pct_pos (NeZero.pos n) k).ne']

end Axis

/- exact atoms directly inserted by Ask into canonical Panel. -/
namespace bed

lemma truth {q} {f : ℝ→ℝ} {col} (N) (h:Ask.Valid q col n)
    (hf:∀ x≤q.z,f x=0) (x y) (hx:x∈q.S) (hy:y∈q.S) :
    ((dfix q N).narrowed q.t).fm (pat (n:=n) q f col) x y =f (q.d x y)*col y := by
   apply Eq.trans (b:=q.two (n:=n) x y (fun s t=>q.atomTrue f col s t x y))
                 (panel_const _ _ _ _ _) (q.normalized_mean h hx hy hf)
lemma tooth {q : Ask} (N x y) :
    ((dfix q N).narrowed q.t).fm (bath (n:=n) q) x y=q.tooth n x y := @panel_const n 0 _ q.u q.t x y (fun s t=> q.bath s t x y)
lemma twopin (q) (f : ℝ→ℝ) (col N a) :
    ((dfix q N).narrowed a).BothPin (pat (n:=n) q f col) :=
     fun i _ j _=> ⟨fun x y=> q.atomTrue f col x y i j,fun _ _=>rfl⟩

lemma onepin (q : Ask) (f : ℝ→ℝ) (col N) (h:q.sp=false) (he:q.a≤q.t) :
    ((dfix q N).narrowed q.t).SinglePin (pat (n:=n) q f col) := by
   intro i hi j hj
   refine ⟨fun t=> f (q.d i j)*throttle q.S q.G q.a q.p.K i t q.z*
       divisor (zeta*q.tooth n i j)*1*col j,?_⟩
   intro s hs
   obtain ⟨hp,hx,hy⟩:= q.valid_broad s.1 s.2.1 i j he hi hj hs.1 hs.2
   rw [pat,q.premask _ _ _ _ _ _ hp hx hy]
   simp only [Grid.incG,Ask.hand,h,Bool.false_eq_true,ite_false, if_false]

end bed
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma raid_id {M} (h:0<M) (hh:M<n) (i x : ℕ) (k) (s:Channel n) :
    hit k (x:ZMod n) (replica M i s) ↔ hit k (↑(radix M x i):ZMod n) s := by
   have hs : (M:ZMod n)≠0:=by
      intro he
      have hh:=congrArg ZMod.val he
      rw [ZMod.val_natCast] at hh
      simp only [ZMod.val_zero,Nat.mod_eq_of_lt ‹M<n›] at hh; omega
   unfold replica hit
   rw [dite_eq_right hs, affine_eval]
   have hq: (↑(radix M x i):ZMod n)= (i:ZMod n)+(x:ZMod n)*(M:ZMod n) := by unfold radix; push_cast <;> ring
   rw [hq]

namespace Axis
variable (d:Axis)

lemma transport {x y i j M : ℕ} (hM:0<M) (hm:M<n) (hx:x%M=i) (hy:y%M=j)
    (f : Pool n→ℝ) :
    Env.cond d.u d.a (x:ZMod n) (y:ZMod n) (fun s=> f (pane M i j s)) =
         Env.cond d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) f := by
   have he (s:Pool n) : Env.mask d.u d.a (x:ZMod n) (y:ZMod n) s ↔
                        Env.mask d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) (pane M i j s) := by
      unfold Env.mask
      change _↔ hit d.u (↑(x/M):ZMod n) (replica M i s.1) ∧ hit d.a _ (replica M j s.2.1)
      rw [raid_id hM hm,raid_id hM hm,show radix M (x/M) i=x from by rw [← hx]; exact Nat.mod_add_div ..,
            show radix M (y/M) j=y from by rw [←hy]; exact Nat.mod_add_div ..]
   apply mul_left_cancel₀ (mul_pos (pct_pos (NeZero.pos n) d.u) (pct_pos (NeZero.pos n) d.a)).ne'
   rw [← Env.two_cond,←Env.two_cond]
   let v (s:Pool n):= if Env.mask d.u d.a (↑(x/M):ZMod n) (↑(y/M):ZMod n) s then f s else 0
   refine Eq.trans (b:=av (fun s=>v (pane M i j s))) ?_ (av_perm (pane M i j) v)
   apply congrArg av; ext s; unfold v
   simp_rw [he]

lemma pep_mean {M i j : ℕ} {p : Pics n} (hM:0<M) (hm:M<n) (x y) :
    (d.nextd M).fm (pep M i j p) x y=markM M i j (d.fm p) x y := by
   unfold pep markM fm
   split
   · next he=> simp_rw [ite_eq_left he]
               exact d.transport hM hm he.1 he.2 (fun s=>p s (x/M) (y/M))
   · next he=> simp [he,Env.cond,av_zero]

lemma pane_ti {M i j : ℕ} {p : Pics n} (hi:i<M) (hj:j<M) (hm:M<n) :
    (d.nextd M).ti (pep M i j p)=d.ti p := by
   rw [fpivot,fpivot]
   have hM:0<M:=by omega
   let f (x y):=pct n d.u*pct n d.a*d.fm p x y
   have he (x y) :
     pct n d.u*pct n d.a*(d.nextd M).fm (pep M i j p) x y=markM M i j f x y := by
       rw [pep_mean d hM hm]; unfold markM; split; rfl; ring
   change scaleM _ _ * (∑ x∈copyZone M d.S,∑ y∈copyZone M d.S,pct n d.u*pct n d.a* _)= _
   simp_rw [he]
   have H (x y) (a b) (ha:a<M) (hb:b<M) :
      markM M i j f (radix M x a) (radix M y b)=
           if a=i then (if b=j then f x y else 0) else 0 := by
      obtain ⟨hp,hq⟩:=fromrad M x a ha
      obtain ⟨hu,hv⟩:=fromrad M y b hb
      unfold markM; grind
   have hh (x a) (ha:a<M) :
     ∑ y∈copyZone M d.S,markM M i j f (radix M x a) y = if a=i then ∑ y∈d.S,f x y else 0 := by
     rw [eval_copies]
     have he (y) : ∑ b∈range M, markM M i j f (radix M x a) (radix M y b) =
                      if a=i then f x y else 0 := by
        rw [Finset.sum_eq_single j,H x y a j ha hj]; simp
        · intro b hb hz; rw [H x y a b ha (mem_range.mp hb)]; split <;> simp_all
        · intro h; exact False.elim (h (mem_range.mpr hj))
     simp_rw [he]
     split <;> simp_all
   rw [eval_copies]
   congr 1
   apply sum_congr rfl; intro x hx
   rw [sum_eq_single i,hh x i hi, ite_eq_left rfl]
   · intro a ha h; rw [hh x a (mem_range.mp ha),ite_eq_right h]
   · intro h; exact False.elim (h (mem_range.mpr hi))

lemma pep_terr {M i j : ℕ} {p q : Pics n} (hi:i<M) (hj:j<M) (hm:M<n) :
    (d.nextd M).terr (pep M i j p) (pep M i j q)=d.terr p q := by
   unfold terr
   let f:Pics n:= fun s x y=> (fourth (p s x y)-fourth (q s x y))^4
   have hs : (fun s x y=> (fourth (pep M i j p s x y)-fourth (pep M i j q s x y))^4)=pep M i j f := by
      ext s x y
      unfold pep markM; split; rfl; ring
   unfold ton Meter.L
   congr 1; change Axis.ti _ _=d.ti f; rw [hs,d.pane_ti hi hj hm]

lemma pep_pin {M i j : ℕ} {p : Pics n} {k} (hi:i<M) (hm:M<n) (hp: d.pinned k p) :
    (d.nextd M).pinned k (pep M i j p) := by
   have hM:0<M:=by omega
   apply realize_pin
   intro s x y he
   unfold pep markM at he; split at he
   · next hh =>
     have hz : y/M ∈ dst d.S k (pane M i j s) := by
         by_contra! hc
         apply he
         conv_lhs=>rw [← show d.wmask k p=p from hp]
         exact ite_eq_right hc
     obtain ⟨hu,hz⟩:=mem_filter.mp hz
     apply mem_filter.mpr ⟨(member_copy hM).2 hu,?_⟩
     have h1:= (raid_id hM hm j (y/M) k s.2.1).1 hz
     have he1:radix M (y/M) j=y := by conv_lhs=>rw [← hh.2]
                                      exact Nat.mod_add_div ..
     rwa [he1] at h1
   exact (he rfl).elim

lemma pep_cap {M i j : ℕ} {p : Pics n} {K : ℝ} (hp:RCap K p) (h:0≤K) :
    RCap K (pep M i j p) := by
   intro s x y; unfold pep markM; split; apply hp
   simp [fourth,h]

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]

namespace Axis
variable (d:Axis)

lemma spout_at (p q:Pics n) (K : ℕ) (u : Pool n) (y) :
    (d.spout p K (crossP u) y-d.spout q K (crossP u) y)^4 ≤
        ∑ x∈src d.S d.u u,(p u x y-q u x y)^4 := by
   let S:=src d.S d.u u
   let a:ℝ:=(Meter.Sum S).L fun x=>p u x y-q u x y
   have he (i) (hi:i∈S) : |p u i y-q u i y| ≤ a := by
      conv_lhs=>rw [← four_fourth (abs_nonneg _)]
      rw [Meter.abs4]; apply fourth_mono
      exact single_le_sum (f:=fun i=>(p u i y-q u i y)^4) (fun i _=>by positivity) hi
   have hs := rank_lip (show 0≤a from Meter.Lnn ..) (f:=fun i=>p u i y) (g:=fun i=>q u i y)
                  (K:=K) he
   conv_lhs=>rw [← Meter.abs4]
   exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hs 4) (le_of_eq (Meter.L4 ..))

lemma rank_fee (p q : Pics n) (K : ℕ) (hz : d.a≤d.u) :
    ratioN d.u d.a * (d.startd d.a).von (fun s i=>d.spout p K s i - d.spout q K s i)
       ≤ d.ton (fun s i j=>p s i j-q s i j) := by
   let u:=fun s i=>d.spout p K s i - d.spout q K s i
   let t:=fun s i j=>p s i j-q s i j
   let e:=ratioN d.u d.a
   let c:=d.startd d.a
   change e*c.von u≤d.ton t
   have hc:0≤e := (box0 _).le
   conv_lhs=>rw [← four_fourth (mul_nonneg hc (c.vn0 u))]
   conv_rhs=>rw [← four_fourth (d.tn0 t)]
   apply fourth_mono
   rw [d.ton_four,mul_pow,c.von_four,vperm _ crossP,ti_apply,upper_flip hz d.N, mul_assoc]
   refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono ?_) (scaleM_nn ..))
                (pow_nonneg hc _)
   intro s
   dsimp only
   rw [sum_comm]
   change ∑ y∈dst d.S d.a s,_ ≤ _
   apply sum_le_sum; intro y hy
   exact d.spout_at p q ..

set_option maxHeartbeats 700000 in
lemma focal (u:Fwd n) (v:Paint n) (D : ℕ) (hk:d.a≤d.u)
    (hs:∀ s y,( (src d.S d.u s).filter fun x=>u s x y).card≤2*D) :
    d.ton (focus u v) ≤ (1+2*D:ℝ)*ratioN d.u d.a * (d.startd d.a).von v := by
   let p:=ratioN d.u d.a
   let k : ℝ:=1+2*D
   let e:=d.startd d.a
   have ht : 0≤ p:= (box0 _).le
   have hK : 1≤k:=by unfold k; simp
   change _ ≤ k*p*e.von _
   apply (d.tm_le (mul_nonneg (by positivity) (e.vn0 _))).2
   rw [mul_pow,mul_pow,Axis.von_four,d.ti_apply, vperm _ crossP,upper_flip hk d.N,mul_assoc]
   have hn : k^4*p^4*(scaleM e.N e.u * av (fun s=>∑ i∈src e.S e.u (crossP s),v (crossP s) i ^4)) =
           ratioN d.u d.a ^4*(scaleM d.N d.a*
             av (fun s=>k^4*∑ y∈dst d.S d.a s,v (crossP s) y ^4)) := by
      rw [av_cmul]; change k^4*p^4*(scaleM d.N d.a*_)=p^4*(scaleM d.N d.a*(k^4*_)); ring_nf; rfl
   rw [hn]
   apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (av_mono _) (scaleM_nn ..))
                                          (by positivity)
   intro s
   dsimp only [focus]; rw [sum_comm,mul_sum]; apply sum_le_sum; intro y hy
   let f x:=u s x y
   let b:=(v (crossP s) y)^4
   have he : (2:ℝ)*D ≤ k^4 := by
       have hi : k≤k^4:=by simpa using pow_le_pow_right₀ hK (show 1≤(4:ℕ) by omega)
       unfold k at *; linarith
   have hz x : (if f x then v (crossP s) y else 0)^4 = if f x then b else 0 := by
       by_cases h:f x
       · rw [ite_eq_left h,ite_eq_left h]
       · rw [ite_eq_right h,ite_eq_right h]; ring
   change ∑ x∈src d.S d.u s,(if f x then v (crossP s) y else 0)^4 ≤ _
   simp_rw [hz]
   rw [← sum_filter]
   simp only [sum_const,nsmul_eq_mul]
   apply mul_le_mul_of_nonneg_right _ (show 0≤b by unfold b; positivity)
   apply le_trans _ he; exact_mod_cast hs s y

end Axis
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
open scoped Classical

variable {n : ℕ} [Fact n.Prime]
lemma fourth0 : fourth (0:ℝ)=0:=by simp [fourth]
lemma fourth1 : fourth (1:ℝ)=1:=by simp [fourth]
lemma fourth_interval {x:ℝ} (h:in01 x) : in01 (fourth x) :=
    ⟨fourth_nn _, le_trans (fourth_mono h.2) (le_of_eq fourth1)⟩

lemma multrip {C a b x y p q : ℝ} (ha:0≤a) (hb:0≤b) (ht: fourth b ≤ C)
    (hx:in01 x) (hy:in01 y) (hp:in01 p) (hq:in01 q) :
    |fourth (a*x*p)-fourth (b*y*q)| ≤
       |fourth a-fourth b| + C*(|fourth x-fourth y| + |fourth p-fourth q|) := by
   have h1 (v) (h:in01 v) : |fourth v| ≤1:= by rw [abs_of_nonneg (fourth_nn _)]; exact (fourth_interval h).2
   have hz:= Frag.lipprod (h1 _ hx) (h1 _ hq) (p:= fourth p) (g:= fourth y)
   rw [fourth_mul (mul_nonneg ha hx.1),fourth_mul (mul_nonneg hb hy.1), fourth_mul ha,fourth_mul hb]
   have h3 : |fourth b| ≤ C:=by rw [abs_of_nonneg (fourth_nn _)]; exact ht
   have h4 : |fourth x*fourth p|≤1:= by
     rw [abs_mul]; exact le_trans (mul_le_mul (h1 _ hx) (h1 _ hp) (abs_nonneg _) zero_le_one)
                             (le_of_eq (one_mul _))
   have he := Frag.lipprod h3 h4 (g:=fourth a) (p:=fourth y*fourth q)
   rw [abs_sub_comm (fourth b),abs_sub_comm (fourth y*_), abs_sub_comm (fourth b*_)] at he
   rw [mul_assoc,mul_assoc]
   have h0 : 0≤ C:=le_trans (fourth_nn _) ht
   linarith [mul_le_mul_of_nonneg_left hz h0]

namespace Builder
variable {d : Axis} (f : Builder d)

set_option maxHeartbeats 900000 in
/-- sparse final wrapper estimate from compressed pre-score and pre-main. -/
lemma sealed (u v : Block n) {C r J : ℝ} (_:0 ≤ r) (w w' : Paint n) (o : Trio) (b:Bool)
    (ho : TS f.tau C o) (hs:TS f.tau C (suppT f.tau false))
    (ht:0<f.tau) (hh:f.c=true) (hm:d.a≤d.u)
    (hw:∀ s x,in01 (w s x)) (hw':∀ s x,in01 (w' s x))
    (hz:Lip J (fun x=>fourth (shutoff x))) (he:0≤J)
    (hoP:Shelf (clim f.p) (f.wrapped u o b w)) (hvP:Shelf (clim f.p) (f.wrapped v o b w'))
    (hy:d.terr (f.coins u o b) (f.coins v o b) ≤ r)
    (hp:d.terr (f.coins u (suppT f.tau false) false) (f.coins v (suppT f.tau false) false) ≤ r) :
    d.terr (f.wrapped u o b w) (f.wrapped v o b w') ≤
       r + C^3*(1+2*clim f.p:ℝ)*(J*(4*(C^3)^3)*r+
                         ratioN d.u d.a * (d.startd d.a).von (flawV w w')) := by
   let oP:=f.wrapped u o b w; let vP:=f.wrapped v o b w'
   let X (v:Block n):=f.coins v o b
   let R (v:Block n):=f.coins v (suppT f.tau false) false
   let M:= clim f.p; let K:ℝ:=1+2*M
   let P:Fwd n:=confl oP vP
   have h0:=ho.start.one
   have hc : 0≤ C^3 := by positivity
   have hK:0≤K:=by unfold K; positivity
   have hi (s y) : ((src d.S d.u s).filter fun x=>P s x y).card≤ 2*M:= by
      let S:= src d.S d.u s
      let A:= S.filter (fun x=>oP s x y≠0)
      let B:= S.filter (fun x=>vP s x y≠0)
      have he : S.filter (fun x=>P s x y) ⊆ A ∪ B := by
         intro i hi; obtain ⟨hi,hk⟩:=mem_filter.1 hi
         rcases hk with hk|hk
         · exact mem_union_left _ (mem_filter.mpr ⟨hi,hk⟩)
         exact mem_union_right _ (mem_filter.mpr ⟨hi,hk⟩)
      have hx:A.card≤M:= hoP s y S
      have hy:B.card≤M:= hvP s y S
      exact (card_le_card he).trans ((card_union_le ..).trans (by linarith))
   let a:Pics n :=fun s x y=>|flaw (X u) (X v) s x y|
   let sp:Paint n:=fun s y=> d.spout (R u) M s y-d.spout (R v) M s y
   let g:Paint n :=fun s y=>J * |sp s y|
   let c:Paint n :=fun s y=>|flawV w w' s y|
   let pp:Pics n := Axis.focus P g
   let qq:Pics n:= Axis.focus P c
   have H (s x y) : |flaw oP vP s x y| ≤ a s x y+C^3*(pp s x y+qq s x y) := by
      by_cases hk:P s x y
      · let m (v:Block n):=(f.sess s).incG (v s) y
        let t:=crossP s
        have heX : |fourth (m u)-fourth (m v)|≤g t y := by
           have H (v:Block n) : m v=shutoff (d.spout (R v) M t y):= by
               change (f.sess _).incG _ _=_
               unfold Grid.incG; rw [ite_eq_left (show (f.sess s).sp=true from hh)]; rfl
           unfold g sp; rw [H,H]; exact hz ..
        obtain h1 := (f.tiling u ho ht b).cap s x y
        obtain h2 := (f.tiling v ho ht b).cap s x y
        change |fourth (X u s x y*m u*w t y)-fourth (X v s x y*m v*w' t y)| ≤ _
        apply le_trans (multrip h1.1 h2.1 h2.2 ((f.sess s).incG_bounds (u s) y)
                              ((f.sess s).incG_bounds (v s) y) (hw ..) (hw' ..))
        change _ ≤ _+C^3*((if _ then _ else _)+(if _ then _ else _))
        rw [ite_eq_left hk,ite_eq_left hk]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add heX le_rfl) hc)
      have ht1 : oP s x y=0:= by_contra (fun e=>hk (Or.inl e))
      have ht2 : vP s x y=0:= by_contra (fun e=>hk (Or.inr e))
      change |fourth (oP s x y)-fourth (vP s x y)| ≤ _+C^3*((if _ then _ else _)+(if _ then _ else _))
      rw [ht1,ht2,ite_eq_right hk,ite_eq_right hk,sub_self,abs_zero, add_zero,mul_zero,add_zero]
      exact abs_nonneg _
   have hb1 : d.ton a ≤ r:=by unfold a; rw [d.ton_subnorm]; exact hy
   let L:=d.startd d.a; let m:=ratioN d.u d.a
   have hm1:0≤ m:= (box0 _).le
   have hq : d.ton qq ≤ K*m*L.von (flawV w w') := by
       have he:=d.focal P c M hm hi
       have hc:L.von c=L.von (flawV w w'):=Meter.Labs ..
       change d.ton qq≤K*m*L.von c at he
       rwa [hc] at he
   have hP : d.ton pp ≤ K*(J*(4*(C^3)^3)*r) := by
      have h0 := d.focal P g M hm hi
      have hZ:L.von g=J*L.von sp := by
          unfold g; rw [L.vscale,abs_of_nonneg he]
          exact congrArg (J*·) (show L.von (fun s y=> |sp s y|)=L.von sp from Meter.Labs ..)
      have hrank := d.rank_fee (R u) (R v) M hm
      have hpr:=d.root_fee (f.tiling u hs ht false).cap (f.tiling v hs ht false).cap (by
                     exact one_le_pow₀ ho.start.one)
      have hv : m*L.von sp ≤4*(C^3)^3*r :=
         hrank.trans (hpr.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
      change d.ton pp≤K*m*L.von g at h0; rw [hZ] at h0; apply h0.trans
      have he1:=mul_le_mul_of_nonneg_left hv (mul_nonneg hK he)
      linarith
   apply (d.torder fun s x y _ _=> H s x y).trans
   let v:Pics n:= fun s i j=>C^3*(pp s i j+qq s i j)
   apply (d.tplus a v).trans
   unfold v; rw [d.tscale,abs_of_nonneg hc]
   have H:= d.tplus pp qq
   apply le_trans (add_le_add hb1 (mul_le_mul_of_nonneg_left
              (le_trans H (add_le_add hP hq)) hc))
   exact le_of_eq (by dsimp [m,K,L,M] <;> ring)

/-- Full-array comparison with exact-ID compression, with membership mask. -/
lemma rated (v : Spray n 0) {s M : ℝ} (he : v.d=d) (hz : v.K=f.p.K)
    {C : ℝ} {o : Trio} (ho : TS f.tau C o) (ht : v.Works s M)
    (h:delta≤f.tau) (hh:f.tau≤1)
    (b : Bool) :
   d.terr (f.coins (fun u x=> (v.go u x).mid v.L) o b)
            (f.coins (fun u x=> (v.go u x).origin) o b) ≤
                 Spray.localP v.K v.b C M*s := by
    subst d
    have hc:= v.compress ht ho h hh
    rw [← v.d.ton_subnorm] at hc; apply le_trans ?_ hc

    apply v.d.torder
    intro u x y hx hy
    unfold Builder.coins Grid.pre
    by_cases he:b=false∨ y∈(f.sess u).narrow
    · have hp : x∈(f.sess u).src ∧ y∈(f.sess u).dst ∧ (b=false∨_) := ⟨hx,hy,he⟩
      rw [ite_eq_left hp,ite_eq_left hp]
      unfold Spray.diff
      simp only [Spray.go,sess,hz]
      exact le_rfl
    · have hp : ¬ (x∈(f.sess u).src ∧ y∈(f.sess u).dst ∧ (b=false∨_)) := fun h=>he h.2.2
      rw [ite_eq_right hp,ite_eq_right hp,sub_self,abs_zero]; exact abs_nonneg _

end Builder

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

omit [Fact (Nat.Prime n)] in
lemma maxima (u v : ℕ→Paint n) (k s x) :
    |Maxer u k s x-Maxer v k s x| ≤ ∑ i∈range k,|u i s x-v i s x| := by
   induction k with
   | zero=>simp [Maxer]
   | succ k ih=>
     rw [show Maxer u (k+1) s x=_ from rfl, sum_range_succ]
     have he : 0≤ ∑ i∈range k, |u i s x-v i s x|:=sum_nonneg fun _ _ => abs_nonneg _
     refine maxnear (ih.trans (le_add_of_nonneg_right (abs_nonneg _))) ?_
     linarith

lemma leaders_mean (P:Stg) (g : ℝ→ℝ) (i s x) :
    Leader g i (fun j (_:Pool n)=>P.testU n j) s x=g (P.probed n i x) := by
   have hh (i) : Maxer (fun j (_:Pool n)=>P.testU n j) i s x=P.probed n i x := by
      induction i with
      | zero=>rfl
      | succ k ih=> exact congrArg (fun i=>max i (P.testU n k x)) ih
   unfold Leader; rw [hh]

namespace Axis
variable (d:Axis)
lemma v_abs (f:Paint n) : d.von (fun s i=> |f s i|)= d.von f := Meter.Labs ..
lemma leader_cost (u v : ℕ→Paint n) {C g} (he : Lip C (fun t=>fourth (g t))) (h0:0≤C)
    {r k} (h:∀ i<k,d.von (fun s x=> u i s x-v i s x) ≤r) :
    d.von (flawV (Leader g k u) (Leader g k v)) ≤ C*k*r := by
   let f:Paint n:=fun s x=> ∑ i∈range k, |u i s x-v i s x|
   have hs (s x) : |flawV (Leader g k u) (Leader g k v) s x|≤C*f s x :=
     le_trans (he _ _) (mul_le_mul_of_nonneg_left (maxima u v k s x) h0)
   apply le_trans (d.vorder (fun s x _=>hs s x))
   rw [d.vscale,abs_of_nonneg h0]
   unfold f
   apply le_trans (mul_le_mul_of_nonneg_left
       (d.vseries (fun i s x=>|u i s x-v i s x|) _) h0)
   have ht (i) (hi:i∈range k) : d.von (fun s x=> |u i s x-v i s x|) ≤ r := by
      rw [d.v_abs (fun s x=>u i s x-v i s x)]; exact h i (mem_range.1 hi)
   have hh:=mul_le_mul_of_nonneg_left (sum_le_sum ht) h0
   apply hh.trans; simp only [sum_const,nsmul_eq_mul,card_range]
   exact le_of_eq (by ring)

lemma multiplier_fee {p : Pics n} (u : Paint n) {D : ℕ} (hr: ∀ s i (S : Domain),
   (S.filter fun x=> p s i x≠0).card ≤ D) :
   d.ton (fun s i j=> if p s i j≠0 then u s i else 0) ≤ (D+1:ℝ)*d.von u := by
   have hv:=d.vn0 u
   apply (d.tm_le (by positivity)).2
   rw [mul_pow,d.von_four,← d.vmul]
   apply d.vi_mono; intro s i hi
   let T:=dst d.S d.a s
   let f x:=p s i x
   have he (x) : (if f x≠0 then u s i else 0)^4= if f x≠0 then u s i^4 else 0 := by
      by_cases h:f x≠0
      · rw [ite_eq_left h,ite_eq_left h]
      rw [ite_eq_right h,ite_eq_right h]; ring
   change ∑ j∈T,(if f j≠0 then u s i else 0)^4≤_
   simp_rw [he]
   have hh : (D:ℝ)≤ (D+1:ℝ)^4:=by
      have he : 0≤(D:ℝ):=by positivity
      nlinarith [sq_nonneg ((D:ℝ)^2)]
   apply le_trans (slots _ (show 0≤u s i^4 by positivity) T f (hr ..))
   exact mul_le_mul_of_nonneg_right hh (by positivity)

end Axis

namespace Axis

variable (d:Axis)
lemma honors_fee {k} (hk:k≤d.u) {p q : Pics n} {u v : Paint n} {C : ℝ} {D : ℕ}
    {a} (hl:a≤d.a)
    (he:RCap C p) (hc0:1≤C) (hq: Tile (d.narrowed a) C D q)
    (hx :∀ s i,in01 (u s i)) (_:∀ s i,in01 (v s i)) :
    d.terr (honor u p) (honor v q) ≤
       (d.narrowed a).terr p q + C*(D+1:ℝ)*ratioN d.u k *(d.startd k).von (flawV u v) := by
   let f:=flaw (honor u p) (honor v q)
   let z:Pics n:=fun s i j=> if q s i j ≠0 then flawV u v s i else 0
   let h:= flaw p q
   have H (s i j) : |f s i j| ≤ |h s i j|+C* |z s i j| := by
      have hv : |fourth (u s i)| ≤1:= by
        rw [abs_of_nonneg (fourth_nn _)]; exact (fourth_interval (hx s i)).2
      obtain ⟨ht,hw⟩:= hq.cap s i j
      have hb:|fourth (q s i j)|≤ C:=by rw [abs_of_nonneg (fourth_nn _)]; exact hw
      unfold f flaw honor
      rw [fourth_mul (he s i j).1,fourth_mul ht]
      unfold h flaw z; split
      · next hNz=>

        rw [mul_comm (fourth (p _ _ _)),mul_comm (fourth (q _ _ _))]
        apply le_trans (Frag.lipprod hv hb)
        unfold flawV; linarith
      · next eco=>
        have hg:q s i j=0:=not_not.mp eco
        rw [hg,fourth0,zero_mul,sub_zero,sub_zero,abs_zero,mul_zero,add_zero,abs_mul]
        exact le_trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (le_of_eq (mul_one _))
   have hA:0≤C:=by linarith
   have hf:= d.torder fun s i j _ _=>H s i j
   apply hf.trans
   apply (d.tplus (fun s i j=>|h s i j|) (fun s i j=>C* |z s i j|)).trans
   rw [d.ton_subnorm,d.tscale,abs_of_nonneg hA, d.ton_subnorm]
   have hz : d.ton z≤(D+1:ℝ)*d.von (flawV u v):=d.multiplier_fee _ hq.rows
   have ht:= (d.narrowed a).tsmall d.a hl h
   have hx:=d.vsmall k hk (flawV u v)
   refine add_le_add (show d.ton h ≤ _ from ht) ?_
   apply le_trans (mul_le_mul_of_nonneg_left
        (hz.trans (mul_le_mul_of_nonneg_left hx (by positivity))) hA)
   exact le_of_eq (by ring)

omit [Fact (Nat.Prime n)] in
lemma root_cap_hon {C : ℝ} {p : Pics n} {u:Paint n} (h:RCap C p) (hw:∀ s i,in01 (u s i)) :
    RCap C (honor u p) := by
   intro s i j
   have hk := h s i j; have he := hw s i
   exact ⟨mul_nonneg hk.1 he.1,le_trans (fourth_mono
          (le_trans (mul_le_mul_of_nonneg_left he.2 hk.1) (le_of_eq (mul_one _)))) hk.2⟩

lemma pinned_hon {t} {p : Pics n} {u : Paint n} (h:d.pinned t p) : d.pinned t (honor u p) := by
   apply d.realize_pin; intro s i j hv
   by_contra! he
   have hh : p s i j=0 := by
      conv_lhs=>rw [← show d.wmask t p=p from h]
      exact ite_eq_right he
   exact hv (by unfold honor; rw [hh,zero_mul])

end Axis
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchicalEstimator
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Print.instSubsingletonSaltOfNatNat
attribute [-simp] _root_.OAI.ExactDerandomization.Aurora.Folk.lowF _root_.OAI.ExactDerandomization.Helix.Foil.recovered _root_.OAI.ExactDerandomization.Helix.Foil.recovery _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff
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
lemma phase (h:v.SetUp) (i) : (v.stage i).i=i := by simp [stage,frame,Prize.index,h.init]
lemma rights (h:v.SetUp) (i) : (v.frame i).Correct:=Prize.all n h.correct i
lemma rankok (h:v.SetUp) (i) : Step (v.stage i).S (rate i) (v.stage i).C := by
    have he:= v.phase h i
    have hu := (v.rights h i).step
    change Step (v.stage i).S (v.stage i).f _ at hu; unfold Stg.f at hu; rwa [he] at hu
lemma fits (h:v.SetUp) {i} (hi:i≤v.roof) : 2^i ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega) hi) h.fuel

end Scene

lemma beyond (p : Const) {k l : ℕ} (h:k+pad p<l) {x}
    (he:x ≤ (p.T+1:ℝ)*rate l) : bin k x=0 := by
   have hs : x/rate k ≤ 1/2 := by
      have hl : 2*(p.T+1:ℝ) ≤ rate k/rate l := by
         rw [swell (by omega)]
         have he0 : (p.T+1:ℝ)≤ box p.T:=box_big _
         have hk : box p.T*box 1≤box (l-k):=by rw [← boxP]; apply box_mono; unfold pad at h; omega
         rw [show box 1=2 from by simp [Est.box]] at hk
         have ha :=box_one (l-k)
         have ha1 : box (l-k) ≤ box (l-k)^4 := by simpa using pow_le_pow_right₀ ha (show 1≤(4:ℕ) by omega)
         linarith
      have ht := (le_div_iff₀ (rate_pos l)).1 hl
      rw [div_le_iff₀ (rate_pos k)]
      linarith
   rw [bin,sw_bot hs]; ring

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

lemma normal (s : Scene n) {p:Quest} (h:p.two=true) :
    p.need s=bed.pat (p.question s) (p.phi s) (p.damp s) := by
   have he(u i) : p.origin s u i=(p.question s).rawplus u.2.1 i := by
     simp only [origin,Ask.rawplus,Ask.raw,truth_second,h,ite_true, if_true]; rfl
   ext u i j
   simp only [need,bed.pat,Builder.wrapped,Ask.atomTrue,trio,h,show p.origin s u=
                   (p.question s).rawplus u.2.1 from funext (he u)]
   rfl

lemma prepared (s : Scene n) {p:Quest} (h:p.main=false) :
    p.need s=bed.bath (p.question s) := by
   have hz : p.two=false := by simp [two,h]
   have he (u i) : p.origin s u i=(p.question s).botRow i := by simp [origin,Ask.botRow,
                     Ask.raw,truth_second,hz]
   ext u i j
   simp only [need,bed.bath,Builder.wrapped,Ask.bath,show p.origin s u=(p.question s).botRow
                              from funext (he u)]
   simp only [trio,phi,h,hz,Bool.false_eq_true,ite_false, if_false,guardP,damp,Bool.false_and]
   rfl
lemma wall0 (s:Scene n) {x} (h:x≤p.tag.theta/2) : p.phi s x=0 := by
   have hz :=p.tag.lowp; have he :=dp
   unfold phi; split
   · apply Kind.wall; linarith
   · exact rising_bot (by linarith) h
lemma dammed (s:Scene n) (x) : in01 (p.damp s x) := by
    unfold damp; split; apply gamma_mem; norm_num [in01]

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
lemma size1 : 1 ≤ u.size := one_le_pow₀ u.one
lemma fee {q:Quest} {s:Scene n} (hv:Tonic s.P) {M} (h:q.ready s M) :
    TS q.tag.theta hv.R (q.trio s) :=
    hv.entry q.tag q.i q.a q.main q.two (q.ampl h)
end Tonic

namespace Quest
variable (q:Quest) (s:Scene n)
lemma kept {v:Trio} {C} (ht: TS q.tag.theta C v) (u: Builder.Block n) (p:Paint n)
    (h:∀ w x,in01 (p w x)) :
    Tile (q.plan s) (C^3) (width s.P) ((q.builder s).wrapped u v q.two p) :=
     Tile.extend ((q.builder s).tiling_out u ht (dp.trans_le q.tag.lowp) q.two p h)
         le_rfl (by dsimp only [builder,width]; omega)
lemma canon {M} (h:q.ready s M) (v:Tonic s.P) :
    Tile (q.plan s) v.size (width s.P) (q.need s) :=
     q.kept s (Tonic.fee v h) (q.origin s) (q.guardP s) fun _=>q.dammed s
lemma covered (h:q.tag.narrow=true) (u:Builder.Block n) (p:Paint n) :
    Shelf (width s.P) ((q.builder s).wrapped u (q.trio s) q.two p) := by
   intro t y S
   apply le_trans ((q.builder s).fromshelf u (dp.trans_le q.tag.lowp) h q.two q.two p (fun x hx=> q.wall0 s hx) t y S)
   dsimp only [builder,width]; omega

lemma form0 {M} (h:q.ready s M) (e:s.SetUp) :
   SB (s.stage q.i).S (s.stage q.i).S (rate q.i) (s.P.T+1:ℝ) (q.question s).G := by
  let p:=s.stage q.i; let f:=rate q.i
  have hp := s.rankok e q.i
  have hh : p.f=f := by unfold Stg.f; rw [s.phase e]
  have hP : p.p=s.P:= s.aligned _
  change Step p.S f p.C at hp
  have hpf : Step p.S p.f p.C:=hh ▸ hp
  have hf := rate_pos q.i
  let T:ℝ:=s.P.T+1
  have hT1 : 1≤T:=by unfold T; simp
  have H (p : Mat) {v} (h : SB (s.stage q.i).S (s.stage q.i).S f v p)
           (he:v≤T): SB (s.stage q.i).S (s.stage q.i).S f T p :=
     ⟨h.nn,fun x y=>(h.key x y).trans (mul_le_mul_of_nonneg_right he hf.le),
      fun i=>(h.row i).trans he,h.loc⟩
  have hk {k} (he:k < s.P.T): SB p.S p.S f T (p.testG n k):=
     H _ (by rw [← hh]; exact p.tbounds n hpf k)
                   (by unfold T; have he1 : (k:ℝ)≤ s.P.T:=by exact_mod_cast he.le
                       linarith)
  unfold question
  obtain ⟨-,-,-,-,-,ht⟩:= h
  cases hu:q.tag
  · exact H _ hp hT1
  · next i=>
    have hp:=p.dbounds n hpf
    constructor
    · exact hp.nn
    · intro x y; change p.D n x y ≤ (s.P.T+1:ℝ)*f; simpa only [Nat.cast_add,Nat.cast_one,one_mul,hP,hh] using hp.key x y
    · intro x; exact (hp.row x).trans hT1
    · exact hp.loc
  · next b k=>
    rw [hu] at ht
    obtain ⟨hv,hh'⟩:=ht
    cases b
    · have he:= data_bounds hpf (p.cbounds n hpf k) (hh.symm ▸ hf)
      unfold Kind.matrix
      exact H _ (hh ▸ he) (by unfold T; have :=Nat.cast_le (α:=ℝ) |>.2 (le_of_lt hh'); linarith)
    · exact hk hh'
  · next k=>
    rw [hu] at ht; exact hk ht.2

set_option maxHeartbeats 800000 in
lemma free_mean {M} (h:q.ready s M) (e:s.SetUp) :
    let a := q.question s
    Ask.Valid a (axle q s) n := by
   have hx := q.form0 s h e
   let t:= s.stage q.i
   obtain ⟨hi,hu,hk,he,hq,hs⟩:=h
   have ht : t.i=q.i :=s.phase e _
   have he':t.p=s.P:=s.aligned _
   have hpf : Step t.S t.f t.C := by
        unfold Stg.f; rw [ht]; exact s.rankok e _
   refine ⟨e.ids _ hi,q.tag.lowp,s.fits e ?_,hk,s.fits e ?_, hx.nn,hx.row,?_⟩
   · change q.u≤_; omega
   · change q.a≤_; omega
   intro hn
   change q.tag.narrow=true at hn
   cases htag:q.tag <;> rw [htag] at hn <;> simp only [Kind.narrow,Bool.false_eq_true] at hn
   next b k=>
   rw [htag] at hs
   obtain ⟨h1,h2⟩:=hs
   unfold question
   simp only [htag]
   refine ⟨rfl,h1 ▸ hu, fun y hy hv=>?_⟩
   change t.gm n (steps q s) y ≠0 at hv
   have hg : 0 < t.gm n (steps q s) y:= lt_of_le_of_ne (gamma_mem ..).1 (Ne.symm hv)
   have hk : steps q s= if b then k+1 else s.P.T := by rw [steps,htag]
   rw [hk] at hg
   have hT: k<t.p.T :=by rw [he']; exact h2
   have hw : 2^t.i≤n:=by rw [ht]; apply s.fits e; omega
   cases b with
   | false=>
     simp only [Bool.false_eq_true,ite_false, if_false,← he'] at hg
     have hh:= t.cols n (e.ids _ hi) hpf hw hT hy hg
     change (rowhi t.S _ _ _).card*(rate q.a)≤limitJ s.P.J
     rw [← he',← show t.i=q.a from ht.trans h1]; exact hh
   | true=>
     simp only [ite_true, if_true] at hg
     have hh:= t.columns n (e.ids _ hi) hpf hw hT hy hg
     change (rowhi t.S _ _ _).card*(rate q.a)≤limitJ s.P.J
     rw [← he',← show t.i=q.a from ht.trans h1]; exact hh

end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

namespace Tonic
variable {p : Const} (v : Tonic p)

lemma four : 4 ≤ v.bank := by
   unfold bank; have he:=v.size1; simp <;> positivity
lemma positiveT : 0<v.ticket := by have he:=v.four; exact mul_pos (by linarith) (box0 _)
lemma positiveC : 0≤v.clergy := by unfold clergy; have :=v.one; have :=v.positiveT; positivity

end Tonic

namespace Purse
variable {p : Const} {v:Tonic p} (u:Purse v)

lemma one_peak : 1 ≤ u.ceil:=le_trans v.size1 u.peak
lemma toll_ok : 1 ≤ u.toll:=by linarith [u.toll1]
lemma prize_pos : 0 ≤ u.prize := by
   have hu:= Spray.charge_pos _ v.one
   have hp:=Spray.bprice_pos (M:=(p.T+1:ℝ)) (by simp) 2
   unfold prize Spray.localP; positivity

end Purse

variable {n : ℕ} [Fact n.Prime]

namespace Tuned
variable {s : Scene n} {T:Tonic s.P} {M : ℕ} {r:Roll n}

lemma estimate (u:StepKey) {v : StepKey} (m k:ℕ) (hp:Connection u k s.P v)
    {q : ℝ} (h:q ≤ T.bank*allowance s.gap m v) :
       ratioN u.u v.u*q ≤ T.ticket*u.allowanceStep s.gap m k := by
   let B:=ratioN u.u v.u
   change B*q≤_
   have he := u.lower k hp.rank hp.epoch hp.turn s.gap m
   have ht : 0≤ T.bank:=by linarith [T.four]
   have hq:=mul_le_mul_of_nonneg_left h (show 0≤B from (box0 _).le)
   have hl:=mul_le_mul_of_nonneg_left he ht
   unfold Tonic.ticket B ratioN at *; linarith
lemma path (h:Tuned (s:=s) T M r) {m} (hi:m<M) {x : Quest} (he:x.ready s m)
    (u:StepKey) {k} (hk:Connection u k s.P (x.key s)) :
       ratioN u.u x.u*(x.plan s).terr (x.need s) ((r m).outR x) ≤
                           T.ticket*u.allowanceStep s.gap m k :=
  estimate u m k hk ((h.history m hi).r he).2.2.2
lemma route (h:Tuned (s:=s) T M r) {m} (hi:m<M) {x : Peek} (he:x.ready s m)
    (u:StepKey) {k} (hk:Connection u k s.P (x.key s)) :
       ratioN u.u x.u*(x.plan s).von (fun p i=>x.wear s p i-(r m).outV x p i) ≤
                           T.ticket*u.allowanceStep s.gap m k :=
  estimate u m k hk ((h.history m hi).v he).2

set_option synthInstance.maxSize 4096 in
lemma election (h:Tuned (s:=s) T M r) (m) (hi:m<M) (u : StepKey) (k j i)
    (g : ℝ→ℝ) (he : Lip T.R (fun t=>fourth (g t)))
    (hp:i ≤ s.P.T)
    (hr:∀ x< i,(detector j x).ready s m) (hk:∀ x< i,Connection u k s.P ((detector j x).key s)) :
    let p:= s.mode j j j
    ratioN u.u j * p.von (flawV (fun _ y=>g ((s.stage j).probed n i y)) (oracle r m j g i))
        ≤ T.clergy*u.allowanceStep s.gap m k := by
   intro d
   let C:= ratioN u.u j
   let V:=T.ticket*u.allowanceStep s.gap m k
   have hC : 0<C:=box0 _
   have h0 (x) (hi':x< i) :
      d.von (fun p i=> (detector j x).wear s p i - (r m).outV (detector j x) p i) ≤ V/C := by
     rw [le_div_iff₀ hC,mul_comm]
     exact h.route hi (hr x hi') u (hk x hi')
   let f (x:ℕ)(p:Pool n): Vec:=(s.stage j).testU n x
   let a (x:ℕ):=(r m).outV (detector j x)
   have he0 := d.leader_cost f a he (le_trans zero_le_one T.one) (fun i h=> h0 i h)
   have ha : (fun (_:Pool n) y=> g ((s.stage j).probed n i y))=Leader g i f:=by
      ext p y; exact (leaders_mean ..).symm
   change C*_≤_
   rw [ha]
   apply le_trans (mul_le_mul_of_nonneg_left he0 hC.le)
   have h1:0≤V:=by unfold V; exact mul_nonneg T.positiveT.le (StepKey.allow_p ..).le
   have hz : 0≤ T.R:=le_trans zero_le_one T.one
   have hh : (i:ℝ) ≤ (s.P.T:ℝ) := by exact_mod_cast hp
   calc _ = T.R*i*V := by field_simp
        _ ≤ (T.R*s.P.T*V:ℝ) := by gcongr
        _ = _ := by unfold Tonic.clergy V; ring

end Tuned
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]
namespace Quest
variable (q:Quest) (s:Scene n)
lemma leavable (M) : 0 < (q.stair s M).key.r := by dsimp only [stair,key]; omega
lemma cutaway {M m k} (h:0<M) (he : m≤ M-(q.stair s M).cut k) : m<M := by
   unfold Stair.cut at he; omega
lemma fuelCap {M k l} (h:s.SetUp) (hz:q.ready s M) (he:k∈q.tray s l M) :
   2^nar q.a k≤n := by
   obtain ⟨ha,hb⟩:=mem_filter.mp he
   replace ha:=mem_range.1 ha
   obtain ⟨_,_,_,_,_,_⟩:= hz
   apply s.fits h; unfold nar; omega
lemma trayBudget {M k l m} (hz:q.ready s M) (he:k∈q.tray s l M)
    (hh:m≤ M-(q.stair s M).cut k) :
   nar q.a k+m ≤ s.roof := by
   obtain ⟨ha,hb⟩:=mem_filter.mp he; replace ha:=mem_range.1 ha
   obtain ⟨_,_,_,_,_,_⟩:=hz
   dsimp only [stair,key,Stair.cut,distn] at hh
   unfold nar; omega

lemma security (h:q.two=true) : (q.plan s).pinned q.t (q.need s) := by
   unfold need; rw [h]; exact Builder.bolts (q.builder s)

lemma ownedValid (e:s.SetUp) {M} (h:q.ready s M) (hv:q.two=true) :
     Ask.Valid (q.question s) (q.damp s) n := by
   obtain ⟨hx,hxa,hxb,hxc,hxd,hxe,hxf,hxg⟩:= q.free_mean s h e
   refine ⟨hx,hxa,hxb,hxc,hxd,hxe,hxf,?_⟩
   intro hs
   have he:q.main=true := by unfold two at hv; grind
   change q.tag.narrow=true at hs
   convert hxg hs using 1
   all_goals try with_reducible_and_instances rfl
   simp only [damp,he,hs,Bool.and_self,ite_true, if_true]

lemma amount (e:s.SetUp) {M} (h:q.ready s M) (hv:q.two=true) (x y)
   (hx:x∈(s.stage q.i).S) (hy:y∈(s.stage q.i).S) :
    (q.goal s).fm (q.need s) x y=q.phi s ((q.question s).d x y)*q.damp s y := by
   rw [normal s hv]
   have he : q.main=true := by unfold two at hv; grind
   exact bed.truth s.N (q.ownedValid s e h hv)
       (fun x hx=> by unfold phi; rw [ite_eq_left he]; exact q.tag.wall _ _ _ hx) _ _ hx hy

lemma slug (q:Quest) (s:Scene n) (h:q.two=true) :
   (q.goal s).BothPin (q.need s) := by rw [normal s h]; exact bed.twopin (n:=n) (q.question s) _ _ s.N _

lemma vapor (q:Quest) (s:Scene n) (h:q.two=true) (hz:q.tag.narrow=false) {M} (he:q.ready s M) :
   (q.goal s).SinglePin (q.need s) := by rw [normal s h]; exact bed.onepin (q.question s) _ _ s.N hz he.2.2.1

lemma unscale {M} (h:q.ready s M) (he:s.SetUp) (hm:q.main=true) (hx : q.tag=.chip)
    (x y) (hl:x∈(s.stage q.i).S) (hr:y∈(s.stage q.i).S) :
    rate q.a * (q.goal s).fm (q.need s) x y = binsV (s.stage q.i) q.a x y := by
   have hv:q.two=true:=by simp [two,hx,hm,Kind.paired]
   rw [q.amount s he h hv x y hl hr]
   let C:= (q.question s).G x y
   have ht : C≤ (s.P.T+1:ℝ)*rate q.i := (q.form0 s h he).key x y
   have hP : C=(s.stage q.i).C x y:=by simp [C,question,hx,Kind.matrix]
   have hd : q.damp s y=1:=by simp [damp,hx,Kind.narrow,hm]
   rw [hd,mul_one,phi, ite_eq_left hm,hx,binsV,←hP]
   have hh := bexact s.P q.a q.i none C ht
   rw [dirShare,mul_one] at hh
   exact hh

lemma transit {M} (h:q.ready s M) (he:s.SetUp) (hm:q.main=true) {j} (hx : q.tag=.slot j)
    (x y) (hl:x∈(s.stage q.i).S) (hr:y∈(s.stage q.i).S) :
    let C:=(s.stage q.i).D n x y
    rate q.a * (q.goal s).fm (q.need s) x y = bin q.a C * share s.P.M j (C/rate q.i) := by
   dsimp only
   have hv:q.two=true:=by simp [two,hx,hm,Kind.paired]
   rw [q.amount s he h hv x y hl hr]
   let C:= (q.question s).G x y
   have ht : C≤ (s.P.T+1:ℝ)*rate q.i := (q.form0 s h he).key x y
   have hP : C=(s.stage q.i).D n x y:=by simp [C,question,hx,Kind.matrix]
   have hd : q.damp s y=1:=by simp [damp,hx,Kind.narrow,hm]
   rw [hd,mul_one,phi, ite_eq_left hm,hx,←hP]
   exact bexact s.P q.a q.i (some j) C ht

lemma valid_E {M b k} (h:q.ready s M) (he:s.SetUp) (hm:q.main=true) (hx:q.tag=.echo b k)
    (x y) (hl:x∈(s.stage q.i).S) (hr:y∈(s.stage q.i).S) :
    rate q.i * (q.goal s).fm (q.need s) x y =
      if b=true then ((s.stage q.i).pilots n (k+1)).E x y else (s.stage q.i).corr n (k+1) x y := by
   have hv:q.two=true := by simp [two,hm,hx,Kind.paired]
   rw [q.amount s he h hv x y hl hr]
   let C:= (q.question s).G x y
   have ht : C≤ (s.P.T+1:ℝ)*rate q.i := (q.form0 s h he).key x y
   have hc : 0≤C:=(q.form0 s h he).nn x y
   let p:=s.stage q.i
   have ha : p.i=q.i := s.phase he _
   have ha1 : q.i=q.a:= by
       obtain ⟨-, -,-,-,-,hp⟩:=h; rw [hx] at hp; exact hp.1
   let f:=rate q.i
   have hp1 : p.f=f:=by unfold Stg.f; rw [ha]
   have hh := rate_pos q.i
   have heP : 0≤ C/f ∧ C/f≤ cap s.P := ⟨div_nonneg hc hh.le,le_trans
       ((div_le_iff₀ hh).2 ht) (by unfold cap; linarith)⟩
   have hq : q.phi s ((q.question s).d x y)=Q (C/f) := by
      have hu : (q.question s).d x y=C/f:=by simp only [Ask.d,question,← ha1]; rfl
      rw [hu,phi,ite_eq_left hm,hx,Kind.piece]
      simp only [Qc,clip,max_eq_right heP.1,min_eq_right heP.2]
   rw [hq]
   have hw (g : ℝ) : f*(Q (C/f)*g)= f*Q (C/f)*g := by ring
   change f*(Q (C/f)*_)=_
   rw [hw]; unfold damp steps; rw [hm,hx,Kind.narrow]
   have heh :=s.aligned q.i
   cases b
   · simp only [Bool.false_eq_true, ite_false, if_false,Bool.and_self,ite_true, if_true]
     have ht : C=p.nextG n k x y := by simp [C,question,hx,Kind.matrix,p]
     change _=correct p.f (p.nextG n k) (p.gm n p.p.T) x y
     rw [correct,hp1, ht,heh]
   · simp only [ite_true, if_true,Bool.and_self]
     have ht : C=p.testG n k x y := by simp [C,question,hx,Kind.matrix,p]
     change _=correct p.f (p.testG n k) (p.gm n (k+1)) x y
     rw [correct,hp1,ht]

lemma complete {b : Batch} (hb:0<b.count) {t M} (he:s.SetUp) (h:(q.bend b t).ready s M)
    (x y) (hx:x∈(s.stage q.i).S) (hy:y∈(s.stage q.i).S) :
    rate q.i * ((q.bend b t).goal s).fm ((q.bend b t).need s) x y=
                    previous (n:=n) b (s.stage q.i) x y := by
   have hz:=(q.bend b t).valid_E s (k:=b.count-1) h he rfl rfl x y hx hy
   rw [show b.count-1+1=b.count by omega] at hz
   unfold previous; by_cases em:b.pilot=true
   · rw [ite_eq_left em]; rw [ite_eq_left em] at hz; exact hz
   · rw [ite_eq_right em]; rw [ite_eq_right em] at hz; exact hz

end Quest

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime]

namespace Quest
variable {s : Scene n} {q : Quest} {b:Batch}

lemma Befit.outer (h:Befit s q b) : 6 < Kind.depth s.P q.tag := by
   obtain ⟨-,he|⟨he,-⟩⟩|⟨-,_,_,j,he⟩ :=h
   · rw [he]; unfold Kind.depth; cases b.pilot <;> simp <;> omega
   · rw [he,Kind.depth]; omega
   · rw [he,Kind.depth]; omega

lemma Befit.count (h:Befit s q b) {M} (he:q.ready s M) : b.count≤ s.P.T := by
   obtain ⟨_,_,_,_,_,hs⟩:=he
   obtain ⟨-,he|⟨he,-⟩⟩|⟨-,_,e1,-⟩ :=h
   · rw [he] at hs; exact hs.2.le
   · rw [he] at hs; exact hs.2.le
   · exact le_of_eq e1
lemma Befit.pos (h:Befit s q b) (ht:b.trim=true) : 0<b.count := by
   rcases h with h|h
   · simp [ht] at h
   rw [h.2.2.1]; exact s.P.tOK.1

lemma Befit.equal (h:Befit s q b) (x y) :
    let p:=s.stage q.i
    let A:=previous (n:=n) b p
    (q.question s).G x y=p.C x y + mm p.S A p.C x y - (if b.trim then A x y else 0) := by
  let p:=s.stage q.i
  have hP:=s.aligned q.i
  unfold question previous
  rcases h with ⟨ht,e|⟨e,hb⟩⟩|⟨ht,hb,hc,j,e⟩
  · cases hs:b.pilot
    · simp only [e,ht,hs,Bool.false_eq_true,ite_false, if_false,sub_zero]; rfl
    · simp only [e,ht,hs,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,sub_zero]; rfl
  · simp only [e,hb,ht,Bool.false_eq_true,ite_true, if_true,ite_false, if_false,sub_zero]; rfl
  · simp only [e,hb,hc,ht,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,← hP]; rfl

lemma Befit.ports (_:Befit s q b) {M} (_:q.ready s M) (hp : s.SetUp) :
    let p:=s.stage q.i
    SB p.S p.S (rate q.i) b.count (previous (n:=n) b p) := by
   let p:=s.stage q.i
   have ht : p.f=rate q.i := by unfold Stg.f; rw [s.phase hp]
   have hs : Step p.S p.f p.C := ht.symm ▸ s.rankok hp q.i
   unfold previous; split
   · exact ht ▸ p.pilot_bounds n hs _
   exact ht ▸ p.cbounds n hs _

lemma prev0 (p:Stg) (h:b.count=0) : previous (n:=n) b p= Hie.zero := by
    unfold previous; rw [h]; split <;> rfl

lemma Befit.covering {T : Tonic s.P} (v:Purse T) (h:Befit s q b) (hs:s.SetUp) {M}
    (hv:q.ready s M) (x y) :
    let p:=s.stage q.i
    let E:=previous (n:=n) b p
    p.C x y+mm p.S E p.C x y+(if b.trim then E x y else 0) ≤
                  v.ceil*(q.question s).G x y := by
    let p:=s.stage q.i
    let F:= previous (n:=n) b p
    let g:=(q.question s).G x y
    have ht:g=p.C x y+mm p.S F p.C x y-(if b.trim then F x y else 0):=h.equal x y
    have he : 0≤g:=(q.form0 s hv hs).nn x y
    change p.C x y + mm p.S F p.C x y+(if b.trim then F x y else 0) ≤ v.ceil*g
    by_cases hp: b.trim=true
    · rcases h with h|h
      · simp [hp] at h
      obtain ⟨-,h1,h2,h3⟩:=h
      have ho := s.rankok hs q.i
      have hH : p.f=rate q.i := by unfold Stg.f; rw [s.phase hs]
      have hE : F=p.corr n s.P.T := by unfold F previous; rw [ite_eq_right (by rw [h1]; decide),h2]
      have hu := cover (S:=p.S) (g:=p.gm n p.p.T)
                    (T:=s.P.T) (x:=x) (y:=y) (hH.symm ▸ ho) (rate_pos (p.i))
                          (fun x=>gamma_mem _)
      change p.C x y+ p.corr n s.P.T x y+mm p.S (p.corr n s.P.T) p.C x y ≤
               (1+2*s.P.T/A)*
            (p.C x y+mm p.S (p.corr n s.P.T) p.C x y - p.corr n s.P.T x y) at hu
      rw [ite_eq_left hp] at ht ⊢
      apply le_trans _ (mul_le_mul_of_nonneg_right v.peakD he)
      rw [ht,hE,add_right_comm]
      exact hu
    · have hx:=v.one_peak
      rw [ite_eq_right hp] at ht ⊢
      nlinarith

lemma eddy {M k m u} (he:q.ready s M) (hr:k∈q.tray s q.i M)
   (hp:m≤ M-(q.stair s M).cut k) (hv:q.i≤u) (ha:u≤q.u) :
    (q.binReq u k).ready s m := by
   have hw:= q.trayBudget s he hr hp
   obtain ⟨hi,hu,hk,hz,ht,hs⟩:=he
   have hm : m≤M:= by omega
   exact ⟨hi,hv,le_max_right ..,by dsimp only [binReq]; omega,hw,(mem_filter.1 hr).2⟩
lemma eddy_rank (h:Befit s q b) {u k} (hv : u≤q.u) :
    Connection (q.key s) k s.P ((q.binReq u k).key s) := by
   have he:= h.outer
   refine ⟨?_,?_,hv⟩
   · change 1+coreR s.P q.i+3+(if true=true then 1 else 0)<1+coreR s.P q.i+Kind.depth s.P q.tag+_ ; rw [ite_eq_left (rfl)]; omega
   dsimp only [key,binReq]; omega

lemma BendOK {a m M} (e:Befit s q b) (hp : q.ready s M) (hh:0<b.count)
   (hi:q.i≤a) (hm:a+m≤ s.roof) (hl : m≤M) :
   (q.bend b a).ready s m := by
   have ht:b.count-1< s.P.T:=by have :=e.count hp; omega
   obtain ⟨ha,hb,hc,hd,hs,hj⟩:=hp
   exact ⟨ha,hb,hi,by unfold bend; dsimp only; omega,hm,rfl,ht⟩
lemma BendRank {k a} (e:Befit s q b) (hh:0<b.count)
    (_:b.count≤ s.P.T) (hk : q.i≤k+pad s.P) :
    Connection (q.key s) k s.P ((q.bend b a).key s) := by
   refine ⟨?_,hk,le_refl _⟩
   unfold key bend; dsimp only [ite_true]
   rcases e with ⟨-,he|⟨he,hb⟩⟩|⟨-,hb,hq,j,he⟩
   · rw [he]
     cases b.pilot <;> dsimp [Kind.depth] <;> omega
   · rw [he,hb,Kind.depth,Kind.depth,ite_eq_left (rfl:Bool.true=Bool.true)]; omega
   · rw [he,hb,Kind.depth,Kind.depth,ite_eq_left (rfl:Bool.true=Bool.true)]; omega

end Quest
end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

lemma ratioN_self (k : ℕ) : ratioN k k=1:=by simp [ratioN,Est.box]

variable {n : ℕ} [Fact n.Prime] {s : Scene n} {M : ℕ} {T:Tonic s.P}

namespace Quest
variable {q : Quest}

lemma hpure (he:s.SetUp) (h:q.ready s M) (x y) : 0≤q.ideal s x y :=
   div_nonneg ((q.form0 s h he).nn x y) (rate_pos _).le

/- standard authorization for first-channel line, in deterministic
unscaled units. -/
set_option maxHeartbeats 700000 in
lemma transact (v:Purse T) (he:s.SetUp) (h:q.ready s M) {L:Line n} {k}
    (P : Mat) (a : ℕ→ Pics n) (g : Pics n) (_:Pics n)
    (hs:L.seq=fun m=> (q.plan s).carry k (a m)) (hA:L.account=fun x y=>P x y/rate q.a)
    (ha:a 0=fun _ _ _=>0)
    (hI:∀ i ∈ (q.plan s).S,∀ j∈(q.plan s).S,
         rate k*((q.plan s).narrowed (nar q.a k)).fm g i j=P i j)
    (hH:∀ i∈(q.plan s).S,∀ j∈(q.plan s).S,P i j ≤ v.ceil * (q.question s).G i j)
    (hK:2^nar q.a k≤n) (hp:RCap v.ceil g) (hr:(q.plan s).pinned (nar q.a k) g)
    (hR:∀ m≤ M-(q.stair s M).cut k,RCap v.ceil (a m) ∧ (q.plan s).pinned (nar q.a k) (a m) ∧
             ((q.plan s).narrowed (nar q.a k)).terr g (a m) ≤ v.slip*(q.stair s M).theta m k) :
    q.grant v M k L := by
   have hV :=le_trans (T.positiveT.le) v.slips
   apply Est.Line.Due.enlarge ?_ v.drives
   refine Est.Line.principal (d:=q.plan s) rfl hs ha (g:=g) ?_ ?_ (fun i _ j _=> hpure he h i j)
             v.one_peak hV hK hp hr hR
   · intro i hi j hj
     let d:= q.plan s
     have hh := d.carry_change k hr i hj
     rw [hh,hA]; dsimp only; rw [← hI i hi j hj]; change rate k / rate q.a * ((q.plan s).narrowed (nar q.a k)).fm g i j=_
     ring
   · intro i hi j hj
     have ht:= hH i hi j hj
     rw [hA]
     apply le_trans (div_le_div_of_nonneg_right ht (rate_pos q.a).le)
     exact le_of_eq (by change _ = v.ceil*((q.question s).G i j/rate q.a); ring)

set_option maxHeartbeats 700000 in
lemma direct (v:Purse T) (he:s.SetUp) (h:q.ready s M) {w : Quest} {r : Roll n}
    (hr:Tuned T M r) (L:Line n) (P:Mat)
    (hi:w.i=q.i) (hu:w.u=q.u) (ht:w.t=nar q.a w.a)
    (hs:L.seq=fun m=> (q.plan s).carry w.a ((r m).outR w))
    (hA:L.account=fun x y=>P x y/rate q.a)
    (hw:w.two=true)
    (hf:∀ m≤M-(q.stair s M).cut w.a,w.ready s m) (hj:Connection (q.key s) w.a s.P (w.key s))
    (hK:∀ i∈(q.plan s).S,∀ j∈ (q.plan s).S,
       rate w.a*(w.goal s).fm (w.need s) i j=P i j)
    (hH:∀ i∈(q.plan s).S,∀ j∈(q.plan s).S,P i j≤ v.ceil*(q.question s).G i j) :
    q.grant v M w.a L := by
   let d:=q.plan s
   have hd:w.plan s=d.narrowed w.a:=by unfold d plan Scene.mode Axis.narrowed; rw [hi,hu]
   have hg:w.goal s=d.narrowed (nar q.a w.a):=by unfold goal; rw [hd,ht]
   have hz : w.ready s 0:=hf _ (by omega)
   have hc := w.canon s hz T
   have hm (f:Pics n) (h : Tile (w.plan s) T.size (width s.P) f) : RCap v.ceil f:=
      (h.extend v.peak (le_refl _)).cap
   have hp (a:Pics n) (hr:(w.plan s).pinned w.t a) : d.pinned (nar q.a w.a) a := by rw [ht,hd] at hr; exact hr
   refine transact v he h P (fun m=> (r m).outR w) (w.need s) (w.need s) hs hA
        (by rw [hr.zero]; rfl) ?_ hH ?_ (hm _ hc) (hp _ (w.security s hw)) ?_
   · exact hg ▸ hK
   · apply s.fits he; rw [← ht]; obtain ⟨_,_,_,_,_,_⟩:=hz; omega
   intro m huM
   have htM := q.cutaway s hr.hM huM
   have hy:=hf _ huM
   obtain ⟨hy1,hy2,hy3,hy4⟩:= (hr.history _ htM).r hy
   refine ⟨hm _ hy1,hp _ (hy3 hw),?_⟩
   have ht:= hr.path htM hy _ hj
   have he : (w.plan s).terr (w.need s) ((r m).outR w) ≤ T.ticket*(q.stair s M).theta m w.a := by
       rw [show (q.key s).u=w.u from hu.symm,ratioN_self,one_mul] at ht; exact ht
   let p:= nar q.a w.a
   change (d.narrowed p).terr _ _≤_
   rw [hd] at he
   apply le_trans ((d.narrowed w.a).tsmall p (le_max_right ..) _)
   exact he.trans (mul_le_mul_of_nonneg_right v.slips ((q.stair s M).theta_nn ..))

namespace Befit

variable {b:Batch}
lemma staying (v:Purse T) (he:s.SetUp) (h:q.ready s M) {r:Roll n} (hr:Tuned T M r)
    (hp:Befit s q b) {k} (hi:k∈q.tray s q.i M) :
    q.grant v M k (q.localR s r k) := by
   let w :=q.binReq q.u k
   let p:=s.stage q.i; let F:=previous (n:=n) b p
   have ha:q.i≤ q.u:= h.2.1
   have H (m) (hm:m≤ M-(q.stair s M).cut k): w.ready s m:= eddy h hi hm ha le_rfl
   refine direct (w:=w) v he h hr (q.localR s r k) (binsV p k) rfl rfl rfl rfl rfl rfl H (eddy_rank hp le_rfl)
         (fun i hi j hj=>w.unscale s (H 0 (by omega)) he rfl rfl i j hi hj) ?_
   intro x hx y hy
   have hc:= hp.covering v he h x y
   have hv := (hp.ports h he).nn
   have hw := (s.rankok he q.i).nn
   have hh : 0≤ mm p.S F p.C x y:=sum_nonneg fun i _=> mul_nonneg (hv ..) (hw ..)
   have ht : 0≤(if b.trim then F x y else 0):=by split; apply hv; rfl
   apply (bin_mem (k:=k) (hw x y)).2.trans
   apply le_trans _ hc; change p.C x y ≤ p.C x y+_+ (if b.trim then F x y else 0)
   linarith

set_option maxHeartbeats 600000 in
lemma negative (v:Purse T) (he:s.SetUp) (h:q.ready s M) {r:Roll n} (hr:Tuned T M r)
    (hp:Befit s q b) (hn:b.trim=true) :
    q.grant v M q.i (q.cutR s r b) := by
   let w:=bend q b (nar q.a q.i)
   let p:=s.stage q.i
   let F:=previous (n:=n) b p
   let L:Line n:=⟨fun m=> (q.plan s).carry q.i ((r m).outR w),fun x y=>F x y/rate q.a⟩
   have hz:= hp.pos hn
   have H (m) (hm:m≤M-(q.stair s M).cut q.i) : w.ready s m := by
      have hm1 : m≤M:=by omega
      apply BendOK hp h hz (le_max_right ..) ?_ hm1
      obtain ⟨_,_,_,_,_,_⟩:=h
      omega
   have ha : q.grant v M q.i L := direct (w:=w) v he h hr L F rfl rfl rfl rfl rfl rfl H
         (BendRank hp hz (hp.count h) (by change q.i ≤ q.i+_; omega)) (fun i hi j hj=>q.complete s (t:=nar q.a q.i) hz he (H 0 (by omega)) i j hi hj) (by
          intro x hx y hy
          have hc:= hp.covering v he h x y
          have hv := (hp.ports h he).nn
          have hw:= (s.rankok he q.i).nn
          have hp : 0≤p.C x y:=hw x y
          have hh : 0≤ mm p.S F p.C x y:=sum_nonneg fun i _=> mul_nonneg (hv ..) (hw ..)
          dsimp only at hc; rw [ite_eq_left hn] at hc
          apply le_trans _ hc; change F x y ≤ p.C x y + _ + F x y; linarith)
   exact ha.negR

end Befit
end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime]
namespace Quest
namespace Befit
variable {M : ℕ} {s:Scene n} {T:Tonic s.P} {q : Quest} {b : Batch}

set_option maxHeartbeats 1200000 in
lemma pooled (v:Purse T) (he:s.SetUp) (h:q.ready s M) {r:Roll n} (hr:Tuned T M r)
    (hp:Befit s q b) {k} (hi:k∈q.tray s q.i M) (ht:0<b.count) :
    q.grant v M k (q.shareR s r b k) := by
   let p:=s.stage q.i; let d:=q.plan s; let t:=nar q.a k
   let f:= q.bend b q.i; let g:= q.binReq q.i k
   let a:=d.narrowed t
   have hi1:q.i≤q.u:= h.2.1
   have H (m) (hm:m≤ M-(q.stair s M).cut k) : f.ready s m ∧ g.ready s m := by
      refine ⟨BendOK hp h ht le_rfl ?_ (by omega), eddy h hi hm le_rfl hi1⟩
      have he := h.2.2.2.1
      omega
   let F:=f.need s; let G:=g.need s
   have hd1:f.plan s=a.deckX q.i:=rfl
   have hd2:g.plan s=a.deckY q.i k:=rfl
   have hz:= H 0 (by omega)
   have hz1:=f.canon s hz.1 T
   have hz2:=g.canon s hz.2 T
   let act:=d.pass q.i F G
   let w:=previous (n:=n) b p
   let account:=mm p.S w (binsV p k)
   have hk:2^q.i≤n:= s.fits he (by obtain ⟨_,_,_,_,_,_⟩:=h; omega)
   have hcap (p q':Pics n) (hp:Tile (f.plan s) T.size (width s.P) p)
       (hq:Tile (g.plan s) T.size (width s.P) q') :
                 RCap v.ceil (d.pass q.i p q') := by

      have ht:= a.pass_range (f:=p) (l:=k) hk T.size1 (hd1 ▸ hp) (hd2 ▸ hq)
      intro s' i j; obtain ⟨h1,h2⟩:=ht s' i j; exact ⟨h1,h2.trans v.peakP⟩
   have loc (p q':Pics n) (h:(g.plan s).pinned g.t q') :
                              d.pinned t (d.pass q.i p q') := by
      change a.pinned a.a (a.pass q.i p q')
      exact a.pass_pin (l:=k) h
   let approximate (m) := d.pass q.i ((r m).outR f) ((r m).outR g)
   refine transact v he h account approximate act act rfl rfl
     ?_ ?_ ?_ (q.fuelCap s he h hi) (hcap F G hz1 hz2) (loc F G (g.security s rfl)) ?_
   · unfold approximate; rw [hr.zero]; ext; simp [Tick.empty,Axis.pass]
   · intro x hx y hy
     change rate k*a.fm (a.pass q.i F G) x y=_
     have hpL:= slug f s rfl
     change (a.deckX q.i).BothPin F at hpL
     have hpR:= vapor g s rfl rfl hz.2
     change (a.startd q.i).SinglePin G at hpR
     rw [a.pass_id q.i F G hpL hpR hx hy]
     unfold account mm
     rw [mul_sum,mul_sum]
     apply sum_congr rfl
     intro i hk
     have hh:= g.unscale s hz.2 he rfl rfl i y hk hy
     have hp:= q.complete s ht he hz.1 x i hx hk
     change rate k * (a.startd q.i).fm G i y=binsV p k i y at hh
     change rate q.i*(a.deckX q.i).fm F x i=w x i at hp
     rw [←hh,←hp]; ring
   · intro x hx y hy
     have hp' := hp.covering v he h x y
     have hc := (s.rankok he q.i).nn
     have hw := (hp.ports h he).nn
     have hx1 : 0 ≤ p.C x y:= hc x y
     have hx2 : 0 ≤ if b.trim=true then w x y else 0:=by split; apply hw; rfl
     apply le_trans (b:=mm p.S w p.C x y) ?_
     · apply le_trans ?_ hp'
       change _ ≤ p.C x y+mm p.S w p.C x y+(if _ then w x y else 0); linarith
     · unfold account mm
       exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (bin_mem (hc i y)).2 (hw x i)
   intro m hm
   have hF:=H m hm; have hW := q.cutaway s hr.hM hm
   obtain ⟨hF1,hF2,hF3,hF4⟩:= (hr.history m hW).r hF.1
   obtain ⟨hG1,hG2,hG3,hG4⟩:= (hr.history m hW).r hF.2
   refine ⟨hcap _ _ hF1 hG1, loc _ _ (hG3 rfl),?_⟩
   let F':=(r m).outR f; let G':=(r m).outR g
   have ht' := a.cost_pass (k:=q.i) (l:=k) (f:=F) (g:=G) (p:=F') (q:=G')
          hk (le_max_right ..) hi1 hz1.cap (hd2 ▸ hz2) hF1.cap (hF2 rfl) hG1.cap T.size1
   have hC:b.count≤ s.P.T:=hp.count h
   have hU:= hr.path hW hF.1 _ (BendRank (a:=q.i) hp ht hC (mem_filter.1 hi).2)
   have hV:= hr.path hW hF.2 _ (eddy_rank hp hi1)
   let c:=(q.stair s M).theta m k
   change ratioN q.u q.u* (a.deckX q.i).terr F F' ≤ T.ticket*c at hU
   rw [ratioN_self,one_mul] at hU
   change ratioN a.u q.i* (a.deckY q.i k).terr G G' ≤ T.ticket*c at hV
   change a.terr (a.pass q.i F G) (a.pass q.i F' G') ≤ v.slip*c
   have hw : 0≤ Axis.fare T.size (width s.P):= by unfold Axis.fare; have hh:=T.size1; positivity
   apply ht'.trans
   have hh:=mul_le_mul_of_nonneg_left (add_le_add hU hV) hw
   apply hh.trans
   have he:= v.slipP
   have hg:0 ≤ c:= Stair.theta_nn ..
   linarith [mul_le_mul_of_nonneg_right he hg]

end Befit
end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

variable {n : ℕ} [Fact n.Prime] {M:ℕ}
namespace Quest
variable {s : Scene n} {T : Tonic s.P} {q : Quest} {b:Batch} {r:Roll n}

lemma trayDust (s:Scene n) (q:Quest) (i) (M) (x) (h:0≤x) (he:x≤ (s.P.T+1:ℝ)*rate i) :
   let v:=scrap (q.tray s i M) x
   0≤v ∧ v ≤rate (q.a+M) ∧ v≤ x := by
   have hu : ∑ j∈ q.tray s i M,bin j x=∑ j∈range (q.a+M+1),bin j x := by
      apply sum_subset (filter_subset ..)
      intro j hj hh
      have he1 : j+pad s.P< i:= lt_of_not_ge fun h=>hh (mem_filter.mpr ⟨hj,h⟩)
      exact beyond _ he1 he
   simp only [scrap,hu]; exact discarded h

lemma massCover (v:Purse T) (e:s.SetUp) (h:q.ready s M) (D:Mat) (p:Flame n)
    (hh : ∀ i j,p.tail i j= D i j / rate q.a)
    (he : ∀ i j,0 ≤ D i j ∧ D i j ≤ (s.P.T+1:ℝ)*rate (q.a+M))
    (hs : ∀ i∈(q.plan s).S,∑ j∈(q.plan s).S,D i j≤ s.P.T+1) :
   (q.plan s).ton (n:=n) (w:=0) (fun _=>p.tail) ≤ v.toll*(q.stair s M).wide := by
   obtain ⟨ha,hu,h1,h2,h3,h4⟩:=h
   let C:ℝ := s.P.T+1
   have he1:q.a≤ s.roof:=by omega
   have he2:q.u≤ s.roof:=by omega
   have hc:1 ≤ C:=by dsimp only [C] <;> simp
   have hv := (q.plan s).fine_tail (m:=M) hc (s.fits e he1) (s.fits e he2)
                              (e.count _ ha) (fun i _ j _=> he i j) hs
   rw [show p.tail=(fun x y=> D x y/rate q.a) from funext (fun i=>funext (hh i))]
   apply hv.trans
   refine le_trans (mul_le_mul_of_nonneg_left (StepKey.unbias (q.key s) s.gap M (q.leavable s M))
                         (show 0≤4*C by positivity)) ?_
   exact mul_le_mul_of_nonneg_right v.tollD (Stair.wide_nn (q.stair s M))

lemma pipeDust (v:Purse T) (e:s.SetUp) (h:q.ready s M) (hw:Befit s q b) :
   (q.plan s).ton (n:=n) (w:=0) (fun _=> (q.pipe s r b M).tail) ≤ v.toll*(q.stair s M).wide := by
   let p:= s.stage q.i; let F:= previous (n:=n) b p
   let A:= q.tray s q.i M
   let x:Mat:=fun i j=> scrap A (p.C i j)
   let G:= x + mm p.S F x
   have hf := s.rankok e q.i
   have hr:= hw.ports h e
   have hn i j: 0≤F i j := hr.nn i j
   have hc i j : p.C i j ≤ (s.P.T+1:ℝ)*rate q.i := calc
      _ ≤ _ := hf.key i j
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simp) (rate_pos _).le
   have hz (i j) := q.trayDust s q.i M (p.C i j) (hf.nn i j) (hc i j)
   let Q:= rate (q.a+M)
   have hz' (i j) : 0≤x i j∧x i j≤Q∧x i j≤p.C i j:=hz i j
   have ha (i) : wt p.S x i≤1 :=
      le_trans (sum_le_sum (fun j _=> (hz' i j).2.2)) (hf.row i)
   have ht (i) : wt p.S F i ≤ s.P.T :=
              le_trans (hr.row i) (Nat.cast_le.2 (hw.count h))
   apply massCover v e h G _ ?_ ?_ ?_
   · intro i j
     let a:= rate q.a
     have hc := hw.equal i j
     let K:= A ×ˢ range (if b.count=0 then 1 else 2)
     let E: Ray:= (q.i,2)
     have hl (f: Ray→ℝ) :
        ∑ k∈ q.company s b M,f k=(∑ k∈K,f k)+(if b.trim then f E else 0) := by
        have hs:E∉K:=by dsimp [K,E]; by_cases e:b.count=0<;> simp [e]
        change ∑ k∈(K∪if b.trim then {E} else ∅),_=_ ; by_cases e:b.trim=true
        · rw [ite_eq_left e,ite_eq_left e,sum_union (disjoint_singleton_right.2 hs),sum_singleton]
        simp [e]
     let g (t:Ray):=(q.sign s r b t).account i j
     unfold Flame.tail
     change (q.question s).d i j-0- (∑ k∈ q.company s b M, g k)=G i j/a
     have hg (k) :
          (∑ j∈range (if b.count=0 then 1 else 2),g (k,j)) =
               bin k (p.C i j)/a + mm p.S F (binsV p k) i j/a := by
        by_cases e:b.count=0
        · simp only [e, ite_true, if_true, sum_range_succ, sum_range_zero,zero_add]
          have hf:F=Hie.zero:=prev0 p e
          rw [hf]; simp [mm,Hie.zero,g,sign,localR,p,binsV,a]
        · rw [ite_eq_right e,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
          rfl
     have hE:g E= -(F i j/a):=rfl
     let V:=∑ k∈ A, bin k (p.C i j)
     let R:=∑ k∈ A, mm p.S F (binsV p k) i j
     rw [sub_zero, hl,sum_product]
     rw [show (∑ k∈ A,∑ j∈range (if b.count=0 then 1 else 2),g (k,j))=V/a + R/a from
         (by simp_rw [hg]; simp only [sum_add_distrib,← sum_div,V,R]),hE,Ask.d]
     have hv : G i j=p.C i j-V + (mm p.S F p.C i j-R) := by
        dsimp only [G,Pi.add_apply,V,R,x,scrap,mm,binsV]
        simp_rw [mul_sub,sum_sub_distrib,Finset.mul_sum]
        congr 2
        apply sum_comm
     change (q.question s).G i j /a- (V/a+R/a+_) =_
     rw [hc,hv]
     change (_ + mm p.S _ _ _ _-(if _ then _ else 0)) / a- _ = _
     cases b.trim<;> simp only [ite_true, if_true,Bool.false_eq_true,ite_false, if_false,F,p] <;> ring
   · intro i j
     have hp:=rate_pos (q.a+M); change 0<Q at hp
     have he:0≤ mm p.S F x i j:=sum_nonneg fun i' _=>mul_nonneg (hn ..) (hz' ..).1
     have hs : mm p.S F x i j ≤ s.P.T*Q := calc
          _ ≤ ∑ k∈p.S,F i k*Q := sum_le_sum fun i' _=>mul_le_mul_of_nonneg_left (hz' ..).2.1 (hn ..)
          _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (ht ..) hp.le
     exact ⟨add_nonneg (hz' ..).1 he, show x i j+mm p.S F x i j≤(s.P.T+1:ℝ)*Q by linarith [(hz' i j).2.1]⟩
   · intro i hi
     have hh : wt p.S (mm p.S F x) i ≤ s.P.T := by
        rw [wt_mm]
        exact le_trans (sum_le_sum (fun j _=>by simpa using mul_le_mul_of_nonneg_left (ha j) (hn i j))) (ht i)
     change wt p.S G i ≤ _
     have hs : wt p.S G i= wt p.S x i+wt p.S (mm p.S F x) i:=sum_add_distrib
     rw [hs]; linarith [ha i]

lemma cap_heat (v:Purse T) (_:s.SetUp) (_:q.ready s M) :
    ∑ t∈ q.company s b M,lull (q.stair s M).key.a t.1 ≤ v.toll := by
   unfold company
   let A := q.tray s q.i M; let I:= range (if b.count=0 then 1 else 2)
   let B: Finset Ray:=if b.trim then {(q.i,2)} else ∅
   have hb: ∑ t∈B,lull q.a t.1≤1:= by
      unfold B; split
      · simp only [sum_singleton]; exact dry_one _
      simp
   have hh:=scale_total A q.a
   have he: ∑ t∈A ×ˢ I,lull q.a t.1 ≤16 := by
      unfold I; rw [sum_product]
      split
      · simpa only [sum_const,nsmul_eq_mul,card_range,Nat.cast_one,one_mul] using le_trans hh
                                          (show (8:ℝ)≤16 by norm_num)
      · simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat,← mul_sum] <;> linarith
   have hs : Disjoint (A ×ˢ I) B := by
     unfold B; split
     · apply disjoint_singleton_right.2
       by_cases he:b.count=0 <;> simp [I,he]
     simp
   change ∑ t∈A ×ˢ I ∪ B,lull q.a t.1≤_
   rw [sum_union hs]; linarith [v.toll1]

set_option maxHeartbeats 500000 in
lemma wellPiped (v:Purse T) (e:s.SetUp) (h:q.ready s M) (hr:Tuned T M r) (hw:Befit s q b) :
    Flame.Owes (q.stair s M) (q.plan s) true v.toll (q.pipe s r b M) := by
   refine ⟨q.leavable s M,e.wind,v.toll_ok,fun t ht=>?_,pipeDust v e h hw,
                  cap_heat v e h,fun i _ j _=> hpure e h i j⟩
   change q.grant v M t.1 (q.sign s r b t)
   change t∈q.company s b M at ht
   unfold company at ht
   rcases mem_union.1 ht with he|he
   · obtain ⟨hx,hp⟩:=mem_product.mp he
     by_cases he:t.2=0
     · rw [sign,ite_eq_left he]; exact hw.staying v e h hr hx
     have hh := mem_range.mp hp
     split at hh
     · omega
     next hd=>
     rw [sign,ite_eq_right he,ite_eq_left (by omega : t.2=1)]
     exact hw.pooled v e h hr hx (Nat.pos_of_ne_zero hd)
   split at he
   · next hz=>
     rw [mem_singleton] at he; subst t
     have hE :=hw.negative v e h hr hz
     exact hE
   · simp at he

end Quest
end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}

lemma castVote (h:Tuned T M r) {m} (hz:m<M) (q : StepKey) (k l i)
    (hr:∀ x< s.P.T,(detector l x).ready s m)
    (hk:∀ x< s.P.T, Connection q k s.P ((detector l x).key s)) :
    ratioN q.u l*(s.mode l l l).von
        (flawV (candidate s l i) (carrier s r m l i)) ≤ T.clergy*q.allowanceStep s.gap m k := by
   by_cases hp:i=0
   · have he : (candidate s l i)=carrier s r m l i:= by
        ext; simp only [carrier,hp,ite_true, if_true,candidate,Stg.fac]
     rw [he]
     have ht : (s.mode l l l).von (flawV (carrier s r m l i) (carrier s r m l i))=0 := by
         simp only [flawV,sub_self,Axis.von]; exact Meter.Lzero ..
     rw [ht,mul_zero]; exact mul_nonneg T.positiveC (StepKey.allow_p ..).le
   have he:=h.election m hz q k l s.P.T boost T.boostR le_rfl hr hk
   have hc : (candidate s l i)= fun (_:Pool n) y=> boost ((s.stage l).probed n s.P.T y):= by
      ext; unfold candidate Stg.fac; rw [ite_eq_right hp,s.aligned]
   rw [hc,carrier,ite_eq_right hp]
   exact he

lemma candid (s : Scene n) (j i p x) : in01 (candidate s j i p x):= Stg.fac_mem ..
lemma bounder (s : Scene n) (r : Roll n) (m i j p x) : in01 (carrier s r m i j p x) := by
   unfold carrier; split
   · norm_num [in01]
   · exact rising_mem ..

namespace Scene
variable (s:Scene n)
lemma mature (i) : s.stage (i+1)=(s.stage i).next n := rfl
lemma reset (i u a) : s.mode (i+1) u a=(s.mode i u a).nextd s.P.M := by
   unfold mode; rw [mature]
   simp [Axis.nextd,Stg.next,s.aligned]
lemma org (h:s.SetUp) (l i j : ℕ) :
    let p:=s.stage l
    let K:=s.P.M
    let x:=i/K; let y:=j/K
    let v:=p.D n x y
    (s.stage (l+1)).C i j=p.fac n x (i%K)*v*share K (j%K) (v/rate l) := by
    rw [mature]; simp [Stg.next,Stg.newMat, s.aligned,Stg.f,s.phase h]
lemma resid_mem (h:s.SetUp) (l i j):
    let p:=s.stage l
    0≤p.D n i j∧p.D n i j≤(s.P.T+1:ℝ)*rate l := by
   let p:= s.stage l
   have he:=s.rankok h l
   have hp:p.f=rate l:=by unfold Stg.f; rw [s.phase h]
   have hz:=p.dbounds n (hp.symm ▸ he)
   refine ⟨hz.nn ..,?_⟩
   have hh:=hz.key i j
   rw [hp] at hh
   simpa only [Nat.cast_add,Nat.cast_one,one_mul,p,s.aligned] using hh

end Scene
namespace Quest
variable {q:Quest}

set_option maxHeartbeats 1300000 in
lemma precinct {l} (v:Purse T) (e:s.SetUp) (h:q.ready s M) (hv:q.i=l+1) (ht:q.tag=.chip)
   (hr:Tuned T M r) {t : Ray} (hx:t∈q.fleet s l M) :
    q.grant v M t.1 (q.inbound s r l t) := by
   let S:=s.stage l; let K:=s.P.M
   have hm:0<K := by have :=s.P.mOK; unfold K; omega
   have hs:K<n:=e.radix_small
   obtain ⟨ha,hb⟩:=mem_product.1 hx
   let i:=t.2/K; let j:=t.2%K
   have hi:i<K:=(Nat.div_lt_iff_lt_mul hm).2 (mem_range.1 hb)
   have hj:j<K:=Nat.mod_lt _ hm
   let k:=t.1; let u:= q.briq l j k
   let d:= u.plan s; let Y:= nar q.a k
   let nd:=u.goal s
   let D:=q.plan s
   have he:(D.narrowed Y) = nd.nextd K:=by
       have hp:= s.reset l q.u q.a; unfold D plan; rw [hv,hp]; rfl
   have hq : q.i ≤ q.u := h.2.1
   have hk : l ≤ k+pad s.P:= (mem_filter.1 ha).2
   have hU (m) (hz : m ≤ M-(q.stair s M).cut k) : u.ready s m := by
      have hb:= q.trayBudget s h ha hz
      obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h; have hm:m≤M:=by omega
      exact ⟨show l≤ s.height by omega,show l≤q.u by omega,
             le_max_right ..,show q.u+m ≤ s.roof by omega,hb,hk,hj⟩
   have hR :=hU 0 (by omega)
   let w:=candidate s l i
   let f:= u.need s
   let g:= honor w f
   let W:= pep K i j g
   let P:= markM K i j (divided s l i j k)
   have hI := u.canon s hR T
   have hmP (x:Pics n) (y:Paint n) (hx:Tile d T.size (width s.P) x)
       (hy:∀ s i,in01 (y s i)): RCap v.ceil (pep K i j (honor y x)) :=
      Axis.pep_cap (Axis.root_cap_hon (hx.extend v.peak le_rfl).cap hy)
                            (le_trans zero_le_one v.one_peak)
   have hPin (x:Pics n) (y : Paint n) (hz : d.pinned Y x) : D.pinned Y (pep K i j (honor y x)):= by
       change (D.narrowed Y).pinned Y _
       rw [he]
       exact Axis.pep_pin _ hi hs (Axis.pinned_hon d hz)
   let a (m):=pep K i j (honor (carrier s r m l i) ((r m).outR u))
   refine transact v e h P a W W (k:=t.1) rfl rfl ?_ ?_ ?_ (q.fuelCap s e h ha)
          (hmP _ _ hI (candid s l i)) (hPin _ _ (u.security s rfl)) ?_
   · unfold a; rw [hr.zero]; ext; unfold honor Tick.empty pep markM
     split <;> simp
   · intro x hx y hy
     change rate k*(D.narrowed Y).fm W x y=P x y
     rw [he]; unfold W P; rw [nd.pep_mean hm hs]
     unfold markM; split
     · next hz=>
       let a:=x/K; let b:=y/K
       have hA : a∈S.S := (member_copy hm).1 (show x∈copyZone K S.S from by
          rw [← show (q.plan s).S = copyZone K S.S from congrArg Axis.S he]; exact hx)
       have hB : b∈S.S := (member_copy hm).1 (show y∈copyZone K S.S from by
          rw [← show (q.plan s).S = copyZone K S.S from congrArg Axis.S he]; exact hy)
       have hZ:= u.transit s hR e rfl rfl a b hA hB
       let V:=S.fac n a i
       have hx:nd.fm g a b=V*nd.fm f a b:= by
           unfold Axis.fm g honor Env.cond
           unfold w candidate; rw [av_mulc]; ring
       change rate k*nd.fm g a b=V*_
       rw [hx,mul_left_comm]
       exact congrArg (V*·) hZ
     · ring
   · intro x hx y hy
     have hp := (q.form0 s h e).nn x y
     let X:= (q.question s).G x y
     have hP:= v.one_peak
     change P x y ≤ v.ceil*X
     apply le_trans (b:=X) _ (by change 0≤X at hp; nlinarith)
     unfold P markM; split
     · next hz=>
       have hz' : X=(s.stage (l+1)).C x y:=by unfold X question; rw [hv,ht]; rfl
       let H:= S.D n (x/K) (y/K)
       have hh : bin k H≤H:=(bin_mem (s.resid_mem e l _ _).1).2
       rw [hz',s.org e]
       obtain ⟨h1,h2⟩:=hz
       dsimp only [divided]; rw [← h1,← h2, mul_assoc]
       apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (share_nn ..))
                                               (Stg.fac_mem ..).1
     · exact hp
   intro m hh
   have hM:=q.cutaway s hr.hM hh
   obtain ⟨h1,h2,h3,h4⟩:= (hr.history m hM).r (hU m hh)
   let f':=(r m).outR u
   let w':=carrier s r m l i
   let c:=(q.stair s M).theta m k
   refine ⟨hmP _ _ h1 (bounder s r m l i), hPin _ _ (h3 rfl),?_⟩
   change (D.narrowed Y).terr (pep K i j g) (pep K i j (honor w' f'))≤ _
   rw [he,nd.pep_terr hi hj hs]
   have hu:=nd.honors_fee (k:=l) (show l ≤ nd.u by change l≤q.u; omega) (p:=f)
         (q:=f') (a:=k) (le_max_right ..) hI.cap T.size1 h1 (candid s l i) (bounder s r m l i)
   apply hu.trans
   have hcon : Connection (q.key s) k s.P (u.key s) := by
      refine ⟨?_,?_,le_refl _⟩
      · unfold key u briq; dsimp
        rw [ht,hv]
        simp only [coreR,Nat.mul_add,Nat.mul_one,Kind.depth]
        unfold lag; omega
      · unfold key; change k≤k+_; omega
   have hr0 := hr.path hM (hU m hh) (q.key s) hcon
   have he : (nd.narrowed k).terr f f' ≤ T.ticket*c := by
       rw [show (q.key s).u=u.u from rfl,ratioN_self,one_mul] at hr0
       exact hr0
   have hV : ratioN nd.u l * (nd.startd l).von (flawV w w') ≤T.clergy*c := by
       have hgo (x) (hx:x< s.P.T) : (detector l x).ready s m := by
           obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h
           exact ⟨show l≤ s.height by omega,le_rfl,show l+m≤ s.roof by omega,rfl,hx⟩
       have hgc (x) (hx:x< s.P.T):Connection (q.key s) k s.P ((detector l x).key s):= by
           refine ⟨?_,hk,show l≤q.u by omega⟩
           · unfold key detector Peek.key
             rw [ht,hv]; dsimp [Kind.depth,coreR,lag]; simp only [Nat.mul_add,Nat.mul_one]
             omega
       exact castVote hr hM (q.key s) k l i hgo hgc
   change _≤v.slip*c
   let Z:=T.size
   have hz0 :=mul_le_mul_of_nonneg_left hV
                       (show 0≤T.size*(width s.P+1:ℝ) from mul_nonneg (le_trans zero_le_one T.size1)
                                                           (by positivity))
   have h0:0 ≤ c:= Stair.theta_nn ..
   linarith [mul_le_mul_of_nonneg_right v.slipH h0]

end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}
namespace Quest
variable {q:Quest}

set_option maxHeartbeats 800000 in
lemma residual_copies {l} (v:Purse T) (h:q.ready s M) (he:s.SetUp)
    (hl:q.i=l+1) (hz:q.tag=.chip) :
    (q.plan s).ton (n:=n) (w:=0) (fun _=> (q.agency s r l M).tail) ≤
                              v.toll*(q.stair s M).wide := by
   let p:=s.stage l; let D:= p.D n; let K:=s.P.M
   let E:=q.tray s l M
   have hk:0<K:=by have :=s.P.mOK; unfold K; omega
   let B:Mat:=fun i j=> D (i/K) (j/K)
   let C:Vec:=fun i=> p.fac n (i/K) (i%K)
   let A:Mat:=fun i j=> share K (j%K) (B i j/rate l)
   let V:Mat:=fun i j=> C i* A i j*scrap E (B i j)
   have h1 i j := q.trayDust s l M (B i j) (s.resid_mem he l .. |>.1) (s.resid_mem he l .. |>.2)
   have hA (i j) : C i*A i j ≤1 ∧ 0≤C i*A i j := by
      have hh:in01 (C i):=Stg.fac_mem ..
      have ht : in01 (A i j) := ⟨share_nn ..,share_le (Nat.mod_lt j hk) _⟩
      exact ⟨le_trans (mul_le_mul hh.2 ht.2 ht.1 zero_le_one) (le_of_eq (one_mul _)),
               mul_nonneg hh.1 ht.1⟩
   have heQ (x y) :
        (q.question s).G x y=(s.stage q.i).C x y:=by rw [question,hz]; rfl
   have hC (x y) : (s.stage q.i).C x y=C x*B x y*A x y:=by
      rw [hl]; exact s.org he l x y
   apply massCover v he h V _ ?_ ?_ ?_
   · intro x y
     let i:=x%K; let j:=y%K
     have hh (k) :
       ∑ z∈range (K*K),(q.inbound s r l (k,z)).account x y =
                         C x*A x y*bin k (B x y)/rate q.a := by
         have ht:=fromrad K i j (Nat.mod_lt y hk)
         rw [sum_eq_single (radix K i j)]
         · dsimp only [inbound]; change markM K ((radix K i j)/K) ((radix K i j)%K) _ x y/_=_
           rw [ht.1,ht.2,markM,ite_eq_left ⟨rfl,rfl⟩]
           change C x*(_*A x y)/_=_
           change C x*(bin k (B x y)*A x y)/_=_
           ring
         · intro t hi hne
           have hu : ¬(x%K=t/K∧y%K=t%K) := by
             rintro ⟨hp,hq⟩
             unfold radix i j at hne
             rw [hp,hq,Nat.mod_add_div] at hne
             exact hne rfl
           unfold inbound; dsimp only
           unfold markM
           change (if x%K=t/K ∧ y%K=t%K then _ else 0) /_=_
           rw [ite_eq_right hu,zero_div]
         intro he
         have hl:i<K:=Nat.mod_lt _ hk
         have hh:=Nat.mod_lt y hk
         have hu : radix K i j < K*K :=
             (Nat.div_lt_iff_lt_mul hk).1 (lt_of_le_of_lt (le_of_eq ht.1) hl)
         exact (he (mem_range.2 hu)).elim
     unfold Flame.tail
     change (q.question s).d x y-0-∑ k∈E ×ˢ range (K*K),(q.inbound s r l k).account x y=_
     rw [sub_zero,sum_product]; simp_rw [hh]
     rw [←sum_div, ← mul_sum]
     unfold Ask.d; rw [heQ,hC]
     change _ / rate q.a-C x*A x y*(∑ i∈E,bin i (B x y))/rate q.a = _
     unfold V scrap; ring
   · intro i j
     obtain ⟨ht,hx,-⟩:= h1 i j
     obtain ⟨ha,hb⟩:= hA i j
     refine ⟨mul_nonneg hb ht,?_⟩
     have hh : C i * A i j*scrap (q.tray s l M) (B i j) ≤ 1*rate (q.a+M) := mul_le_mul ha hx ht zero_le_one
     exact le_trans hh (mul_le_mul_of_nonneg_right (by simp) (rate_pos _).le)
   · intro i hi
     have ht := (q.form0 s h he).row i
     apply le_trans (sum_le_sum (s:=(q.plan s).S) _) ht
     intro j hj
     have hp:=mul_le_mul_of_nonneg_left (h1 i j).2.2 (hA i j).2
     rw [heQ,hC]; unfold V; unfold E; linarith

lemma dues_in {l} (v:Purse T) (h:q.ready s M) (he:s.SetUp)
    (hl:q.i=l+1) (hz:q.tag=.chip) (hr:Tuned T M r):
    (q.agency s r l M).Owes (q.stair s M) (q.plan s) true v.toll := by
   refine ⟨q.leavable s M,he.wind,v.toll_ok,fun t ht=> precinct v he h hl hz hr ht,
         residual_copies v h he hl hz,?_,fun i _ j _=> hpure he h i j⟩
   let K:=s.P.M; let E:=q.tray s l M
   change ∑ t∈ E ×ˢ range (K*K), lull q.a t.1 ≤ v.toll
   rw [sum_product]
   simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,← mul_sum]
   apply le_trans (mul_le_mul_of_nonneg_left (scale_total E q.a) (show 0≤(K:ℝ)*K by positivity))
   have hx:=v.tollC; unfold K; linarith

lemma owesFirst (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hr:Tuned T M r) :
   (q.start s r M).Owes (q.stair s M) (q.plan s) true v.toll := by
   cases ht:q.tag with
   | chip =>
     rw [start,ht]
     cases hq:q.i with
     | zero=>
       refine ⟨q.leavable s M,he.wind,v.toll_ok,by intros _ e; simp at e,?_,?_,
                            fun i _ j _=>hpure he h i j⟩
       · change (q.plan s).ton (n:=n) (w:=0) (fun _ i j=> (q.question s).d i j-(q.question s).d i j-∑ t∈ (∅:Finset Ray), _) ≤ _
         simp only [sum_empty,sub_self]
         apply le_trans (le_of_eq (Meter.Lzero _))
                   (mul_nonneg (le_trans zero_le_one v.toll_ok) (Stair.wide_nn ..))
       · simp only [sum_empty] <;> linarith [v.toll1]
     | succ i=>exact dues_in v h he hq ht hr
   | echo b k=>
     rw [start,ht]; apply wellPiped v he h hr
     exact Or.inl ⟨rfl,Or.inl ht⟩
   | score k=>
     rw [start,ht]; apply wellPiped v he h hr; exact Or.inl ⟨rfl,Or.inr ⟨ht,rfl⟩⟩
   | slot j=>
     rw [start,ht]; apply wellPiped v he h hr; exact Or.inr ⟨rfl,rfl,rfl,j,ht⟩

lemma lit (s:Scene n) (q:Quest) (r M) : (q.start s r M).lamp=(q.question s).d := by
   unfold start; cases q.tag <;> try rfl
   cases q.i <;> rfl

end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

variable {n:ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}
namespace Quest
variable {q:Quest}

lemma toothway (q:Quest) (s:Scene n) (x y) : 0≤q.truth_second s x y∧q.truth_second s x y≤ zeta := by
   unfold truth_second
   split
   · next h=>
     have ht := (q.question s).tooth_mem (n:=n) x y
     exact ⟨mul_nonneg zp.le ht.1,le_trans (mul_le_mul_of_nonneg_left ht.2 zp.le)
                            (le_of_eq (mul_one _))⟩
   exact ⟨le_rfl,zp.le⟩

lemma forerunner {m} (h:q.ready s M) (he:m≤M) : q.fore.ready s m := by
   obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h
   exact ⟨h1,h2,h3,le_trans (Nat.add_le_add_left he _) h4,le_trans (Nat.add_le_add_left he _) h5,h6⟩
lemma foreground (h : q.two=true) (s:Scene n) : Connection (q.key s) q.a s.P (q.fore.key s) := by
   have he:q.main=true:=by unfold two at h; grind
   refine ⟨?_,?_,le_rfl⟩
   · unfold key fore; simp [he]
   change q.a≤_; omega

set_option maxHeartbeats 900000 in
lemma owesBath (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hr:Tuned T M r) :
    (q.companion s r).Owes (q.stair s M) (q.goal s) false v.toll := by
   let p:=q.companion s r
   have hez : p.tail=fun _ _=>0:= by
       by_cases ht:q.two=true
       · ext; simp [p,Flame.tail,companion,ht]
       · ext; simp [p,companion,truth_second,Flame.tail,ht]
   have hs : ∀ x y,0≤p.lamp x y:=fun x y=> (q.toothway s x y).1
   let t:=q.stair s M; let d:=q.goal s
   change p.Owes t d false v.toll
   have hZ : d.ton (n:=n) (w:=0) (fun _=>p.tail)≤ v.toll*t.wide := by
      rw [hez]; exact le_trans (le_of_eq (Meter.Lzero _)) (mul_nonneg (le_trans zero_le_one v.toll_ok) t.wide_nn)
   refine ⟨q.leavable s M,he.wind,v.toll_ok,?_, hZ, ?_,fun i _ j _=>hs i j⟩
   · intro i hi
     change i∈if _ then _ else _ at hi
     split at hi
     · next ht=>
       rw [mem_singleton] at hi; subst i
       let L:=p.lines (q.a,0); let g:= q.fore.need s
       change L.Due t t.key.a d p.lamp false v.toll
       have hx := forerunner h (show 0≤M from Nat.zero_le _)
       have hc : Tile (q.plan s) T.size (width s.P) g:= q.fore.canon s hx T
       let c:= zeta*T.natural*T.ticket
       have he0 : 0 ≤ 4*T.size^3 := by have hx:=T.size1; positivity
       have hc':0 ≤ c := mul_nonneg (mul_nonneg zp.le he0) T.positiveT.le
       apply Est.Line.Due.enlarge ?_ v.baths
       refine Est.Line.plain hc' (g:=fun u i j=> zeta*g u i j) (fun i _ j _=>hs i j)
                           ?_ (fun i hi j hj=>?_) ?_
       · change (fun u i j=> zeta*(r 0).outR q.fore u i j)=_
         rw [hr.zero]; ext; simp only [Tick.empty,mul_zero]
       · have hf: g=bed.bath (q.question s):= prepared s rfl
         rw [d.fscalar,hf]
         change zeta*d.fm _ i j=q.truth_second s i j
         unfold truth_second; simp only [ht,ite_true, if_true]
         congr 1
         exact bed.tooth (n:=n) (q:=q.question s) s.N i j
       intro m hm
       have hW:q.fore.ready s m:= forerunner h (Nat.le_trans hm (Nat.sub_le _ _))
       have hm1:m<M:= q.cutaway s hr.hM hm
       have hh:= hr.history m hm1
       have hl:= hr.path hm1 hW _ (q.foreground ht s)
       rw [show (q.key s).u= q.fore.u from rfl,ratioN_self,one_mul] at hl
       let u:= (r m).outR q.fore; let K:=t.theta m q.a
       have hx' := (q.plan s).root_fee hc.cap (hh.r hW).1.cap T.size1
       have hs1 : d.ton (fun s i j=>g s i j-u s i j) ≤ T.natural*(T.ticket*K) :=
         le_trans ((q.plan s).tsmall _ h.2.2.1 _) (hx'.trans
           (mul_le_mul_of_nonneg_left hl (show 0≤ 4*T.size^3 by have hu:=T.size1; positivity)))
       change d.ton (fun s i j=> zeta*g s i j-zeta*u s i j)≤ c*K
       simp_rw [←mul_sub]
       rw [d.tscale,abs_of_pos zp]
       have hu:=mul_le_mul_of_nonneg_left hs1 zp.le
       apply hu.trans; exact le_of_eq (by unfold c; ring)
     · simp at hi
   · change (∑ t∈(if _ then _ else _),_) ≤ _
     split
     · simp only [sum_singleton]; exact le_trans (dry_one _) v.toll_ok
     · simp only [sum_empty] <;> linarith [v.toll1]

lemma tepid {i j} (h : (q.question s).d i j ≤ small) :
    q.truth_second s i j=0 := by
   have he:(q.question s).z=q.tag.theta:=rfl
   have ht:=q.tag.lowp
   unfold truth_second; split
   · dsimp only; rw [Ask.tooth0 (q.question s) (dp.trans_le ht),mul_zero]
     apply le_trans h; rw [he]; unfold small delta A at *; linarith
   · rfl

lemma exhaust (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hr:Tuned T M r) :
     (q.flame s r M).Works (2* Flame.contract (q.stair s M) v.toll) (s.P.T+1) := by
    unfold flame
    have hs:=s.rankok he q.i
    have heT:= q.form0 s h he
    refine Flame.ready (owesFirst v he h hr) (owesBath v he h hr) (by simp)
               (he.ids q.i h.1) h.2.2.1 (s.fits he ?_) ?_ ?_
    · obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h
      change q.a≤_; omega
    · intro i hi j hj; obtain ⟨ha,hb⟩:=q.toothway s i j
      rw [q.lit]
      exact ⟨(le_of_eq (abs_of_nonneg ha)).trans hb,tepid⟩
    · intro i hi
      rw [q.lit]; unfold Ask.d; simp only [←sum_div]
      let t := ∑ j∈(q.plan s).S, (q.question s).G i j
      change t/rate q.a*rate q.a ≤_
      rw [div_mul_cancel₀ _ (rate_pos _).ne']; exact heT.row i

lemma rootBills (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hr:Tuned T M r)
    {o : Trio} (ho:TS q.tag.theta T.R o) (b : Bool) :
    (q.plan s).terr ((q.builder s).coins (q.origin s) o b)
                ((q.builder s).coins (q.rowBlock s r M) o b) ≤ v.prize*(q.stair s M).wide := by
   let p:=q.flame s r M
   let H:= q.builder s
   have he1 (u i): q.origin s u i=(p.go u i).origin := by
      unfold p flame Flame.spill Spray.go origin; rw [q.lit]; rfl
   have he2 : q.origin s=(fun u i=>(p.go u i).origin):= funext (fun i=>funext (he1 i))
   have hb:= H.rated p (C:=T.R) rfl rfl ho (exhaust v he h hr) q.tag.lowp q.tag.highp b
   rw [he2]
   unfold Axis.terr; rw [opposing]
   let S:=q.stair s M
   apply hb.trans
   change Spray.localP s.P.K 2 T.R (s.P.T+1)*(2*(Flame.contract S v.toll)) ≤ v.prize*S.wide
   exact le_of_eq (by unfold Purse.prize Flame.contract; ring)

end Quest
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
set_option synthInstance.maxSize 4096
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}
namespace Quest
variable {q:Quest}

lemma wallClock (s : Scene n) (q:Quest) (i u M) (r:Roll n) : in01 (q.tower s r M u i):=by
   unfold tower; split; apply gamma_mem
   norm_num [in01]

set_option maxHeartbeats 700000 in
lemma threshold {p k} (h:q.ready s M) (ht:q.tag=.echo p k) (hr:Tuned T M r):
    ratioN q.u q.a * ((q.plan s).startd q.a).von (flawV (q.guardP s) (q.tower s r M)) ≤
              4*T.clergy * (q.stair s M).wide := by
   let A := (q.stair s M).wide
   rcases em : q.main
   · have H : q.guardP s = q.tower s r M := by ext; simp [em,guardP,tower,damp]
     rw [H]
     simp only [flawV,sub_self,Axis.von,Meter.Lzero,mul_zero]
     exact mul_nonneg (mul_nonneg (by positivity) T.positiveC) (Stair.wide_nn ..)
   obtain ⟨hi,hU,hA,h1,h2,h3⟩:=h
   rw [ht] at h3
   obtain ⟨hb,hk⟩:=h3
   let t:=q.steps s
   have hu : t=if p then k+1 else s.P.T := by unfold t steps; rw [ht]
   have hT : t≤ s.P.T:=by rw [hu]; split <;> omega
   have H : q.tower s r M=oracle r (M-1) q.i gamma t := by
       unfold tower; rw [em,ht]; rfl
   have H' : q.guardP s=fun (_:Pool n) i=>gamma ((s.stage q.i).probed n t i):=by
       unfold guardP damp; rw [em,ht]; rfl
   have hg:M-1<M:=by have:=hr.hM; omega
   have ha j (h:j<t) : (detector q.i j).ready s (M-1):=by
       exact ⟨hi,le_rfl,show q.i+(M-1)≤ s.roof by omega,rfl,show j< s.P.T by omega⟩
   have hz j (h:j<t) : Connection (q.key s) q.a s.P ((detector q.i j).key s) := by
       refine ⟨?_, show q.i ≤ q.a+pad s.P by omega,hU⟩
       unfold key detector Peek.key; rw [ht,em]; rw [hu] at h
       cases p <;> simp only [Kind.depth,Bool.false_eq_true,ite_true, if_true,ite_false, if_false] at * <;> omega
   have he := hr.election (M-1) hg (q.key s) q.a q.i _ _ T.gammaR hT ha hz
   have hs := StepKey.divide (q.key s) (Nat.sub_le M 1)
               (show M-(M-1)≤1+distn q.a q.a+1 by unfold distn; omega) le_rfl
                    (q.leavable s M) (A:=s.gap)
   have hv : (q.key s).allowanceStep s.gap (M-1) q.a ≤ 4*A:=by
      change salary q.a q.a*_≤ A* _* dry (distn q.a q.a/2) at hs

      simp only [salary,le_refl,ite_true, if_true,Nat.sub_self,distn,Nat.zero_add,Nat.zero_div] at hs
      norm_num [Est.box,dry] at hs
      simpa only [mul_comm] using hs
   rw [H,H']
   have hh : (q.plan s).startd q.a=s.mode q.i q.i q.i:=by unfold plan Scene.mode Axis.startd; rw [hb]
   rw [hh]
   change ratioN q.u q.a * _ ≤ _
   conv_lhs=>lhs; rw [← hb]
   apply he.trans
   apply le_trans (mul_le_mul_of_nonneg_left hv T.positiveC)
   exact le_of_eq (by unfold A; ring)

set_option maxHeartbeats 1100000 in
lemma lively (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hp:Tuned T M r)
    (hm:v.askFor s.gap) :
     (q.plan s).terr (q.need s) (q.activeR s r M)≤T.bank*allowance s.gap M (q.key s) := by
    let V:=allowance s.gap M (q.key s)
    let c:=(q.stair s M).wide
    have hc0 : 0≤V:= (StepKey.allow_p ..).le
    have hr (a : ℝ) (hh:a*dry s.gap≤T.bank) : a*c≤ T.bank*V := by
       change a*(V*dry s.gap)≤_
       linarith [mul_le_mul_of_nonneg_right hh hc0]
    let K:=q.builder s
    let i:=q.origin s; let j:=q.rowBlock s r M
    let u:=q.guardP s; let w:=q.tower s r M
    let z:= q.trio s
    have h0:=T.one
    have hh:TS K.tau T.R z:=Tonic.fee T h
    have he1 := rootBills v he h hp hh q.two
    change (q.plan s).terr (K.wrapped i z q.two u) (K.wrapped j z q.two w)≤T.bank*V
    by_cases hx:q.tag.narrow=true
    · have hC:∃ b k,q.tag=.echo b k := by
          cases he:q.tag <;> rw [he] at hx <;> simp [Kind.narrow] at *
      obtain ⟨b,k,hg⟩:=hC
      have hZ := threshold h hg hp
      have hu := T.support q.tag
      have heT : 0<q.tag.theta:= dp.trans_le q.tag.lowp
      have hm1:q.i=q.a:= by obtain ⟨_,_,_,_,_,hp⟩:=h; rw [hg] at hp; exact hp.1
      have hv0:q.a≤q.u:=hm1 ▸ h.2.1
      have hf (o:Builder.Block n) (u:Paint n):
          Shelf (clim K.p) (K.wrapped o z q.two u):= K.fromshelf o heT hx q.two q.two u
                                    (fun x hx=>q.wall0 s hx)
      have ha:= Builder.sealed K i j (mul_nonneg v.prize_pos (show 0 ≤ c from Stair.wide_nn ..))
                        u w z q.two hh hu heT hx hv0 (fun _=>q.dammed s)
                        (fun u i=>q.wallClock s i u M r) T.shutR (by linarith : 0≤T.R)
                        (hf i u) (hf j w) he1 (rootBills v he h hp hu false)
      apply ha.trans
      apply le_trans _ (hr v.venture hm.2.1)
      unfold Purse.venture
      let X:ℝ:= T.R^3*(1+2*clim s.P)
      have htX:0≤ X := by unfold X; positivity
      have hQ:=mul_le_mul_of_nonneg_left hZ htX
      change v.prize*c+X*(_*(v.prize*c)+_)≤_
      simp only [Tonic.natural,Tonic.size,u,w,X,plan,Scene.mode,c] at * <;> linarith
    · have H (u : Paint n) (h:u=fun _ _=>1) (f : Builder.Block n) :
            K.wrapped f z q.two u=K.coins f z q.two := by
         ext s' x y
         unfold Builder.wrapped Builder.coins Grid.result Grid.incG
         simp [h, K,Builder.sess,builder,hx]
      have hu': u=fun _ _=>1 := by unfold u guardP damp; simp [show q.tag.narrow=false from Bool.eq_false_iff.mpr hx]
      have hw': w=fun _ _=>1 := by unfold w tower; simp [show q.tag.narrow=false from Bool.eq_false_iff.mpr hx]
      rw [H _ hu',H _ hw']
      exact he1.trans (hr _ hm.1)

lemma contents_oai (v:Purse T) (he:s.SetUp) (h:q.ready s M) (hp:0<M→Tuned T M r)
    (hm:v.askFor s.gap) :
    let f:=(current s r M).outR q
    Tile (q.plan s) T.size (width s.P) f ∧
       (q.tag.narrow=true→Shelf (width s.P) f) ∧
       (q.two=true → (q.plan s).pinned q.t f) ∧
       (q.plan s).terr (q.need s) f ≤ T.bank * allowance s.gap M (q.key s) := by
   dsimp only [current]
   split
   · next hi=>
     have hx:0<M:=by by_contra! ht; simp [onQ,Nat.eq_zero_of_le_zero ht] at hi
     refine ⟨q.kept s (Tonic.fee T h) _ _ (fun u i=>q.wallClock s i u M r),
          fun he=> q.covered s he _ _,?_,lively v he h (hp hx) hm⟩
     intro ht; rw [activeR,ht]; exact Builder.bolts (q.builder s)
   next hi=>
   have ht:= T.size1
   refine ⟨tile_zero _ (by linarith) _,fun _=>shelf_zero _,fun _=>?_,?_⟩
   · unfold Axis.pinned Axis.wmask; ext; split<;>rfl
   · have hZ : 1≤allowance s.gap M (q.key s) := StepKey.inactive (q.key s)
                 (by unfold onQ at hi; unfold Est.active; simpa using hi)
     have hc:=q.canon s h T
     obtain ⟨h1,h2,h3,h4,h5,h6⟩:=h
     have hh:= (q.plan s).zero_root (D:=width s.P) (s.fits he (show q.u≤ s.roof by omega))
                           (he.count _ h1) hc T.size1
     apply hh.trans
     have hx:=T.four
     have hh1 : T.bank ≤ T.bank*allowance s.gap M (q.key s) := by nlinarith
     unfold Tonic.bank at *; linarith

end Quest
end
end ExactDerandomization.Net

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Net.Quest.contents_oai := @OAI.ExactDerandomization.Net.Quest.contents_oai
