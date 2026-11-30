-- Prove2me | solution 1 for OAI.ExactDerandomization.Umbra.TrustQ.starb
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:53.463159+00:00
-- url     : https://prove2.me/submissions/15f232d5-15ba-4a9f-8aba-48e986a4b65f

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
-- module Solutions.OAIQ527.Logspace_CatalyticComparison
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Catalytic comparison of encoded identifiers and bounded traversal operations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Deterministic catalytic ID comparisons. B logarithmic is raw code-bit
bound for the ids. Work simultaneously active still controlled by the
priced Bout stack. -/
namespace ExactDerandomization.Glass
open Relay Counter Finset
namespace NatD

lemma letter {b z k} (hb:2≤b) (h:∀ j<k,z j<b) {j:ℕ}(he:j<k):
   dig b (record b z k) j=z j := by
   induction k with
   | zero=>omega
   | succ k ih=>
     have hz:=under (b:=b) (k:=k) (fun j hj=> h j (by omega))
     have hs:0 < b^j:=Nat.pow_pos (by omega)
     by_cases hu:j=k
     · subst j
       unfold dig; rw [next,Nat.add_mul_div_right _ _ hs,Nat.div_eq_of_lt hz,zero_add,Nat.mod_eq_of_lt (h _ he)]
     unfold dig; rw [next]
     have hk : b^k=b^(k-(j+1))*b*b^j:=by
       rw [←pow_succ,←pow_add]; rw [show k-(j+1)+1+j=k by omega]
     rw [hk,show z k*(b^(k-(j+1))*b*b^j)=z k*b^(k-(j+1))*b*b^j by ring,
         Nat.add_mul_div_right _ _ hs,Nat.add_mul_mod_self_right]
     exact ih (fun j hz=>h j (by omega)) (by omega)

lemma record_mod (b x k:ℕ) (hb:2≤b) : record b (dig b x) k = x%(b^k):= by
   induction k with
   | zero=>simp [record,forNat]; omega
   | succ k ih=>
     rw [next,ih,pow_succ]
     have hk : 0 < b^k:=Nat.pow_pos (by omega)
     rw [Nat.mod_mul]
     dsimp [dig] <;> ring
lemma equal {b k x y:ℕ}(hb:2≤b)(hx:x<b^k)(hy:y<b^k)
    (h:∀ i<k,dig b x i=dig b y i) : x=y:= by
    have he : ∀ j≤k, record b (dig b x) j=record b (dig b y) j:=by
       intro j hj; induction j with
       | zero=>rfl
       | succ j ih=> rw [next,next,ih (by omega),h _ (by omega)]
    have ht:=he k le_rfl; simpa [record_mod _ _ _ hb,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using ht

end NatD

namespace Rod
variable (p:Rod)
lemma n_hi:p.B< p.n:=below _
lemma L_le:p.L≤p.n:=by
    have he:=p.n_hi; unfold L; have hx:=Nat.div_le_self p.B p.e; omega
lemma coded {x}(h:x≤p.peak): x< p.n^p.L:= by
    have hz:= Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two p.L_price.2
    unfold n; rw [←pow_mul]
    exact lt_of_le_of_lt h ((below _).trans_le hz)
end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter Finset NatD

namespace Rod
variable (p:Rod)
private lemma equals {x y:ℕ}(hx:x < p.M)(hy:y < p.M)
    (h:(x:ZMod p.M)=(y:ZMod p.M)) : x=y := by
    have he:=congrArg ZMod.val h
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using he
lemma cast_shove (b x y) :
    (shove p.M b x y:ZMod p.M) =
       if b then (x:ZMod p.M)+y else (x:ZMod p.M)-y := by
   unfold shove; have hm : y%p.M ≤ x+p.M:=by
      have hr:=Nat.mod_lt y (le_trans (by omega :1≤4) p.M4); omega
   cases b <;> simp [Nat.cast_sub hm]
lemma cancel (b i j) (hi:i < p.M) : shove p.M (!b) (shove p.M b i j) j =i:= by
   refine p.equals (enoughS _ (by have:=p.M4; omega)) hi ?_
   simp_rw [p.cast_shove]; cases b <;> simp

lemma pigment (b u x):p.mix b u x < p.F:= by
    unfold mix F; apply under; intro i _
    apply enoughS; have := p.M4; omega
lemma component (b u x) {i} (he:i < p.L):
    dig p.M (p.mix b u x) i=shove p.M b (dig p.M u i) (dig p.n x i):= by
    have h:=p.M4
    unfold mix
    exact letter (by omega) (fun j hj=> enoughS _ (by omega)) he
lemma opposite {u}(b x)(hi:u < p.F):p.mix (!b) (p.mix b u x) x=u := by
    have h:=p.M4
    apply equal (by omega:2 ≤ p.M) (p.pigment ..) hi
    intro i hi
    rw [p.component _ _ _ hi,p.component _ _ _ hi]
    apply p.cancel; exact Nat.mod_lt _ (by omega)

lemma twist (u x y):
    (p.aloft (p.mix true u x) y:ZMod p.M)= ↑(p.aloft u y)+↑(p.hinge x y) := by
    unfold aloft hinge; push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i hi
    rw [p.component _ _ _ (mem_range.1 hi),p.cast_shove,ite_eq_left rfl,add_mul]

lemma stay (b x) {v}(h:p.proper v): p.proper (p.first b x v) ∧ p.proper (p.second b x v) ∧
               p.proper (p.pointR b x v) ∧ p.proper (p.pointZ b x v):=by
   have hM:=p.M4; have he:0< p.M:=by omega
   exact ⟨⟨p.pigment ..,enoughS _ he,h.2.2⟩,⟨h.1,enoughS _ he,h.2.2⟩,
           ⟨p.pigment ..,h.2⟩,⟨h.1,enoughS _ he,h.2.2⟩⟩
lemma negone (b x) {v:Pane}(h:p.proper v):
    p.first (!b) x (p.first b x v)=v ∧ p.second (!b) x (p.second b x v)=v ∧
      p.pointR (!b) x (p.pointR b x v)=v ∧ p.pointZ (!b) x (p.pointZ b x v)=v :=by
    obtain ⟨v,z,Q⟩:=v
    have hM:=p.M4
    have hs(v w i):shove p.M v w i< p.M:=enoughS _ (by omega)
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [first]; rw [p.cancel b z _ h.2.1,p.opposite _ _ h.1]
    · unfold second; refine Prod.ext rfl (Prod.ext ?_ rfl)
      apply p.equals (hs ..) h.2.1
      dsimp only; simp_rw [p.cast_shove]; cases b <;> simp <;> ring
    · unfold pointR; exact Prod.ext (p.opposite (!b) x h.1) rfl
    · unfold pointZ; exact Prod.ext rfl (Prod.ext (p.cancel b _ _ h.2.1) rfl)

lemma sepia (x y) {v} (h:p.proper v): p.proper (p.fair x y v):=
   (p.stay true y ((p.stay true x ((p.stay true y ((p.stay true x h).1)).2.1)).2.2.1)).2.2.2
lemma back (x y) {v}(h:p.proper v): p.dark x y (p.fair x y v)=v := by
   let a:=p.first true x v
   let b:=p.second true y a
   let c:=p.pointR true x b
   have h1:p.proper a:=(p.stay true x h).1
   have h2:p.proper b:=(p.stay true y h1).2.1
   have h3:p.proper c:=(p.stay true x h2).2.2.1
   have e1:p.pointZ false y (p.pointZ true y c)=c:=(p.negone true y h3).2.2.2
   have e2:p.pointR false x c=b:=(p.negone true x h2).2.2.1
   have e3:p.second false y b=a:=(p.negone true y h1).2.1
   unfold dark; change p.first false x (p.second false y (p.pointR false x (p.pointZ false y (p.pointZ true y c))))=v
   rw [e1,e2,e3]; exact (p.negone true x h).1

lemma bows (x y) : p.hugs x y+2*p.hinge x y=p.hinge x x+p.hinge y y := by
   unfold hugs hinge; rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
   apply sum_congr rfl; intro i _
   let a:=dig p.n x i; let b:=dig p.n y i
   rcases le_total a b with h|h
   · have he:p.moat x y i+a=b:=by unfold moat; change (a-b+(b-a))+a=b; omega
     change _^2+2*(a*b)=a*a+b*b; nlinarith
   have he:p.moat x y i+b=a:=by unfold moat; change (a-b+(b-a))+b=a; omega
   change _^2+2*(a*b)=a*a+b*b; nlinarith
lemma small (x y): p.hugs x y < p.M:=by
    have hu:= p.n2
    have he: p.hugs x y≤ ∑ _∈range p.L,p.n^2:= sum_le_sum fun i _=> by
       have hh (x i):dig p.n x i< p.n := Nat.mod_lt _ (by omega)
       apply Nat.pow_le_pow_left
       unfold moat; have := hh x i; have := hh y i; omega
    simp at he
    have hr:=p.L_le
    unfold M
    exact lt_of_le_of_lt he (by nlinarith [Nat.mul_le_mul_right (p.n^2) hr])
lemma paw (x y) (hx:x≤p.peak)(hy:y≤p.peak): p.hugs x y=0 ↔ x=y:=by
   constructor
   · intro h
     have he:= p.coded hx
     apply equal p.n2 he (p.coded hy)
     intro i hi
     have hz : (p.moat x y i)^2 ≤ p.hugs x y := single_le_sum
                       (f:=fun i=> (p.moat x y i)^2) (fun _ _=>Nat.zero_le _) (mem_range.2 hi)
     have hu : p.moat x y i=0:=by rw [h,Nat.le_zero] at hz; simpa using hz
     unfold moat at hu; omega
   rintro rfl; simp [hugs,moat]

lemma pupils (x y) {v}(h:p.proper v):
   p.fair x y v = (v.1, shove p.M true v.2.1 (p.hugs x y),v.2.2) := by
   have he:=p.opposite true x h.1
   apply Prod.ext
   · exact he
   refine Prod.ext ?_ rfl
   have hM:=p.M4
   apply p.equals (p.sepia x y h).2.1 (enoughS true (by omega))
   unfold fair pointZ second pointR first
   dsimp only
   change mix ..=_ at he
   simp only [show (!(true:Bool))=false from rfl] at he
   simp only [Bool.not_true, he]
   simp_rw [p.cast_shove]
   push_cast
   rw [p.twist]
   have ht:= congrArg (fun k:ℕ=>(k:ZMod p.M)) (p.bows x y)
   push_cast at ht
   apply add_right_cancel (b:=2*(p.hinge x y:ZMod p.M))
   linear_combination -ht

lemma test_eye (x y)(hx:x≤p.peak)(hy:y≤p.peak){v}(h:p.proper v):
   (p.fair x y v).2.1=v.2.1 ↔ x=y:=by
   rw [p.pupils x y h]
   have hM:=p.M4
   constructor
   · intro he
     have hs:= congrArg (fun k:ℕ=>(k:ZMod p.M)) he
     rw [p.cast_shove] at hs
     apply (p.paw x y hx hy).1
     apply p.equals (p.small ..) (by omega)
     simpa using hs
   intro he; rw [(p.paw x y hx hy).2 he]
   simp only [shove,ite_true, if_true,Nat.add_zero,Nat.mod_eq_of_lt h.2.1]
end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter NatD Finset
namespace Rod
variable (p:Rod)

lemma freeze (u i): p.frosting u i < p.Q:=under (fun _ _=>foil_lt ..)
lemma hit (u i j)(h:j<p.n): dig 2 (p.frosting u i) j = foil u i j:= by
    unfold frosting; apply letter (by omega) (fun j _=>foil_lt ..) h
lemma frost_eq (u i j)(h:j<p.n):
    line (p.frosting u i) j = if i=j then !(line u j) else line u j:= by
   by_cases he:i=j
   · have hz:dig 2 u j<2:=Nat.mod_lt _ (by omega)
     subst i; have he:(dig 2 u j)=0∨ dig 2 u j=1:=by omega
     cases he <;> simp_all [line,p.hit u j j h,foil]
   simp [line,p.hit u i j h,foil,he,Ne.symm he]
lemma frost_c {u}(i:ℕ)(h:u < p.Q):
   p.frosting (p.frosting u i) i=u:=by
   apply equal (by omega:2 ≤2) (p.freeze ..) h
   intro j hk; rw [p.hit _ _ _ hk]
   unfold foil; rw [p.hit _ _ _ hk]; unfold foil
   split
   · have hx:dig 2 u j<2:=Nat.mod_lt _ (by omega); omega
   all_goals simp_all

lemma glaze2 (j:ℕ) {v}(h:p.proper v):p.proper (p.glaze v j) ∧ p.glaze (p.glaze v j) j=v :=
    ⟨⟨h.1,h.2.1,p.freeze ..⟩, Prod.ext rfl (Prod.ext rfl (p.frost_c _ h.2.2))⟩
lemma glass {v}(h:p.proper v)(i x y:ℕ):
   (p.ask (p.fair x y (p.glaze v i)) i ≠ p.ask (p.fair x y v) i)↔
           (dig p.n (p.fair x y v).2.1 i = dig p.n v.2.1 i):=by
   rw [p.pupils x y h,p.pupils x y (p.glaze2 i h).1]
   have hk (v i): dig p.n v i < p.n:= Nat.mod_lt _ (by have := p.n2; omega)
   dsimp only [ask,glaze]; rw [p.frost_eq _ _ _ (hk ..)]
   split <;> grind

lemma learned (x y)(hx:x≤p.peak)(hy:y≤p.peak){v}(hv:p.proper v):
   x=y ↔ ∀ i<4, p.ask (p.fair x y (p.glaze v i)) i ≠ p.ask (p.fair x y v) i:=by
   have hh(i): p.ask (p.fair x y (p.glaze v i)) i ≠ p.ask (p.fair x y v) i↔
          dig p.n (p.fair x y v).2.1 i = dig p.n v.2.1 i:=p.glass hv i x y
   simp_rw [hh,← p.test_eye x y hx hy hv]
   constructor
   · intro h i he; rw [h]
   exact equal p.n2 (p.sepia x y hv).2.1 hv.2.1

end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter NatD Rod

namespace Eye
variable (p:Eye)

namespace Twirl
variable {p m x y} (h:p.Twirl m x y)
include h
lemma idol (v)(hv:(rod p m).proper v):m.l.state m.k m.v (m.knot v):= (h.walk v hv .push true).spots.1
lemma tint {v}(k)(hv:(rod p m).proper v):
    m.wants (p.Toggle k) (m.knot v) (m.knot ((rod p m).glaze v k)):=
   .edit (by simp [flip,eye,Mantle.knot]; rfl)
             (h.idol v hv) (h.idol _ ((rod p m).glaze2 k hv).1)
omit h in
lemma looked (v k): (p.Glare k).f m.l.x (m.q,m.knot v)=(rod p m).ask v k:=by
    simp [Glare,glare,eye,Mantle.knot]; rfl
lemma furl {v}(hv:(rod p m).proper v){c u}
    (hc:m.wants c (m.knot ((rod p m).fair x y v)) u):
    m.wants (p.fairp c) (m.knot v) u:=by
    let r:=rod p m
    let f:=r.first true x v; let g:=r.second true y f
    have he1:r.proper f:=(r.stay true x hv).1
    have he2:r.proper g:=(r.stay true y he1).2.1
    exact .seq (h.walk v hv .push true) (.seq (h.walk _ he1 .step2 true)
      (.seq (h.walk _ he2 .ret true) (.seq (h.walk _ (r.stay true x he2).2.2.1 .dial true) hc)))
lemma moot {v}(hv:(rod p m).proper v){c u}(hc:m.wants c (m.knot v) u):
    m.wants (p.fairm c) (m.knot ((rod p m).fair x y v)) u:=by
    let r:=rod p m
    let w:=r.fair x y v
    let f:=r.pointZ false y w
    let g:=r.pointR false x f
    have h0:r.proper w:=r.sepia x y hv
    have h1:r.proper f:=(r.stay false y h0).2.2.2
    have h2:r.proper g:=(r.stay false x h1).2.2.1
    have ht:m.wants c (m.knot (r.dark x y w)) u:= by rwa [r.back x y hv]
    exact .seq (h.walk w h0 .dial false) (.seq (h.walk _ h1 .ret false)
          (.seq (h.walk _ h2 .step2 false) (.seq (h.walk _ (r.stay false y h2).2.1 .push false) ht)))

lemma retina {v} (hv:(rod p m).proper v)(k){b y1 n c}
    (_:(rod p m).ask ((rod p m).fair x y ((rod p m).glaze v k)) k=b)
    (h1:b≠ (rod p m).ask ((rod p m).fair x y v) k → m.wants y1 (m.knot v) c)
    (h0:b= (rod p m).ask ((rod p m).fair x y v) k → m.wants n (m.knot v) c):
    m.wants (p.after k b y1 n) (m.knot ((rod p m).fair x y ((rod p m).glaze v k))) c:=by
   let r:=rod p m
   have hp:=(rod p m).glaze2 k hv
   have heo:=h.idol _ (r.sepia x y hp.1)
   have hz:=h.tint k hp.1
   rw [hp.2] at hz
   refine .seq (.edit rfl heo heo) (h.moot hp.1 (.seq hz (h.furl hv ?_)))
   cases he0:r.ask (r.fair x y v) k
   · apply Lot.Mane.no ((looked (p := p) (m := m) (r.fair x y v) k).trans he0)
     apply h.moot hv
     split
     · next e=> apply h1; change b≠r.ask (r.fair x y v) k; grind
     · next e=> apply h0; change b=r.ask (r.fair x y v) k; grind
   apply Lot.Mane.yes ((looked (p := p) (m := m) (r.fair x y v) k).trans he0)
   apply h.moot hv
   split
   · next e=> apply h0; change b=r.ask (r.fair x y v) k; grind
   · next e=> apply h1; change b≠r.ask (r.fair x y v) k; grind

lemma rosette {v} (hv:(rod p m).proper v)(k){y1 n c}
    (hp:condH (rod p m) x y k v → m.wants y1 (m.knot v) c)
    (he:¬condH (rod p m) x y k v → m.wants n (m.knot v) c):
    m.wants (p.block k y1 n) (m.knot v) c:=by
    apply Lot.Mane.seq (h.tint k hv)
    apply h.furl ((rod p m).glaze2 k hv).1
    let r:=rod p m
    let z:=r.fair x y (r.glaze v k)
    have hm(b:Bool)(hb:r.ask z k=b): m.wants (p.after k b y1 n) (m.knot z) c := by
       apply h.retina hv k hb
       · intro hs; rw [←hb] at hs; exact hp hs
       intro hs
       apply he; intro hf
       change r.ask z k≠_ at hf
       exact hf (hb.trans hs)
    cases e : r.ask z k
    · exact .no (((looked (p := p) (m := m)) z k).trans e) (hm _ e)
    · exact .yes (((looked (p := p) (m := m)) z k).trans e) (hm _ e)
lemma blocks {v} (hv:(rod p m).proper v)(k){y1 n c}
    (hp:(∀ i<k,condH (rod p m) x y i v) → m.wants y1 (m.knot v) c)
    (he:(∃ i<k,¬condH (rod p m) x y i v) → m.wants n (m.knot v) c):
    m.wants (p.nexts k y1 n) (m.knot v) c:=by
   induction k with
   | zero=> exact hp (by omega)
   | succ k ih=>
     apply h.rosette hv k
     · intro hb
       refine ih (fun e=>hp ?_) ?_
       · intro i hi; rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hs|hg
         · rw [hs]; exact hb
         exact e _ hg
       · rintro ⟨i,hi,e⟩; exact he ⟨i,by omega,e⟩
     intro hb; exact he ⟨k,by omega,hb⟩
theorem done0 {v}(hv:(Mantle.param p m).proper v){y1 n c}
    (hx:x≤(Mantle.param p m).peak)(hy:y≤(Mantle.param p m).peak)
    (hp:x=y → m.wants y1 (m.knot v) c)(he:x≠y → m.wants n (m.knot v) c):
    m.wants (p.nexts 4 y1 n) (m.knot v) c:=by
   have hs := (rod p m).learned x y hx hy hv
   apply h.blocks hv 4 (fun hh=>hp (hs.2 hh))
   rintro ⟨i,hi,hv⟩
   exact he fun h=> hv (hs.1 h i hi)

end Twirl
end Eye
end ExactDerandomization.Glass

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

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma rate0 : rate 0=1 := by norm_num [rate]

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
lemma sat_size {u:ℝ} (h:0≤u) (x : ℝ) : |sat u x| ≤ u := by rw [sat_abs h]; exact min_le_left ..
lemma ht_line {z} (h:0≤z) : ht (line z)=z := by simp [ht,h]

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
lemma U_rho (v : Blob) (h : p.rho ≤ 4) : p.rho ≤ p.U v := by unfold U; grind
lemma Z_w (v : Blob) : p.U v≤p.Z v∧ p.Z v≤3*p.U v ∧ p.Z v≤4 := by
  have h:=p.U_nn v; have e:=p.U_four v
  unfold Z; grind
lemma Z_nn (v : Blob) : 0≤p.Z v := (p.U_nn v).trans (p.Z_w v).1

lemma nearbase {v : Blob} {i} (h: ht (v.ts i)≤2*p.U v) :
    (p.push v).ts i = line (p.Z v) := by
   have H x : sat 0 x=0 := by unfold sat clip; grind
   dsimp only [push]
   rw [max_eq_left (show ht (v.ts i)-2*p.U v≤0 from by linarith)]
   simp [clp,H]

end Params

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

end Run

namespace Params
variable (p : Params)

lemma enough {B : Domain} {v : Blob} (h:p.U v<4) (hh:B⊆p.S)
    (hs : ∀ i∈B,p.U v<ht (v.ts i)) :
    B.card ≤ p.n := by
   have he : rank p.S (fun i=>ht (v.ts i)) p.n ≤ p.U v := by unfold U at *; grind
   by_contra! hn
   have hg : B⊆ p.S.filter (fun i=>p.U v<ht (v.ts i)) :=
     fun i hi => mem_filter.2 ⟨hh hi,hs i hi⟩
   exact not_lt_of_ge he ((rank_gt (p.U_nn v)).2 (lt_of_lt_of_le hn (card_le_card hg)))

lemma listed {B : Domain} {v : Blob} (L : ℝ) (hl:4≤L)
    (hh : ∀ i∈p.S,2*p.U v<ht (v.ts i) → i∈B)
    {i} (hi:i∈p.S) (hj:i∉B) :
    (struck L (p.push v)).ts i=line ((struck L (p.push v)).base) := by
   have hs : ht (v.ts i) ≤2*p.U v:=le_of_not_gt fun e=>hj (hh _ hi e)
   have hp :=(p.Z_w v).2.2; have hn :=p.Z_nn v
   change clp L ((p.push v).ts i)=line (p.Z v)
   rw [p.nearbase hs]
   exact Prod.ext (sat_id (x:=p.Z v) (by rw [abs_of_nonneg hn]; linarith)) (sat_id (x:=0) (by rw [abs_zero]; linarith))

end Params
end
end ExactDerandomization.Buf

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
lemma transportD (P:Cub ℕ ℕ){s:Seats}{T i f c x v}(e:P.f s.l.x s.info=v)
   (h:band (panelx s v) c T i f x):s.band c T i (transformed P f) x:=by
   obtain ⟨w,h⟩:=h
   have hh(t:ℕ)(ht:t ≤ T):hear (panelx s v) t c f 0 (enc (dsign w t)):=
       fun z hz=>(h z hz).2.digits t ht
   exact ⟨w,fun z hz=> ⟨(h z hz).1,⟨fun t ht=>importD P e (hh t ht) z hz⟩⟩⟩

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
noncomputable section
open Buf Analysis Hie At Finset

/-! A single update view of a pool of endpoints.
Old slots are expressed as (their two coordinates minus the current
baseline). Identity of a slot includes its walk code, implemented but
not exposed to the real arithmetic except as a bit. -/

namespace Poolx
variable (v:Poolx)

namespace Nice
variable {v:Poolx}(h:Nice v)
include h
lemma serves {i:ℕ}(hi:i∈v.P)(he:v.valid i): v.meal i=v.raw.ts (v.place i):=by
   unfold meal; rw [h.plan _ (h.atS i hi he)]; unfold grainp pals; dsimp [valid] at *; simp [he]
lemma deserted {y:ℕ}(he:y∈v.S) (hg:∀ i∈v.P,¬v.mayor i ∨ v.place i≠y):
    v.raw.ts y=line v.b := by
    have hh(j)(hj:j∈v.P): ¬ v.joins j y:=by
       intro ht
       let s:= v.P.filter fun i=> v.joins i y
       have hc:s.Nonempty:=⟨j,mem_filter.2 ⟨hj,ht⟩⟩
       let i:=s.min' hc
       have hf:i∈s:=min'_mem ..; obtain ⟨h1,h2,h3⟩:=mem_filter.1 hf
       have hw:= (hg i h1).resolve_right (by simp only [h3] <;> simp)
       apply hw
       refine ⟨h2,fun l hl hu=>?_⟩
       have hx:= mem_range.1 hl
       have hv:l∈s:=mem_filter.2 ⟨mem_range.2 (hx.trans (mem_range.1 h1)),⟨hu.2.1,hu.2.2.trans h3⟩⟩
       exact not_lt_of_ge (min'_le _ _ hv) hx
    rw [h.plan y he]
    rw [sum_eq_zero]
    · simp
    intro j hj; rw [ite_eq_right (hh j hj)]

omit h in
lemma unique {i j:ℕ} (hi:v.mayor i)(hj:v.mayor j)(he:v.place i=v.place j):i=j:=by
   rcases lt_trichotomy i j with hs|hs|hs
   · exact False.elim (hj.2 i (mem_range.2 hs) ⟨hj.1,hi.1,he⟩)
   · exact hs
   exact False.elim (hi.2 j (mem_range.2 hs) ⟨hi.1,hj.1,he.symm⟩)
lemma citizens {i:ℕ} (he:i∈v.S)(hi:v.raw.ts i≠line v.b):∃ j∈v.P,v.mayor j∧v.place j=i:= by
   by_contra! hh
   apply hi (h.deserted he (fun j hj=> or_iff_not_imp_left.mpr (by by_contra hc; grind)))

lemma sampled (f:Pt→ℝ)(hf:f (line v.b)=v.b){x:ℝ}(hp:v.b  ≤  x):
    (v.P.filter (fun i=>x<listP v f i)).card = (v.S.filter (fun j=>x< f (v.raw.ts j))).card:=by
    let P:=v.P.filter (fun i=> x<listP v f i)
    let S:=v.S.filter (fun j=> x<f (v.raw.ts j))
    have h0(i)(hi:i∈P): v.mayor i ∧ v.meal i=v.raw.ts (v.place i) := by
        obtain ⟨hx,he⟩:=mem_filter.1 hi
        unfold listP at he
        split at he
        · next hg=> exact ⟨hg,h.serves hx hg.1⟩
        have hl:=h.baseM.1; linarith
    have hl:P.image v.place=S:= by
       ext j; constructor
       · intro hx; obtain ⟨i,he,rfl⟩:=mem_image.1 hx
         obtain ⟨ha,hb⟩:=h0 i he; obtain ⟨he,hf'⟩:=mem_filter.1 he
         refine mem_filter.2 ⟨h.atS _ he ha.1,?_⟩
         unfold listP at hf'; rw [ite_eq_left ha,hb] at hf'; exact hf'
       intro he; obtain ⟨he,hg⟩:=mem_filter.1 he
       have hv:v.raw.ts j≠line v.b:=by intro hw; rw [hw,hf] at hg; linarith
       obtain ⟨i,hi,hA,hB⟩:=h.citizens he hv
       apply mem_image.2; refine ⟨i,mem_filter.2 ⟨hi,?_⟩,hB⟩
       unfold listP; rw [ite_eq_left hA,h.serves hi hA.1,hB]; exact hg
    change P.card=S.card
    rw [← hl]; symm; apply card_image_iff.mpr
    intro i hi j hj h1
    exact (unique (v := v)) (h0 i hi).1 (h0 j hj).1 h1

lemma staged (f:Pt→ℝ)(hf:f (line v.b)=v.b)(k):
    max v.b (rank v.P (listP v f) k)=max v.b (rank v.S (fun j=> f (v.raw.ts j)) k):=by
   have h0{x:ℝ}(hx:v.b ≤ x): (x < rank v.P (listP v f) k) ↔ (x < rank v.S (fun j=>f (v.raw.ts j)) k):=by
      have ht:=h.baseM.1.trans hx
      rw [rank_gt ht,rank_gt ht,h.sampled f hf hx]
   let a:=rank v.P (listP v f) k; let b:=rank v.S (fun j=>f (v.raw.ts j)) k
   have hh{x}: (x < max v.b a) ↔ (x < max v.b b):=by
      by_cases hv:x<v.b
      · simp [lt_max_iff,hv]
      rw [lt_max_iff,lt_max_iff]; exact or_congr Iff.rfl (h0 (le_of_not_gt hv))
   change max v.b a= max v.b b
   rcases lt_trichotomy (max v.b a) (max v.b b) with he|he|he
   · exact False.elim (lt_irrefl _ (hh.mpr he))
   · exact he
   exact False.elim (lt_irrefl _ (hh.1 he))
lemma whole {B:Finset ℕ} (hp:B⊆v.P)(hb:U v <4)
     (he:∀ i∈B,v.mayor i ∧ U v< ht (v.meal i)): B.card  ≤  v.p.n:=by
   have hz: (B.image v.place).card=B.card:=card_image_iff.2 fun i hi j hj hx=>
             (unique (v := v)) (he i hi).1 (he j hj).1 hx
   rw [← hz]
   apply Params.enough v.p hb
   · intro j hj
     obtain ⟨i,h1,rfl⟩:=mem_image.1 hj
     exact h.atS _ (hp h1) (he _ h1).1.1
   intro j hj; obtain ⟨i,he1,rfl⟩:=mem_image.1 hj
   obtain ⟨ht,hv⟩:=he i he1; rw [← h.serves (hp he1) ht.1]; exact hv

lemma coverHome {B:Finset ℕ}(he:∀ i∈v.P,v.mayor i → 2*U v<ht (v.meal i) → i∈ B)
    (R:ℝ)(hr:4 ≤  R){j:ℕ}(hj:j∈v.S)(ht:j∉B.image v.place):
    (struck R (v.p.push v.raw)).ts j=line (Z v):=by
   apply v.p.listed R hr _ hj ht
   intro i hi hz
   have hh:v.raw.ts i ≠ line v.b:=by
      intro hg; rw [hg,ht_line h.baseM.1] at hz
      have ha:=v.p.U_old (v:=v.raw) h.baseM.2; have hp:=v.p.U_nn v.raw
      change _ ≤ _ at ha; linarith
   obtain ⟨k,hk,hA,hB⟩:=h.citizens hi hh
   have hh:k∈B:=he k hk hA (by rw [h.serves hk hA.1,hB]; exact hz)
   exact mem_image.2 ⟨k,hh,hB⟩
end Nice
end Poolx
end
end ExactDerandomization.Reed

end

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

namespace Board
noncomputable section
variable (p:Board)
lemma backBE (s:Seats) (b:Bool) i j k a:
   (film s i j).bench (p.bridgeQ b k) a=if b then film s a 0 else film s i a:=by
   cases b <;> simp [film,bench,Branch.port,stairs,panelx,bridgeQ]

lemma nowEQ(v:Poolx)(i:ℕ):solar v i≠0 ↔ v.mayor i:=by
    unfold solar; split
    · next h=>exact iff_of_true h.1 h
    next h=>simp [h]

namespace Holds
variable {s:Seats}{p c T v}(h:Holds p s c T v)
include h
lemma hpos : 1 ≤ s.d:=(stable_home h.good).1.1
lemma act (i j):hasOK (film s i j):=rocks (spread h.good i j)
lemma lenpoll (i j) k b : (film s i j).freq (p.bridgeQ b k)=v.P:=by
    change range ((rootsD _).f s.l.x (film s i j).info)=_
    rw [numbers,h.N]
lemma book {i:ℕ}(he:i<v.m):
   (film s i 0).rite (postC c) p.offer (solar v i):=by
   let f:=film s i 0
   let q:=p.detective
   have hm:q.N f=i:=by simp [q,Seek.N, detective,pollStack,f,film,leftQ,info,panelx]
   have hz:=h.act i 0; have hx:=h.pri
   have hp:=q.earns hz (by omega:2  ≤  c) (gcat v i) (by
      rw [hm]; unfold Punct; exact le_trans (Nat.add_le_add_right (lb_mono he.le) _) h.coverM) (show ∀ j<q.N f,
      _ from fun j hj=>by
         rw [hm] at hj
         constructor
         · unfold gcat
           split
           · unfold Punct; rw [lb_one]; change 1+1  ≤  c*s.d; have he:=h.hpos; nlinarith
           exact punct0 (has_home hz) (by omega)
         have hg : f.bench q.b j=film s i j:=by simp [bench,f,q,detective,pollStack,film,panelx,bridgeQ,Branch.port,stairs]
         rw [hg]; exact h.both i he j (hj.trans he))
   dsimp only at hp
   change Punct f.head (4*c) (Seek.relief (gcat v i) 0 (q.N f)).2 ∧ _ at hp
   let r:= (Seek.relief (gcat v i) 0 i).2
   rw [hm] at hp
   have hh : r=0 ↔ ∀ j∈range i,¬v.pals i j:=by
      rw [show (r=0) ↔ _ from Seek.missed]; unfold Seek.part gcat
      constructor
      · intro hg j hj ht
        have hq:0<((range i).filter (fun j=> (if v.pals i j then 1 else (0:ℕ))≠0)).card:=
          card_pos.mpr ⟨j,mem_filter.2 ⟨hj,by rw [ite_eq_left ht]; omega⟩⟩
        omega
      intro hg
      rw [le_zero_iff,card_eq_zero]
      ext j
      simp only [mem_filter,notMem_empty,iff_false]
      rintro ⟨hj,hq⟩; rw [ite_eq_right (hg _ hj)] at hq; contradiction
   apply Seats.steer hp.2
   · intro hl; have hA:=hh.1 hl
     have hu :solar v i=v.tag i:=by unfold solar; split <;> grind
     rw [hu]; exact higher (h.tagM i he).1 (by omega) (by omega)
   intro hl
   have hu:solar v i=0:=ite_eq_right (fun hv=> hl (hh.2 hv.2))
   rw [hu]; exact Seats.blankD hz (by omega)

end Holds
end
end Board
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
lemma lo0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.inf f g) (min x y):=
     he.minuet hg h.st .lesser
lemma additions (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (psum f g) (x+y):=
     he.minuet hg h.st .plus
lemma dubs (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (diff f g) (x-y):=
     he.minuet hg h.st .minus
lemma mult0 (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (times f g) (x*y):=
     he.minuet hg h.st .prod
lemma neg0 (he:Chor p c T s f x) : Chor p c T s (diff zeroE f) (-x):=by
    simpa using h.dubs h.sil he
lemma absti (he:Chor p c T s f x): Chor p c T s (absE f) |x|:= by
    have hp: |x|=max x (-x):=by exact abs_eq_max_neg
    rw [hp]; exact h.up0 he (h.neg0 he)
lemma clips (he:Chor p c T s f x)(hg:Chor p c T s g y): Chor p c T s (clippy f g) (sat x y):=
     h.lo0 he (h.up0 (h.neg0 he) hg)
lemma ring0 (he:Chor p c T s f x)(w)(hb:|x|  ≤  massB w s.d):Chor p c T s (reset f w) x:=by
    have ht:Doop.val .plus x 0=x:=add_zero _
    have hu:|Doop.val .plus x 0|  ≤  massB w s.d:=by rw [ht]; exact hb
    convert Chor.doo h.st he h.sil hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact ht.symm)
end Standard
end
end Lu

namespace Board
noncomputable section
open Lu
variable (p:Board)

namespace Holds
variable {s:Seats}{p c T v}(h:Holds p s c T v)
include h
lemma stifle (i j):Standard (film s i j) (campk p.I) T:=
   ⟨spread h.good i j,spanFilm h.horizon i j⟩
lemma currency : 1  ≤  c ∧ c ≤  goalCost c ∧ 1  ≤  goalCost c:=by have:=h.pri; unfold goalCost postC; omega
lemma chorus {i}(he:i<v.m): Cext p s c T i 0 (p.warmth) (if v.mayor i then 1 else 0):=by
   let f:=film s i 0
   let b:=goalCost c
   have hp:=h.stifle i 0; have hq:=h.pri
   have hz:f.rite b p.offer (solar v i):=higher (h.book he) (by unfold postC; omega) (by unfold b goalCost; omega)
   apply Chor.byear
   apply Seats.avis hz
   · intro hl
     rw [ite_eq_right (show ¬v.mayor i by intro e; exact ((nowEQ v i).2 e) hl)]
     have ht:=sing hp.sil (h.currency.2.2) (H:=T) (by simp [tail,zeroE,son])
     exact flex ht (by change 1  ≤  powder 100; unfold powder; omega)
             (by change powder 100  ≤  goalCost c; unfold goalCost powder; omega) le_rfl
   intro hl
   rw [ite_eq_left ((nowEQ v i).1 hl)]
   have hh:Cext p s c T i 0 (son 1 0) 1:=by
      convert hp.shins b 0 1 (by simp [massB]) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
   exact flex (sing hh (h.currency.2.2) (H:=T) (by simp [son,tail])) (by change 1  ≤  powder 100; unfold powder; omega)
             (by change powder 100  ≤  goalCost c; unfold goalCost powder; omega) le_rfl

lemma slices {i j:ℕ}(hi:i<v.m)(hj:j<v.m)(b:Bool):
    Cext p s c T i j (.use p.inp (p.pit b)) (sideq (v.grainp i j) b):=by
   have hp:=h.stifle i j; have he:=h.currency
   apply Chor.byear
   apply Seats.avis (higher (h.both i hi j hj) he.1 he.2.1)
   · intro hl
     have hh :¬ v.pals i j:=by intro x; unfold gcat at hl; rw [ite_eq_left x] at hl; omega
     have ht:Cext p s c T i j (son 0 p.inp) 0:=by
        convert hp.shins (goalCost c) p.inp 0 (by simp) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
     unfold Poolx.grainp; rw [ite_eq_right hh]
     have hh2:sideq 0 b=0:=by cases b <;> rfl
     rw [hh2]
     exact flex (sing ht (h.currency.2.2) (H:=T) (by simp [tail,son])) (by change 1 ≤  powder 100; unfold powder; omega)
             (by change powder 100  ≤  goalCost c; unfold goalCost powder; omega) le_rfl
   intro hh
   have hz:v.pals i j:=by by_contra hc; unfold gcat at hh; rw [ite_eq_right hc] at hh; contradiction
   unfold Poolx.grainp; rw [ite_eq_left hz]
   exact flex (h.glow i hi j hj hz b) he.1 he.2.1 le_rfl
end Holds

end
end Board
end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed.Board
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Poolx.Nice Lu
open Fret.Lyric
noncomputable section
variable (p:Board)

namespace Holds
variable {s:Seats}{p c T v}(h:Holds p s c T v)
include h

lemma rowUp {i}(hi:address v i)(b):Cext p s c T i 0 (p.rowB b) (sideq (Buf.line v.b) b):=by
   cases b
   · exact (h.stifle i 0).sil
   exact .byear (flex (h.baseU i hi) h.currency.1 h.currency.2.1 le_rfl)

lemma scoopG (i j:ℕ)(b u:Bool)(k:Cub ℕ ℕ)(f:Lyric)(V:ℕ→ℝ)
    (hp:∀ a∈v.P,
          Cext p s c T (if b then a else i) (if b then 0 else a) f (V a)):
      Cext p s c T i j (.heap u (p.bridgeQ b k) f) (if u then ∑ a∈v.P,V a else
                            rank v.P V (k.f s.l.x (film s i j).head.info)):=by
    let m:=p.bridgeQ b k; let x:=film s i j
    have hh:x.freq m=v.P:= h.lenpoll i j k b
    rw [← hh]; apply Chor.little
    · exact spread h.good i j
    · change (rootsD _).f s.l.x x.info < 2^(p.cup*s.d)
      unfold x; rw [numbers]; exact h.N.symm ▸ h.volume
    intro a ha
    rw [p.backBE]
    rw [hh] at ha; cases b <;> exact hp a ha

lemma bowlC {i}(he:i<v.m)(b):Cext p s c T i 0 (p.bites b) (sideq (v.meal i) b):=by
   let m:=p.bridgeQ false ⟨_,Kn.fix 0⟩
   have hp:Cext p s c T i 0 (.heap true m (.use p.inp (p.pit b)))
                      (∑ j∈v.P,sideq (v.grainp i j) b):=h.scoopG i 0 false true ⟨_,Kn.fix 0⟩
                                   _ _ fun a ha=> h.slices he (mem_range.1 ha) b
   have hz:sideq (v.meal i) b=sideq (Buf.line v.b) b+∑ j∈v.P,sideq (v.grainp i j) b:=by
        cases b <;> simp [Poolx.meal,sideq] <;> first | exact Prod.snd_sum | exact Prod.fst_sum
   rw [hz]; exact (h.stifle i 0).additions (h.rowUp (Or.inr he) b) hp

lemma sky {i} (he:i<v.m): Cext p s c T i 0 p.sight (ht (v.meal i)):=
   let hp:=h.stifle i 0
   hp.up0 (hp.absti (h.bowlC he true)) (hp.absti (h.bowlC he false))

lemma weep {i}(he:i<v.m)(b:Bool):
    Cext p s c T i 0 (Lu.times p.warmth (if b then p.rawP else p.sight))
           (Poolx.Nice.listP v (if b then Prod.fst else ht) i):=by
    have ht:Cext p s c T i 0 (if b then p.rawP else p.sight)
          ((if b then (Prod.fst:Pt→ℝ) else Buf.ht) (v.meal i)):=by
       cases b
       · exact h.sky he
       exact h.bowlC he true
    convert (h.stifle i 0).mult0 (h.chorus he) ht using 1
    all_goals try with_reducible_and_instances rfl
    unfold listP; split <;> simp

lemma starship {i}(hi:address v i)(b:Bool):
    Cext p s c T i 0 (p.starsR b) (max v.b (rank v.S (fun j=> (if b then Prod.fst else ht) (v.raw.ts j))
                                                                (if b then v.p.K else v.p.n))):=by
   let k := if b then v.p.K else v.p.n
   let G:= if b then (Prod.fst:Pt→ℝ) else ht
   let f:=film s i 0
   let p0:= p.bridgeQ true (rootsD (p.kth b))
   have hu:(rootsD (p.kth b)).f s.l.x f.head.info=k:=by
        change (rootsD (p.kth b)).f s.l.x (film s i 0).info=k
        rw [numbers]; cases b
        · exact h.carry
        exact h.cap
   have hz:= h.scoopG i 0 true false (rootsD (p.kth b))
            _ (Poolx.Nice.listP v G) fun a ha=>h.weep (mem_range.1 ha) b
   have hr: G (Buf.line v.b)=v.b:=by
      cases b
      · exact ht_line h.ball.baseM.1
      exact rfl
   simp only [Bool.false_eq_true,ite_false, if_false] at hz
   rw [hu] at hz
   rw [← h.ball.staged G hr]; exact (h.stifle i 0).up0 (h.rowUp hi true) hz

lemma aurora {i} (hi:address v i): Cext p s c T i 0 p.riseR (U v):=by
   let z:=goalCost c; let w:=h.stifle i 0
   have hh:Cext p s c T i 0 (.use p.inp p.reserveC) v.p.rho:=
       .byear (flex (h.rhoQ i hi) h.currency.1 h.currency.2.1 le_rfl)
   have hf:Cext p s c T i 0 (kohn 4) 4:=by exact w.rove z 4
   exact w.lo0 hf (w.up0 hh (h.starship hi false))

lemma skyline {i} (hi:address v i):Cext p s c T i 0 p.zenith (Z v):=by
   let z:=goalCost c; let w:=h.stifle i 0
   have hf:Cext p s c T i 0 (kohn 4) 4:=by exact w.rove z 4
   have hg:Cext p s c T i 0 (kohn 3) 3:=by exact w.rove z 3
   have hu:Cext p s c T i 0 (p.starsR true) (v.raw.rk v.S v.p.K):=by
       unfold At.Blob.rk; rw [max_comm]; exact h.starship hi true
   have he:=h.aurora hi
   exact w.lo0 hf (w.up0 he (w.lo0 hu (w.mult0 hg he)))

lemma trench {i} (he:i<v.m): Cext p s c T i 0 p.harsh (2*ht (v.meal i)-3*U v):=
    let w:=h.stifle i 0; let z:=goalCost c
    have hz:Cext p s c T i 0 (kohn 2) 2:=by exact w.rove z 2
    have hg:Cext p s c T i 0 (kohn 3) 3:=by exact w.rove z 3
    w.dubs (w.mult0 hz (h.sky he)) (w.mult0 hg (h.aurora (Or.inr he)))

lemma blankx {i}(hi:address v i)(b):Cext p s c T i 0 (p.border b) (sideq (Buf.line (Z v)) b):=by
   cases b
   · exact (h.stifle i 0).sil
   exact h.skyline hi
lemma boardU {i}(hi:address v i)(b):Cext p s c T i 0 (p.borderE b) (sideq (Buf.line (Z v)) b):=by
   apply (h.stifle i 0).ring0 (h.blankx hi b)
   have ht : 0 ≤  Z v:=v.p.Z_nn v.raw
   have hz : Z v ≤ 4:=(v.p.Z_w v.raw).2.2
   have hp : 4 ≤ p.R s:=h.clampR
   cases b
   · change |(0:ℝ)|  ≤  p.R s; rw [abs_zero]; linarith
   change |Z v|  ≤  p.R s; rw [abs_of_nonneg ht]; linarith

lemma heights(i):Cext p s c T i 0 p.topE (p.R s):=by
   let f:=film s i 0; let w:=h.stifle i 0
   let c0:=campk p.I
   let B:=scaleC c0 p.lid s.l.x f.info
   have hz : B.v=p.R s:=scalen (stable_home w.st) p.lid
   rw [← hz]
   apply Chor.played w.st w.he (fun x _=>rfl)
   rw [hz]; exact (abs_of_pos (mass0 ..)).le

lemma foam {i} (hi:i<v.m)(he:v.mayor i)(b):
   Cext p s c T i 0 (p.guardE b) (sideq ((paid p s v).ts (v.place i)) b):=by
   let x:=v.place i
   let w:=h.stifle i 0; let z:=goalCost c
   have hz:Cext p s c T i 0 (kohn 2) 2:=by exact w.rove z 2
   have hg:Cext p s c T i 0 (kohn 7) 7:=by exact w.rove z 7
   let k:ℝ:=7*max 0 (Buf.ht (v.meal i)-2*U v)
   have he0:Cext p s c T i 0 p.shore k:=w.mult0 hg (w.up0 w.sil (w.dubs (h.sky hi)
                                                               (w.mult0 hz (h.aurora (Or.inr hi)))))
   let L:=Buf.line (Z v); let r:=sideq L b
   have hr:Cext p s c T i 0 (p.border b) r:=h.blankx (Or.inr hi) b
   have he1:=w.clips (h.heights i) (w.additions hr (w.clips he0 (w.dubs (h.bowlC hi b) hr)))
   have hA :
       sideq ((paid p s v).ts (v.place i)) b=
                       sat (p.R s) (r+sat k (sideq (v.meal i) b-r)):=by
      unfold paid struck Params.push k
      rw [h.ball.serves (mem_range.2 hi) he.1]
      cases b <;> rfl
   rw [hA]
   apply w.ring0 he1; exact sat_size (mass0 p.lid s.d).le _

end Holds
end
end ExactDerandomization.Reed.Board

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

lemma felt {f k c T s j X} (hp:Standard s k T)(he:Chor k c T s f X)(hz:1 ≤ c)(ht:extra f j*s.d  ≤ T) (u:ℕ):
    let B:=arm f k u j
    ∃ a:ℕ,a ≤ 1∧s.rite (B.tariff (seatC f c)) B.check a ∧
             (a=0→ X  ≤  u+(massB j s.d)⁻¹/2) ∧ (a≠0→ (u:ℝ)-(massB j s.d)⁻¹/2 < X):=by
   dsimp only; let B:=arm f k u j
   let t:=B.m*s.d
   let c0:=seatC f c
   obtain ⟨w,h⟩:=flex (sing he hz (H:=t) (by unfold t B arm; unfold extra at ht; rwa [add_mul] at ht))
               (cost_hi hz) (show f.cost c  ≤  seatC f c by unfold seatC; omega) le_rfl
   let Q:Coin:=Coin.mult (scaleC k B.i s.l.x s.info) (Coin.place (w t) (2^t))
   let a:= (heated u).f s.l.x (s.info,Q)
   have hh: a=0∨a=1:=by unfold a heated; dsimp only; split <;> simp
   have hz0: Align s.head k:=stable_home hp.st
   have hd:1 ≤ s.d:=hz0.1.1
   have hx:B.i=f.weight:=rfl
   have hA:=B.accuracy (s:=s.head) hz0 (h _ s.hm).1
   change |Q.v-X|  ≤  massB f.weight s.d*2/(2:ℝ)^((f.weight+j+6)*s.d) at hA
   obtain ⟨h1,h2⟩:= abs_lt.1 (hA.trans_lt (f_marg s.d f.weight j hd))
   have hu : a=0 ↔ Q.v  ≤  u:=by
       unfold a heated
       simp only [ite_eq_left_iff,Coin.low_eq,Coin.ofv] <;> norm_num
   refine ⟨a,by omega,fun x hx=>?_,fun ht=>by have h:=hu.1 ht; linarith,
                                   fun ht=>by have h:=not_le.1 (mt hu.2 ht); linarith⟩
   have hM:4 ≤ c0:=by unfold c0 seatC; omega
   refine B.query (hp.st x hx) (by change 1  ≤  c0; omega) rfl  (h x hx) ?_ rfl
   · unfold Punct; change lb a+1  ≤  c0*s.d
     rcases hh with ha|ha <;> simp only [ha,lb_one,lb_zero] <;> nlinarith
end Test

namespace Board
variable (p:Board)

namespace Holds
variable {p:Board}{s c T v}(h:Holds p s c T v)
include h
omit h in
private lemma pay_arc : 1 ≤ p.heatp.tariff (Test.seatC p.riseR (goalCost c))∧
                         1 ≤ p.touchp.tariff (Test.seatC p.harsh (goalCost c)):=by
    unfold Badge.tariff Oven.price Oven.bill Badge.tariffStart; omega

lemma brooms (hr:p.burn*s.d ≤ T):∃ b:Broom p s c v,b.Fell:=by
   have hf:Test.extra p.riseR 0*s.d ≤ T ∧ Test.extra p.harsh p.lips*s.d  ≤ T:=by
                           unfold burn at hr; rw [add_mul] at hr; omega
   let c0:= goalCost c; let z:=p.bankC c
   have he:=h.pri; have hP:=(pay_arc (p := p) (c := c)); have hk:=h.currency
   have hM:z≥ c0∧z≥2:=by unfold z c0 bankC goalCost; omega
   let u:=U v
   obtain ⟨a,ha,hv,hA,hB⟩:=Test.felt (h.stifle 0 0) (h.aurora (i:=0) (Or.inl rfl)) hk.2.2 hf.1 2
   have hl:a=0→u < 4:=by intro h0; specialize hA h0; norm_num [massB] at hA; change u ≤ _ at hA; linarith
   have hl' : a≠0 →1 ≤  u:=by intro h1; specialize hB h1; norm_num [massB] at hB; change _ < u at hB; linarith
   have hm (i:ℕ): (film s i 0).rite z p.melt a:=
          importD ⟨_,centerK⟩ (centeral _ i 0)
             (higher hv hP.1 (by unfold z bankC heatp; omega))
   let D:ℝ:= (massB p.lips s.d)⁻¹
   have hd:D ≤ u:=le_trans h.costrho.1 (v.p.U_rho v.raw (by linarith [h.costrho.2]))
   have hg0:0<D:=by unfold D; positivity
   have hx(i:ℕ):∃ w,i<v.m →
      (film s i 0).rite z p.keep0 w ∧ Punct s.head z w ∧
          (w≠0 → w=v.tag i ∧v.mayor i ∧ u<ht (v.meal i)) ∧
                           (v.mayor i→2*u<ht (v.meal i) → w≠0):=by
       by_cases hi:i<v.m
       · obtain ⟨e,he1,hv,hA,hB⟩:=Test.felt (h.stifle i 0) (h.trench hi) hk.2.2 hf.2 0
         let y:=ht (v.meal i)
         change _ → 2*y-3*u ≤  (0:ℕ)+D/2 at hA
         change _ → ((0:ℕ):ℝ)-D/2 < 2*y-3*u at hB
         norm_num at hA hB
         have ht:=higher hv hP.2 (show _  ≤  z by unfold z bankC touchp; omega)
         have hr:=h.tagM i hi
         by_cases hj:e=0
         · refine ⟨0,fun _=>⟨Seats.steer ht (fun _=> Seats.blankD (h.act i 0) hM.2)
                             (fun hm=> (hm hj).elim),punct0 (stable_home h.good).1 hM.2,by simp,?_⟩⟩
           intro h1 h2; change 2*u<y at h2
           have hu:v.p.rho >0:=lt_of_lt_of_le hg0 h.costrho.1
           have hZ:= hA hj; have hu0:v.p.rho ≤ u:=v.p.U_rho _ (by linarith [h.costrho.2]); linarith
         refine ⟨solar v i,fun _=>⟨Seats.steer ht (fun hm=> (hj hm).elim)
                   (fun _=>higher (h.book hi) (by unfold postC; omega)
                                   (by unfold goalCost at *; unfold c0 goalCost at hM; omega)),?_ ,?_,?_⟩⟩
         · unfold solar
           split
           · exact punct_up hr.2 (hk.2.1.trans hM.1)
           exact punct0 (stable_home h.good).1 hM.2
         · intro hw; have hu:=(nowEQ v i).1 hw
           refine ⟨ite_eq_left hu,hu,?_⟩
           have hz:=hB hj; change u<y; linarith
         intro ht _; exact (nowEQ v i).2 ht
       exact ⟨0,fun hl=> (hi hl).elim⟩
   choose w hw using hx
   let b:Broom p s c v:=⟨a,w⟩
   refine ⟨b,⟨fun i hi=>(hw i (mem_range.1 hi)).2.2.1,
               fun i hi=>(hw i (mem_range.1 hi)).2.2.2,hl',hl,fun i=>?_⟩⟩
   let f:=film s i 0
   have hh:=higher (hm i) (by omega) (show z ≤  p.payC c by unfold payC; unfold z; omega)
   have hp:=h.act i 0
   by_cases hq:a=0
   · change f.rite _ p.shift _ ∧ _
     have hmN:p.jack.N f=v.m:=by change (rootsD _).f s.l.x f.info=_; unfold f; rw [numbers]; exact h.N
     have hmK:p.jack.b.key f.head=i:=by simp [jack,Branch.key,f,bridgeQ,leftQ,film,info,panelx]
     have hz:p.bankC c=z:=rfl
     have he:=p.jack.earns hp hM.2 w (hmN ▸ (punct_up h.coverM (hk.2.1.trans hM.1)))
                         (fun j hj=>by
                            rw [hmN] at hj
                            have hg:f.bench p.jack.b j=film s j 0:= by exact p.backBE s true i 0 _ j
                            rw [hg]; exact ⟨(hw j hj).2.1,(hw j hj).1⟩)
     dsimp only at he
     have heX:b.answer i=(Seek.relief w i v.m).2:=ite_eq_left hq
     rw [hmK,hmN] at he; rw [heX]
     exact ⟨Seats.steer hh (fun _=>he.2) (fun h1=>(h1 hq).elim),punct_up he.1
                                        (by unfold payC; unfold z; omega)⟩
   have heX:b.answer i=0:=ite_eq_right hq
   have hx0: 2 ≤ p.payC c:=by unfold z at hM; unfold payC; omega
   rw [heX]; exact ⟨Seats.steer hh (fun y=> (hq y).elim)
                         (fun _=> Seats.blankD hp hx0),punct0 (stable_home h.good).1 hx0⟩
end Holds
end Board
end
end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed.Board
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Poolx.Nice Lu Board
open Fret.Lyric Holds Broom
noncomputable section
variable (p:Board)

lemma pays_sides {T i H}(b)(he:H+p.prompt*i ≤ T):
   H+(p.guardE b).tail*i ≤ T ∧ H+(p.borderE b).tail*i ≤ T:=by
   unfold prompt hills at he; simp only [add_mul] at he
   cases b <;> omega
lemma tune_sides {c}(b): (p.guardE b).cost (goalCost c)  ≤  p.tuneC c ∧
                  (p.borderE b).cost (goalCost c)  ≤  p.tuneC c:=by
   cases b <;> unfold tuneC vibes <;> omega

namespace Broom
variable {p:Board}{s:Seats}{v:Poolx}{c}

namespace Fell
variable {b:Broom p s c v}(g:b.Fell)
include g
lemma there {i}(hi:i∈b.reach):i∈v.P ∧ v.mayor i ∧ U v<ht (v.meal i):=by
   unfold reach at hi; split at hi
   · next e=>
     obtain ⟨ha,hb⟩:=mem_filter.1 hi
     exact ⟨ha,(g.matches0 i ha hb).2⟩
   simp at hi
lemma capacity (hv:v.Nice): b.reach.card  ≤  v.p.n:=by
    by_cases hz:b.hot=0
    · exact hv.whole (fun _ he=> (g.there he).1) (g.crests hz) (fun _ he=> (g.there he).2)
    simp [reach,hz]
lemma locale {i}(he:b.answer i≠0):
     b.hot=0 ∧ b.who i∈b.reach ∧ b.answer i=Seek.bin (b.who i) (v.tag (b.who i)) ∧
                                          (Seek.part b.marked (b.who i)).card=i:=by
    unfold answer at he
    by_cases hg:b.hot=0
    · rw [ite_eq_left hg] at he
      obtain ⟨j,h1,h2,h3⟩:= (Seek.casebook b.marked i v.m).resolve_left he
      have hu:b.answer i=Seek.bin j (b.marked j):=(ite_eq_left hg).trans h3
      have hh:b.who i=j:=by unfold who; rw [hu]; simp [Seek.bin,Relay.mark]
      have ht :=mem_filter.1 h1
      have ha :b.marked j=v.tag j :=(g.matches0 j ht.1 ht.2).1
      unfold reach; rw [hh,ite_eq_left hg]
      exact ⟨hg,h1,ha ▸ hu,h2⟩
    rw [ite_eq_right hg] at he; contradiction

omit g in
lemma allot {i}:b.answer i≠0 ↔ i< b.reach.card:=by
   unfold answer reach; split
   · simp only [ne_eq,Seek.missed,not_le]
   simp
omit g in
lemma locates {j}(he:j∈b.reach): ∃ i,b.answer i≠0 ∧ b.who i=j:= by
   unfold reach at he; split at he
   · next hg=>
     obtain ⟨h1,h2⟩:=mem_filter.1 he
     let i:=(Seek.part b.marked j).card
     have hp:b.answer i=Seek.bin j (b.marked j):=(ite_eq_left hg).trans (Seek.order (mem_range.1 h1) h2 rfl)
     refine ⟨i,?_,?_⟩
     · rw [hp]; exact ne_of_gt (Seek.binpos j _)
     unfold who; rw [hp,Relay.marked]
   simp at he
lemma sole {i j} (he:b.answer i≠0)(hz:b.answer j≠0)(_:v.Nice)
     (hk:b.spot i=b.spot j):i=j:=by
    have hh:=g.locale he; have hg:=g.locale hz
    have hm:b.who i=b.who j:=(Poolx.Nice.unique (v := v)) (g.there hh.2.1).2.1 (g.there hg.2.1).2.1 hk
    exact hh.2.2.2.symm.trans (hm.symm ▸ hg.2.2.2)
lemma framed (hv:v.Nice)(hr: 4 ≤ p.R s) (i) (hi:i∈v.S)
     (he:∀ j,b.answer j≠0→ b.spot j≠i):
     b.product.ts i=line (Z v):=by
    unfold product; split
    · next hc=>
      refine hv.coverHome (B:=b.reach) ?_ _ hr hi ?_
      · intro i hi hv hp
        unfold reach; rw [ite_eq_left hc]
        exact mem_filter.2 ⟨hi,g.total i hi hv hp⟩
      intro hd
      obtain ⟨j,hg,hj⟩:=mem_image.1 hd
      obtain ⟨m,h1,h2⟩:=(locates (b := b)) hg
      apply he m h1; unfold spot; rw [h2,hj]
    rfl

end Fell
end Broom

namespace Holds
variable {p:Board}{s:Seats} {c T v} (h:p.Holds s c T v)
include h

lemma tune1 : 1 ≤  p.tuneC c:=by have:=h.pri; unfold tuneC; omega
lemma tune0 : 1 ≤  p.payC c ∧ p.payC c ≤  p.tuneC c ∧ p.tuneC c ≤  p.totalC c:=by
   have:=tune1 h; have:=h.pri
   unfold tuneC payC bankC totalC goalCost at *
   unfold tuneC payC bankC goalCost
   omega

lemma baseHear {H}(hr:H+p.prompt*s.d ≤ T)(i:ℕ)(b): (film s i 0).band (p.tuneC c) H p.lid (p.plaza b)
                                                       (sideq (line (Z v)) b):=by
    let u:=h.boardU (i:=0) (Or.inl rfl) b
    let z:= goalCost c
    have hh : 1 ≤ z:=h.currency.2.2
    apply transportD ⟨_,centerK⟩ (centeral s i 0)
    exact flex (sing u hh (p.pays_sides b hr).2) (cost_hi hh) (p.tune_sides b).2 le_rfl

lemma turmoil {b:Broom p s c v}(g:b.Fell){H}(hr:H+p.prompt*s.d  ≤ T)(i)(a):
    (film s i 0).band (p.totalC c) H p.lid (p.rateMood a) (b.valueq i a):=by
    let C:=p.tuneC c
    have hh:=h.tune0; have hc:=h.tune1; have he:=g.arrival i
    have ht:= higher he.1 hh.1 hh.2.1
    apply Seats.avis (higher ht hc hh.2.2)
    · intro hz; rw [Broom.valueq,ite_eq_left hz]
      exact flex (h.baseHear hr i a) hc hh.2.2 le_rfl
    intro hp
    rw [Broom.valueq,ite_eq_right hp]
    obtain ⟨hu,h1,h2,h3⟩:=g.locale hp
    obtain ⟨h4,h5,h6⟩:=g.there h1
    have hz := sing (h.foam (mem_range.1 h4) h5 a) h.currency.2.2 (p.pays_sides a hr).1
    unfold Broom.product
    rw [ite_eq_left hu]
    let f:=film s i 0; let k:Cub History ℕ:=⟨_,rearmK⟩
    have hk: berth k f (b.answer i) = film s (b.who i) 0:=by simp [berth,k,panelx,f,film,
                                                   rearm,stairs,who,Relay.mark,info]
    apply advises (h.act i 0) (punct_up he.2 hh.2.1) hc ht
    rw [hk]
    exact flex hz (cost_hi h.currency.2.2) (p.tune_sides a).1 le_rfl

end Holds

theorem mounted {s c T v} (h:Holds p s c T v) (hr:p.prompt*s.d ≤ T):
      ∃ b, Page p s c T v b:=by
   obtain ⟨b,hb⟩:= brooms h (by exact le_trans (Nat.mul_le_mul_right _ (by unfold prompt; omega)) hr)
   have hp:=tune0 h
   have he:=hp.2.1.trans hp.2.2
   exact ⟨b,hb,(tune1 h).trans hp.2.2,fun i=>
        ⟨punct_up (hb.arrival i).2 he,higher (hb.arrival i).1 hp.1 he⟩,
        fun i a _ hz=>turmoil h hb hz i a,fun i H hz=>
                flex (h.baseHear hz i true) (h.tune1) hp.2.2 le_rfl⟩

end
end ExactDerandomization.Reed.Board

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

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega

end
end ExactDerandomization.Est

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

end Scene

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
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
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

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Glass.Rod
noncomputable section

namespace Torch
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma tints (x:Word)(a:Part)(he:(pigmentA r x).proper a.2): (pigmentA r x).proper (ray r x a).2:=by
    rcases a with ⟨⟨⟨⟨m,b⟩,⟨k,j⟩,⟨L,n⟩,s⟩,i⟩, t⟩
    simp only [ray]
    by_cases h:m<4
    · simp only [ite_eq_left h]
      have ht := (pigmentA r x).stay b i he
      cases denote m
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
      exact ht.2.2.2
    rw [ite_eq_right h]
    split <;> exact he
lemma life (x:Word)(P:Cog)(p:Cone)(he:2  ≤  v.slope):Harp.Wick.Life (harp r v p) (wick r v x P) := by
   refine ⟨scenic _ _ _ _ he,rfl,rfl,fun q h u _ a z=>?_⟩
   exact tints r x ((dec q.2,ray0 (r.n x) q.1 u),a) z

lemma housed(x:Word){a:Candle} (h:a.1.1 ≤  16)(ha:a.2.1.1  ≤  roof r x)(hk:a.2.1.2 ≤ roof r x)
   (hu:a.2.2.1.1 ≤ r.w.ell*M r x)(hz:a.2.2.1.2  ≤ 2^(planets r x*v.e))(hh:a.2.2.2  ≤ WaresCap r x):
    enc a ≤ wax r v x:=by
   exact bead_mono (bead_mono h (show enc a.1.2 ≤ enc true from by cases b:a.1.2 <;> decide)) (bead_mono (bead_mono ha hk)
                                                  (bead_mono (bead_mono hu hz) hh))
lemma litwax (x:Word)(p:Cone)(f:Candle)(b i)(he:i ≤ r.n x):
    (harp r v p).lit x (waxy f) i b=ray r x ((f,i),b):=by
    simp only [harp,Harp.lit,Harp.port,ray0,lamp]; simp [he]
lemma litmode (x i b m f) :
    ray r x ((charm m b,i),f)= (false,pigment (pigmentA r x) m b i f):=by
    cases m<;>rfl

end Torch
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
lemma places {x a f} (hA:Trace u p x a f)(i:ℕ)(hi:a i≠0)(hk:u.smallQ p.dataN i):
    f i∈ u.D.P := by cases hA.caseM i hi hk with
                      | leaf h0 _=> exact h0.hy
                      | born h0 _ _ _ _=> exact h0.hy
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
lemma fluc (p:MintV){d:ℕ}(h:p.fine)(hp:1  ≤  d):16  ≤  p.roofX d:=by
    have he: 4 ≤ p.sealR*d:=by have:=h.1; nlinarith
    calc
      (16:ℝ)  ≤  2^(4:ℕ):=by norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) he
end MintV
open MintV
variable {q w h:ℕ}

namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Fabric
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)
namespace Good
variable {v:Fabric u}(e:u.Chart)(hu:v.Good)
include e hu
lemma encs {i:ℕ}(hx:i∈ v.world.S):i< u.n:= mem_range.1 (e.sc.ids _ hu.2.1 hx)
lemma n1 {i:ℕ}(hx:i∈ v.S1):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
end Good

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

lemma positioned {a x}(h:u.D.Suite a)(he:x∈u.D.P)(i j):
   stable (Reed.film (dockA u a x) i j) (Reed.campk (Mold.knob u.r u.v)):=by
   apply spread
   apply Mold.knows u.r u.v u.x u.prog a x (by classical exact of_decide_eq_true h.stage) he
       (show 2  ≤  u.v.slope from h.shape.price)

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
lemma ray_size{d i:ℕ}(he:1 ≤ d)(hp:i<p.rangeN d):lb i ≤ p.vol*d:=
   modest hp (Nat.mul_pos (by have :=h0.rooms;omega) he)
lemma bill0 {d i j:ℕ}(hd:1 ≤ d) (hp:i<p.rangeN d)(hj:j ≤ bootC r+1):
    lb (Seek.bin i j) ≤ hu p r*d:=by
     have h1:lb (enc (i,j)) ≤ 2*lb i+lb j+2:=measure_pair i j
     have h2:= h0.ray_size hd hp
     have h3:= lb_le_inc j
     unfold hu hi Seek.bin
     nlinarith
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
lemma wide0 (a i:ℕ):u.smallQ (v.c a i) 0:=by
   change lb 0  ≤  u.eye.e * u.D.D (v.c a i)
   rw [lb_zero]; have hx : 1 ≤ u.D.D (v.c a i):=by rw [D]; exact (pace ..).1
   have hf : 1 ≤ u.eye.e:=by have h:=h0.book.cost0; change _ ≤ u.eye.e at h; unfold Bank.hx hu hi at h; omega
   nlinarith

variable (hc:v.activeR)
lemma frontI (hc:v.activeR) (i)(he:i < Age.L v.m): (v.α p i).Front u := by
   apply h0.provision (by decide) (by decide) (h0.midUnits hc 1 i (Or.inl ⟨by decide,by decide,he⟩))
                                      (h0.midUnits hc 2 i (Or.inl ⟨by decide,by decide,he⟩))
   intro j hj; rw [D]; exact h0.book.saving.ray_size (gap_pos _ i) hj
end Rector
end Stone
end
end ExactDerandomization.Terrain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryCombinators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite query combinators and transparent Bernoulli operations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome

/-! Small combinators on Dome requests. All queries renormalized to
a local "info" origin. External typing covers any wind. -/

namespace Pier
noncomputable section

variable (p:Dome)
variable {u q x y c z t:ℕ}
lemma seal0 (he:p.Suite u)(hi:2  ≤  c):StampX q 0 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_zero]; change 1+1 ≤ c*p.D u
   nlinarith
lemma seal1 (he:p.Suite u)(hi:2 ≤ c) :StampX q 1 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_one]; change 1+1  ≤  c*p.D u
   nlinarith
end
end Pier

/- local switch after a small tag. cost raised simultaneously. -/

end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier
noncomputable section
open scoped Classical

namespace Flash

variable (p:Dome) {u c q x:ℕ}
lemma pureQ (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)
   (m:ℕ)(hp:StampX q m p u c) : (p.chord u x q).rite c (plumb m) m:= by
    exact pointed0 (hu.pit hx q) hc (seal0 p (q:=q) hu hc) hp
lemma wanted (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)(a n:ℕ){g w:Cog}
    (hg:(p.chord u x q).rite c g a)(hw:a≠0→(p.chord u x q).rite c w n) :
    (p.chord u x q).rite c (demand g w) (win a n):=by
    apply Seats.steer hg
    · intro h; unfold win; rw [ite_eq_left h]; exact Seats.blankD (hu.pit hx q) hc
    intro h; unfold win; rw [ite_eq_right h]; exact hw h

end Flash

end
end ExactDerandomization.Arena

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

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Wear

namespace Paper
lemma oneself (x:Lyric): same x x:=⟨rfl,rfl,fun _=>rfl⟩
lemma use (f g:Cog) (i:ℕ):same (.use i f) (.use i g):=⟨rfl,rfl,fun _=>rfl⟩
lemma everF {i:ℕ}{x y:Cub CoinQuery Coin}:same (.solo i x) (.solo i y):=⟨rfl,rfl,fun _=>rfl⟩
namespace same
lemma stronger {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop)(b:ℕ):same (.duet v x m b) (.duet v y n b):=by
   obtain ⟨_,_,_⟩:=h; obtain ⟨_,_,_⟩:=e
   simp_all [same,Lyric.weight,Lyric.cost,Lyric.tail]
lemma plies {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop):same (bi v x m) (bi v y n):=by
   unfold bi; rw [h.1,e.1]; exact h.stronger e v _
lemma stow {x y}(h:same x y)(i):same (reset x i) (reset y i):= h.stronger (oneself _) _ _
end same
end Paper
end Wear
end
end ExactDerandomization.Cambria

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_TransitionEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Programs evaluating transitions and the next level of the probability hierarchy.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Tiber
open Analysis Counter Relay Rill Fret Finset Mint Swirl Grain Net At Est Hie Stage
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Chime Scheme
open Dome Cone ConeX Glass Glass.Rod
open Reed Fret.Seats SiteX Terrain Bank Arena Song
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Sky

variable (p:MintV) (r:Rock q w h) (v: Tags)
namespace Estate
open Board Fret.Lyric Cambria.Wear.Paper Fret.Lyric Holds Lu
lemma pile (b:Bool)(p q:Branch)(he:p.e=q.e){f g:Lyric}(h:same f g):
    same (.heap b p f) (.heap b q g):=by
    obtain ⟨ha,hb,hc⟩:=h
    simp only [Cambria.Wear.Paper.same,Lyric.weight,Lyric.tail,Lyric.cost,he,ha,hb,hc,Branch.reserve,Branch.foldC] <;> simp

lemma sta {f:Board}{g:Board}
   (hi:f.inp=g.inp)(hl:f.lid=g.lid)(hc:f.cup=g.cup)(he:f.lips=g.lips):
    f.prompt = g.prompt ∧ ∀ c,f.totalC c =g.totalC c:=by
   have h1(b:Bool):same (f.rowB b) (g.rowB b):=by
     cases b
     · exact oneself _
     unfold rowB; rw [hi]; exact use _ _ _
   have h2(b:Bool):same (f.bites b) (g.bites b):=by
     refine (h1 b).plies (pile _ _ _ hc ?_) _
     rw [hi]; exact use _ _ _
   have hX {x y:Lyric}(h:same x y):same (Lu.absE x) (Lu.absE y):=
        h.plies ((oneself _).plies h _) _
   have h3:same f.sight g.sight:= (hX (h2 true)).plies (hX (h2 false)) _
   have h4(b):same (f.starsR b) (g.starsR b):=by
        refine (h1 true).plies (pile _ _ _ hc ((use _ _ _).plies ?_ Doop.prod)) _
        cases b; exact h3; exact h2 true
   have h5:same f.riseR g.riseR:=by
        apply same.plies (oneself _)
           (same.plies (show same (.use f.inp f.reserveC) (.use g.inp g.reserveC)
                                              from by rw [hi];exact use ..) (h4 false) Doop.greater)
   have h6:same f.shore g.shore:=
      (oneself _).plies ((oneself _).plies (h3.plies ((oneself _).plies h5 _) _) _) _
   have hz:same f.zenith g.zenith:=
      (oneself _).plies (h5.plies ((h4 true).plies ((oneself _).plies h5 _) _) _) _
   have h7(b):same (f.border b) (g.border b):=by cases b; exact oneself _; exact hz
   have hu:same f.harsh g.harsh := ((oneself _).plies h3 _).plies ((oneself _).plies h5 _) _
   have OK{x y u v:Lyric}(h:same x y)(e:same u v) : same (Lu.clippy x u) (Lu.clippy y v) :=
           h.plies (((oneself _).plies h _).plies e _) _
   have h8(b):same (f.surf b) (g.surf b):= (h7 b).plies (OK h6 ((h2 b).plies (h7 b) _)) _
   have hg:same f.topE g.topE:=by unfold Board.topE; refine ?_; cases f; cases g; dsimp only at hl; subst_vars; exact everF
   have hr(b):same (f.guardE b) (g.guardE b):=by unfold guardE; rw [hl]; exact (OK hg (h8 b)).stow _
   have hy(b):same (f.borderE b) (g.borderE b):=by unfold borderE;rw [hl];exact (h7 b).stow _
   have hm(b): f.hills b=g.hills b:=by unfold hills; rw [(hr b).2.1,(hy b).2.1]
   have hV(c b): f.vibes c b=g.vibes c b:=by unfold vibes; rw [(hr b).2.2,(hy b).2.2]
   refine ⟨?_,fun c=>?_⟩
   · unfold Board.prompt Board.burn Test.extra Test.draw
     rw [hm,hm,h5.1,h5.2.1,he,hu.1,hu.2.1]
   unfold Board.totalC tuneC payC Board.bankC Badge.tariff Badge.tariffStart Test.seatC
   change 4*(16*(16*(4*Oven.price (_ + Test.draw f.riseR 0 +100)+4*Oven.price (_ +Test.draw f.harsh f.lips+100)+_))+_+_+_)=_
   simp only [Board.heatp,Board.touchp,Test.arm,Test.draw,h5.1,h5.2.2,hu.1,hu.2.2,he,hV]
end Estate
lemma swamp (f g:Board)(c:ℕ) (hi:f.inp=g.inp)(hl:f.lid=g.lid)(hc:f.cup=g.cup)(he:f.lips=g.lips):
       c ≤ festival g c∧f.prompt ≤ festival g c∧f.totalC c ≤ festival g c:=by
   have ⟨h1,h2⟩:=Estate.sta hi hl hc he
   rw [h1,h2];unfold festival; omega

lemma funded :
   coverC p r  ≤ budget0 p r ∧ (stadium p r v).prompt ≤ budget0 p r ∧
                           (stadium p r v).totalC (coverC p r) ≤ budget0 p r:=
    swamp (stadium p r v) (baseC p r) (coverC p r) rfl rfl rfl rfl
end Sky

namespace SliceD
open Line Line.Fabric Sky
namespace Fire
variable (v:Fire u)

namespace Lamp0
variable {v:Fire u} (h0:v.Lamp0)
include h0

lemma againC : v.inc.Front u:= h0.he.frontI h0.ha v.i h0.hz
omit h0 in
lemma jump : u.D.D v.inc.dataN=v.d ∧ u.D.W v.inc.visN+v.d ≤ u.D.W v.a ∧ u.D.W v.inc.dataN+v.d ≤ u.D.W v.a:= by
    change u.D.D (v.v.c 1 v.i)=u.D.D (v.v.c 3 v.i)∧ u.D.W (v.v.c 2 v.i)+u.D.D (v.v.c 3 v.i) ≤ u.D.W (v.v.c 3 v.i)∧
                                  u.D.W (v.v.c 1 v.i)+u.D.D (v.v.c 3 v.i)≤_
    rw [Terrain.Stone.D,Terrain.Stone.D,Terrain.Stone.W,Terrain.Stone.W,Terrain.Stone.W]
    exact ⟨rfl,Age.sooner rfl (by omega) (by omega), Age.sooner rfl (by omega) (by omega)⟩
omit h0 in
lemma price :4 ≤ v.cost∧ Bullet.roomS ≤ v.cost∧powder 100≤ v.cost ∧ Cambria.Era.tariff u.r ≤ v.cost:=by
    have hr:= Cambria.Era.billed u.r
    unfold cost coverC;omega
omit h0 in
lemma height0 : v.d=v.μ:= by
    change u.D.D (v.v.c 3 _) =_
    rw [Terrain.Stone.D];rfl
lemma stored(i j) : Reed.Lu.Standard (v.pan i j) (campk v.frame.I) v.H:=by
    have ht:v.H ≤ u.D.H:= Studio.stayedC h0.aimD le_rfl h0.heat
    exact ⟨Studio.positioned h0.aimD h0.hx i j,spanFilm (Studio.vital (u:=u) v.H ht) i j⟩
omit h0 in
lemma urn (i j) (b:Bool)(k):
     (seek 1 k ⟨_,whoK b⟩).f (v.pan i j).l.x (v.pan i j).info=
                           hole v.inc.dataN (hole k (if b then i else j)):=by
   change Sky.pre 1 k _ _ _=_
   unfold Sky.pre whichSide pan Seats.l film
   cases b <;> simp only [Reed.V, Seats.info, dec_round]
   · rw [show pointer v.pond.info 1=v.inc.dataN from Stone.pointing ..]
   rw [show pointer v.pond.info 1=v.inc.dataN from Stone.pointing ..]

omit h0 in
lemma quoted(i j)(p:Mode)(b:Bool):
    (rocket u.r p b).f u.x (v.pan i j).info =
             hole v.inc.visN (enc ((if pivot p then i else j),Helix.Torch.waxy (Helix.Torch.charm p b))):=by
   let z:=v.pan i j
   change hole (pointer (Reed.V u.x z.info).1 2) (enc (whichSide (pivot p) u.x z.info , _))=_
   have hp:Reed.V u.x z.info=(v.pond.info,i,j):=dec_round ..
   rw [show whichSide _ u.x z.info= (if pivot p then i else j) from ?_,hp]
   · rw [show pointer v.pond.info 2=v.inc.visN from Stone.pointing ..]
   unfold whichSide;rw [hp]

omit h0 in
lemma moderate (p:Mode)(b:Bool):u.wick0.Ok (Helix.Torch.waxy (Helix.Torch.charm p b)):=by
    have hi:=NeZero.pos u.n
    apply And.intro _ ⟨hi,Nat.zero_le _⟩
    exact Helix.Torch.housed u.r u.v u.x (by change Helix.Torch.innate p ≤ 16; cases p<;>decide) (Nat.zero_le _) (Nat.zero_le _)
               (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
end Lamp0
end Fire
end SliceD
end
end ExactDerandomization.Tiber

end

section

namespace ExactDerandomization.Tiber.SliceD.Fire
open Analysis Counter Relay Rill Fret Finset Mint Swirl Grain Net At Est Hie Stage
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Chime Scheme
open Dome Cone ConeX Glass Glass.Rod
open Reed Fret.Seats SiteX Terrain Bank Arena Song
open Tiber.Sky Line Line.Fabric
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {v: Fire u}

namespace Bindq
variable {f:v.v.Yolk v.p v.i v.x} (hf:Bindq f)
include hf
lemma fits (i:ℕ)(hi:i<f.raw.m):u.smallQ v.inc.dataN i:= hf.lamp.againC.awake (hf.lamp.againC.size0 _ (by rwa [← hf.money.ns]))
lemma trunk(i a b:ℕ):Punct (v.pan a b).head v.cost (f.raw.tag i):=by
    have he := hf.tagB i; have ht:= lb_le_inc (f.raw.tag i)
    have hp:4+Cambria.Era.budget u.r ≤ v.cost:=by
                 have hz:=(Lamp0.price (v := v)).2.2.2; unfold Cambria.Era.tariff at hz; omega
    have hd:1≤ v.d:= hf.lamp.aimD.well.1; change _ +_ ≤ _ *v.d;nlinarith

lemma stepC (b:Bool) (i j:ℕ)(hi:(if b then i else j)< f.raw.m):
    (v.pan i j).rite v.cost (tag 1 0 b) (f.raw.tag (if b then i else j)):=by
      let n:= if b then i else j
      have ht:= hf.lamp
      have hq:=ht.againC
      have hs:u.smallQ v.inc.dataN n:=hf.fits _ hi
      have hm:=hf.money.found.next n hs
      apply Bullet.copy u.D ht.aimD ((by omega:2 ≤ 4).trans (Lamp0.price (v := v)).1) ht.hx (Lamp0.jump (v := v)).2.2 _ (hf.trunk n i j) hm
      exact (Lamp0.urn (v := v)) i j b 0

lemma glows (m:Mode) (b:Bool) (i j:ℕ) (hi:(if pivot m then i else j) < f.raw.m)
    (hv:f.raw.valid (if pivot m then i else j)){c:Pane}(hz:u.D.r.proper c):
   let x:=v.pan i j; let q:= x.seat (glove c v.x)
   let e:= f.raw.place (if pivot m then i else j)
   q.comp 0 v.cost ((globe u.r).visit m b) (0,q.src) (0,glove (pigment u.D.r m b e c) v.x):=by
    dsimp only
    let n:=if pivot m then i else j; let c' := Helix.Torch.charm m b
    let p:= Helix.Torch.waxy c'
    let e:= f.raw.place n
    let D:=u.D
    have hT:= hf.money.found
    have hs:= hf.lamp; have ht:= (Lamp0.moderate (u := u)) m b
    have hk:= hT.road n (hf.fits n hi)
    rw [ite_eq_right hv] at hk
    have hc := hs.veil _ _ ht v.x _ hk _ hz
    let f':= pigment D.r m b e c
    have ho:e ≤ u.n:=Nat.le_of_lt_succ (mem_range.1 (hT.places n hv (hf.fits _ hi)))
    have hg:u.torch.lit u.x p e c=(false,f'):=by
       rw [Helix.Torch.litwax u.r u.v u.x (coneX u.r u.s.pave) c' c e ho,Helix.Torch.litmode]
       rfl
    have hb:u.wick0.state u.torch p v.x (some (f.raw.tag n,e)) c=(0,glove f' v.x):=by
         unfold Harp.Wick.state; change (enc (u.torch.lit u.x p e c).1,glove (u.torch.lit u.x p e c).2 v.x)=_; rw [hg];rfl
    have hp:D.talk (Harp.quoteQ v.inc.visN n p) (glove c v.x) (0,glove f' v.x):= hb ▸ hc
    have he:D.r.proper f':=by
        have he: u.D.r.proper (u.torch.lit u.x p e c).2 := (Helix.Torch.life u.r u.v u.x u.prog
                                    (coneX u.r u.s.pave) hs.aimD.shape.price).sober p ht _
                                    (mem_range.2 (Nat.lt_succ_of_le ho)) _ hz
        rwa [hg] at he
    have hP:= hs.aimD; have hh: 2 ≤ v.cost:= (le_trans (by decide) (Lamp0.price (v := v)).1)
    exact Bullet.past D hP hh hs.hx (Lamp0.jump (v := v)).2.1 (Lamp0.quoted (v := v) i j m b) 0 0 v.x hs.hx
                     (Arena.Pier.seal0 _ hP hh (q:=(v.pan i j).info)) hz he hp

set_option maxHeartbeats 800000 in
lemma equalityP (i j:ℕ)(hi:i < f.raw.m)(hj:j<f.raw.m):
    (v.pan i j).rite v.cost (queryEq u.r) (Reed.Board.gcat f.raw i j):=by
   let s:=v.pan i j
   let R:= hf.lamp.aimD; have hc : 2 ≤ v.cost:= (le_trans (by decide) (Lamp0.price (v := v)).1)
   let a:=f.raw.tag i; let b:=f.raw.tag j
   let x:= f.raw.place i; let y:=f.raw.place j
   let t :ℕ:= if x=y then 1 else 0
   have hp: Reed.Board.gcat f.raw i j = Flash.win a (Flash.win b t):= by
       dsimp only [Reed.Board.gcat,Flash.win,t,a,b,x,y]; unfold Poolx.pals Poolx.joins Poolx.valid; grind
   rw [hp]
   apply Flash.wanted u.D R hf.lamp.hx hc a (Flash.win b t) (hf.stepC true i j hi)
   intro h
   apply Flash.wanted u.D R hf.lamp.hx hc b t (hf.stepC false i j hj); intro h'
   rintro n ⟨p,hp,rfl⟩
   let r:=globe u.r
   let q:=postcard s.info 0
   let m:Eye.Mantle:=⟨u.D.l,q,⟨u.D.W v.a,0⟩,v.cost,v.d,v.x⟩
   have hs:Eye.Twirl r m x y:=by
        constructor
        intro e he k b
        let i':= if pivot k then i else j
        have hl:i'<f.raw.m:=by unfold i'; split <;> assumption
        have hv:f.raw.valid i':=by unfold i';split
                                   · exact h
                                   exact h'
        have ht:= hf.glows k b i j hl hv he
        cases hq : pivot k <;> simp only [hq,ite_false, if_false,ite_true, if_true,Bool.false_eq_true] at *
        · exact ht
        exact ht
   have hx(v:ℕ)(hv:v<f.raw.m)(hm:f.raw.valid v) :
          f.raw.place v  ≤ u.n:= Nat.le_of_lt_succ (mem_range.1 (hf.money.found.places v hm (hf.fits _ hv)))
   let l:=glove p v.x
   apply hs.done0 hp (hx i hi h) (hx j hj h')
   · intro hh
     change (s.seat l).comp 0 _ _ _ (t,l); rw [show t=1 from ite_eq_left hh]
     exact Flash.pureQ u.D R hf.lamp.hx hc 1 (Pier.seal1 _ R hc (q:=s.info)) l ⟨p,hp,rfl⟩
   intro hh; change (s.seat l).comp 0 _ _ _ (t,l); rw [show t=0 from ite_eq_right hh]
   exact blankD (R.pit hf.lamp.hx _) hc _ ⟨p,hp,rfl⟩

end Bindq
end
end ExactDerandomization.Tiber.SliceD.Fire

end

section

namespace ExactDerandomization.Tiber.SliceD.Fire
open Analysis Counter Relay Rill Fret Finset Mint Swirl Grain Net At Est Hie Stage
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Chime Scheme
open Dome Cone ConeX Glass Glass.Rod
open Reed Fret.Seats SiteX Terrain Bank Arena Song
open Tiber.Sky Line Line.Fabric Fret.Lyric
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {v: Fire u}

lemma bolt {s:Seats}{I:Knob}(H i T:ℕ)(h: Lu.Standard s (campk I) H):
   let w:= (massB i s.d)⁻¹
   Chor (campk I) 1 H s (.solo T (spilt I i)) w:=by
   intro w
   let k:=campk I
   let v:=scaleC k i s.l.x s.info
   have ht:w=(Coin.inv v).v:=by unfold w v; rw [Coin.inv0]; rw [show (scaleC k i s.l.x s.info).v=massB i s.d from scalen (stable_home h.st) _]
   rw [ht]; apply Chor.played h.st h.he (fun _ _=>rfl)
   rw [Coin.inv0,show v.v=massB i s.d from scalen (stable_home h.st) _,abs_inv,abs_of_pos (mass0 ..)]
   exact le_trans (inv_le_one_of_one_le₀ (mass1 ..)) (mass1 ..)

namespace Bindq
variable {f:v.v.Yolk v.p v.i v.x}(hf:Bindq f)
include hf
omit hf in
lemma qpres(i): (seek 1 5 ⟨_,Kn.fix 0⟩).f u.x (v.pan i 0).info=hole v.inc.dataN (hole 5 0):= by
   let a:=V u.x (v.pan i 0).info
   have hz:a=(v.pond.info,i,0):=dec_round ..
   change hole (pointer a.1 _) _=_
   rw [hz]; exact congrArg (fun a=>hole a (hole 5 0)) (Stone.pointing _ _ _ _)
lemma qcall(i): (v.pan i 0).band v.cost v.H v.p.inputH v.frame.baseC f.raw.b:=by
    have hp:= hf.lamp
    have hz:= hp.aimD
    obtain ⟨hd,he,hx⟩:= (Lamp0.jump (v := v))
    have hv:=hf.money.baseX
    rw [show v.v.c 1 v.i=v.inc.dataN from rfl,hd] at hv
    apply Bullet.clef u.D hz (Lamp0.price (v := v)).2.1 hp.hx hx ((Bindq.qpres (v := v)) i) (Studio.soonerC hz hx hp.heat le_rfl) hv
lemma qstamp {b:Bool}(i j:ℕ)(hj:j<f.raw.m):
     (v.pan i j).band v.cost v.H v.p.inputH (v.frame.pot b) (Reed.sideq (f.raw.chip j) b):=by
    have hp:=hf.lamp
    have hz:=hp.aimD
    obtain ⟨hd,he,hx⟩:=(Lamp0.jump (v := v))
    have hv:=(hf.money.hue b).ready j (hf.fits j hj)
    rw [hd] at hv
    let k:= if b then 1 else 2
    exact Bullet.clef u.D hz (Lamp0.price (v := v)).2.1 hp.hx hx ((Lamp0.urn (v := v)) i j false k) (Studio.soonerC hz hx hp.heat le_rfl) hv

lemma leadX : f.raw.p.K=u.w0.p.K∧ f.raw.p.rho = (massB (fexpo 2) v.d)⁻¹∧
                                      f.raw.p.n=v.v.Snum v.i:=by
    rw [hf.money.params,(Lamp0.height0 (v := v))];exact ⟨rfl,rfl,rfl⟩
set_option maxRecDepth 6000 in
lemma leafC (i j:ℕ) : (v.pan i j).band v.cost v.H v.p.inputH v.frame.reserveC f.raw.p.rho:= by
   have hp:= hf.lamp.stored i j
   let k:=fexpo 2
   let K:= campk (knob u.r u.v)
   let q:Lyric:=.solo v.p.inputH (spilt (knob u.r u.v) k)
   let s:=v.pan i j
   have he1:= stable_home hp.st
   let w:= f.raw.p.rho
   have he:w=(massB k v.d)⁻¹:=hf.leadX.2.1
   apply Seats.flex (c:=powder 100) ?_ (show 1 ≤ powder 100 from by unfold powder;omega)
                           (Lamp0.price (v := v)).2.2.1 le_rfl
   have h :Chor (campk v.frame.I) 1 v.H s q w:=by
        rw [he]; exact bolt (s:=s) v.H (fexpo 2) _ hp
   exact Lyric.sing h (by omega) (by unfold q; simp [tail])

lemma sizes0 :let c:=v.frame; let _:=stable_home hf.amp.1
    c.n.f u.x v.pond.info=f.raw.m ∧ (c.kth false).f u.x v.pond.info=f.raw.p.n :=by
   intro c h
   have hp:v.frame.I.bank.f u.x v.pond.info=2^v.d:=h.2.2
   have hh1: ∀ i,(v.frame.I.bank.f u.x v.pond.info)^i=2^(i*v.d):=fun i=> by rw [hp,← pow_mul,Nat.mul_comm]
   have he: c.n.f u.x v.pond.info=2^(v.p.vol*v.d):=hh1 v.p.vol
   have hh:(c.kth false).f u.x v.pond.info= 2^(Rain.CarryE u.w0*v.d):=hh1 (Rain.CarryE u.w0)
   rw [he,hh,hf.money.ns,hf.leadX.2.2,(Lamp0.height0 (v := v))]
   exact ⟨rfl,(Bank.Green.capacityE u.w0 v.v.m v.i).symm⟩
theorem offeredR : v.frame.Holds v.pond v.cost v.H f.raw:=by
   have hp:= hf.lamp
   have hs:= hp.aimD
   have ha:= hp.he.book.saving
   have he1:1 ≤ v.d:= hp.aimD.well.1
   refine ⟨(Lamp0.price (v := v)).1,hf.money.nice,hf.amp.1,hf.amp.2,hf.sizes0.1,hf.leadX.1.symm,
                       hf.sizes0.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · rw [hf.money.ns]
     have hL:v.inc.m = 2^(v.p.vol*v.d):=by rw [(Lamp0.height0 (v := v))];rfl
     change v.inc.m<2^((v.p.vol+1)*v.d)
     rw [hL]
     exact Nat.pow_lt_pow_right (by omega) (by nlinarith)
   · rw [hf.money.ns]; unfold Punct
     rw [show v.inc.m=2^(v.p.vol*v.d) from by rw [(Lamp0.height0 (v := v))]; rfl,lb_shift]
     have hc:v.p.vol+2 ≤ v.cost:=by unfold cost coverC;omega
     change _ ≤ v.cost*v.d; nlinarith [Nat.mul_le_mul_right v.d hc]
   · exact le_trans (show (4:ℝ) ≤ 16 by norm_num) (v.p.fluc ha.tested he1)
   · rw [hf.leadX.2.1]; exact ⟨le_rfl, inv_le_one_of_one_le₀ (mass1 ..)⟩
   · exact fun i _=> hf.qcall _
   · exact fun i _=> hf.leafC _ _
   · intro i hi; exact ⟨hf.stepC true i 0 hi,hf.trunk i i 0⟩
   · exact fun i hi j hj=>hf.equalityP _ _ hi hj
   exact fun i _ j he _ b=> hf.qstamp i j he
end Bindq
end
end ExactDerandomization.Tiber.SliceD.Fire

end

section

namespace ExactDerandomization.Tiber.SliceD.Fire
open Analysis Counter Relay Rill Fret Finset Mint Swirl Grain Net At Est Hie Stage
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Chime Scheme
open Dome Cone ConeX Glass Glass.Rod
open Reed Fret.Seats SiteX Terrain Bank Arena Song Stem Buf
open Tiber.Sky Line Line.Fabric Fret.Lyric Reed.Board
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {v: Fire u}

namespace Bakin
variable (f:v.v.Yolk v.p v.i v.x)
variable (b: Basket f)
namespace Receives
variable {f:v.v.Yolk v.p v.i v.x}{b:Basket f}(he:Receives f b)
include he
omit he in
lemma beforeK {i:ℕ}(hi:i ≤ v.i): HistoryC.actual v.v (trackQ f b) i=HistoryC.actual v.v f.hist i:=by
    unfold HistoryC.actual; induction i with
    | zero=>rfl
    | succ i ih=>
      rw [Run.actual_push,Run.actual_push,ih (by omega),trackQ]
      dsimp only;rw [ite_eq_right (by omega)]
lemma earn0 :HistoryC.actual v.v (trackQ f b) (v.i+1)=b.product :=by
   have ht:= he.knows.money; have hd:= (Lamp0.height0 (v := v)); let v0:=v.v.marathon v.x
   change v0.actual _ _ _=_
   rw [Run.actual_push]
   rw [show v0.actual _ (trackQ f b).kap v.i= _ from (beforeK) le_rfl]
   have hp:v0.pm v.i=f.raw.p:=ht.params.symm
   have hw:HistoryC.R v.p v.v v.i=v.frame.R v.pond:=by
       change _=massB _ v.d; rw [hd]; rfl
   unfold Broom.product trackQ; dsimp only
   unfold Run.taken
   have hh:v0.shifted v.i (HistoryC.actual v.v f.hist v.i)=f.raw.raw:=ht.posed.symm
   rw [hp, hw, hh]
   by_cases hh':b.hot=0 <;> simp only [hh'] <;> first | rfl| simp ; grind

lemma lawful0: HistoryC.Compared v.v (trackQ f b):=by
    have ht:= he.knows.money
    constructor
    · intro i hi h
      rw [(beforeK) (show i ≤ v.i by omega)]
      by_cases he0:v.i=i
      · subst i
        rw [←ht.params,← ht.posed]
        have hb:b.hot ≠ 0:=by unfold trackQ at h; simpa using h
        exact he.cap.fell.lands hb
      exact ht.compared.cooling _ (by omega) (by unfold trackQ at h;simpa [he0] using h)
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hh|hh
    · rw [hh]; exact ht.cap
    exact ht.compared.shield _ hh

omit he in
lemma salary : v.h0+v.frame.prompt*v.d  ≤  v.H∧ v.frame.totalC v.cost ≤ budget0 v.p u.r:=
   let H:=funded v.p u.r u.v
   ⟨Nat.add_le_add_left (Nat.mul_le_mul_right v.d H.2.1) _,H.2.2⟩

lemma amount :2 ≤ coinC v ∧ coinC v ≤ u.v.slope:=
   ⟨le_trans (b:=v.cost) ((by omega:2 ≤ 4).trans (Lamp0.price (v := v)).1)
                                (funded _ _ u.v).1,he.knows.lamp.heat⟩

lemma boot (i:ℕ)(hi:u.smallQ v.a i):
   u.D.swears (post v.a 0 i 0) v.x (b.answer i):=by
   have hv:= he.cap
   have hp: rite (v.pan i 0) (coinC v) (bodyP v.p u.r u.v 0) (b.answer i):=
                             higher (hv.transact i).2 hv.iex (salary).2
   exact Studio.echoTicket he.knows.lamp.aimD (by omega:(0:ℕ) ≤ 5) (by omega) hi
          he.amount.1 he.amount.2 hp he.fixed

lemma corded (i:ℕ)(hi:u.smallQ v.a i)(a:Bool):
   u.D.Voice v.a v.x (hole (if a then 1 else 2) i) (u.D.high v.a) (v.p.sealR*u.D.D v.a) (b.valueq i a):=by
   have hv:= he.cap
   let k:= if a then 1 else 2
   have hp:(v.pan i 0).band (coinC v) v.h0 v.p.sealR (bodyP v.p u.r u.v k) (b.valueq i a):=by
       cases a <;> exact Seats.flex (hv.wave _ _ _ (salary).1) hv.iex (salary).2 le_rfl
   have hk:k ≤ 5:=by unfold k;split<;>omega
   exact Studio.scoreTicket he.knows.lamp.aimD hk (by omega) hi he.amount.1 he.amount.2 le_rfl hp he.fixed

omit he in
lemma bare0: b.product.base=Poolx.Nice.Z f.raw := by unfold Broom.product; split <;> rfl
private lemma baseP_band:
    (v.pan 0 0).band (coinC v) v.h0 v.p.sealR
      (bodyP v.p u.r u.v 5) (Poolx.Nice.Z f.raw):=by
    have hp : bodyP v.p u.r u.v 5 = v.frame.primary := by
      simp only [bodyP, show (5:ℕ) ≠ 0 by decide, show ¬((5:ℕ)=1 ∨ 5=2) by decide,
        ite_false, if_false]
    rw [hp]
    exact Seats.flex (he.cap.baseP 0 v.h0 (salary).1) he.cap.iex (salary).2 le_rfl

lemma baseP :
    u.D.Voice v.a v.x (hole 5 0) (u.D.high v.a) (v.p.sealR*u.D.D v.a) b.product.base:=by
    rw [(bare0)]
    exact Studio.scoreTicket (u := u) (a := v.a) (x := v.x) (i := 0) (j := v.p.sealR)
      (c := coinC v) (o := 5) (m := 5) (H := v.h0) (f := bodyP v.p u.r u.v)
      he.knows.lamp.aimD (by omega) (by omega)
      (he.knows.lamp.he.wide0 3 v.i) he.amount.1 he.amount.2 le_rfl he.baseP_band he.fixed
lemma taxed(i:ℕ): lb (b.answer i) ≤ Bank.hu v.p u.r*v.μ:=by
     by_cases ht:b.answer i=0
     · rw [ht,lb_zero]
       have hh:0 < Bank.hu v.p u.r:=by unfold Bank.hu Bank.hi; omega
       have he:0<v.μ:=Age.gap_pos ..
       nlinarith
     have hh:=he.cap.fell
     obtain ⟨hc,hA,hB,hW⟩:= hh.locale ht
     conv_lhs=> rw [hB]
     apply he.knows.lamp.he.book.saving.bill0 (Age.gap_pos ..) _ (he.knows.tagB ..)
     have hp:= mem_range.1 (hh.there hA).1
     exact lt_of_lt_of_le hp (le_of_eq he.knows.money.ns)
lemma costed(i:ℕ):u.smallQ v.bud.visN (b.answer i):=by
     have hp:=he.knows.lamp
     apply hp.primal.back0
     change lb (b.answer i) ≤ u.eye.e*v.d
     rw [(Lamp0.height0 (v := v))]; exact le_trans (he.taxed i) (Nat.mul_le_mul_right _ (le_trans
                    (show Bank.hu v.p u.r  ≤ Bank.hx v.p u.r by unfold Bank.hx;omega) hp.he.book.cost0))
lemma harvest0 (i:ℕ)(hi:b.answer i≠0):
     i< v.bud.m∧ f.raw.valid (b.who i)∧b.spot i∈v.v.S1:=by
    have hv:=he.cap.fell
    obtain ⟨ht,hb,hc,hk⟩:=hv.locale hi
    obtain ⟨hr,hh,hs⟩:=hv.there hb; have hl:=he.knows.money
    have hm: f.raw.S=v.v.S1:=by unfold Poolx.S; rw [hl.params];rfl
    have hz:=hl.nice
    refine ⟨lt_of_lt_of_le (Broom.Fell.allot.1 hi) ((hv.capacity hz).trans ?_),hh.1,
                                               hm ▸ hz.atS _ hr hh.1⟩
    exact (le_of_eq he.knows.leadX.2.2)
lemma vault : (readP f b).Trust:=by
    let p:= readP f b
    have hp:= he.knows; have hf:=he.cap.fell
    refine ⟨?_,fun i hi=> (he.harvest0 i hi).1,fun i hi=>(he.harvest0 i hi).2.2,?_ ,?_⟩
    · change 0 ≤ b.product.base
      rw [← he.earn0]; exact (v.v.marathon v.x).actual_closed .. |>.1
    · intro i j hi hj hk; exact hf.sole hi hj hp.money.nice hk
    intro i hi hh
    have hA:4 ≤ v.frame.R v.pond:=hp.offeredR.clampR
    change b.product.ts i=line b.product.base
    rw [(bare0)]; apply hf.framed hp.money.nice hA i _ hh
    unfold Poolx.S
    rw [hp.money.params]; exact hi

lemma pegged(i:ℕ)(hi:u.smallQ v.bud.dataN i):
    u.eye.Flora u.torch.p v.bud.visN i v.x (if b.answer i=0 then none else some (b.answer i,b.spot i)):=by
    have hp:=he.knows.lamp; have hz:=he.boot i hi
    have hW:u.D.swears (post v.bud.dataN v.bud.tagop i 0) v.x (b.answer i):=hz
    let p:=v.bud
    by_cases hh:b.answer i=0
    · rw [ite_eq_left hh]; apply Flora.abs
      have hx:=hp.primal.point0 hp.he.chart i (hp.primal.back0 hi)
      refine ⟨hx,hp.hx,?_⟩
      rw [show u.eye.ear u.torch.p _ _ =_ from hp.primal.ear0 i]
      exact (u.D.identity hW).trans hh
    rw [ite_eq_right hh]
    let z:=b.who i; have hv:=he.cap.fell
    obtain ⟨hX,hL,hT,hO⟩:= he.cap.fell.locale hh
    have hr:z<f.raw.m:=mem_range.1 (hv.there hL).1
    have hk:= he.knows.money.found.caseM z (he.harvest0 i hh).2.1 (he.knows.fits z hr)
    have hc:p.visN=v.v.c 4 v.i:=rfl
    apply hp.he.chart.Rope hp.primal i v.x (b.answer i) z v.inc.visN (b.spot i) _ hi (he.costed i) hh
            hp.hx _ _ _ _ (Fabric.Good.n1 hp.he.chart hp.he.good (he.harvest0 i hh).2.2) hW hk
    · unfold Mold.offer; dsimp only
      rw [Stone.roleR, ite_eq_right (by decide:(4:ℕ)≠ 2),ite_eq_left rfl]
      exact congrArg (fun a=>rope a z) (Stone.pointing ..)
    · exact Stone.zeroR ..
    · rw [← hp.primal.grain]
      exact le_trans (Lamp0.jump (v := v)).2.1 ((Nat.le_add_right ..).trans hp.primal.price)
    rw [←hp.primal.grain,←hp.againC.grain,(Lamp0.jump (v := v)).1]; change v.d ≤ 2*v.d;omega

omit he in
lemma plates (i:ℕ)(a):b.valueq i a= Reed.sideq ((readP f b).qpoint i) a:=by
   unfold Broom.valueq Stem.Depot.qpoint; split
   · next h=> rw [ite_eq_right (show ¬(readP f b).live _ from by change ¬b.answer i≠0; rw [h]; simp)]
              rw [←(bare0)]; rfl
   next h=> rw [ite_eq_left (show (readP f b).live i from h)]; rfl

lemma tucked : v.v.HFine v.p v.i v.x (cookP f b):=by
   have hp:= he.knows
   refine ⟨he.lawful0,he.earn0.symm,rfl,rfl,he.vault,?_,?_,he.baseP,?_⟩
   · refine ⟨fun i hi=>he.boot i hi,fun i _=>he.costed i,?_,fun i hi=>he.pegged i hi⟩
     intro i hi
     by_contra hn; exact Nat.not_lt_of_ge hi (he.harvest0 i hn).1
   · intro a; refine ⟨?_⟩; intro i hi
     have hn:=he.corded i hi a; rw [plates] at hn;exact hn
   intro h i hk
   exact (he.harvest0 i hk).2.1 (hp.money.night h _)
end Receives

theorem beam0 {f:v.v.Yolk v.p v.i v.x} (h:Bindq f)(he:Studio.Parcel u v.a (progP v.p u.r u.v)):
    ∃ b, v.v.HFine v.p v.i v.x b ∧ ∀ j, lb (b.depot.tag j)  ≤  Bank.hu v.p u.r*v.μ:=by
    have ht:= funded v.p u.r u.v
    have hp:v.frame.prompt*v.d  ≤ v.H:=by
         unfold H; exact le_trans (Nat.mul_le_mul_right _ ht.2.1) (Nat.le_add_left ..)
    obtain ⟨b,hv⟩:= Reed.Board.mounted v.frame h.offeredR hp
    have hq: Receives f b:=⟨h,hv,he⟩
    exact ⟨cookP f b,hq.tucked,fun i=>hq.taxed i⟩
end Bakin
end
end ExactDerandomization.Tiber.SliceD.Fire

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

lemma starb_oai (v:Fabric u)(i:ℕ)(hp:v.Good)(hi:v.activeR)(hj:i<Age.L v.m)
      (hc:Promised u p (v.c 3 i)):Mark p v i:=by
    intro x hx
    let s:Tiber.SliceD.Fire u:=⟨p,v,i,x⟩
    have ht:=hQ.owns v hp
    have h2(k:ℕ)(he:k=1∨k=2∨k=3):= ht.midUnits hi k i (Or.inl ⟨by omega,by omega,hj⟩)
    have hs:=h2 3 (by omega)
    have h1(k:ℕ)(hh:k=1∨k=2):FullV u p (v.c k i):=by
       apply hc.sooner (h2 k (by omega)).stage ?_ hs
       rw [Stone.W,Stone.D,Stone.W]
       apply Age.sooner ?_ (by omega) (by omega)
       rcases hh with hh|hh <;> rw [hh] <;> rfl
    obtain ⟨f,hf,he⟩:=(h1 1 (by omega)).old.θ v hp hi i hj rfl x hx
    apply Tiber.SliceD.Fire.Bakin.beam0 (v:=s) (f:=f)
    · exact ⟨⟨ht,hj,hi,hx,(h1 2 (by omega)).wick,hQ.plan.funds.h3⟩,hf,he⟩
    exact hQ.pearlR v 3 i hs.stage (by omega) (by intro i;omega)

end TrustQ

end
end ExactDerandomization.Umbra

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Umbra.TrustQ.starb_oai := @OAI.ExactDerandomization.Umbra.TrustQ.starb_oai
