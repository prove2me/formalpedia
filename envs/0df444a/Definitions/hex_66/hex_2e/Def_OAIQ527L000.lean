-- Prove2me | Definitions.hex_66.hex_2e.Def_OAIQ527L000
-- name    : OAIQ527L000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T16:50:48.269153+00:00
-- url     : https://prove2.me/theorems/662e6c31-d385-556b-80bf-de18bf9f535c
-- title:
--   Definitions bundle OAIQ527L000 of the split of OpenAI, Exact derandomization of logarithmic space: L = RL = BPL (result family 103)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.ExactDerandomization.exact_logarithmic_space_derandomization`, carved from OpenAI's openai/math development (OpenAI, *Exact derandomization of logarithmic space: L = RL = BPL (result family 103)*, OpenAI Math Release, September 23, 2026, result family 103, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3569 declarations of OpenAI's Lean: 2537 definitions, 284 inductive types or structures, 33 instances, 714 theorems and 1 other declaration. The definitions and types are `OAI.ExactDerandomization.Analysis.Affine.Cmd`, `OAI.ExactDerandomization.Analysis.Affine.Fperm`, `OAI.ExactDerandomization.Analysis.Affine.Frame`, `OAI.ExactDerandomization.Analysis.Affine.Gen`, `OAI.ExactDerandomization.Analysis.Affine.V`, `OAI.ExactDerandomization.Analysis.Affine.act`, `OAI.ExactDerandomization.Analysis.Affine.chart`, `OAI.ExactDerandomization.Analysis.Affine.crossTerm`, `OAI.ExactDerandomization.Analysis.Affine.fSlice`, `OAI.ExactDerandomization.Analysis.Affine.fSliceE`, `OAI.ExactDerandomization.Analysis.Affine.face`, `OAI.ExactDerandomization.Analysis.Affine.gap0`, `OAI.ExactDerandomization.Analysis.Affine.gens`, `OAI.ExactDerandomization.Analysis.Affine.lead`, `OAI.ExactDerandomization.Analysis.Affine.leadPerm`, `OAI.ExactDerandomization.Analysis.Affine.ov`, `OAI.ExactDerandomization.Analysis.Affine.sh`, `OAI.ExactDerandomization.Analysis.Affine.stepE`, `OAI.ExactDerandomization.Analysis.Affine.tran`, `OAI.ExactDerandomization.Analysis.Affine.weighingF`, `OAI.ExactDerandomization.Analysis.Affine.weighingU`, `OAI.ExactDerandomization.Analysis.Affine.zoom`, `OAI.ExactDerandomization.Analysis.Channel`, `OAI.ExactDerandomization.Analysis.Env`, `OAI.ExactDerandomization.Analysis.Env.Atom`, `OAI.ExactDerandomization.Analysis.Env.Choice`, `OAI.ExactDerandomization.Analysis.Env.Paths`, `OAI.ExactDerandomization.Analysis.Env.Roller`, `OAI.ExactDerandomization.Analysis.Env.Slice`, `OAI.ExactDerandomization.Analysis.Env.cond`, `OAI.ExactDerandomization.Analysis.Env.exportP`, `OAI.ExactDerandomization.Analysis.Env.fullact`, `OAI.ExactDerandomization.Analysis.Env.go`, `OAI.ExactDerandomization.Analysis.Env.live`, `OAI.ExactDerandomization.Analysis.Env.mask`, `OAI.ExactDerandomization.Analysis.Env.mixP`, `OAI.ExactDerandomization.Analysis.Env.outward`, `OAI.ExactDerandomization.Analysis.Env.panel`, `OAI.ExactDerandomization.Analysis.Env.rol`, `OAI.ExactDerandomization.Analysis.Env.rollG` and 2781 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, in whole or in part: `Logspace_AffineSampling`, `Logspace_AllocationPrograms`, `Logspace_Amplification`, `Logspace_BoundedTours`, `Logspace_CatalyticComparison`, `Logspace_CompressionBounds`, `Logspace_CompressionEvaluation`, `Logspace_CompressionPrograms`, `Logspace_ConfigurationEvaluation`, `Logspace_ConfigurationGraph`, `Logspace_ContourPrograms`, `Logspace_ContourTraversal`, `Logspace_CounterPrograms`, `Logspace_Deterministic`, `Logspace_DiagonalEvaluation`, `Logspace_DyadicArithmetic`, `Logspace_EstimatorBounds`, `Logspace_EstimatorInstructions`, `Logspace_EstimatorInterfaces`, `Logspace_EstimatorMachine`, `Logspace_EstimatorOperations`, `Logspace_EstimatorParameters`, `Logspace_FiniteFieldPrograms`, `Logspace_HierarchicalEstimator`, `Logspace_HierarchyEvaluation`, `Logspace_IterationSchedule`, `Logspace_ProbabilityAtoms`, `Logspace_ProbabilityDecision`, `Logspace_ProbabilityHierarchy`, `Logspace_QueryCombinators`, `Logspace_QueryPrograms`, `Logspace_RecursivePrograms`, `Logspace_RowEvaluation`, `Logspace_SparseRows`, `Logspace_TerminalEvaluation`, `Logspace_TransitionEvaluation`, `Logspace_TransitionTables`, `Logspace_UniformEstimator`.
--
--   **Imports.** It imports the published bundle `Def_ExactDerandomization`.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ527L002`; the statements `OAI.ExactDerandomization.Net.Quest.contents`, `OAI.ExactDerandomization.Umbra.TrustQ.stara`, `OAI.ExactDerandomization.Umbra.TrustQ.starb`, `OAI.ExactDerandomization.Umbra.TrustQ.stard`, `OAI.ExactDerandomization.Umbra.TrustQ.terrarium`, `OAI.ExactDerandomization.Umbra.fixed_precision_estimator` and `OAI.ExactDerandomization.Vessel.Ferry.Wells.harvests`; the proofs of `OAI.ExactDerandomization.Umbra.TrustQ.stara`, `OAI.ExactDerandomization.Umbra.TrustQ.starb`, `OAI.ExactDerandomization.Umbra.TrustQ.stard`, `OAI.ExactDerandomization.Umbra.TrustQ.terrarium` and `OAI.ExactDerandomization.Vessel.Ferry.Wells.harvests`.
-- source:
--   OpenAI, Exact derandomization of logarithmic space: L = RL = BPL (result family 103), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 103; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Exact-Derandomization-of-Logarithmic-Space-L-equals-RL-equals-BPL-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability at commit 3344da5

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

section
-- module Solutions.OAIQ527.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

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

def fourth (x : ℝ) := Real.sqrt (Real.sqrt x)
def Ic (c : ℝ) (f : ℝ→ℝ) :=
    ∀ x y : ℝ, x ≤ y → f x≤f y ∧ f y - f x ≤ c*(y-x)
def Lip (c : ℝ) (f : ℝ→ℝ) := ∀ x y, |f y-f x| ≤ c*|y-x|
def smooth (x : ℝ) := min 1 (max 0 x)
def in01 (x : ℝ) := 0≤x ∧ x≤1

def fade (x : ℝ) := (smooth (2*x)^4 + (1-smooth (2*(1-x))^4))/2

def rising (a b x : ℝ) := fade ((x-a)/(b-a))

/-- simpler shoulder for the hierarchy threshold; gap W. -/
def shoulder (A W x : ℝ) :=
    W*smooth ((x-A)/W)^4+max 0 (x-A-W)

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

def avs (s : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ s, f i) / s.card
def av [Fintype α] (f : α → ℝ) : ℝ := avs univ f
variable [Fintype α] [Fintype β]

lemma av_cmul (x : ℝ) (f : α → ℝ) : av (fun i=> x*f i) = x*av f := by
  rw [av,av,avs,avs,← mul_sum]; ring
lemma av_add (f g : α → ℝ) : av (fun i=>f i+g i)=av f+av g := by
  simp only [av,avs,sum_add_distrib,add_div]

lemma av_mono {f g : α → ℝ} (h : f ≤ g) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _=>h i) (Nat.cast_nonneg _)

variable [Nonempty α]

/-- Variance around the finite average. -/
def var2 (f : α → ℝ) := av (fun i=>(f i-av f)^2)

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

abbrev T (n : ℕ) := ZMod n × ZMod n
abbrev order (n : ℕ) [NeZero n] := Fintype.card (T n)
variable {n : ℕ} [NeZero n]

abbrev c (x : ZMod n) := ZMod.stdAddChar x

def dot (x y : T n) : ZMod n := x.1*y.1+x.2*y.2
abbrev e (x y : T n) := c (dot x y)

def hat (f : T n → ℂ) (k : T n) := ∑ x, e k x*f x

def shear (b : Bool) (d : ZMod n) : T n → T n :=
  match b with
  | true => fun x => (x.1+d*x.2, x.2)
  | false => fun x=> (x.1,x.2+d*x.1)

omit [NeZero n] in
lemma shear_shear (b) (d : ZMod n) (x : T n) : shear b (-d) (shear b d x)=x := by
  cases b <;> simp [shear]

def shPerm (b : Bool) (d : ZMod n) : Equiv.Perm (T n) :=
  ⟨shear b d,shear b (-d),shear_shear b d, fun x=>by simpa using shear_shear b (-d) x⟩

def mass (f : T n → ℝ) (k : T n) := normSq (hat (fun i=> (f i:ℂ)) k)

/-- Character displacement away from low frequencies. -/
abbrev lift (i : ZMod n) := i.valMinAbs
def near (i : ZMod n) : Prop := 16*|lift i|<(n:ℤ)

instance instDecidableNear (i : ZMod n) : Decidable (near i) := by unfold near; infer_instance

def threshold : ℝ := 2*(1-Real.cos (Real.pi/8))

end Square
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α β γ : Type}

def energy [Fintype α] (k : ℕ) (f : α → ℝ) (p : α → α) :=
  av fun i=> (f (p i)-f i)^k
def mass4 [Fintype α] (f : α → ℝ) := av fun i=> f i^4
abbrev Family (γ α : Type) := γ → Equiv.Perm α
def energies [Fintype α] [Fintype γ] (G : Family γ α) (f : α → ℝ) :=
  ∑ j : γ, energy 2 f (G j)

def expands [Fintype α] [Fintype γ] (G : Family γ α) (C : ℝ) :=
  ∀ f : α → ℝ, var2 f ≤ C * energies G f

variable [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ]

def lazyK (G : Family γ α) (f : α → ℝ) : α → ℝ :=
    fun i => av fun j=> (f (G j i)+f i)/2

def loss (γ : Type) [Fintype γ] (C : ℝ) := (16384*(C*Fintype.card γ)^2)⁻¹

def walk (G : Family γ α) (f : α → ℝ) : ℕ → α → ℝ
 | 0 => f
 | d+1 => lazyK G (walk G f d)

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

def core (k : T n) := k≠0 ∧ near k.1 ∧ near k.2
instance instDecidableCore (k : T n) : Decidable (core k) := by unfold core; infer_instance

def sector (k : T n) : Bool := decide (|lift k.2| ≤ |lift k.1|)
def signcode (k : T n) : Bool := decide ((lift k.2 > 0) = (lift k.1 > 0))

abbrev Shears := Bool × Bool

def amount (b : Bool) : ℤ := if b then 3 else -3
/-- Frequency moves -/
def move (b : Shears) : Equiv.Perm (T n) := shPerm (!b.1) (amount b.2 : ZMod n)

variable {α : Type} [Fintype α] [Nonempty α]
variable (F : α → T n → ℝ)
def atoms (k : T n) := av (fun i => mass (F i) k)

def changeF (b : Shears) (u : Equiv.Perm α) (i : α) (x : T n) : ℝ :=
    F (u i) (shear b.1 (-(amount b.2 : ZMod n)) x) - F i x
def changed (b : Shears) (u : Equiv.Perm α) := atoms (changeF F b u)

def axial (b : Bool) : T n := if b then (1,0) else (0,1)
def shifted (b : Bool) (i : α) (x : T n) := F i (x+axial b)-F i x
def evalC (b : Bool) (k : T n) := c (-(if b then k.1 else k.2))

def meanSq := av fun i=> av (fun x=> F i x ^2)

end
end ExactDerandomization.Analysis.Square

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

variable {α β γ : Type}
variable [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

abbrev Punc (α : Type) [Zero α] := {a : α // a≠0}

variable [Zero α] [DecidableEq α]
variable [hp : Nonempty (Punc α)]

def rows (f : α → α → ℝ) : ℝ := av (fun i:Punc α=>var2 (f i.val))
def ctr (f : α → α → ℝ) : ℝ := av fun i:Punc α=>av fun j:Punc α=> f i.val j.val
abbrev switch (f : α → α → ℝ) : α → α → ℝ := fun i j=>f j i

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
open Square

namespace Affine

abbrev V (n : ℕ) := T n × T n
abbrev Cmd := (Shears ⊕ Bool) ⊕ (Bool × Bool)
abbrev Gen := Bool × Cmd
abbrev sh (b : Shears) : Cmd := Sum.inl (Sum.inl b)
abbrev tran (b : Bool) : Cmd := Sum.inl (Sum.inr b)
abbrev ov (i j : Bool) : Cmd := Sum.inr (i,j)

variable {n : ℕ} [NeZero n]

def crossTerm (y : T n) (i j : Bool) : T n :=
  let t := if j then y.1 else y.2
  if i then (t,0) else (0,t)

/-- act on lead coordinates with parameter other pair fixed. aff=true includes translations -/
def lead (k : Cmd) (aff : Bool) (d : T n) : Equiv.Perm (T n) :=
  match k with
  | Sum.inl (Sum.inl b) => shPerm b.1 (-(amount b.2 : ZMod n))
  | Sum.inl (Sum.inr b) => if aff then Equiv.addRight (axial b) else Equiv.refl _
  | Sum.inr (i,j) => Equiv.addRight (crossTerm d i j)

def face (b : Bool) : Equiv.Perm (V n) :=
    if b then Equiv.prodComm _ _ else Equiv.refl _

def leadPerm (aff : Bool) (k : Cmd) : Equiv.Perm (V n) :=
  ⟨fun x=> (lead k aff x.2 x.1,x.2), fun y=> ((lead k aff y.2).symm y.1,y.2),
    fun i=>by simp,fun i=>by simp⟩

def act (aff : Bool) (g : Gen) : Equiv.Perm (V n) :=
  ((face g.1).trans (leadPerm aff g.2)).trans (face g.1)

omit [NeZero n] in
lemma nodrift (g : Gen) : act false g (0:V n)=0 := by
  have he (b) : face b (0:V n)=0 := by cases b <;> rfl
  simp only [act,Equiv.trans_apply,he]; rw [show leadPerm false g.2 (0:V n)=0 from ?_,he]
  cases g.2 with
  | inl a =>
    cases a with
    | inl b =>
      rcases b with ⟨a,b⟩; cases a <;> simp [leadPerm,lead,shPerm,shear,Prod.ext_iff]
    | inr b => simp [leadPerm,lead]
  | inr a =>
    rcases a with ⟨i,j⟩; cases i <;> cases j <;> simp [leadPerm,lead,crossTerm,Prod.ext_iff]

def Fperm (g : Gen) : Equiv.Perm (Punc (V n)) :=
   Equiv.subtypeEquiv (act false g) (by
     intro x; constructor
     · exact fun h he=>h ((act false g).injective (he.trans (nodrift _).symm))
     · intro h e; subst x; exact h (nodrift g))

abbrev gap0 := 6+4/threshold

section Torus

variable {α : Type} [Fintype α] [Nonempty α] (f : α × V n → ℝ)
    (p : Family Gen α)

def stepE (j : Gen) := energy 2 f ((p j).prodCongr (act true j))
def chart (b : Bool) := av (fun i:α=> av fun y:T n=>var2 (fun x=> f (i,face b (x,y))))

end Torus
end Affine
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis.Affine
noncomputable section
open Square Finset

abbrev Frame (n : ℕ) := Punc (V n)
variable {n : ℕ} [Fact n.Prime]

instance square_punc : Nonempty (Punc (T n)) :=
    ⟨⟨(1,0),by simp [Prod.ext_iff]⟩⟩

def zoom (d : ZMod n) (e : d ≠ 0) : Equiv.Perm (T n) :=
   ⟨fun x=>(d*x.1,d*x.2),fun x=>(d⁻¹*x.1,d⁻¹*x.2),by intro x; simp [e],
      by intro x; simp [e]⟩

variable (F : Frame n → ℝ) (f : V n → ℝ)

def weighingF (n : ℕ) [Fact n.Prime] : ℝ := Fintype.card (Frame n)
def weighingU (n : ℕ) [Fact n.Prime] : ℝ := (Fintype.card (Punc (T n)):ℝ)* order n

def fSlice (b : Bool) (y x : T n) := f (face b (x,y))
def fSliceE (b : Bool) (c : Cmd) (y : T n) := energy 2 (fSlice f b y) (lead c false y)

variable (l : ℕ) [NeZero l]

def gens (k : Gen) : Equiv.Perm (Frame n × V l) :=
   Equiv.prodCongr (Fperm k) (act true k)

end
end ExactDerandomization.Analysis.Affine

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

def side (n k : ℕ) := (n-1)/ (2^k)+1
instance instNeZeroNatSide (n k : ℕ) : NeZero (side n k) := ⟨Nat.succ_ne_zero _⟩

def rate (k : ℕ) : ℝ := (2^k)⁻¹ ^ (4:ℕ)
def pct (n k : ℕ) := ((side n k : ℝ)/n)^ (4:ℕ)
lemma rate_pos (k) : 0 < rate k := by unfold rate; positivity

def vmap {α β : Type} (f : α→ β) (a : (α × α) × (α × α)) :=
    ((f a.1.1,f a.1.2),(f a.2.1,f a.2.2))
def each {α : Type} (f : α → Prop) (a : (α × α) × (α × α)) :=
    f a.1.1 ∧ f a.1.2 ∧ f a.2.1 ∧ f a.2.2

variable {n : ℕ} [Fact n.Prime]

abbrev Channel (n : ℕ) := Frame n × V n

def restr (k : ℕ) (v : V n) : Prop := each (fun i:ZMod n=> i.val < side n k) v
def vwide (k) (v : V (side n k)) : V n := vmap (fun i=> (i.val:ZMod n)) v
def vshort (k) (v : V n) : V (side n k) := vmap (fun i=> (i.val:ZMod (side n k))) v

instance instDecidableRestr (v : V n) (k) : Decidable (restr k v) := by unfold restr each; infer_instance

def vEval (s : Channel n) (y : ZMod n) : V n := s.2+y • s.1.val
def hit (k) (y : ZMod n) (s : Channel n) := restr k (vEval s y)
instance instDecidableHit (k) (y : ZMod n) (s) : Decidable (hit k y s) := by unfold hit; infer_instance

abbrev pc (n k : ℕ) := Frame n × V (side n k)
def openP (k) (y : ZMod n) (s : pc n k) : Channel n :=
   (s.1,vwide k s.2-y • s.1.val)
def closeP (k) (y : ZMod n) (s : Channel n) : pc n k :=
   (s.1,vshort k (vEval s y))

def atP (k : ℕ) (y : ZMod n) (f : Channel n → ℝ) : ℝ := av (fun s=> f (openP k y s))

def ind (k : ℕ) (y : ZMod n) (s : Channel n) : ℝ := if hit k y s then 1 else 0

def ri (n : ℕ) [Fact n.Prime] (k : ℕ) (w : V n) : ℝ := if restr k w then 1 else 0

def scale (z : ZMod n) (h : z≠0) : Equiv.Perm (Frame n) :=
   let m (z:ZMod n) (e:z≠0) (x : Frame n) : Frame n :=
           ⟨z • x.val,smul_ne_zero e x.prop⟩
   ⟨m z h,m z⁻¹ (inv_ne_zero h),
     fun _=>Subtype.ext (inv_smul_smul₀ h _),fun _=>Subtype.ext (smul_inv_smul₀ h _)⟩

/-- padding by a fixed suffix leaves joint law unchanged -/
def affineChannel (u t : ZMod n) (h : u≠0) : Equiv.Perm (Channel n) :=
   let m := scale u h
   ⟨fun s=>(m s.1,s.2+t • s.1.val),fun s=>(m.symm s.1,s.2-t • (m.symm s.1).val),
     fun x=> by simp,fun x=>by simp⟩

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α : Type}

abbrev Vals (α : Type) := α → ℝ

def rkSet (s : Finset α) (f : Vals α) (K : ℕ) :=
   insert 0 ((s.image f).filter (fun v=>
          K < (s.filter (fun i=> v ≤ f i)).card))

lemma rkSet_zero (s : Finset α) (f : Vals α) (K) : 0 ∈ rkSet s f K := by simp [rkSet]

/-- zero-based descending rank, padded by zeros -/
def rank (s : Finset α) (f : Vals α) (K : ℕ) :=
   (rkSet s f K).max' ⟨0,rkSet_zero s f K⟩

lemma rank_member (s : Finset α) (f : Vals α) (K) : rank s f K ∈ rkSet s f K := Finset.max'_mem _ _

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset

/-- A convenience for the different integrated-error sums. -/
structure Meter (α : Type) where
  I : (α → ℝ) → ℝ
  mono {f g : α → ℝ} : f≤g → I f≤I g
  add (f g) : I (fun i=> f i + g i) = I f+I g
  scl (c : ℝ) (f) : I (fun i=>c*f i)=c*I f

namespace Meter
variable {α β : Type}

def Avg [Fintype α] : Meter α := ⟨av,av_mono,av_add,av_cmul⟩
def Sum (S : Finset α) : Meter α :=
   ⟨fun f=>∑ i∈S,f i,fun h=>sum_le_sum fun i _=>h i,fun _ _=>sum_add_distrib,
     fun _ _=>(mul_sum ..).symm⟩
def Scale (u : Meter α) (c : ℝ) (h:0 ≤ c) : Meter α :=
   ⟨fun f=>c*u.I f,fun e=>mul_le_mul_of_nonneg_left (u.mono e) h,
     fun f g=>by rw [u.add,mul_add],fun a f=>by rw [u.scl]; ring⟩
def Along (u : Meter α) (v : α → Meter β) : Meter (α × β) :=
   ⟨fun f=> u.I (fun a=> (v a).I fun b=>f (a,b)), fun h=>u.mono fun a=>(v a).mono fun b=>h (a,b),
     fun f g=> by simp only [Meter.add],fun c f=>by simp only [Meter.scl]⟩

variable (u : Meter α)

def m2 (f : α → ℝ) := u.I fun i=>f i^2
def m4 (f : α → ℝ) := u.I fun i=>f i^4
def L (f) := fourth (u.m4 f)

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
abbrev Four (α : Type) := (α × α) × (α × α)
variable {R : Type} [CommRing R]

def lower (aff : Bool) (k : Cmd) (x y : R × R) : R × R :=
 match k with
 | Sum.inl (Sum.inl k)=>
   let t : R := -(amount k.2:R)
   if k.1 then (x.1+t*x.2,x.2) else (x.1,x.2+t*x.1)
 | Sum.inl (Sum.inr b)=> if aff then if b then (x.1+1,x.2) else (x.1,x.2+1) else x
 | Sum.inr (i,j) =>
   let t := if j then y.1 else y.2
   if i then (x.1+t,x.2) else (x.1,x.2+t)

def pol (aff : Bool) (g : Gen) (x : Four R) : Four R :=
    if g.1 then (x.1,lower aff g.2 x.2 x.1) else (lower aff g.2 x.1 x.2,x.2)

variable {m : ℕ} [NeZero m]

def reduceV (m : ℕ) (z : Four ℤ) : V m := vmap (fun i : ℤ=> (i:ZMod m)) z
def raiseV (z : V m) : Four ℤ := vmap (fun i=> (i.val:ℤ)) z

abbrev W := Four (Fin 11)
def addin (m : ℕ) (w : W) : Four ℤ := vmap (fun i=> (m:ℤ)*((i.val:ℤ)-5)) w

def chooseOne (m : ℕ) (i : ℤ) : Fin 11 :=
    ⟨min 10 (5-i/(m:ℤ)).toNat,by omega⟩

def guess (m : ℕ) (x : Four ℤ) : W := vmap (chooseOne m) x

variable {n : ℕ} [Fact n.Prime]

def guessP (k : ℕ) (g : Gen) (s : pc n k) : W := guess (side n k) (pol true g (raiseV s.2))

/-- each fixed guessed variant permutes the *full* environment and does
not involve its not-yet-known retained point y. -/
def Variant (k : ℕ) (g : Gen) (w : W) : Equiv.Perm (Channel n) :=
   Equiv.prodCongr (Fperm g) ((act true g).trans (Equiv.addRight (reduceV n (addin (side n k) w))))

end Wrap
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 1024

namespace ExactDerandomization.Analysis
noncomputable section
open Finset Square _root_.OAI.ExactDerandomization.Analysis.Affine

abbrev Salt (d : ℕ) := V (2^d)

namespace Salt
variable {b d : ℕ}
abbrev Reg (d : ℕ) := ZMod (2^d)

def lo (d : ℕ) (s : Reg b) : Reg d := (s.val:Reg d)
def hi (d : ℕ) (s : Reg b) : Reg (b-d) := ↑(s.val/2^d)
def join (s : Reg d × Reg (b-d)) : Reg b := ↑(s.1.val+2^d*s.2.val)

def strip (e : d≤b) : Reg b ≃ Reg d × Reg (b-d) :=
  have hp : (2:ℕ)^b=2^(b-d)*2^d := by rw [← pow_add,Nat.sub_add_cancel e]
  { toFun := fun v=>(lo d v, hi d v)
    invFun := join
    left_inv := by
      intro v
      dsimp only [lo,hi,join]
      have hg : v.val/2^d < 2^(b-d) :=
         (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hp]; exact v.val_lt)
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hg, Nat.mod_add_div,ZMod.natCast_zmod_val]
    right_inv := by
      intro v
      have hv : v.1.val < 2^d := v.1.val_lt
      have he : v.2.val<2^(b-d) := v.2.val_lt
      have hg : v.1.val+2^d*v.2.val<2^b := by rw [hp]; nlinarith
      dsimp only [lo,hi,join]
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hg]
      rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) _),Nat.div_eq_of_lt hv,Nat.zero_add,
         ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,
         show ((↑(2^d:ℕ) : Reg d))=0 from ZMod.natCast_self _,zero_mul,add_zero,
         ZMod.natCast_zmod_val] }

def par {α β γ : Type} (e : α ≃ β × γ) :
    (α × α) ≃ (β × β) × (γ × γ) :=
  (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm _ _ _ _)

def splitBits (e : d≤b) : Salt b ≃ Salt d × Salt (b-d) := par (par (strip e))

set_option synthInstance.maxSize 1024

end Salt

/-- Canonical roles: X,Y,Z, then raw (unreduced) salt bits. -/
abbrev Env (n w : ℕ) := Channel n × Channel n × Channel n × Salt w

namespace Env

variable {n w d : ℕ} [Fact n.Prime]
abbrev Slice (n k j d : ℕ) := pc n k × pc n j × Channel n × Salt d

def outward (k j : ℕ) (x y : ZMod n) (s : Slice n k j w) : Env n w :=
    (openP k x s.1,openP j y s.2.1,s.2.2)

abbrev mask (k j : ℕ) (x y : ZMod n) (s : Env n w) :=
    hit k x s.1 ∧ hit j y s.2.1

def cond (k j : ℕ) (x y : ZMod n) (f : Env n w → ℝ) :=
    av (fun s=> f (outward k j x y s))

def subSalt {k j : ℕ} (e : d≤w) : Slice n k j w ≃ Slice n k j d × Salt (w-d) :=
    let t := Salt.splitBits e
    { toFun := fun ⟨a,b,c,v⟩=> ((a,b,c,(t v).1),(t v).2)
      invFun := fun ⟨⟨a,b,c,v⟩,u⟩=> (a,b,c,t.symm (v,u))
      left_inv := by rintro ⟨a,b,c,v⟩; simp
      right_inv := by rintro ⟨⟨a,b,c,v⟩,u⟩; simp }

def panel (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (f : Env n w → ℝ) :
    Slice n k j d → ℝ :=
   fun s=>f (outward k j x y ((subSalt e).symm (s,z)))

end Env
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

def unionG {α β γ δ : Type} (f : Family γ α) (g : Family δ β) :
    Family (γ⊕δ) (α × β) :=
  Sum.elim (fun i=> Equiv.prodCongr (f i) (Equiv.refl β))
           (fun i=> Equiv.prodCongr (Equiv.refl α) (g i))

namespace Env
variable {n w d : ℕ} [Fact n.Prime]

abbrev Choice := Gen ⊕ Gen ⊕ Gen ⊕ Gen
abbrev Atom := Bool × Choice
abbrev Roller := Wrap.W

def mixP (k j : ℕ) : Family Choice (Slice n k j d) :=
    unionG (gens (side n k)) (unionG (gens (side n j)) (unionG
      (gens n) (act true)))

def rolling (e : d≤w) (i : Gen) : Equiv.Perm (Salt w) :=
  let eq := Salt.splitBits e
  (eq.trans (Equiv.prodCongr (act true i) (Equiv.refl _))).trans eq.symm

def rollG (k j : ℕ) (e : d≤w) (v : Roller) : Family Choice (Env n w) :=
   unionG (fun i=> Wrap.Variant k i v) (unionG (fun i=> Wrap.Variant j i v)
      (unionG (gens n) (rolling e)))

def rol (k j : ℕ) (e : d≤w) (a : Atom) (v : Roller) :
    Equiv.Perm (Env n w) :=
    if a.1 then rollG k j e v a.2 else Equiv.refl _

def winner (k j : ℕ) (x y : ZMod n) (a : Atom) (s : Env n w) : Roller :=
   if a.1 then match a.2 with
     | Sum.inl i => Wrap.guessP k i (closeP k x s.1)
     | Sum.inr (Sum.inl i) => Wrap.guessP j i (closeP j y s.2.1)
     | _ => 0
   else 0

def fullact (k j : ℕ) (a : Atom) : Equiv.Perm (Slice n k j d) :=
    if a.1 then mixP k j a.2 else Equiv.refl _

def exportP (k j : ℕ) (x y : ZMod n) (e : d≤w) (z : Salt (w-d)) (s : Slice n k j d) :=
    outward k j x y ((subSalt e).symm (s,z))

def weight := (↑(Fintype.card Atom) : ℝ)⁻¹

abbrev Paths (α : Type) : ℕ → Type
 | 0 => Unit
 | d+1 => α × Paths α d
instance pathFin (α) [Fintype α] (d) : Fintype (Paths α d) :=
  match d with
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI : Fintype (Paths α k) := pathFin α k; inferInstanceAs (Fintype (α × Paths α k))

def go (k j : ℕ) (e : d≤w) :
      {l : ℕ}→Paths Atom l → Paths Roller l → Equiv.Perm (Env n w)
 | 0,_,_=> Equiv.refl _
 | _+1,(a,s),(v,t)=> (rol k j e a v).trans (go k j e s t)

def live (k j : ℕ) (x y : ZMod n) (e : d≤w) :
      {l : ℕ}→ Paths Atom l → Paths Roller l → Env n w → Bool
 | 0,_,_,_=>true
 | _+1,(a,s),(v,t),u=>
    if v=winner k j x y a u then live k j x y e s t (rol k j e a v u)
    else false

def sampling (k j : ℕ) (x y : ZMod n) (e : d ≤ w) (l : ℕ)
    (f : Env n w → ℝ) (s : Env n w) : ℝ :=
   ∑ p : Paths Atom l, ∑ r : Paths Roller l,
      if live k j x y e p r s then weight^l * f (go k j e p r s) else 0

end Env
end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
variable {α : Type}

abbrev rel (x d : ℝ) := min 1 (|x| / (1+d))

end
end ExactDerandomization.Analysis

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_Deterministic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Deterministic logarithmic-space machines and their probabilistic-class inclusions. -/

namespace ExactDerandomization

namespace Machine

variable {q w h : ℕ} {M : Machine q w h}

@[simp] theorem run_zero (x : Word) (coins : CoinTape) :
    M.run x coins 0 = M.initial x.length := rfl

@[simp] theorem run_succ (x : Word) (coins : CoinTape) (t : ℕ) :
    M.run x coins (t + 1) = M.step x (coins t) (M.run x coins t) := rfl

@[simp] theorem extendCoins_apply {t : ℕ} (bits : Fin t → Bool) (s : Fin t) :
    extendCoins bits s.val = bits s := by
  simp [extendCoins, s.isLt]

@[simp] theorem spaceThrough_zero (x : Word) (coins : CoinTape) :
    M.spaceThrough x coins 0 = w := by
  simp [spaceThrough]

end Machine

abbrev ConfigurationCode (q w h n s : ℕ) :=
  Fin (q + 1) × (Fin h → Fin (n + 2)) × (Fin w → Fin (2 * s + 1)) ×
    (Fin w → Fin (2 * s + 1) → Bool)

def cellPosition (s : ℕ) (i : Fin (2 * s + 1)) : ℤ := (i.val : ℤ) - s

def cellIndex {s : ℕ} (z : ℤ) (hz : |z| ≤ (s : ℤ)) : Fin (2 * s + 1) :=
  ⟨(z + s).toNat, by obtain ⟨_, _⟩ := abs_le.mp hz; omega⟩

@[simp] theorem cellPosition_cellIndex {s : ℕ} (z : ℤ) (hz : |z| ≤ (s : ℤ)) :
    cellPosition s (cellIndex z hz) = z := by
  obtain ⟨_, _⟩ := abs_le.mp hz
  dsimp [cellPosition, cellIndex]
  omega

namespace Configuration

variable {q w h n s : ℕ}

def encode (c : Configuration q w h n) (hp : ∀ k, |c.workPos k| ≤ (s : ℤ)) :
    ConfigurationCode q w h n s :=
  (c.state, c.inputPos, (fun k => cellIndex (c.workPos k) (hp k)),
    (fun k i => c.work k (cellPosition s i)))

end Configuration

end ExactDerandomization

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_TransitionTables
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite transition tables, configuration semantics, and reindexing into finite machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
A notational convenience: transition tables whose finite index sets
are not necessarily written as Fin k. Reindex back to Machine without
changing any run.
-/

namespace ExactDerandomization.Table

variable (S W H : Type)

structure Act where
  next : S
  write : W → Bool
  workMove : W → Direction
  inputMove : H → Direction

structure TM where
  start : S
  out : S → Option Bool
  go : S → (H → InputSymbol) → (W → Bool) → Bool → Act S W H

@[ext]
structure Conf (n : ℕ) where
  state : S
  inputPos : H → Fin (n + 2)
  workPos : W → ℤ
  work : W → ℤ → Bool

namespace TM

variable {S W H} (P : TM S W H)

def init (n : ℕ) : Conf S W H n :=
  ⟨P.start, fun _ => ⟨0, by omega⟩, fun _ => 0, fun _ _ => false⟩

def applyAct {n : ℕ} (c : Conf S W H n) (a : Act S W H) : Conf S W H n :=
  { state := a.next
    inputPos := fun j => (a.inputMove j).moveInput (c.inputPos j)
    workPos := fun k => (a.workMove k).move (c.workPos k)
    work := fun k => Function.update (c.work k) (c.workPos k) (a.write k) }

def step (x : Word) (coin : Bool) (c : Conf S W H x.length) : Conf S W H x.length :=
  match P.out c.state with
  | some _ => c
  | none =>
    applyAct c (P.go c.state (fun j => readInput x (c.inputPos j))
      (fun k => c.work k (c.workPos k)) coin)

def run (x : Word) (coins : CoinTape) :
    ℕ → Conf S W H x.length
  | 0 => P.init x.length
  | t+1 => P.step x (coins t) (run x coins t)

def det : Prop :=
  ∀ s i v, P.go s i v false = P.go s i v true

def spaceThrough [Fintype W] (x : Word) (coins : CoinTape) (t : ℕ) : ℕ :=
  ∑ k : W, ((Finset.range (t+1)).image (fun s => (P.run x coins s).workPos k)).card

def halts (x : Word) (t : ℕ) : Prop :=
  ∀ coins : CoinTape, ∃ b : Bool, P.out (P.run x coins t).state = some b

def prob (x : Word) (t : ℕ) : ℚ :=
  ((Finset.univ.filter (fun bits : Fin t → Bool =>
     P.out (P.run x (Machine.extendCoins bits) t).state = some true)).card : ℚ) / 2 ^ t

def idle (s : S) (v : W → Bool) : Act S W H := ⟨s, v, fun _ => .stay, fun _ => .stay⟩

/-- Uniform form of step: give halting states self-loop actions writing
the scanned bits back. -/
def goStutter (s : S) (i : H → InputSymbol) (v : W → Bool) (coin : Bool) :
    Act S W H :=
  if P.out s = none then P.go s i v coin else idle s v

variable {q w h : ℕ}

def reindex (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h) :
    Machine q w h :=
  { initialState := e P.start
    output := fun a => P.out (e.symm a)
    transition := fun s i v coin =>
      let a := P.go (e.symm s) (fun j => i (g j)) (fun k => v (f k)) coin
      { nextState := e a.next
        write := fun k => a.write (f.symm k)
        workMove := fun k => a.workMove (f.symm k)
        inputMove := fun j => a.inputMove (g.symm j) } }

def mapConf (e : S ≃ Fin (q+1)) (f : W ≃ Fin w) (g : H ≃ Fin h)
    {n : ℕ} (c : Conf S W H n) : Configuration q w h n :=
  ⟨e c.state, fun j => c.inputPos (g.symm j), fun k => c.workPos (f.symm k),
    fun k => c.work (f.symm k)⟩

/-- Regard a Machine as a table (no reindexing). -/
def ofMachine (M : Machine q w h) : TM (Fin (q+1)) (Fin w) (Fin h) :=
  ⟨M.initialState, M.output, fun s i v coin =>
     let a := M.transition s i v coin
     ⟨a.nextState, a.write, a.workMove, a.inputMove⟩⟩

@[simp] theorem reindex_refl (M : Machine q w h) :
    (ofMachine M).reindex (.refl _) (.refl _) (.refl _) = M := rfl

/-- The index equivalence is routine, but we record it to compile a nonempty-state
table to the concrete Machine class. -/
noncomputable def number [Fintype S] [Nonempty S] :
    S ≃ Fin (Fintype.card S - 1 + 1) :=
  (Fintype.equivFin S).trans (finCongr (by have := Fintype.card_pos (α:=S); omega))

end TM
end ExactDerandomization.Table

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CounterPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded natural-register programs and their realization by finite deterministic machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Counter

def scan (x : Word) (m : ℕ) : InputSymbol :=
  if h : m < x.length+2 then readInput x ⟨m,h⟩ else .rightMarker

@[simp] lemma scan_zero (x : Word) : scan x 0 = .leftMarker := by simp [scan, readInput]

@[simp] lemma scan_lt (x : Word) (m : Fin (x.length+2)) :
    scan x m.val = readInput x m := by simp [scan]

@[simp] lemma marker_left {x : Word} {m : Fin (x.length+2)} :
    readInput x m = .leftMarker ↔ m.val = 0 := by
  unfold readInput; split
  · simp_all
  · split <;> simp_all

@[simp] lemma marker_right {x : Word} {m : Fin (x.length+2)} :
    readInput x m = .rightMarker ↔ m.val+1 = x.length+2 := by
  classical
  unfold readInput; split
  · simp_all
  · rename_i h
    split
    · rename_i he
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp he
      simp
      omega
    · rename_i he
      have := List.getElem?_eq_none_iff.mp he
      simp
      omega

lemma scan_is_zero (x : Word) (m : ℕ) :
    scan x m = .leftMarker ↔ m = 0 := by
  unfold scan; split <;> simp_all
  omega

/-- dir = false means ascending -/
def dir (q : ℕ) : Bool := decide (q%2=1)

@[simp] lemma dir_zero : dir 0 = false := rfl
@[simp] lemma dir_next (q) : dir (q+1) = !(dir q) := by
  unfold dir
  rw [Bool.eq_iff_iff]; simp; omega

def digit (n a : ℕ) : Fin (n+2) :=
  let r : Fin (n+2) := ⟨a%(n+2), Nat.mod_lt _ (by omega)⟩
  if dir (a/(n+2)) then r.rev else r

def dirs (n : ℕ) : (d a : ℕ) → Fin d → Bool
 | 0, _ => Fin.elim0
 | d+1, a => Fin.cons (dir (a/(n+2))) (dirs n d (a/(n+2)))

def digits (n : ℕ) : (d a : ℕ) → Fin d → Fin (n+2)
 | 0, _ => Fin.elim0
 | d+1, a => Fin.cons (digit n a) (digits n d (a/(n+2)))

abbrev obs (x : Word) (d a : ℕ) := fun i => readInput x (digits x.length d a i)

def symbol : (d : ℕ) → (Fin d → InputSymbol) → InputSymbol
  | 0, _ => .leftMarker
  | d+1, r => if ∀ i : Fin d, r i.succ = .leftMarker then r 0 else .rightMarker

/-- gray positive step at a digit: 'up' = increase overall number, 'rev' = digit reversed -/
def goLeft (up rev : Bool) : Bool := decide (up = rev)
def spills (up rev : Bool) (s : InputSymbol) : Bool :=
  decide (s = if goLeft up rev then InputSymbol.leftMarker else InputSymbol.rightMarker)
def shift (up rev : Bool) : Direction :=
  if goLeft up rev then .left else .right

/-- change orientation and multi-head moves, attempting to step (uses at
interior, no overflow or underflow) -/
def attempt (up : Bool) :
    (d : ℕ) → (Fin d → Bool) → (Fin d → InputSymbol) → (Fin d → Bool) × (Fin d → Direction)
  | 0, r, _ => (r, Fin.elim0)
  | d+1, r, s =>
    if spills up (r 0) (s 0) then
      let q := attempt up d (fun i => r i.succ) (fun i => s i.succ)
      (Fin.cons (!(r 0)) q.1, Fin.cons .stay q.2)
    else (r, Fin.cons (shift up (r 0)) fun _ => .stay)

abbrev steps (up : Bool) (x : Word) (d a b : ℕ) : Prop :=
  let q := attempt up d (dirs x.length d a) (obs x d a)
  q.1 = dirs x.length d b ∧
    dirs_needs_move x.length q.2 (digits x.length d a) (digits x.length d b)
where
 dirs_needs_move n {d : ℕ} (m : Fin d → Direction) (a b : Fin d → Fin (n+2)) :=
   ∀ i, (m i).moveInput (a i) = b i

def adj (d : ℕ) (b : Direction) (o : Fin d → Bool) (r : Fin d → InputSymbol) :
    (Fin d → Bool) × (Fin d → Direction) :=
  match b with
  | .stay => (o,fun _=>.stay)
  | .left => if symbol d r = .leftMarker then (o,fun _=>.stay) else attempt false d o r
  | .right => attempt true d o r

def ch (b : Direction) (a : ℕ) :=
  match b with
  | .stay => a
  | .left => a-1
  | .right => a+1

end ExactDerandomization.Counter

end

section

/-!
A finite-control, natural-register while-program implementation device.
CM source semantics has unbounded natural counters, left motion clipped at zero,
read of symbol at counter address (off-data is Right, hence Left iff zero).
To compile to Machine we must prove all counters at all steps are of polynomial
magnitude. Only a fixed number of counters is ever used.
-/

namespace ExactDerandomization.Counter

abbrev Store := ℕ → ℕ
abbrev Fit (c : Store) (k : ℕ) := ∀ i, c i < k

/-- bounded program instruction: read at i, set pc and maybe ±1 that same i. -/
structure Jump (S : Type) where
  atReg : ℕ
  op : InputSymbol → S × Direction

def tweak (c : Store) (i : ℕ) (b : Direction) : Store :=
  fun j => ch (if i=j then b else .stay) (c j)

@[simp] theorem tweak_self (c : Store) (i : ℕ) (b : Direction) :
    tweak c i b i = ch b (c i) := by simp [tweak]

@[simp] theorem tweak_other (c : Store) (i : ℕ) (b : Direction) (j : ℕ) (h : i≠j) :
    tweak c i b j = c j := by simp [tweak,h,ch]

@[simp] theorem tweak_stay (c : Store) (i : ℕ) : tweak c i .stay = c := by funext a; simp [tweak,ch]

variable {S : Type}

def Jump.apply (j : Jump S) (x : Word) (c : Store) : S × Store :=
  let a := j.op (scan x (c j.atReg))
  (a.1, tweak c j.atReg a.2)

structure CM (S : Type) where
  start : S
  prog : S → Bool ⊕ Jump S

namespace CM

variable (p : CM S)

inductive Runs (x : Word) (k : ℕ) : S → Store → Bool → Prop
 | stop s c b (hc : Fit c k) (es : p.prog s = .inl b) : Runs x k s c b
 | more {s c s' c' b} (j : Jump S) (hc : Fit c k) (es : p.prog s = .inr j)
        (ea : j.apply x c = (s', c')) (h : Runs x k s' c' b) : Runs x k s c b

open Table

def tab (m d : ℕ) :
    TM (S × (Fin m → Fin d → Bool)) Empty (Fin m × Fin d) :=
  { start := (p.start, fun _ _ => false)
    out := fun s => match p.prog s.1 with
      | .inl b => some b
      | .inr _ => none
    go := fun s r v _ => match p.prog s.1 with
      | .inl _ => TM.idle s v
      | .inr j =>
        if e : j.atReg < m then
          let scans := fun (i : Fin m) u => r (i,u)
          let a := j.op (symbol d (scans ⟨j.atReg,e⟩))
          let z := fun (i : Fin m) => adj d (if j.atReg=i.val then a.2 else .stay) (s.2 i) (scans i)
          ⟨(a.1, fun i => (z i).1), v, Empty.elim, fun (i,u) => (z i).2 u⟩
        else TM.idle s v }

def rep (n m d : ℕ) (s : S) (c : Store) :
    Table.Conf (S × (Fin m → Fin d → Bool)) Empty (Fin m × Fin d) n :=
  ⟨(s,fun i => dirs n d (c i.val)),fun (i,u) => digits n d (c i.val) u,Empty.elim,Empty.elim⟩

end CM
end ExactDerandomization.Counter

end

section

namespace ExactDerandomization.Counter

inductive Cmd where
 | atom (i : ℕ) (b : Direction)
 | seq (p q : Cmd)
 | bif (i : ℕ) (test : InputSymbol → Bool) (p q : Cmd)
 | loop (i : ℕ) (test : InputSymbol → Bool) (body : Cmd)

namespace Cmd

abbrev cond (i : ℕ) (test : InputSymbol → Bool) (x : Word) (a : Store) : Bool :=
  test (scan x (a i))

inductive Run (x : Word) (k : ℕ) : Cmd → Store → Store → Prop
 | atom {i d a b} (e : tweak a i d = b) (ha : Fit a k) (hb : Fit b k) :
     Run x k (.atom i d) a b
 | seq {p q a b c} : Run x k p a b → Run x k q b c → Run x k (.seq p q) a c
 | yes {i t a b p q} : cond i t x a = true → Run x k p a b → Run x k (.bif i t p q) a b
 | no {i t a b p q} : cond i t x a = false → Run x k q a b → Run x k (.bif i t p q) a b
 | endLoop {i t a p} : cond i t x a = false → Fit a k → Run x k (.loop i t p) a a
 | iter {i t a b c p} : cond i t x a = true → Run x k p a b →
     Run x k (.loop i t p) b c → Run x k (.loop i t p) a c

lemma Run.fits {x k p a c} (h : Run x k p a c) : Fit a k ∧ Fit c k := by
  induction h <;> grind

lemma Run.mono {x k p a c} (h : Run x k p a c) {l} (e : k≤l) : Run x l p a c := by
  have imp (a) (h : Fit a k) : Fit a l := fun i => lt_of_lt_of_le (h i) e
  induction h with
  | atom eq ha hb => exact .atom eq (imp _ ha) (imp _ hb)
  | seq _ _ ha hb => exact .seq ha hb
  | yes h _ ha => exact .yes h ha
  | no h _ ha => exact .no h ha
  | endLoop h hk => exact .endLoop h (imp _ hk)
  | iter h _ _ ha hb => exact .iter h ha hb

def Node : Cmd → Type
 | .atom _ _ => Unit
 | .seq p q => Node p ⊕ Node q
 | .bif _ _ p q => Unit ⊕ Node p ⊕ Node q
 | .loop _ _ p => Unit ⊕ Node p

instance instFiniteNode (p : Cmd) : Finite (Node p) := by
  induction p <;> (dsimp only [Node]; infer_instance)

def enter : (p : Cmd) → Node p
 | .atom _ _ => ()
 | .seq p _ => Sum.inl (enter p)
 | .bif .. => Sum.inl ()
 | .loop .. => Sum.inl ()

variable {S : Type}

def code : (p : Cmd) → (Node p → S) → S → Node p → Jump S
 | .atom i b, _, y, _ => ⟨i,fun _=>(y,b)⟩
 | .seq p q, f, _, Sum.inl u =>
      code p (fun u => f (Sum.inl u)) (f (Sum.inr (enter q))) u
 | .seq _p q, f, y, Sum.inr u =>
      code q (fun u => f (Sum.inr u)) y u
 | .bif i t p q, f, _, Sum.inl _ =>
    ⟨i,fun s => (f (Sum.inr (if t s then Sum.inl (enter p) else Sum.inr (enter q))),.stay)⟩
 | .bif _ _ p _q, f, y, Sum.inr (Sum.inl u) =>
    code p (fun u=> f (Sum.inr (Sum.inl u))) y u
 | .bif _ _ _p q, f, y, Sum.inr (Sum.inr u) =>
    code q (fun u=> f (Sum.inr (Sum.inr u))) y u
 | .loop i t p, f, y, Sum.inl _ =>
    ⟨i, fun s => (if t s then f (Sum.inr (enter p)) else y,.stay)⟩
 | .loop _ _ p, f, _, Sum.inr u =>
    code p (fun u => f (Sum.inr u)) (f (Sum.inl ())) u

abbrev States (p : Cmd) := Unit ⊕ Bool ⊕ Node p
def mach (p : Cmd) (i : ℕ) : CM (States p) :=
  let f := fun u => Sum.inr (Sum.inr u)
  { start := f (enter p)
    prog := fun s => match s with
      | Sum.inl _ => Sum.inr ⟨i, fun s => (Sum.inr (Sum.inl (decide (s≠.leftMarker))),.stay)⟩
      | Sum.inr (Sum.inl b) => Sum.inl b
      | Sum.inr (Sum.inr u) => Sum.inr (code p f (Sum.inl ()) u) }

end Cmd
end ExactDerandomization.Counter

end

section

namespace ExactDerandomization.Counter

abbrev High0 (a : Store) (l : ℕ) := ∀ i, l ≤ i → a i=0
abbrev put (a : Store) (i v : ℕ) : Store := fun j => if i=j then v else a j

@[simp] lemma put_self (a i v) : put a i v i = v := by simp [put]
@[simp] lemma put_ne (a i v j) (e : i≠j) : put a i v j = a j := by simp [put,e]
@[simp] lemma put_same (a i) : put a i (a i) = a := by funext j; by_cases i=j <;> simp_all
@[simp] lemma put_over (a i v w) : put (put a i v) i w = put a i w := by
  funext j; by_cases i=j <;> simp_all
lemma put_swap (a i j v w) (e : i≠j) :
    put (put a i v) j w = put (put a j w) i v := by
  funext r
  by_cases i=r <;> by_cases j=r <;> simp_all

lemma put_fit {a k v} (i) (h : Fit a k) (hv : v<k) : Fit (put a i v) k := by
  intro j; by_cases i=j <;> simp_all [Fit]
lemma put_high0 {a i l} (v) (h : High0 a l) (hi : i<l) : High0 (put a i v) l := by
  intro j hj; rw [put_ne _ _ _ _ (by omega)]; exact h _ hj
lemma tweak_put (a i d) : tweak a i d = put a i (ch d (a i)) := by
  funext j; by_cases i=j <;> simp_all

abbrev Tr := Word → Store → Store

/-- Counter program transformations, correctness with initial certified
zeros available FROM threshold l onwards. l is quantified: we can
request a program with the scratch moved out to make room. d bounds
all counters throughout simultaneously. -/
def Room (f : Tr) (l : ℕ) : Prop :=
  ∃ p : Cmd, ∃ d : ℕ, 0<d ∧ ∀ x a B, x.length+2≤B → High0 a l →
     Fit a B → Cmd.Run x (B^d) p a (f x a) ∧ High0 (f x a) l

def Op (f : Tr) : Prop := ∃ l, ∀ r, l ≤ r → Room f r

lemma fit_mono {a k l} (h : Fit a k) (hl : k≤l) : Fit a l := fun i => lt_of_lt_of_le (h i) hl
lemma high_mono {a k l} (h : High0 a k) (hl : k≤l) : High0 a l :=
  fun i hi => h i (le_trans hl hi)
lemma self_pow {B d : ℕ} (hp : 0<B) (hd : 0<d) : B≤B^d :=
  calc B = B^1 := by simp
       _ ≤ B^d := Nat.pow_le_pow_right hp hd

lemma Op.trans {f g : Tr} (h : Op f) (e : Op g) : Op (fun x a => g x (f x a)) := by
  obtain ⟨k,h⟩ := h; obtain ⟨l,e⟩ := e
  refine ⟨k+l,fun r hr => ?_⟩
  obtain ⟨p,d,hd,h⟩ := h r (by omega)
  obtain ⟨q,D,hD,e⟩ := e r (by omega)
  refine ⟨.seq p q,d*D,by positivity,fun x a B hB hh hf => ?_⟩
  obtain ⟨hp, hz⟩ := h x a B hB hh hf
  have hB2 := self_pow (B:=B) (by omega) hd
  obtain ⟨hq,hzq⟩ := e x _ (B^d) (le_trans hB hB2) hz hp.fits.2
  rw [pow_mul]
  exact ⟨.seq (hp.mono (self_pow (by omega) hD)) hq,hzq⟩

lemma Op.hide {f : Tr}
    (h : ∃ k, ∀ l, k≤l → ∃ g : Tr, Op g ∧
       ∀ x a, High0 a l → f x a = g x a ∧ High0 (f x a) l) : Op f := by
  obtain ⟨k,h⟩ := h
  refine ⟨k, fun l hl => ?_⟩
  obtain ⟨g,⟨t,ht⟩,he⟩ := h l hl
  obtain ⟨p,d,hd,hg⟩ := ht (t+l) (by omega)
  refine ⟨p,d,hd,fun x a B hB hh hf => ⟨?_, (he _ _ hh).2⟩⟩
  rw [(he _ _ hh).1]
  exact (hg _ _ _ hB (high_mono hh (by omega)) hf).1

lemma Op.atom (i d) : Op (fun _x a => put a i (ch d (a i))) := by
  refine ⟨i+1,fun l hl => ⟨.atom i d,2,by decide,fun x a B hb hh hf => ?_⟩⟩
  have e : 1<B := by omega
  have eb : B<B^2 := by nlinarith
  have ha := fit_mono hf (le_of_lt eb)
  have hi := hf i
  refine ⟨.atom (tweak_put ..) ha (put_fit _ ha ?_), put_high0 _ hh (by omega)⟩
  cases d <;> dsimp [ch] <;> omega

lemma Op.identity : Op (fun _ a=>a) := by simpa [ch] using Op.atom 0 .stay

lemma Op.inc (i) : Op (fun _ a=>put a i (a i+1)) := Op.atom i .right
lemma Op.dec (i) : Op (fun _ a=>put a i (a i-1)) := Op.atom i .left

lemma Op.bif {f g : Tr} (i) (t : InputSymbol → Bool) (h : Op f) (e : Op g) :
    Op (fun x a => if t (scan x (a i)) then f x a else g x a) := by
  obtain ⟨kf,h⟩ := h
  obtain ⟨kg,e⟩ := e
  refine ⟨kf+kg, fun r hr => ?_⟩
  obtain ⟨p,d,hd,h⟩ := h r (by omega)
  obtain ⟨q,D,hD,e⟩ := e r (by omega)
  refine ⟨.bif i t p q,d+D,by omega,fun x a B hb hh hf => ?_⟩
  simp only []
  split
  · rename_i htest; obtain ⟨he,he'⟩ := h x a B hb hh hf
    exact ⟨.yes htest (he.mono (Nat.pow_le_pow_right (by omega) (by omega))),he'⟩
  · rename_i htest; obtain ⟨he,he'⟩ := e x a B hb hh hf
    exact ⟨.no (Bool.eq_false_iff.mpr htest) (he.mono
       (Nat.pow_le_pow_right (by omega) (by omega))),he'⟩

/-- Iterate transformation while condition true, supplied sequence of finite
states proves termination and the two bounds on the trajectory. -/
lemma Op.loop {f g : Tr} (i) (t : InputSymbol → Bool) (h : Op f)
    (e : ∃ k, ∀ l, k≤l → ∃ d : ℕ, 0<d ∧ ∀ x a B, x.length+2≤B →
       High0 a l → Fit a B → ∃ (n : ℕ) (r : ℕ → Store),
       r 0=a ∧ (∀ j, j≤n → High0 (r j) l ∧ Fit (r j) (B^d)) ∧
       (∀ j, j<n → Cmd.cond i t x (r j)=true ∧ r (j+1) = f x (r j)) ∧
       Cmd.cond i t x (r n)=false ∧ g x a=r n) :
    Op g := by
  obtain ⟨k,h⟩ := h
  obtain ⟨K,e⟩ := e
  refine ⟨k+K,fun l hl => ?_⟩
  obtain ⟨p,D,hD,h⟩ := h l (by omega)
  obtain ⟨d,hd,e⟩ := e l (by omega)
  refine ⟨.loop i t p,d*D,by positivity,fun x a B hB hh hf => ?_⟩
  obtain ⟨n,r,h0,hk,hj,hn,rn⟩ := e x a B hB hh hf
  have hp : 0<B := by omega
  have hu := self_pow hp hd
  have hs (j) (e : j≤n) : Cmd.Run x ((B^d)^D) (.loop i t p) (r j) (r n) := by
    induction e using Nat.decreasingInduction with
    | self => exact .endLoop hn (fit_mono (hk n le_rfl).2 (self_pow (by positivity) hD))
    | of_succ j ej ih =>
      obtain ⟨ht,he'⟩ := hj j ej
      refine .iter ht ?_ ih
      rw [he']; exact (h x _ (B^d) (le_trans hB hu) (hk j (by omega)).1 (hk j (by omega)).2).1
  rw [rn, ← h0, pow_mul]
  exact ⟨hs 0 n.zero_le,(hk n le_rfl).1⟩

def nz (s : InputSymbol) : Bool := decide (s ≠ .leftMarker)

@[simp] lemma cond_nz (x : Word) (i a) : Cmd.cond i nz x a = decide (a i≠0) := by
  simp [Cmd.cond,nz,scan_is_zero]

lemma Op.zero (i : ℕ) : Op (fun _ a=>put a i 0) := by
  refine Op.loop i nz (Op.dec i) ⟨i+1,fun l hl=>⟨1,by omega,fun x a B hB hh hf =>
    ⟨a i, fun j => put a i (a i-j), by simp, fun j hj=>?_,fun j hj=>?_,by simp,by simp⟩⟩⟩
  · exact ⟨put_high0 _ hh (by omega), put_fit _ (by simpa using hf) (by
      have := hf i; simp; omega)⟩
  · simp only [cond_nz, put_self, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not,
      put_over]
    constructor
    · omega
    · congr 1

lemma sum_lt_cube {B a b : ℕ} (hb : 1<B) (ha : a<B) (h : b<B) : a+b<B^2 := by
  nlinarith

lemma Op.send (s i : ℕ) (e : s≠i) :
    Op (fun _ a => put (put a s 0) i (a i+a s)) := by
  refine Op.loop s nz ((Op.dec s).trans (Op.inc i)) ⟨s+i+1,fun l hl =>
   ⟨2,by omega,fun x a B hB hh hf =>
    ⟨a s,fun j=>put (put a s (a s-j)) i (a i+j),?_,fun j hj=>?_,fun j hj=>?_,?_,by simp⟩⟩⟩
  · simp
  · have hd := self_pow (B:=B) (by omega) (show 0<2 by decide)
    have hs := hf s
    exact ⟨put_high0 _ (put_high0 _ hh (by omega)) (by omega),
      put_fit _ (put_fit _ (fit_mono hf hd) (by omega))
        (sum_lt_cube (by omega) (hf _) (by omega))⟩
  · have ex : i≠s := Ne.symm e
    simp only [cond_nz, ne_eq, put_ne _ _ _ _ ex, put_ne _ _ _ _ e, put_self, decide_not,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · omega
    · funext v; by_cases i=v <;> by_cases s=v <;> simp_all [put] <;> omega
  · simp [Ne.symm e]

lemma Op.sendTwo (s i j : ℕ) (e : s≠i) (h : s≠j) (g : i≠j) :
    Op (fun _ a => put (put (put a s 0) i (a i+a s)) j (a j+a s)) := by
  refine Op.loop s nz (((Op.dec s).trans (Op.inc i)).trans (Op.inc j))
   ⟨s+i+j+1,fun l hl =>
   ⟨2,by omega,fun x a B hB hh hf =>
    ⟨a s,fun t=>put (put (put a s (a s-t)) i (a i+t)) j (a j+t),?_,
      fun t ht=>?_,fun t ht=>?_,?_,by simp⟩⟩⟩
  · funext v; by_cases i=v <;> by_cases s=v <;> by_cases j=v <;> simp_all
  · have hd := self_pow (B:=B) (by omega) (show 0<2 by decide)
    have hs := hf s
    exact ⟨put_high0 _ (put_high0 _ (put_high0 _ hh (by omega)) (by omega)) (by omega),
      put_fit _ (put_fit _ (put_fit _ (fit_mono hf hd) (by omega))
        (sum_lt_cube (by omega) (hf _) (by omega)))
        (sum_lt_cube (by omega) (hf _) (by omega))⟩
  · have es : i≠s := Ne.symm e
    have hs : j≠s := Ne.symm h
    have gs : j≠i := Ne.symm g
    constructor
    · simp [es, hs]; omega
    · funext v; by_cases i=v <;> by_cases s=v <;> by_cases j=v <;> simp_all [put] <;> omega
  · simp [Ne.symm e, Ne.symm h]

lemma Op.copy (i j : ℕ) : Op (fun _ a=>put a j (a i)) := by
  by_cases h : i=j
  · subst j; simpa using identity
  refine Op.hide ⟨i+j+1, fun l hl => ⟨_,
    ((Op.zero j).trans (Op.sendTwo i j l h (by omega) (by omega))).trans
        (Op.send l i (by omega)),fun x a ha => ?_⟩⟩
  refine ⟨?_, put_high0 _ ha (by omega)⟩
  have h1 : l≠i := by omega
  have h2 : l≠j := by omega
  have ha := ha l le_rfl
  funext v
  by_cases i=v <;> by_cases j=v <;> by_cases l=v <;> simp_all [put]; grind

end ExactDerandomization.Counter

end

section

/-! Closure layer: symbolic natural-valued expressions evaluable by a
polynomial-magnitude counter program. Locality binds the expression to finitely
many arguments so scratch registers can be hidden. -/

namespace ExactDerandomization.Counter

abbrev NE := Word → Store → ℕ

abbrev Agree (l : ℕ) (a b : Store) := ∀ i, i<l → a i=b i
lemma Agree.mono {l s a b} (h : Agree l a b) (e : s≤l) : Agree s a b :=
  fun i hi => h i (lt_of_lt_of_le hi e)
lemma Agree.put {l a b i} (v) (h : Agree l a b) (e : l ≤ i) :
    Agree l a (Counter.put b i v) :=
  fun j hj => by rw [put_ne _ _ _ j (by omega),h j hj]

abbrev Local (e : NE) := ∃ k, ∀ x a b, Agree k a b → e x a = e x b
abbrev setE (e : NE) (i : ℕ) : Tr := fun x a => put a i (e x a)
def E (e : NE) := Local e ∧ ∀ i, Op (setE e i)

lemma E.bound {f : NE} (h : E f) :
    ∃ d : ℕ, 0<d ∧ ∀ x a B, x.length+2≤B → Fit a B → f x a < B^d := by
  obtain ⟨⟨k,h⟩,hf⟩ := h
  obtain ⟨l,e⟩ := hf 0
  obtain ⟨p,d,hd,e⟩ := e (k+l+1) (by omega)
  refine ⟨d,hd,fun x a B hB ha => ?_⟩
  let r : Store := fun i => if i<k then a i else 0
  have hh : Agree k a r := fun i hi => by simp [r,hi]
  have hr : High0 r (k+l+1) := fun i hi => by simp [r,show ¬i<k by omega]
  have hk : Fit r B := by
    intro i; dsimp [r]; split
    · apply ha
    · omega
  rw [h x a r hh]; simpa [setE] using ((e x r B hB hr hk).1.fits.2 0)

lemma E.var (i : ℕ) : E (fun _ a=>a i) := ⟨⟨i+1,fun x a b e=>e i (by omega)⟩,Op.copy i⟩

lemma E.succ {f : NE} (h : E f) : E (fun x a=>f x a+1) := by
  obtain ⟨⟨k,h⟩,hf⟩ := h
  exact ⟨⟨k,fun x a b he => by simp only [h x _ _ he]⟩,fun i=> by
    simpa [setE] using (hf i).trans (Op.inc i)⟩

lemma E.pred {f : NE} (h : E f) : E (fun x a=>f x a-1) := by
  obtain ⟨⟨k,h⟩,hf⟩ := h
  exact ⟨⟨k,fun x a b he => by simp only [h x _ _ he]⟩,fun i=> by
    simpa [setE] using (hf i).trans (Op.dec i)⟩

lemma E.const (a : ℕ) : E (fun _ _=>a) := by
  induction a with
  | zero => exact ⟨⟨0,fun _ _ _ _=>rfl⟩,Op.zero⟩
  | succ a ih => exact E.succ ih

lemma put_restore (a : Store) (i j v u : ℕ) (h : i≠j) :
    put (put (put a i v) j u) i (a i) = put a j u := by rw [put_swap a i j _ _ h,put_over,
       ← put_ne a j u i (Ne.symm h), put_same]

lemma E.bif {g f e : NE} (p : InputSymbol → Bool) (hg : E g) (hf : E f) (he : E e) :
    E (fun x a=> if p (scan x (g x a)) then f x a else e x a) := by
  obtain ⟨⟨kG,hg⟩,gp⟩ := hg
  obtain ⟨⟨kF,hf⟩,fp⟩ := hf
  obtain ⟨⟨kE,he⟩,ep⟩ := he
  refine ⟨⟨kG+kE+kF,fun x a b h => by
    simp only [he x a b (h.mono (by omega)),hf x a b (h.mono (by omega)),hg x a b (h.mono (by omega))]⟩,
    fun i=>?_⟩
  apply Op.hide
  refine ⟨kE+kF+i+1,fun l hl => ⟨_,
    ((gp l).trans (Op.bif l p (fp i) (ep i))).trans (Op.zero l),fun x a hh => ?_⟩⟩
  refine ⟨?_, put_high0 _ hh (by omega)⟩
  simp only [setE, put_self]
  have hs (k') (hk : k'≤l) : Agree k' a (put a l (g x a)) :=
    Agree.put _ (fun _ _ => rfl) hk
  rw [← he x _ _ (hs _ (by omega)),← hf x _ _ (hs _ (by omega))]
  split <;> rw [← hh l le_rfl, put_restore a l i _ _ (by omega)]

lemma E.ite {g f e : NE} (hg : E g) (hf : E f) (he : E e) :
    E (fun x a => if g x a=0 then f x a else e x a) := by
  simpa [scan_is_zero] using E.bif (fun s=>decide (s=.leftMarker)) hg hf he

/-- Synthetic state trajectory. Like Op.loop, but allows loop valid just
between a setup and teardown block, for one requested room. -/
lemma drive {beg step done ans : Tr} (l i : ℕ) (t : InputSymbol → Bool)
    (hg : Op beg) (hf : Op step) (hj : Op done)
    (h : ∃ (u d : ℕ), 0<d ∧ ∀ x a B, x.length+2≤B →
       High0 a l → Fit a B → ∃ (n : ℕ) (r : ℕ → Store),
       r 0=beg x a ∧ (∀ j, j≤n → High0 (r j) u ∧ Fit (r j) (B^d)) ∧
       (∀ j, j<n → Cmd.cond i t x (r j)=true ∧ r (j+1) = step x (r j)) ∧
       Cmd.cond i t x (r n)=false ∧ ans x a=done x (r n) ∧ High0 (ans x a) l) :
    Room ans l := by
  obtain ⟨u,d,hd,h⟩ := h
  obtain ⟨g,hg⟩ := hg; obtain ⟨f,hf⟩ := hf; obtain ⟨j,hj⟩ := hj
  let v := g+f+j+u+l
  obtain ⟨pg,dg,eg,hg⟩ := hg v (by dsimp [v]; omega)
  obtain ⟨pf,df,ef,hf⟩ := hf v (by dsimp [v]; omega)
  obtain ⟨pj,dj,ej,hj⟩ := hj v (by dsimp [v]; omega)
  let N := dg + d*(df+dj)
  refine ⟨.seq pg (.seq (.loop i t pf) pj), N, show 0<N by dsimp [N] <;> positivity,
        fun x a B he ha heB => ?_⟩
  have hk0 : l ≤ v := by dsimp [v]; omega
  obtain ⟨n,r,h0,hk,hr,hn,hy,he'⟩ := h x a B he ha heB
  have hB : 0<B := by omega
  have hu := self_pow hB hd
  have le {t : ℕ} (e : t≤N) := Nat.pow_le_pow_right hB e
  have hvf : (B^d)^df≤B^N := by
    rw [← pow_mul]
    exact le (by dsimp [N]; rw [mul_add]; omega)
  have hvj : (B^d)^dj≤B^N := by
    rw [← pow_mul]
    exact le (by dsimp [N]; rw [mul_add]; omega)
  have hh (j) (h : j≤n) := high_mono (hk j h).1 (show u ≤ v by dsimp [v]; omega)
  have heq (j) (e : j≤n) : Cmd.Run x (B^N) (.loop i t pf) (r j) (r n) := by
    induction e using Nat.decreasingInduction with
    | self => exact .endLoop hn (fit_mono (fit_mono (hk n le_rfl).2
                    (self_pow (by positivity) ej)) hvj)
    | of_succ j e ih =>
      obtain ⟨ht,ea⟩ := hr j e
      refine .iter ht ?_ ih
      rw [ea]
      exact ((hf x _ (B^d) (le_trans he hu) (hh j (by omega))
               (hk j (by omega)).2).1).mono hvf
  refine ⟨?_,he'⟩
  rw [hy]
  refine .seq ?_ (.seq (heq 0 n.zero_le) ?_)
  · rw [h0]
    exact ((hg x a B he (high_mono ha hk0) heB).1).mono (le (by dsimp [N]; omega))
  · exact ((hj x _ (B^d) (le_trans he hu) (hh n le_rfl)
          (hk n le_rfl).2).1).mono hvj

/-- Fold counting up. -/
def forNat {α : Type} (f : ℕ → α → α) (z : α) : ℕ → α
  | 0 => z
  | k+1 => f k (forNat f z k)

lemma E.iterate (f : Word → Store → ℕ → ℕ → ℕ) (n z : NE)
    (hf : ∀ g j, E g → E j → E (fun x a => f x a (g x a) (j x a)))
    (hn : E n) (hz : E z)
    (hloc : ∃ k, ∀ x a b, Agree k a b → f x a=f x b)
    (hb : ∃ d, 0<d ∧ ∀ x a B, x.length+2≤B → Fit a B →
          ∀ j≤ n x a, forNat (f x a) (z x a) j <B^d) :
    E (fun x a=> forNat (f x a) (z x a) (n x a)) := by
  have nk := hn.bound
  obtain ⟨⟨ln,hn⟩,en⟩ := hn
  obtain ⟨⟨lz,hz⟩,ez⟩ := hz
  obtain ⟨lf,hl⟩ := hloc
  let k := ln+lz+lf
  have hk : ln≤k ∧ lz≤k ∧ lf≤k := by dsimp [k]; omega
  refine ⟨⟨k,fun x a b e=> by
    simp only [hn x a b (e.mono hk.1),hz x a b (e.mono hk.2.1),hl x a b (e.mono hk.2.2)]⟩,
    fun i => ⟨k+i+1, fun l hh=>?_⟩⟩
  let g := l
  let s := l+1
  let u := l+2
  have ei : i<l := by omega
  have hu : s=l+1 ∧ g=l ∧ u=l+2 := ⟨rfl,rfl,rfl⟩
  let start : Tr := fun x a=> setE n s x (setE z g x a)
  let loopf : NE := fun x a=> f x a (a u) (a g)
  let next : Tr := fun x a=>
    let r := setE loopf g x a
    let t := put r u (r u+1)
    put t s (t s-1)
  let done : Tr := fun _ a=> put (put (put a i (a g)) g 0) u 0
  refine drive (beg:=start) (step:=next) (done:=done) l s nz
     ((ez g).trans (en s))
     ((((hf _ _ (E.var u) (E.var g)).2 g).trans (Op.inc u)).trans (Op.dec s))
     (((Op.copy g i).trans (Op.zero g)).trans (Op.zero u)) ?_
  obtain ⟨dn,hdn,nb⟩ := nk
  obtain ⟨dj,hdj,hb⟩ := hb
  refine ⟨l+3,dn+dj,by omega,fun x a B he ha hfit=>?_⟩
  let v := n x a
  let w := forNat (f x a) (z x a)
  let r (j) := put (put (put a g (w j)) s (v-j)) u j
  have es : g≠s := by omega
  have eg : g≠u := by omega
  have eus : s≠u := by omega
  have heq (j) : Agree k a (r j) :=
     Agree.put _ (Agree.put _ (Agree.put _ (fun _ _=>rfl) (by omega)) (by omega)) (by omega)
  have hag := ha g (by omega)
  have has := ha s (by omega)
  have hau := ha u (by omega)
  have hr0 (j) : r j g = w j := by simp [r,Ne.symm es,Ne.symm eg]
  have hr1 (j) : r j s = v-j := by simp [r,Ne.symm eus]
  have hr2 (j) : r j u = j := by simp [r]
  refine ⟨v,r,?_,fun j h=>?_,fun j h=>?_,by simp [cond_nz,hr1],?_,
     put_high0 _ ha ei⟩
  · have H := hn x a (put a g (z x a)) (Agree.put _ (fun _ _=>rfl) (by omega))
    dsimp only [start,r,w,forNat,setE]
    rw [← H]
    funext j
    by_cases u=j
    · subst j; simp [put,hau,eus,eg]
    · rename_i e; simp [put,e,v]
  · have hB : 0<B := by omega
    have hi := self_pow hB hdn
    have hd : B^dn≤B^(dn+dj) := Nat.pow_le_pow_right hB (by omega)
    have hj : B^dj≤B^(dn+dj) := Nat.pow_le_pow_right hB (by omega)
    have hv : v<B^dn := nb _ _ _ he hfit
    exact ⟨put_high0 _ (put_high0 _ (put_high0 _ (high_mono ha (by omega))
        (by omega)) (by omega)) (by omega),
      put_fit _ (put_fit _ (put_fit _ (fit_mono hfit (le_trans hi hd))
              (lt_of_lt_of_le (hb _ _ _ he hfit j h) hj)) (by omega))
        (by omega)⟩
  · refine ⟨by simp [cond_nz,hr1]; omega,?_⟩
    have hs : loopf x (r j)=w (j+1) := by
      dsimp only [loopf]
      rw [hr2,hr0,← hl x a _ ((heq j).mono hk.2.2)]
      rfl
    dsimp only [next,setE]
    rw [hs, put_ne _ _ _ u eg,hr2,put_ne _ _ _ s (Ne.symm eus),
        put_ne _ _ _ s es,hr1]
    funext m
    by_cases m1 : g=m
    · subst m; simp [Ne.symm eg, Ne.symm es,r]
    by_cases m2 : s=m
    · subst m; simp [Ne.symm eus, r]; try omega
    by_cases m3 : u=m
    · subst m; simp [eus,r]
    simp [r,m1,m2,m3]
  · dsimp only [done,setE]; rw [hr0]
    funext m
    by_cases m1 : g=m
    · subst m; simp [show i≠g by omega, hag,Ne.symm eg]
    by_cases m2 : u=m
    · subst m; simp [show i≠u by omega, hau]
    by_cases m3 : s=m
    · subst m; simp [show i≠s by omega, has,es,Ne.symm eus,r]
    by_cases m4 : i=m
    · subst m; simp [m1,m2,w,v]
    simp [m1,m2,m3,m4,r]

end ExactDerandomization.Counter

end

section

namespace ExactDerandomization.Counter

namespace E

lemma plus_sum {u v p q B d e : ℕ} (hu : u<B^d) (hv : v<B^e)
    (hp : p≤u) (hq : q≤v) (hb : 2≤B) : p+q<B^(d+e+1) := by
  have hx := Nat.pow_le_pow_right (show 0<B by omega) (show d≤d+e by omega)
  have hy := Nat.pow_le_pow_right (show 0<B by omega) (show e≤d+e by omega)
  rw [pow_succ]
  nlinarith

lemma addIter (a b : ℕ) : forNat (fun _ v=>v+1) a b = a+b := by
  induction b <;> simp_all [forNat, Nat.add_assoc]

lemma subIter (a b : ℕ) : forNat (fun _ v=>v-1) a b = a-b := by
  induction b <;> simp_all [forNat, Nat.sub_sub]

lemma mulIter (a b : ℕ) : forNat (fun _ v=>v+a) 0 b = a*b := by
  induction b <;> simp_all [forNat, Nat.mul_add]

variable {f g m r : NE}

lemma add (h : E f) (e : E g) : E (fun x a=> f x a + g x a) := by
  have H := E.iterate (fun _ _ _ v=>v+1) g f (fun _ _ _ e=> e.succ)
      e h ⟨0,fun _ _ _ _=>rfl⟩ (by
        obtain ⟨d,hd,h⟩ := h.bound; obtain ⟨D,hD,e⟩ := e.bound
        refine ⟨d+D+1,by omega,fun x a B hB ha j hj => ?_⟩
        rw [addIter]
        exact plus_sum (h _ _ _ hB ha) (e _ _ _ hB ha) le_rfl hj (by omega))
  simpa only [addIter] using H

lemma sub (h : E f) (e : E g) : E (fun x a=> f x a - g x a) := by
  have H := E.iterate (fun _ _ _ v=>v-1) g f (fun _ _ _ e=> e.pred) e h
      ⟨0,fun _ _ _ _=>rfl⟩ (by
        obtain ⟨d,hd,h⟩ := h.bound
        refine ⟨d,hd,fun x a B hB ha j hj => ?_⟩
        rw [subIter]
        exact lt_of_le_of_lt (Nat.sub_le _ _) (h _ _ _ hB ha))
  simpa only [subIter] using H

lemma mul (h : E f) (e : E g) : E (fun x a=> f x a * g x a) := by
  have H := E.iterate (fun x a _ v=>v+f x a) g (fun _ _=>0) (fun _ _ _ t=>t.add h)
      e (E.const 0) (by
        obtain ⟨k,h⟩ := h.1
        exact ⟨k,fun x a b hab=> by simp only [h x a b hab]⟩) (by
        obtain ⟨d,hd,h⟩ := h.bound; obtain ⟨D,hD,e⟩ := e.bound
        refine ⟨d+D,by omega,fun x a B hB ha j hj => ?_⟩
        simp only [mulIter,pow_add]
        have hh := e _ _ _ hB ha
        exact Nat.mul_lt_mul_of_lt_of_lt (h x a B hB ha) (lt_of_le_of_lt hj hh))
  simpa only [mulIter] using H

lemma pow_const (h : E f) (d : ℕ) : E (fun x a=> (f x a)^d) := by
  induction d with
  | zero => simpa using E.const 1
  | succ d e => simpa [pow_succ] using E.mul e h

lemma ite_le (h : E f) (e : E g) (s : E m) (t : E r) :
    E (fun x a => if f x a ≤ g x a then m x a else r x a) := by
  simpa only [Nat.sub_eq_zero_iff_le] using (h.sub e).ite s t

lemma ite_lt (h : E f) (e : E g) (s : E m) (t : E r) :
    E (fun x a => if f x a < g x a then m x a else r x a) :=
  ite_le (h.succ) e s t

lemma minE (h : E f) (e : E g) : E (fun x a => min (f x a) (g x a)) := by
  simpa only [min_def] using ite_le h e h e

lemma scan_right (x : Word) (m : ℕ) : scan x m = .rightMarker ↔ x.length < m := by
  unfold scan
  split <;> simp <;> omega

lemma length : E (fun x _ => x.length) := by
  let f (i) : Tr := fun x a => put a i (max (a i) (x.length+1))
  have hs (i : ℕ) : Op (f i) := by
    let t := fun s : InputSymbol => decide (s≠.rightMarker)
    apply Op.loop i t (Op.inc i)
    refine ⟨i+1,fun l hl=>⟨1,by decide,fun x a B hB hh hf=> ?_⟩⟩
    refine ⟨x.length+1-a i, fun j=>put a i (a i+j),by simp,fun j hj=>?_,
      fun j hj=>?_,?_,?_⟩
    · exact ⟨put_high0 _ hh (by omega),put_fit _ (by simpa using hf)
              (by have := hf i; simp; omega)⟩
    · simp [Cmd.cond,t,scan_right,Nat.add_assoc]; omega
    · simp [Cmd.cond,t,scan_right]; omega
    · dsimp [f]; congr 1; omega
  refine ⟨⟨0,fun _ _ _ _=>rfl⟩,fun i=>?_⟩
  simpa [setE,f] using (((Op.zero i).trans (hs i)).trans (Op.dec i))

lemma ite_eq (h : E f) (e : E g) (s : E m) (t : E r) :
    E (fun x a => if f x a = g x a then m x a else r x a) := by
  have H := ite_le h e (ite_le e h s t) t
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  grind

lemma powStep (a b c : ℕ) :
    forNat (fun _ v=> min c (v*a)) (min c 1) b = min c (a^b) := by
  induction b with
  | zero => simp [forNat]
  | succ b ih =>
    simp only [forNat, ih, pow_succ]
    by_cases h : c ≤ a^b
    · rw [min_eq_left h]
      match a with
      | 0 => simp
      | a+1 =>
        have e : c ≤ c*(a+1) := by nlinarith
        have g : c ≤ (a+1)^b*(a+1) :=
           le_trans e (Nat.mul_le_mul_right (a+1) h)
        simp [e,g]
    · rw [min_eq_right (show a^b ≤ c by omega)]

lemma capPow (h : E f) (e : E g) (s : E m) :
    E (fun x a => min (m x a) ((f x a)^(g x a))) := by
  have H := E.iterate (fun x a _ v=>min (m x a) (v*f x a)) g
    (fun x a=> min (m x a) 1) (fun _ _ _ u=>s.minE (u.mul h))
    e (s.minE (E.const 1)) (by
      obtain ⟨k,h⟩ := h.1; obtain ⟨l,s⟩ := s.1
      exact ⟨k+l,fun x a b e=> by
        simp only [h x a b (e.mono (by omega)),s x a b (e.mono (by omega))]⟩) (by
      obtain ⟨d,hd,s⟩ := s.bound
      refine ⟨d,hd,fun x a B hB ha j _=>?_⟩
      simpa only [powStep] using
        lt_of_le_of_lt (min_le_left (m x a) ((f x a)^j)) (s x a B hB ha))
  simpa only [powStep] using H

lemma searchDiv (a b n : ℕ) :
    forNat (fun j v=> if b=0 then 0 else if (j+1)*b≤a then j+1 else v)
       0 n = min n (a/b) := by
  induction n with
  | zero => simp [forNat]
  | succ n ih =>
    simp only [forNat,ih]
    by_cases h : b=0
    · simp [h]
    rw [ite_eq_right h]
    have H := Nat.le_div_iff_mul_le (x:=n+1) (y:=a) (show 0<b by omega)
    split <;> omega

lemma div (h : E f) (e : E g) : E (fun x a=> f x a / g x a) := by
  let q x a (j v : ℕ) := if g x a = 0 then 0 else if (j+1)*g x a ≤ f x a then j+1 else v
  have H := E.iterate q f (fun _ _=>0) (fun _ _ j v=>e.ite (E.const 0)
    (((j.succ).mul e).ite_le h j.succ v))
    h (E.const 0) (by
      obtain ⟨k,h⟩ := h.1; obtain ⟨l,e⟩ := e.1
      exact ⟨k+l,fun x a b t=> by
        simp only [q,h x a b (t.mono (by omega)),e x a b (t.mono (by omega))]⟩) (by
      obtain ⟨d,hd,h⟩ := h.bound
      refine ⟨d,hd,fun x a B hB ha j hj=>?_⟩
      simp only [q,searchDiv]
      exact lt_of_le_of_lt (le_trans (min_le_left _ _) hj) (h _ _ _ hB ha))
  simpa only [q, searchDiv, min_eq_right (Nat.div_le_self ..)] using H

lemma mod (h : E f) (e : E g) : E (fun x a=> f x a % g x a) := by
  convert h.sub (e.mul (h.div e)) using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  have H := Nat.mod_add_div (f x a) (g x a); omega

end E

end ExactDerandomization.Counter

end

section

namespace ExactDerandomization.Counter

variable {S T : Type}

def Pick (f : Word → Store → S) : Prop :=
  ∀ g : S → NE, (∀ s, E (g s)) → E (fun x a=> g (f x a) x a)

lemma Pick.const (s : S) : Pick (fun _ _=>s) := fun _ h=> h s

lemma Pick.bind {f : Word → Store → S} {g : S → Word → Store → T}
    (h : Pick f) (e : ∀ s, Pick (g s)) :
    Pick (fun x a=> g (f x a) x a) := fun _ hk=> h _ (fun s=>e s _ hk)

lemma Pick.map {f : Word → Store → S} (h : Pick f) (g : S → T) :
    Pick (fun x a=> g (f x a)) := h.bind (g:=fun s _ _=>g s) (fun _=>Pick.const _)

lemma Pick.ite {f : Word → Store → Bool} (h : Pick f) {s t : NE} (e : E s) (g : E t) :
    E (fun x a=> if f x a then s x a else t x a) := by
  apply h (fun b x a=> if b then s x a else t x a); intro b
  cases b
  · simpa using g
  · simpa using e

lemma Pick.test_lt {f g : NE} (e : E f) (h : E g) :
    Pick (fun x a=> decide (f x a<g x a)) := by
  intro s H
  convert e.ite_lt h (H true) (H false) using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  by_cases he : f x a<g x a <;> simp [he]

lemma Pick.test_eq {f g : NE} (e : E f) (h : E g) :
    Pick (fun x a=> decide (f x a=g x a)) := by
  intro s H
  convert e.ite_eq h (H true) (H false) using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  by_cases f x a=g x a <;> simp_all

lemma Pick.and {s t : Word → Store → Bool} (e : Pick s) (h : Pick t) :
    Pick (fun x a=> s x a && t x a) := by
  refine e.bind (g:=fun b x a=> b && t x a) (fun b=> h.map (fun u=> b&&u))

lemma Pick.tuple {n} {f : Word → Store → Fin n → S}
    (h : ∀ i, Pick (fun x a=> f x a i)) : Pick f := by
  induction n with
  | zero =>
    intro g hg
    convert hg (fun i=>Fin.elim0 i) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; congr 2; exact funext (fun i=>Fin.elim0 i)
  | succ n ih =>
    let p := fun x a (i : Fin n)=> f x a i.succ
    have hp : Pick p := ih (fun i=>h i.succ)
    convert (h 0).bind (g:=fun s x a=> Fin.cons (α:=fun _ : Fin (n+1) => S) s (p x a)) (fun s => hp.map
      (fun g : Fin n → S => Fin.cons (α:=fun _ : Fin (n+1) => S) s g)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a i
    refine Fin.cases ?_ ?_ i <;> simp [p]

lemma Pick.pos {n} {f : Word → Store → Fin n} (e : E fun x a => (f x a).val) :
    Pick f := by
  classical
  intro g hg
  have aux (s : Finset (Fin n)) :
      E (fun x a=> if f x a ∈ s then g (f x a) x a else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using E.const 0
    | @insert b s h H =>
      convert e.ite_eq (E.const b.val) (hg b) H using 1
      all_goals try with_reducible_and_instances rfl
      ext x a
      by_cases f x a=b <;> simp_all; grind
  simpa using aux .univ

lemma Pick.read {f : NE} (h : E f) : Pick (fun x a=>scan x (f x a)) := by
  intro g e
  let u := InputSymbol.leftMarker
  let v := InputSymbol.rightMarker
  let b := InputSymbol.bit
  have hz (s : InputSymbol) {i j : NE} (e : E i) (k : E j) := h.bif (fun x=>decide (x=s)) e k
  have H := hz u (e u) (hz v (e v) (hz (b false) (e (b false)) (e (b true))))
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  cases he : scan x (f x a) with
  | leftMarker => simp [he,u]
  | rightMarker => simp [he,u,v]
  | bit i => cases i <;> simp [he,u,v,b]

lemma Pick.all {n} (p : Word → Store → Fin n → Prop) [(x : Word) → (a : Store) → DecidablePred (p x a)]
    (h : ∀ i, Pick (fun x a=> decide (p x a i))) :
    Pick (fun x a=> decide (∀ i, p x a i)) := by
  let f (x a) (i : Fin n) := decide (p x a i)
  have hf : Pick f := Pick.tuple h
  convert hf.map (fun l=> decide (∀ i, l i=true)) using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  simp [f]

end ExactDerandomization.Counter

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RecursivePrograms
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

def lb (x : ℕ) := x.log2+1

lemma lb_pos (x) : 0<lb x := by dsimp [lb]; omega
lemma lb_zero : lb 0=1 := rfl
lemma below (x) : x < 2^lb x := Nat.lt_log2_self
lemma above {x:ℕ} (h:0<x) : 2^(lb x)  ≤  2*x := by
   unfold lb; rw [pow_succ]
   have he : 2^x.log2 ≤ x := Nat.log2_self_le (by omega)
   omega
lemma modest {x k : ℕ} (h:x < 2^k) (e:1 ≤ k) : lb x ≤ k := by
   by_cases hx : x=0
   · simpa [hx,lb_zero]
   by_contra! hh
   have he : lb x ≥ k+1 := by omega
   have ht := le_trans (Nat.pow_le_pow_right (Nat.zero_lt_two) he) (above (x:=x) (by omega))
   rw [pow_succ] at ht
   omega
lemma growing (x : ℕ) : x+1 ≤ 2^x := by
   induction x with
   | zero=> simp
   | succ x ih=> rw [pow_succ]; omega
lemma lb_le_inc (x : ℕ) : lb x ≤ x+1 :=
    modest (lt_of_lt_of_le (show x < (x+1)+1 by omega) (growing _)) (by omega)
lemma lb_mono {x y} (h:x ≤ y) : lb x ≤ lb y:=
   modest (h.trans_lt (below _)) (lb_pos y)
lemma lb_succ (x) : lb (x+1)  ≤  lb x+1 :=
   modest (by have:= below x; rw [pow_succ]; omega) (by omega)
lemma lb_shift (x) : lb (2^x)=x+1 := by
   apply le_antisymm
   · have ht : 0<(2:ℕ)^x := by positivity
     exact modest (by rw [pow_succ]; omega) (by omega)
   by_contra! he
   have hs:=Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two (show lb (2^x) ≤ x by omega)
   have he:=below (2^x); omega

def cord (a s : ℕ) : ℕ := 2^(lb a) * (1+ 2*a +2^(lb a+1)*s)

lemma cord_bounds (a s : ℕ) (hs : 1  ≤  s) :
   2 ^ (lb s-1+(2*lb a+1))  ≤  cord a s ∧ cord a s<2^(lb s+ (2*lb a+1)) := by
   let k:=lb a
   have he1 := (below a)
   have he2 := (below s)
   have he3 : 2^(lb s-1) ≤ s := by
      simp only [lb, Nat.add_sub_cancel]
      exact Nat.log2_self_le (by omega)
   have he4 (i) : 2^(i+(2*k+1)) = 2^k*(2^(k+1)* (2:ℕ)^i) := by
      rw [show i+(2*k+1)=k+((k+1)+i) by omega,pow_add,pow_add]
   change 2^(lb s-1+ (2*k+1))  ≤  2^k*(1+2*a+2^(k+1)*s) ∧
        2^k*(1+2*a+2^(k+1)*s) < 2^(lb s+(2*k+1))
   simp only [he4]
   constructor
   · exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left (2^(k+1)) he3).trans (by omega))
   apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
   have he := Nat.mul_le_mul_left (2^(k+1)) (show s+1  ≤  2^(lb s) from he2)
   change a < 2^k at he1
   nlinarith [pow_succ (2:ℕ) k]

lemma lb_cord (a s : ℕ) (hs : 1  ≤  s) :
   lb (cord a s)=lb s+(2*lb a+1) := by
  obtain ⟨ha,hb⟩:=cord_bounds a s hs
  apply le_antisymm (modest hb (by omega))
  by_contra! h
  have h1:=lb_pos s
  have h2:=Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two
          (show lb (cord a s)  ≤  lb s-1+(2*lb a+1) by omega)
  have he:=below (cord a s)
  omega

lemma cord_fine (a s : ℕ) : s< cord a s ∧ a < cord a s ∧ 1 < cord a s := by
   have h : 2  ≤  2^(lb a):=by
      simpa using Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two (lb_pos a)
   unfold cord; rw [pow_succ]
   have he := Nat.mul_le_mul_right (1+ 2*a +2^lb a*2*s) h
   have hz := Nat.mul_le_mul_right s h
   refine ⟨?_,?_,?_⟩ <;> nlinarith

def discover (x : ℕ) (k : ℕ) : ℕ :=
   forNat (fun j t=> if x % (min (x+1) (2^(j+1)))=0 then j+1 else t) 0 k

def pierce (x : ℕ) := discover x x
def wing (x : ℕ) := min (x+1) (2^pierce x)
def middle (x : ℕ) := x/ wing x /2
def fore (x) := middle x % wing x
def aft (x) := middle x / wing x

lemma pierce_rule (a s : ℕ) : pierce (cord a s)=lb a := by
   let k:=lb a
   let n:=2^k
   let x:=cord a s
   let w:=a+n*s
   have hn : 0<n := by dsimp [n] <;> positivity
   have hx : x = n*(1+2*w) := by simp only [x,w,n,k,cord,pow_succ] <;> ring
   have hh : n  ≤  x := by nlinarith
   have hp (j : ℕ) : x%min (x+1) (2^j)=0 ↔ j ≤ k := by
      by_cases hg : j ≤ k
      · have he : 2^j ∣ x := (pow_dvd_pow _ hg).trans (hx ▸ ⟨_,rfl⟩)
        have ht : 2^j  ≤  x+1 := by
           have h2 : 2^j ≤ n := Nat.pow_le_pow_right Nat.zero_lt_two hg; omega
        simp [hg,ht,Nat.mod_eq_zero_of_dvd he]
      by_cases ho : 2^j  ≤  x+1
      · rw [min_eq_right ho]; refine ⟨fun he=>?_,fun e=>by omega⟩
        have he1:= (pow_dvd_pow 2 (show k+1 ≤ j by omega)).trans (Nat.dvd_of_mod_eq_zero he)
        rw [pow_succ,hx] at he1
        obtain ⟨b,hb⟩:=he1
        change n*(1+2*w)=n*2*b at hb
        rw [mul_assoc] at hb
        have ht := Nat.eq_of_mul_eq_mul_left hn hb
        omega
      rw [min_eq_left (by omega),Nat.mod_eq_of_lt (by omega)]; omega
   have hi (j) : discover x j=min j k := by
      induction j with
      | zero=> simp [discover,forNat]
      | succ j ih=>
         change (if _ then _ else discover x j)=_
         rw [ih]; simp only [hp]
         by_cases he:j+1 ≤ k
         · simp [he]
         have ht:k≤j:=by omega
         simp [he,ht,le_trans ht (show j ≤ j+1 by omega)]
   have hv:=growing k
   change k+1 ≤ n at hv
   exact (hi x).trans (by omega)

@[simp] lemma wing_cord (a s) : wing (cord a s)=2^lb a := by
   rw [wing,pierce_rule, min_eq_right]
   unfold cord
   apply le_trans (show _ ≤ 2^lb a*(1+2*a+ 2^(lb a+1)*s) from ?_) (by omega)
   exact Nat.le_mul_of_pos_right _ (by omega)

lemma middle_cord (a s) : middle (cord a s)=a+2^(lb a)*s := by
   rw [middle,wing_cord,cord,pow_succ]
   rw [Nat.mul_div_cancel_left _ (by positivity)]
   have he : 1+2*a+2^(lb a)*2*s=1+(a+2^(lb a)*s)*2 :=by ring
   rw [he,Nat.add_mul_div_right _ _ (by omega)]
   simp

@[simp] lemma fore_cord (a s) : fore (cord a s)=a := by simp [fore,middle_cord,Nat.mod_eq_of_lt (below a)]
@[simp] lemma aft_cord (a s) : aft (cord a s)=s := by
   rw [aft,middle_cord,wing_cord,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (below a),
       zero_add]

def bead (a b : ℕ) : ℕ := cord a (b+1)
def heed (n : ℕ) := fore n
def readt (n : ℕ) := aft n-1

@[simp] lemma heed_eq (a b) : heed (bead a b)=a := by simp [heed,bead]
@[simp] lemma read_eq (a b) : readt (bead a b)=b := by simp [readt,bead]

lemma bead_small (a b) : lb (bead a b)  ≤  2*lb a + lb b +2 := by
   rw [bead,lb_cord _ _ (by omega)]
   have:= lb_succ b; omega

end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

def hunt (x k : ℕ) := forNat (fun j a=> if min (x+1) (2^(j+1)) ≤ x then j+1 else a) 0 k

lemma under_pow (x j : ℕ) :
    min (x+1) (2^(j+1)) ≤ x ↔ j+1 ≤ x.log2 := by
   by_cases h:x=0
   · subst x
     have hs : 1 ≤ (2:ℕ)^(j+1) := Nat.one_le_pow _ _ (by omega)
     simp [hs]
   have hs : 2^x.log2 ≤ x := Nat.log2_self_le h
   have he := below x
   unfold lb at he
   constructor
   · intro hf; have hl : 2^(j+1) ≤ x:=by omega
     by_contra! hm
     have hg := (Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two (show x.log2+1 ≤ j+1 by omega))
     omega
   intro hh
   have hl : 2^(j+1) ≤ x := le_trans (Nat.pow_le_pow_right Nat.zero_lt_two hh) hs
   omega

lemma found (x k) : hunt x k=min k x.log2 := by
   induction k with
   | zero=> simp [hunt,forNat]
   | succ k ih=>
     change (if _ then _ else hunt x k)=_
     rw [ih]; simp only [under_pow]
     by_cases h:k+1≤x.log2
     · simp [h]
     have he : x.log2≤ k := by omega
     simp [h,he,show x.log2≤ k+1 by omega]

variable {f g : NE}

/-- E calculation of a "current or small index" loop -/
lemma run_huntE (f : NE) (p : ℕ→ℕ→Prop) [(x y : ℕ) → Decidable (p x y)]
    (hp : ∀ {g j:NE}, E g → E j → Counter.Pick (fun x a => decide (p (g x a) (j x a))))
    (h : E f) :
    E (fun x a => forNat
         (fun j v=> if p (f x a) j then j+1 else v) 0 (f x a)) := by
   apply E.iterate (fun x a j v=> if p (f x a) j then j+1 else v) f (fun _ _=>0)
   · intro g j hg he
     simpa only [decide_eq_true_eq] using (hp h hg).ite hg.succ he
   · exact h
   · exact E.const 0
   · obtain ⟨k,h⟩:=h.1; exact ⟨k,fun x a b e=>by rw [h x a b e]⟩
   obtain ⟨d,hp,he⟩:=h.bound
   refine ⟨d,hp,fun x a B hb hs j hj=>?_⟩
   have hl (j) : forNat (fun j v=> if p (f x a) j then j+1 else v) 0 j ≤ j := by
      induction j <;> simp only [forNat]
      · exact le_rfl
      split <;> omega
   exact lt_of_le_of_lt (le_trans (hl j) hj) (he _ _ _ hb hs)

lemma log2E (h:E f) : E (fun x a=> (f x a).log2) := by
   have he (n) : hunt n n=n.log2 := (found n n).trans
     (min_eq_right (by have he:=lb_le_inc n; unfold lb at he; omega))
   simp_rw [← he]
   apply run_huntE _ (fun x j=> min (x+1) (2^(j+1)) ≤ x) _ h
   intro x j hx hj
   have hr := E.capPow (E.const 2) hj.succ hx.succ

   convert Pick.test_eq (hr.sub hx) (E.const 0) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   simp
   omega

lemma lbE (h:E f) : E (fun x a=> lb (f x a)) := (log2E h).succ
lemma digitsE (h:E f) : E (fun x a=> 2^lb (f x a)) := by
   have he(n) : min (2*(n+1)) (2^lb n)=2^lb n := by
      apply min_eq_right
      by_cases h:n=0
      · subst n; simp [lb_zero]
      have he:=above (x:=n) (by omega); omega
   simpa only [he] using E.capPow (E.const 2) (lbE h) ((E.const 2).mul h.succ)

lemma cordE (h:E f) (e:E g) : E (fun x a=> cord (f x a) (g x a)) := by
   unfold cord; simp_rw [pow_succ]
   have ht:=digitsE h
   exact ht.mul (((E.const 1).add ((E.const 2).mul h)).add ((ht.mul (E.const 2)).mul e))
lemma pierceE (h:E f) : E (fun x a=> pierce (f x a)) := by
   apply run_huntE _ (fun x j=> x%min (x+1) (2^(j+1))=0) _ h
   intro x j hx hj
   exact Pick.test_eq (hx.mod (E.capPow (E.const 2) hj.succ hx.succ)) (E.const 0)
lemma wingE (h:E f) : E (fun x a=> wing (f x a)) :=
   E.capPow (E.const 2) (pierceE h) h.succ
lemma middleE (h:E f) : E (fun x a=> middle (f x a)) := (h.div (wingE h)).div (E.const 2)
lemma foreE (h:E f) : E (fun x a=> fore (f x a)) := (middleE h).mod (wingE h)
lemma aftE (h:E f) : E (fun x a=> aft (f x a)) := (middleE h).div (wingE h)

def Uni (f : Word → ℕ → ℕ) := ∀ ⦃g : NE⦄,E g → E fun x a=> f x (g x a)

class Wire (α:Type) where
    enc : α→ℕ
    dec : ℕ→α
    eq : ∀ a,dec (enc a)=a
    tidy : Uni (fun _ i=>enc (dec i))

export Wire (enc dec)

abbrev measure {α} [Wire α] (a : α) := lb (enc a)

instance instWireNat : Wire ℕ := ⟨id,id,fun _=>rfl,fun _ h=>h⟩
lemma enc_nat (n:ℕ) : enc n=n := rfl

instance instWireProd {α β} [Wire α] [Wire β] : Wire (α×β) where
   enc p:= bead (enc p.1) (enc p.2)
   dec i:= (dec (heed i),dec (readt i))
   eq p:= by simp [Wire.eq]
   tidy:= by
     intro g h
     have he:= @Wire.tidy α _
     have ht:= @Wire.tidy β _
     exact cordE (he (foreE h)) (ht (aftE h).pred).succ

instance instWireBool : Wire Bool where
   enc p:= if p then 1 else 0
   dec i:= decide (1 ≤ i)
   eq p:= by cases p <;> simp
   tidy:= by
     intro g h
     have hg:= E.ite_le (E.const 1) h (E.const 1) (E.const 0)
     simpa only [decide_eq_true_eq] using hg

@[simp] lemma dec_round {α} [Wire α] (a : α) : dec (enc a)=a := Wire.eq a
lemma measure_pair {α β} [Wire α] [Wire β] (a : α) (b:β) :
    measure (a,b) ≤2*measure a+measure b+2:=bead_small _ _

/-- Pointwise semantic LF functions requiring only wire encodings. -/
abbrev PT (α β : Type) := Word→α→β

def Kn {α β : Type} [Wire α] [Wire β] (f : PT α β) := Uni fun x a => enc (f x (dec a))

namespace Kn
variable {α β γ δ : Type} [Wire α] [Wire β] [Wire γ] [Wire δ]

lemma identity : Kn (fun (_:Word) (x:α)=>x) := Wire.tidy

lemma comp {f:PT α β} {g:PT β γ} (h:Kn g) (e:Kn f) :
   Kn (fun x a=> g x (f x a)) := by
   intro v hv
   simpa only [Wire.eq] using h (e hv)
lemma tuple {f:PT α β} {g:PT α γ} (h:Kn f) (k:Kn g) :
   Kn (fun x a=> (f x a,g x a)) := by
   intro v hv
   exact cordE (h hv) (k hv).succ
lemma first : Kn (fun (_:Word) (x:α×β)=> x.1) := by
   intro g h
   exact @Wire.tidy α _ _ (foreE h)
lemma next : Kn (fun (_:Word) (x:α×β)=> x.2) := by
   intro g h
   exact @Wire.tidy β _ _ (aftE h).pred
lemma left {f:PT α (β×γ)} (h:Kn f) : Kn (fun x a=> (f x a).1) := first.comp h
lemma right {f:PT α (β×γ)} (h:Kn f) : Kn (fun x a=> (f x a).2) := next.comp h
lemma wash : Kn (fun (_:Word) (x:α)=>enc x):= Wire.tidy
lemma unpack : Kn (fun (_:Word) (x:ℕ)=> (dec x:α)):= Wire.tidy
lemma fix (b:β) : Kn (fun (_:Word) (_:α)=>b):= fun _ _=> E.const _
lemma word (b : Word→β) (h:E (fun x _=>enc (b x))) :
    Kn (fun (x:Word) (_:α)=>b x) := fun _ _=>h

variable {f g t w : PT α ℕ}

lemma add (h:Kn f) (e:Kn g) : Kn (fun x a=> f x a+g x a):=fun _ u=>(h u).add (e u)
lemma sub (h:Kn f) (e:Kn g) : Kn (fun x a=> f x a-g x a):=fun _ u=>(h u).sub (e u)
lemma times (h:Kn f) (e:Kn g) : Kn (fun x a=> f x a*g x a):=fun _ u=>(h u).mul (e u)
lemma div (h:Kn f) (e:Kn g) : Kn (fun x a=> f x a/g x a):=fun _ u=>(h u).div (e u)
lemma mod (h:Kn f) (e:Kn g) : Kn (fun x a=> f x a%g x a):=fun _ u=>(h u).mod (e u)
lemma power (d:ℕ) (h:Kn f) : Kn (fun x a=> (f x a)^d) := fun _ u=>E.pow_const (h u) d
lemma succ (h:Kn f) : Kn (fun x a=> f x a+1):=h.add (fix (α:=α) (1:ℕ))
lemma pred (h:Kn f) : Kn (fun x a=> f x a-1):=h.sub (fix (α:=α) (1:ℕ))

lemma cond {f g:PT α β} {s:PT α Bool} (hs:Kn s) (h:Kn f) (e:Kn g) :
    Kn (fun x a=> if s x a then f x a else g x a) := by
   intro u hu
   convert (hs hu).ite (e hu) (h hu) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; cases hv:s x (dec (u x a)) <;> simp [Wire.enc,hv]

lemma le (h:Kn f) (e:Kn g) : Kn (fun x a=> decide (f x a ≤ g x a)) := by
   intro u hu
   have ht:= (h hu).ite_le (e hu) (E.const 1) (E.const 0)
   convert ht using 1 <;> first | (with_reducible_and_instances rfl) | (ext x a; simp [Wire.enc])
lemma lt (h:Kn f) (e:Kn g) : Kn (fun x a=> decide (f x a < g x a)) :=
   h.succ.le e
lemma eq (h:Kn f) (e:Kn g) : Kn (fun x a=> decide (f x a=g x a)) := by
   intro u hu
   have ht:= (h hu).ite_eq (e hu) (E.const 1) (E.const 0)
   convert ht using 1 <;> first | (with_reducible_and_instances rfl) | (ext x a; simp [Wire.enc])
lemma cond_le (h:Kn f) (e:Kn g) {u v:PT α β} (hu:Kn u) (hv:Kn v) :
    Kn (fun x a=> if f x a ≤ g x a then u x a else v x a) := by
   simpa only [decide_eq_true_eq] using (h.le e).cond hu hv
lemma cond_lt (h:Kn f) (e:Kn g) {u v:PT α β} (hu:Kn u) (hv:Kn v) :
    Kn (fun x a=> if f x a < g x a then u x a else v x a) := by
   simpa only [decide_eq_true_eq] using (h.lt e).cond hu hv
lemma cond_eq (h:Kn f) (e:Kn g) {u v:PT α β} (hu:Kn u) (hv:Kn v) :
    Kn (fun x a=> if f x a=g x a then u x a else v x a) := by
   simpa only [decide_eq_true_eq] using (h.eq e).cond hu hv
lemma cap (h:Kn t) (k:Kn f) (u:Kn g) :
    Kn (fun x a=> min (t x a) ((f x a)^(g x a))) :=
   fun _ e=>E.capPow (k e) (u e) (h e)
lemma small (h:Kn f) (k:Kn g) : Kn (fun x a=> min (f x a) (g x a)) :=
    fun _ e=>E.minE (h e) (k e)
lemma bl (h:Kn f) : Kn (fun x a=> lb (f x a)) := fun _ e=>lbE (h e)

lemma push (h:Kn f) (k:Kn g) :
    Kn (fun x a=> cord (f x a) (g x a)):= fun _ e=>cordE (h e) (k e)
lemma top (h:Kn f) :
    Kn (fun x a=> fore (f x a)):= fun _ e=>foreE (h e)
lemma tail (h:Kn f) :
    Kn (fun x a=> aft (f x a)):= fun _ e=>aftE (h e)

/-- LF state loops with a uniform numeric ceiling given by another LF expression -/
lemma stroll (step : PT (α×ℕ×ℕ) ℕ)
    (n z limit : PT α ℕ)
    (h : Kn step) (hn:Kn n) (hz:Kn z) (he:Kn limit)
    (hp : ∀ x a,∀ j≤ n x a, forNat (fun k v=>step x (a,k,v)) (z x a) j ≤ limit x a) :
    Kn (fun x a=> forNat (fun k v=> step x (a,k,v)) (z x a) (n x a)) := by
   intro g hg
   let f (x : Word) (a : Store) (j v: ℕ) := step x ((dec (g x a):α), j, v)
   apply E.iterate f (fun x a=> n x (dec (g x a))) (fun x a=> z x (dec (g x a)))
   · intro j v hj hv
     have eu : E (fun x a=> enc ((dec (g x a):α), j x a, v x a)) :=
       cordE (@Wire.tidy α _ _ hg) (cordE hj hv.succ).succ
     simpa only [Wire.eq,enc_nat,f] using h eu
   · exact hn hg
   · exact hz hg
   · obtain ⟨k,h⟩:=hg.1; exact ⟨k,fun x a b e=>by simp only [f,h x a b e]⟩
   obtain ⟨d,hd,h⟩:=(he hg).bound
   exact ⟨d,hd,fun x a B e u j v => lt_of_le_of_lt (hp x (dec (g x a)) j v) (h x a B e u)⟩

end Kn
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

lemma cord_mono {a b c d} (h:a≤b) (e:c≤d) : cord a c ≤ cord b d := by
   have ht:=lb_mono h
   unfold cord; gcongr <;> first | omega | norm_num
lemma bead_mono {a b c d} (h:a≤b) (e:c≤d) : bead a c≤bead b d := cord_mono h (by omega)
lemma pair_mono {a b c d : ℕ} (h:a≤b) (e:c≤d) : enc (a,c)≤enc (b,d):=bead_mono h e

lemma Kn.fold {α β : Type} [Wire α] [Wire β] (step : PT (α× ℕ×β) β)
    (z : PT α β) (n lim : PT α ℕ)
    (hf: Kn step) (hz:Kn z) (ht:Kn n) (he: Kn lim)
    (hh : ∀ x a,∀ j≤ n x a, enc (forNat (fun k v=>step x (a,k,v)) (z x a) j) ≤ lim x a) :
    Kn (fun x a=> forNat (fun k v=>step x (a,k,v)) (z x a) (n x a)) := by
   let f : PT (α×ℕ×ℕ) ℕ := fun x u=> enc (step x (u.1,u.2.1,dec u.2.2))
   have hu(x a j) :
       forNat (fun k v=>f x (a,k,v)) (enc (z x a)) j= enc
           (forNat (fun k v=>step x (a,k,v)) (z x a) j) := by
     induction j <;> simp_all [forNat,f]
   have hn : Kn f := wash.comp (hf.comp
          (first.tuple (next.left.tuple (unpack.comp next.right))))
   have h:= stroll f _ _ _ hn ht (wash.comp hz) he (fun x a j hv=>by rw [hu]; exact hh x a j hv)
   simpa only [hu,Wire.eq] using (unpack (α:=β)).comp h

def mesh : List ℕ → ℕ
   | []=>1
   | a::b=>cord a (mesh b)

def ebb {α} (f:PT (α×ℕ×ℕ) ℕ) (x : Word) (a : α) (lim load : ℕ) (v:ℕ×ℕ) : ℕ×ℕ :=
   if v.1≤1 then v else (min load (aft v.1),min lim (f x (a,fore v.1,v.2)))
def sweep {α} (f:PT (α×ℕ×ℕ) ℕ) (r z lim : PT α ℕ) : PT α ℕ :=
   fun x a=>
   (forNat (fun _ v=>ebb f x a (lim x a) (r x a) v)
      (r x a,min (lim x a) (z x a)) (r x a)).2

lemma Kn.sweepK {α : Type} [Wire α] (f:PT (α×ℕ×ℕ) ℕ) (r z lim : PT α ℕ)
   (hf:Kn f) (hr:Kn r) (hz:Kn z) (h:Kn lim) : Kn (sweep f r z lim) := by
   let step : PT (α×ℕ×(ℕ×ℕ)) (ℕ×ℕ) := fun x a=> ebb f x a.1 (lim x a.1) (r x a.1) a.2.2
   let src : PT α (ℕ×ℕ) := fun x a=>(r x a,min (lim x a) (z x a))
   have hv : Kn step := by
     have h1 : Kn (fun (_:Word) (a:α×ℕ×(ℕ×ℕ))=> a.1):=first
     have ht : Kn (fun (_:Word) (a:α×ℕ×(ℕ×ℕ))=> a.2.2):=next.right
     exact ht.left.cond_le (fix 1) ht (((hr.comp h1).small ht.left.tail).tuple
       ((h.comp h1).small (hf.comp (h1.tuple (ht.left.top.tuple ht.right)))))
   have hh : Kn src := hr.tuple (h.small hz)
   have he : Kn (fun x a=>enc ((r x a),(lim x a))) := wash.comp (hr.tuple h)
   apply right (fold step src r _ hv hh hr he ?_)
   intro x a j _
   let p:= forNat (fun k v=>step x (a,k,v)) (src x a)
   have h1 (j) : (p j).1 ≤ r x a ∧ (p j).2≤ lim x a := by
     induction j with
     | zero=> exact ⟨le_rfl,min_le_left ..⟩
     | succ j ih=>
       change (ebb _ _ _ _ _ (p j)).1 ≤ _ ∧ (ebb _ _ _ _ _ (p j)).2 ≤ _
       unfold ebb; split
       · exact ih
       · exact ⟨min_le_left ..,min_le_left ..⟩
   exact pair_mono (h1 j).1 (h1 j).2

inductive Scan (lim:ℕ) (g:ℕ→ℕ→ℕ) : ℕ→List ℕ→ℕ→Prop
   | nil {x} (h:x≤lim) : Scan lim g x [] x
   | cons {x a l y} (h:x≤lim) (e:Scan lim g (g a x) l y) : Scan lim g x (a::l) y

def caplen (n:ℕ) := 2^lb n
def windback (_:Word) (n:ℕ) :=
    sweep (fun _ (i : ℕ×ℕ×ℕ) => cord i.2.1 i.2.2)
      (fun _ k=>k) (fun _ _=>1) (fun _ k=>caplen k) [] n

lemma Kn.caplenK : Kn (fun (_:Word) (n:ℕ)=>caplen n) := fun _ h=>digitsE h
lemma Kn.windbackK : Kn windback :=
   sweepK _ _ _ _ (next.left.push next.right) identity (fix 1) caplenK

end ExactDerandomization.Relay

end

section

/-!
A recursive fixed program interface (only for algorithms whose
space certificates include the suspended calls). The replayed child
query is computed from the caller's tuple and suspended record. In
particular that recipe has **no** access to the caller's shared cursor.
Computed through already uniform functions (LF), charging those as
ephemeral scratch of log magnitude. -/
namespace ExactDerandomization.Relay
open Counter

structure Cub (α β : Type) [Wire α] [Wire β] where
    f : PT α β
    runs : Kn f

abbrev Site := ℕ×ℕ
abbrev Plot := ℕ×Site
abbrev Slip := ℕ×ℕ
abbrev Drain := Slip × Site
abbrev Flag := Cub Plot Bool

inductive Cog where
   | edit (move : Cub Plot Site)
   | toss (stem : Cub Slip ℕ) (send : Cub Drain Site)
   | seq (p q : Cog)
   | bif (cond : Flag) (p q : Cog)
   | loop (cond : Flag) (p : Cog)

structure Fare where
   limit : ℕ
   meter : ℕ→ℕ
def Fare.atm (v:Fare) (q : ℕ) (p : Site) :=
    q ≤ v.limit ∧ p.2 ≤ v.limit ∧ lb p.1≤v.meter q

def Fare.pull (v:Fare) (q h q':ℕ) := lb h+1+v.meter q'≤v.meter q

inductive Boots (x:Word) (F:Fare) (main : Cog) :
     ℕ → Cog → Site → Site → Prop
   | edit {q p a b} : p.f x (q,a)=b → F.atm q a → F.atm q b →
       Boots x F main q (.edit p) a b
   | toss {q p e a a' b q'} :
       p.f x (q,a.1)=q' → e.f x ((q,a.1),a')=b →
       F.atm q a → F.atm q b → F.pull q a.1 q' →
       Boots x F main q' main (0,a.2) a' →
       Boots x F main q (.toss p e) a b
   | seq {q p s a b c} : Boots x F main q p a b → Boots x F main q s b c →
       Boots x F main q (.seq p s) a c
   | yes {q u p s a b} : u.f x (q,a)=true → Boots x F main q p a b →
       Boots x F main q (.bif u p s) a b
   | no {q u p s a b} : u.f x (q,a)=false → Boots x F main q s a b →
       Boots x F main q (.bif u p s) a b
   | more {q u p a b c} : u.f x (q,a)=true → Boots x F main q p a b →
       Boots x F main q (.loop u p) b c →
       Boots x F main q (.loop u p) a c
   | lend {q u p a} : u.f x (q,a)=false → F.atm q a →
       Boots x F main q (.loop u p) a a

inductive Act where
   | edit (move : Cub Plot Site) (goal : ℕ)
   | fork (u : Flag) (A B : ℕ)
   | toss (p : Cub Slip ℕ) (e : Cub Drain Site) (goal : ℕ)
   | rest

structure Grid where
    slot : ℕ
    entry : ℕ
    prog : ℕ → Act
    low : entry ≤ slot
    shut : prog 0=.rest
    dome : ∀ i,slot < i → prog i=.rest

namespace Grid
variable (r:Grid)

/-- routes represent synchronous, hence restoring-program-frame execution.
(They need not be cursor-restoring.) -/
inductive Route (r:Grid) (x:Word) (F:Fare) : ℕ→ℕ→Site→ℕ→Site→Prop
   | edit {q i a j b f} : r.prog i=.edit f j → f.f x (q,a)=b →
          i ≤ r.slot → j ≤ r.slot → F.atm q a → F.atm q b → Route r x F q i a j b
   | toss {q i a j b q' a' p e} : r.prog i=.toss p e j →
          p.f x (q,a.1)=q' → e.f x ((q,a.1),a')=b →
          i ≤ r.slot → j ≤ r.slot → F.atm q a → F.atm q b → F.pull q a.1 q' →
          Route r x F q' r.entry (0,a.2) 0 a' →
          Route r x F q i a j b
   | fork {q i a j f s t} : r.prog i=.fork f s t → (if f.f x (q,a) then s else t)=j →
          i ≤ r.slot → j ≤ r.slot → F.atm q a → Route r x F q i a j a
   | seq {q i a j b l c} : Route r x F q i a j b → Route r x F q j b l c → Route r x F q i a l c

end Grid

namespace Cog

def Body : Cog→Type
   | .edit _| .toss ..=> Unit
   | .seq p q=> Body p ⊕ Body q
   | .loop _ p=> Unit ⊕ Body p
   | .bif _ p q=> Unit ⊕ (Body p ⊕ Body q)
instance instFiniteBody (p:Cog) : Finite (Body p):=by
   induction p <;>(dsimp only [Body];infer_instance)

def first : (p : Cog) → Body p
   | .edit _| .toss ..=>()
   | .seq p _=> .inl (first p)
   | .loop ..| .bif ..=>.inl ()

def code : (p : Cog) → (Body p → ℕ) → ℕ → Body p → Act
   | .edit p,_,t,_=> .edit p t
   | .toss p q,_,t,_=> .toss p q t
   | .seq p q,f,_,.inl u=>code p (fun i=>f (.inl i)) (f (.inr (first q))) u
   | .seq _ q,f,t,.inr u=>code q (fun i=>f (.inr i)) t u
   | .loop c p,f,t,.inl _=>.fork c (f (.inr (first p))) t
   | .loop _ p,f,_,.inr u=>code p (fun i=>f (.inr i)) (f (.inl ())) u
   | .bif c p q,f,_,.inl _=> .fork c (f (.inr (.inl (first p)))) (f (.inr (.inr (first q))))
   | .bif _ p _,f,t,.inr (.inl u)=>code p (fun i=> f (.inr (.inl i))) t u
   | .bif _ _ q,f,t,.inr (.inr u)=>code q (fun i=> f (.inr (.inr i))) t u

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Grid
variable (r:Grid)

abbrev Motor := ℕ × ℕ × Site
abbrev Hood := ℕ×ℕ
abbrev Carrier := Hood × Motor

/-- which query was invoked from this instruction -/
def fame (x:Word) (a q:ℕ) : ℕ :=
   let p : ℕ×ℕ:= dec a
   match r.prog p.1 with
   | .toss h _ _=>h.f x (q,p.2)
   | _=>0

def replay : PT (Hood × ℕ) ℕ :=
    sweep (fun x j => r.fame x j.2.1 j.2.2)
      (fun x j=>windback x j.2)
      (fun _ j=>j.1.2) (fun _ j=>j.1.1)

def advance (r:Grid) (op:Act) (x:Word) (a:Carrier) : Motor :=
   let q:=r.replay x (a.1,a.2.2.1)
   let m:=a.2
   match op with
   | .edit f i=> (i,m.2.1, f.f x (q,m.2.2))
   | .fork f i j=> (if f.f x (q,m.2.2) then i else j,m.2.1,m.2.2)
   | .toss ..=> (r.entry,cord (enc (m.1,m.2.2.1)) m.2.1,0,m.2.2.2)
   | .rest=>m

def recede (r:Grid) (op:Act) (x:Word) (a:Carrier) : Motor :=
   let m:=a.2; let s:=aft m.2.1; let q:=r.replay x (a.1,s)
   match op with
   | .toss _ e i=> (i,s, e.f x ((q,(dec (fore m.2.1):ℕ×ℕ).2),m.2.2))
   | _=>m

def roll (r:Grid) (x:Word) (a:Carrier) : Motor :=
   let m:=a.2
   if m.1=0 then
     if m.2.1≤1 then m else r.recede (r.prog (dec (fore m.2.1):ℕ×ℕ).1) x a
   else r.advance (r.prog m.1) x a

end Grid
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

/-- bounded transitive closure -/
inductive WPath {α} (safe:α→Prop) (g:α→α) : α→α→Prop
   | start {x} (h:safe x) : WPath safe g x x
   | next {x y z} : safe x → g x=y → WPath safe g y z → WPath safe g x z

namespace Grid
variable (r:Grid)

def elbow := 10*(lb r.slot+1)
def rooms (U : ℕ) := caplen U ^ (10*r.elbow)
abbrev fitsM (U:ℕ) (m:Motor) := enc m ≤ r.rooms U

end Grid
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

abbrev hitloop (f : ℕ→ℕ) (x:ℕ) := forNat (fun _=>f) x

variable {α} [Wire α]

namespace Grid
variable (r:Grid)
abbrev Job := Hood × Site
def run (r : Grid) : PT Job Site :=
   fun x a=>
   let L:=r.rooms a.1.1
   let z:Motor:= (r.entry,1,a.2)
   let n:= hitloop (fun i : ℕ=> min L (enc (r.roll x (a.1,(dec i))))) (min L (enc z)) L
   (dec n : Motor).2.2

end Grid

end ExactDerandomization.Relay

end

section

/-! A local recipe layer, with spans accounting for numerical clock difference.
The allowance gap pays for both immediate structural information and any
overshoot in requested precision. -/
namespace ExactDerandomization.Relay
open Counter

abbrev span (c d t j x : ℕ) := x+c*j ≤ c*t+c*c*d
abbrev charge (c w t : ℕ):=c*t+c*c*w

lemma acock {c d t j x} (h : span c d t j x) (he: 1≤ c) : j ≤ t+c*d:= by
   unfold span at h
   by_contra! hz; nlinarith

lemma lax {c d t j x} (h:span c d t j x) {D m : ℕ} (he:m*c ≤ D) (hp:1 ≤ c) :
    m*x + D*j ≤ D*t+D*c*d := by
   obtain ⟨u,hD⟩:=Nat.exists_eq_add_of_le he
   have hz:=acock h hp
   unfold span at *
   have hu:=Nat.mul_le_mul_left u hz
   have hw:=Nat.mul_le_mul_left m h
   rw [hD]
   nlinarith

lemma span_mono {c d t j x} (h:span c d t j x) {D} (he:c ≤ D) (hp:1 ≤ c):
    span D d t j x := by
   apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.mul_le_mul_left D he)) (D*t))
   simpa only [one_mul] using lax h (m:=1) (by omega) hp

structure Level where
    w : ℕ
    t : ℕ

/-- fixed syntactic play, prices ignored until the enclosing layer is ready. -/
structure Lot where
    x : Word
    P : Cog
    F : Fare
    book : ℕ→Level

namespace Lot
variable (l:Lot)
def state (c : ℕ) (b : Level) (h:Site) :=
    h.2 ≤ l.F.limit ∧ span c b.w b.t 0 (lb h.1+1)
def jump (c : ℕ) (b : Level) (d h q:ℕ) :=
    let b':=l.book q
    b'.w+d ≤ b.w ∧ span c (b.w-b'.w) b.t b'.t (lb h+1)

/-- The clock argument is in b. q is the immutable tuple seen by the
inline recipe (may be virtual, i.e. regenerated via an inline frame). -/
inductive Mane (l:Lot) (c : ℕ) (b : Level) (d : ℕ) (q : ℕ) : Cog→Site→Site→Prop
   | edit {p h j} : p.f l.x (q,h)=j → l.state c b h → l.state c b j →
         Mane l c b d q (.edit p) h j
   | toss {p e a a' u q'} :
       p.f l.x (q,a.1)=q' → e.f l.x ((q,a.1),a')=u →
       l.state c b a → l.state c b u → l.jump c b d a.1 q' →
       Boots l.x l.F l.P q' l.P (0,a.2) a' →
       Mane l c b d q (.toss p e) a u
   | seq {p s a y u} : Mane l c b d q p a y → Mane l c b d q s y u →
       Mane l c b d q (.seq p s) a u
   | yes {s u p a y} : s.f l.x (q,a)=true → Mane l c b d q p a y →
       Mane l c b d q (.bif s p u) a y
   | no {s u p a y} : s.f l.x (q,a)=false → Mane l c b d q u a y →
       Mane l c b d q (.bif s p u) a y
   | more {s p a y v} : s.f l.x (q,a)=true → Mane l c b d q p a y →
       Mane l c b d q (.loop s p) y v → Mane l c b d q (.loop s p) a v
   | stop {s p a} : s.f l.x (q,a)=false → l.state c b a → Mane l c b d q (.loop s p) a a

end Lot

def hold (o:ℕ) (a:Site) : Site := (enc (o,a.1),a.2)
def mark (a:ℕ) := (dec a:ℕ×ℕ).1
def unseat (a:ℕ) := (dec a:ℕ×ℕ).2

namespace Cog
variable (f:Cub Slip ℕ)
def locate (a:Cub Slip ℕ) : PT Plot Plot :=
   fun x p=> (a.f x (p.1,mark p.2.1),unseat p.2.1,p.2.2)
lemma location : Kn (locate f):= by
   let p (_:Word) (a:Plot):= (dec a.2.1:ℕ×ℕ)
   have ht:Kn p:= Kn.unpack.comp Kn.next.left
   exact (f.runs.comp (Kn.first.tuple ht.left)).tuple (ht.right.tuple Kn.next.right)

lemma binds {α} [Wire α] (o:PT α ℕ) (a:PT α Site) (h:Kn o) (e:Kn a) :
   Kn (fun x v=> hold (o x v) (a x v)):= (Kn.wash.comp (h.tuple e.left)).tuple e.right

theorem markK {α} [Wire α] {a:PT α ℕ} (e:Kn a) :
    Kn (fun x v=> mark (a x v)):= Kn.left ((Kn.unpack (α:=ℕ×ℕ)).comp e)
theorem unseatK {α} [Wire α] {a:PT α ℕ} (e:Kn a) :
    Kn (fun x v=> unseat (a x v)):= Kn.right ((Kn.unpack (α:=ℕ×ℕ)).comp e)

def guard0 (p:Flag) : Flag := ⟨fun x a=>p.f x (locate f x a),p.runs.comp (location f)⟩

/-- Inlining carries an inner tuple regenerated from q and the piece o. -/
def focus (v:Cog) : Cog :=
   match v with
   | .edit p=> .edit ⟨fun x a=> hold (mark a.2.1) (p.f x (locate f x a)),
                       binds _ _ (markK Kn.next.left) (p.runs.comp (location f))⟩
   | .toss p g=> .toss ⟨fun x a=> p.f x (f.f x (a.1,mark a.2),unseat a.2),
                       p.runs.comp ((f.runs.comp (Kn.first.tuple (markK Kn.next))).tuple (unseatK Kn.next))⟩
                       ⟨fun x a=>let o:=mark a.1.2
                                 hold o (g.f x ((f.f x (a.1.1,o),unseat a.1.2),a.2)),
                        binds _ _ (markK Kn.first.right) (g.runs.comp
                            (((f.runs.comp (Kn.first.left.tuple (markK Kn.first.right))).tuple
                              (unseatK Kn.first.right)).tuple Kn.next))⟩
   | .seq q w=>.seq (focus q) (focus w)
   | .bif p q w=>.bif (guard0 f p) (focus q) (focus w)
   | .loop p q=>.loop (guard0 f p) (focus q)

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

variable {α β : Type} [Wire α] [Wire β]
abbrev Lore (α) := ℕ×α
abbrev Pause (v : α) (c:ℕ) : Site := (enc v,c)

def topNote (f:PT (Lore α) β) (h:Kn f) : Cub Plot Site :=
   ⟨fun x a=> (enc (f x (a.1, dec a.2.1)),a.2.2),
     (Kn.wash.comp (h.comp (Kn.first.tuple (Kn.unpack.comp Kn.next.left)))).tuple Kn.next.right⟩
def etch (f:PT (Lore α) β) (h:Kn f) : Cog := .edit (topNote f h)
def gear (f:PT (Lore α) Bool) (h:Kn f) : Flag :=
   ⟨fun x a=> f x (a.1, dec a.2.1),h.comp (Kn.first.tuple (Kn.unpack.comp Kn.next.left))⟩

lemma Kn.bneg (f:PT α Bool) (h: Kn f) : Kn (fun x a=> !(f x a)) := by
   convert h.cond (Kn.fix false) (Kn.fix true) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   cases he:f x a <;> simp []

end ExactDerandomization.Relay

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ContourTraversal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Contour traversal of finite functional graphs with explicit predecessor enumeration.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Contour on a functional graph with raw-name-labelled cursor nodes.
Include slots for absent incidences. This enables scanning arbitrary raw
program records of comparable size for predecessors; incidence
alphabets at this graph layer need not be bounded by constants. -/
namespace ExactDerandomization.Swirl
open Relay Finset

abbrev Dot := ℕ×ℕ
abbrev Gem := Dot×ℕ

structure Fir where
   V : Finset Dot
   rad : ℕ → ℕ
   up : Dot → Option Dot
   kid : Dot → ℕ → Option Dot
   pairU : ∀ x∈V,∀ {y},up x=some y  →
       y∈V ∧ y.1 < rad x.1 ∧ x.1 < rad y.1 ∧ kid y x.1=some x
   pairK : ∀ y∈V,∀ i {x},kid y i=some x  →  x∈V ∧ up x=some y ∧ x.1=i

namespace Fir
variable (g:Fir)

def broad (x:Dot):=g.rad x.1
def roll (x:Gem): Gem :=
   let p:=x.1; let i:=x.2
   if i < g.broad p then
      match g.kid p i with
      | none=>(p,i+1)
      | some y=>(y,0)
   else
      match g.up p with
      | none=>(p,0)
      | some y=>(y,p.1+1)
def fold (x:Gem): Gem :=
   let p:=x.1; let i:=x.2
   if i=0 then
       match g.up p with
       | none=> (p,g.broad p)
       | some y=> (y,p.1)
   else
       match g.kid p (i-1) with
       | none=>(p,i-1)
       | some y=>(y,g.broad y)

def live (x:Gem):= x.1∈g.V ∧ x.2 ≤ g.broad x.1

inductive Flight (S:Dot) : ℕ → Dot → Prop
  | node (h:S∈g.V): Flight S 0 S
  | above {n y x} (h:x∈g.V) (e:g.up x=some y) (p:Flight S n y):
                  Flight S (n+1) x

def nest (S:Dot) (p:Gem) := g.live p ∧ ∃ n,g.Flight S n p.1

end Fir

def lap {α} (f:α → α) (v:α) : ℕ → α
   | 0=> v
   | n+1=> f (lap f v n)

section
variable {α:Type} (f:α → α)

def Link (x y : α):= ∃ i, lap f x i=y
end

end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay

variable {α:Type}

/-- Linear link with internal points explicit; endpoints can coincide. -/
inductive Stripe (r:α→α→Prop) : α→List α→α→Prop
  | run {x y} (h:r x y) : Stripe r x [] y
  | hook {x y z l} : r x y → Stripe r y l z → Stripe r x (y::l) z

inductive Flare (r:α→α→Prop) (f:α→Bool) : α→α→Prop
   | arrive {x y} : r x y → f y=true → Flare r f x y
   | climb {x y z} : r x y → f y=false → Flare r f y z → Flare r f x z

namespace Rope
variable (f:α→α)
def rope (x:α) : ℕ→ List α
   | 0=>[]
   | n+1=> f x :: rope (f x) n

end Rope

namespace Fir
variable (g:Fir)
def march (b:Bool) (i j:Gem) := g.live i ∧ (if b then g.roll i else g.fold i)=j ∧ g.live j

end Fir
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay

def Fir.riseQ (g:Fir) (v:Dot) (i:ℕ):Option Dot :=
   match g.up v with
   | some y=> if y.1=i then some y else none
   | none=>none
def Fir.probe (g:Fir) (parent:Bool) (v:Dot) (i:ℕ) :=
   if parent then g.riseQ v i else g.kid v i

abbrev Seat := ℕ×ℕ
abbrev Panel := Bool×Seat

structure Arena where
    l : Lot
    b : Level
    d : ℕ
    q : ℕ
    cost : ℕ
    trees : Fir
    hand : ℕ→ℕ

namespace Arena
variable (s:Arena)
abbrev acts := Lot.Mane s.l s.cost s.b s.d s.q
abbrev wait {α} [Wire α] (v:α) (c:ℕ):Site := Pause v (s.hand c)
abbrev tag (p:Gem) (f:Bool :=false) : Site := s.wait ((f,p.1.1,p.2):Panel) p.1.2

def touch (b:Bool) (v:Dot) (i:ℕ):Site :=
    match s.trees.probe b v i with
    | none=> s.tag (v,i) false
    | some w=> s.wait ((true,v.1,i):Panel) w.2

end Arena

structure Shows where
    rad : Cub (Lore ℕ) ℕ
    marked : Cub (Lore Seat) Bool
    probes : Bool→ Cog
namespace Shows
variable (p:Shows)

abbrev Chart := Lore Panel

def ray (x:Word) (a:Chart) := p.rad.f x (a.1,a.2.2.1)
lemma rayK : Kn p.ray:=p.rad.runs.comp (Kn.first.tuple Kn.next.right.left)

def keep (x:Word) (a:Chart) : Bool :=
   if a.2.1 then false else decide (a.2.2.2< p.ray x a)
lemma keepK : Kn p.keep:= Kn.next.left.cond (Kn.fix _) (Kn.next.right.right.lt p.rayK)

def upmov (dir:Bool) (_:Word) (a:Chart) : Panel :=
    let (b,v,i):=a.2
    if b then (true,i,if dir then v+1 else v)
    else (false,v,i+1)
lemma upK (b): Kn (upmov b):=by
    have ht : Kn (fun (_:Word) (a:Chart)=>a.2):=Kn.next
    let v:=upmov b
    change Kn v
    cases b
    · exact ht.left.cond ((Kn.fix _).tuple (ht.right.right.tuple ht.right.left))
                  ((Kn.fix _).tuple (ht.right.left.tuple ht.right.right.succ))
    · exact ht.left.cond ((Kn.fix _).tuple (ht.right.right.tuple ht.right.left.succ))
                  ((Kn.fix _).tuple (ht.right.left.tuple ht.right.right.succ))

def summit (p:Shows) (dir:Bool) (x:Word) (a:Chart) : Panel :=
    let (b,v,i):=a.2
    (false,v, if b then i else if dir then 0 else p.rad.f x (a.1,v))
lemma summitK (b):Kn (p.summit b):=by
    have ht : Kn (fun (_:Word) (a:Chart)=>a.2):=Kn.next
    cases b
    · exact (Kn.fix _).tuple (ht.right.left.tuple (ht.left.cond ht.right.right p.rayK))
    · exact (Kn.fix _).tuple (ht.right.left.tuple (ht.left.cond ht.right.right (Kn.fix _)))

def topseat (_:Word) (a:Chart) : Panel := (false,a.2.2.1,0)
lemma topK : Kn topseat := (Kn.fix _).tuple (Kn.next.right.left.tuple (Kn.fix _))

def tryU (dir:Bool) : Cog := .seq (p.probes true) (etch (upmov dir) (upK dir))
def chase (dir:Bool) : Cog := .loop (gear p.keep p.keepK) (p.tryU dir)
def rise (dir:Bool) : Cog := .seq (etch _ topK) (.seq (p.chase dir) (etch _ (p.summitK dir)))

def downgrade (_:Word) (a:Chart):Panel := (false,a.2.2.1,a.2.2.2-1)
lemma downgrades : Kn downgrade := (Kn.fix _).tuple
         (Kn.next.right.left.tuple Kn.next.right.right.pred)
def dock (p:Shows) (dir:Bool) (x:Word) (a:Chart) : Panel :=
   let (b,v,i):=a.2
   if b then (false,i,if dir then 0 else p.rad.f x (a.1,i))
   else (false,v, if dir then i+1 else i)
lemma dockK (d): Kn (p.dock d) := by
    have ht : Kn (fun (_:Word) (a:Chart)=> a.2):=Kn.next
    cases d
    · exact ht.left.cond ((Kn.fix _).tuple (ht.right.right.tuple
                         (p.rad.runs.comp (Kn.first.tuple ht.right.right))))
                    ((Kn.fix _).tuple ht.right)
    · exact ht.left.cond ((Kn.fix _).tuple (ht.right.right.tuple (Kn.fix _)))
                   ((Kn.fix _).tuple (ht.right.left.tuple ht.right.right.succ))

def highp (_:Word) (a:Chart) : Bool := decide (0<a.2.2.2)
lemma highK : Kn highp := (Kn.fix _).lt Kn.next.right.right
def seeD (dir:Bool) : Cog :=
   .seq (p.probes false) (etch _ (p.dockK dir))
def step : Bool→ Cog
   | true=> .bif (gear _ p.keepK) (p.seeD true) (p.rise true)
   | false=> .bif (gear _ highK) (.seq (etch _ downgrades) (p.seeD false)) (p.rise false)

def repeatQ (x:Word) (a:Chart) := !(p.marked.f x (a.1,a.2.2))
lemma repeatK : Kn p.repeatQ := Kn.bneg _ (p.marked.runs.comp (Kn.first.tuple Kn.next.right))
def spool (b:Bool) : Cog := .loop (gear _ p.repeatK) (p.step b)
def away (b:Bool) : Cog := .seq (p.step b) (p.spool b)
def check (s:Arena) (v:Gem):Bool:= p.marked.f s.l.x (s.q,v.1.1,v.2)

structure Covers (s:Arena) : Prop where
    rate : ∀ v∈s.trees.V,p.rad.f s.l.x (s.q,v.1)=s.trees.broad v
    adm : ∀ v,s.trees.live v → ∀ b,s.l.state s.cost s.b (s.tag v b)
    know : ∀ b v, v∈s.trees.V → ∀ i, i < s.trees.broad v →
           s.acts (p.probes b) (s.tag (v,i) false) (s.touch b v i)

end Shows
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay
namespace Shows
variable {p:Shows} {s:Arena} (u:p.Covers s)

def promote (_:Fir) (b:Bool) (v:Dot)(w:Dot) :Gem := (w,if b then v.1+1 else v.1)

def counted (s:Arena) (b:Bool) (v:Dot):Site :=
   match s.trees.up v with
   | none => s.tag (v,s.trees.broad v) false
   | some w=> s.tag (promote s.trees b v w) true

def rer (s:Arena) (b:Bool) (v:Dot):Gem :=
   match s.trees.up v with
   | none=> (v, if b then 0 else s.trees.broad v)
   | some w=>promote s.trees b v w

namespace Covers
include u

def chosen (s:Arena) (b:Bool) (v:Dot) (i:ℕ): Gem:=
   match s.trees.kid v i with
   | none=>(v,if b then i+1 else i)
   | some w=>(w, if b then 0 else s.trees.broad w)

end Covers
end Shows
end ExactDerandomization.Swirl

end

section

/-! Cap from bounded tours; constants are continuation tags, not
additional allocations. -/
namespace ExactDerandomization.Swirl
open Relay

structure Rake where
    p : Shows
    flag : Flag
namespace Rake
variable (r:Rake)
abbrev forth := r.p.away true
abbrev back := r.p.away false
abbrev root (s:Arena) (v:Gem) := r.flag.f s.l.x (s.q,s.tag v false)
abbrev pass (s:Arena) (a b: Gem) :=
   s.acts r.forth (s.tag a false) (s.tag b false) ∧
       s.acts r.back (s.tag b false) (s.tag a false)

structure Circuit (s:Arena) (x:Gem) (l:List Gem) : Prop where
   round : Stripe (r.pass s) x l x
   init : r.root s x=true
   others : ∀ y∈l,r.root s y=false

def seek (r:Rake) : ℕ→(ℕ → Cog) → Cog → Cog
  | 0,y,n=> .bif r.flag (y 0) n
  | k+1,y,n=> .bif r.flag (y 0) (.seq r.forth (r.seek k (fun i=>y (i+1)) (.seq r.back n)))
inductive Alley (r:Rake) (s:Arena) (rootv:Gem) : Gem→ℕ→Prop
  | home (h:r.root s rootv=true) : Alley r s rootv rootv 0
  | walk {n a b} (h:r.pass s a b) (e:r.root s a=false) (g:Alley r s rootv b n) :
       Alley r s rootv a (n+1)

def gather (r:Rake) (k:ℕ) (f:ℕ → Cog) : Cog :=
   .seq r.forth (seek r k f (.seq r.back (f k)))

def ply (f: Cog) : ℕ→ Cog→ Cog
   | 0,w=>w
   | n+1,w=>.seq f (ply f n w)

def surf (r:Rake) (k:ℕ) (y:ℕ → Cog) (bad:Cog) : Cog :=
   seek r k (fun i=> gather r (k+1) fun m=>
        if m≤k then y (m+1-i) else ply r.back i bad) bad

def dune (r:Rake) (k i:ℕ) (yes bad:Cog) : Cog :=
   gather r (k+1) fun n=> if n≤ k ∧ 0 < i ∧ i≤n then ply r.forth i yes else bad

end Rake
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset

structure Twig where
    V : Finset Dot
    rad : ℕ → ℕ
    goes : Dot →  Dot →  Prop
    pairs : ∀ {x y},goes x y  →  x∈V∧ y∈V∧ y.1 < rad x.1 ∧ x.1 < rad y.1
    aim : ∀ {x y z},goes x y  →  goes x z  →  z=y
    projected : ∀ {x y z},goes x y  →  goes z y  →  z.1=x.1  →  z=x

namespace Twig
noncomputable section
variable (p:Twig)

def sole (f:Dot → Prop) : Option Dot := by
   classical
   exact if h:∃ i,f i then some (Classical.choose h) else none
lemma solely (f:Dot → Prop) (h:∀ i,f i → ∀ j,f j  →  j=i) (i) :
    sole f=some i ↔ f i:=by
   classical
   unfold sole; split
   · next he=> have hh:=Classical.choose_spec he; grind
   next he=> grind

def upward (x:Dot):= sole (p.goes x)
def fromp (y:Dot)(i:ℕ):= sole (fun x=> p.goes x y ∧ x.1=i)

lemma atU {x y}:p.upward x=some y ↔ p.goes x y:= solely _ (fun _ h _ e=>p.aim h e) y
lemma atD {x y i}:p.fromp y i=some x ↔ p.goes x y ∧ x.1=i :=
   solely _ (fun _ ⟨h,e⟩ _ ⟨u,v⟩=>p.projected h u (v.trans e.symm)) _

def tree : Fir where
   V:=p.V
   rad:=p.rad
   up:=p.upward
   kid:=p.fromp
   pairU := fun _ _ _ h=> let u:=p.atU.1 h;
                           ⟨(p.pairs u).2.1,(p.pairs u).2.2.1,(p.pairs u).2.2.2,p.atD.2 ⟨u,rfl⟩⟩
   pairK := fun _ _ _ _ h=>let u:=p.atD.1 h; ⟨(p.pairs u.1).1,p.atU.2 u.1,u.2⟩

end
end Twig

/-- The finite path-kernel: `after q name val = next_raw_name + 1`, zero for no
edge. Modes 0 = static, 1 = opaque stationary, any other = mobile. Every
operation-dependent guard is generated in LF before calling a lower query. -/
structure Bud where
    rad : Cub (Lore ℕ) ℕ
    mark : Cub (Lore Seat) Bool
    allow : Cub (Lore Seat) Bool
    mode : Cub (Lore ℕ) ℕ
    after : Cub (Lore Seat) ℕ
    beta : Cub (Lore Seat) ℕ
    stem : Bool →  Cub (Lore Seat) ℕ

/-- Root kernel proof data. hand maps addresses to the shared register carrying
that address and a catalyst, not to local pc states. Different hand embeddings
of the same addresses during different invocations are allowed. -/
structure Clay where
   l:Lot
   b:Level
   d:ℕ
   q:ℕ
   cost:ℕ
   raw: Finset ℕ
   cursor: Finset ℕ
   hand: ℕ → ℕ
   echo : ℕ → ℕ → ℕ
   stream : ℕ → ℕ → Bool → ℕ → Option ℕ

namespace Bud
variable (p:Bud) (s:Clay)

abbrev pk (s:Clay)(v i:ℕ) : Lore Seat := (s.q,v,i)
abbrev ready (v i) := p.allow.f s.l.x (pk s v i)

abbrev entry v:= p.mode.f s.l.x (s.q,v)
abbrev nextx (v i) := p.after.f s.l.x (pk s v i)
abbrev code (v i):=p.beta.f s.l.x (pk s v i)
abbrev range0 v:=p.rad.f s.l.x (s.q,v)

def earth:= s.raw ×ˢ s.cursor
lemma walled {x:Dot} : x∈ earth s ↔ x.1∈s.raw ∧ x.2∈s.cursor:=mem_product

def Hill (x y:Dot) :Prop :=
   x∈earth s ∧ y∈earth s ∧ p.ready s x.1 y.1=true ∧
    match p.entry s x.1 with
    | 0=> p.nextx s x.1 0=y.1+1 ∧ x.2=y.2
    | 1=> p.nextx s x.1 (s.echo x.1 x.2)=y.1+1 ∧ x.2=y.2
    | _=> s.stream x.1 (p.code s x.1 y.1) true x.2=some y.2

/-- Canonical toss calls for stationary/moving candidates -/
abbrev poke (b:Bool) (i j:ℕ) := p.stem b |>.f s.l.x (pk s i j)
def motorout (v z:ℕ)(b:Bool)(c:ℕ): Site :=
    match s.stream v z b c with
    | none=> (0,s.hand c)
    | some w=> (1,s.hand w)

def bed (a:Bool) (v i c:ℕ):Site:= Pause ((a,v,i):Panel) (s.hand c)

structure Wall : Prop where
    scaled : ∀ {v i},p.ready s v i=true  →
                    v∈s.raw ∧ i∈s.raw ∧ i<p.range0 s v ∧ v<p.range0 s i
    size : ∀ {v c},v∈s.raw  →  c∈s.cursor  →  ∀ i≤ p.range0 s v,∀ b,s.l.state s.cost s.b (bed s b v i c)
    call : ∀ {v i}, p.ready s v i=true  →  p.entry s v≠0  →  ∀ b,
          let a : Seat:= if b then (v,i) else (i,v)
          s.l.jump s.cost s.b s.d (enc ((false,a):Panel)) (p.poke s b v i)
    upright : ∀ {v i}, p.ready s v i=true  →  p.entry s v=1  →  ∀ x∈s.cursor,∀ b,
         Boots s.l.x s.l.F s.l.P (p.poke s b v i) s.l.P (0,s.hand x) (s.echo v x,s.hand x)
    kite : ∀ {v i}, p.ready s v i=true  →  2 ≤ p.entry s v  →
         p.nextx s v (p.code s v i)=i+1 ∧ ∀ x∈s.cursor,∀ b,
           Boots s.l.x s.l.F s.l.P (p.poke s b v i) s.l.P (0,s.hand x)
                (motorout s v (p.code s v i) b x) ∧
               ∀ y,s.stream v (p.code s v i) b x=some y  →
                   y∈s.cursor ∧ s.stream v (p.code s v i) (!b) y=some x
    unique : ∀ {v i j}, p.ready s v i=true  →  p.ready s v j=true  →  2≤ p.entry s v  →
       ∀ x∈s.cursor,∀ y z, s.stream v (p.code s v i) true x=some y  →
                             s.stream v (p.code s v j) true x=some z  →
                             p.code s v i=p.code s v j

def Wall.twig {s:Clay} {p:Bud} (h:Wall p s) : Twig where
    V:=earth s
    rad:=p.range0 s
    goes:=p.Hill s
    pairs:= fun {_ _} ⟨ha,hb,hc,_⟩=> ⟨ha,hb,(h.scaled hc).2.2⟩
    aim:=by
       rintro x y z ⟨ha,hb,hc,hp⟩ ⟨_,hd,he,hq⟩
       let i:=x.1
       cases ht:p.entry s x.1 with
       | zero=> rw [ht] at hp hq; grind
       | succ n=>
         cases n with
         | zero=> rw [ht] at hp hq; grind
         | succ n=>
           rw [ht] at hp hq
           have hs : 2 ≤ p.entry s x.1:=by omega
           have hu:= h.unique hc he hs x.2 ((walled _).1 ha).2 _ _ hp hq
           have hx: z.1=y.1:=by have h1:= (h.kite hc hs).1; have h2:=(h.kite he hs).1; grind
           apply Prod.ext hx
           grind
    projected:=by
       rintro x y z ⟨ha,hb,hc,hp⟩ ⟨hz,_,he,hq⟩ e
       apply Prod.ext e; rw [e] at hq
       cases ht:p.entry s x.1 with
       | zero=> rw [ht] at hp hq; grind
       | succ n=>
         cases n with
         | zero=> rw [ht] at hp hq; grind
         | succ n=>
           rw [ht] at hp hq
           have hs : 2 ≤ p.entry s x.1:=by omega
           have h1:=((h.kite hc hs).2 x.2 ((walled _).1 ha).2 true).2 _ hp
           have h2:=((h.kite hc hs).2 z.2 ((walled _).1 hz).2 true).2 _ hq
           grind

noncomputable def arena {p:Bud} {s:Clay}(h:p.Wall s):Arena :=
    ⟨s.l,s.b,s.d,s.q,s.cost,h.twig.tree,s.hand⟩

end Bud
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset
namespace Bud
variable (p:Bud) (s:Clay)

def invert (b:Bool) (a:Seat) : Seat := if b then a else (a.2,a.1)

def lit (s:Clay) (b:Bool) (a:Seat) (c:ℕ) : Option ℕ :=
    let (v,i):=invert b a
    if p.ready s v i then
      match p.entry s v with
      | 0=> if p.nextx s v 0=i+1 then some c else none
      | 1=> if p.nextx s v (s.echo v c)=i+1 then some c else none
      | _=> s.stream v (p.code s v i) b c
    else none

end Bud
end ExactDerandomization.Swirl

end

section

namespace ExactDerandomization.Swirl
open Relay Finset
namespace Bud
variable (p:Bud)

def putter (b:Bool) (_:Word) (a:Lore Panel) : Lore Seat :=
    (a.1,invert b a.2.2)
lemma putK(b):Kn (putter b):= by
   cases b
   · exact Kn.first.tuple (Kn.next.right.right.tuple Kn.next.right.left)
   · exact Kn.first.tuple Kn.next.right
def gate (b:Bool) (x:Word) (a:Lore Panel) : Bool:= p.allow.f x (putter b x a)
def chk (b:Bool) (x:Word) (a:Lore Panel):ℕ :=
     let u:=putter b x a
     p.mode.f x (u.1,u.2.1)
lemma chkK (b):Kn (p.chk b) := p.mode.runs.comp ((putK b).left.tuple (putK b).right.left)

def printx (b:Bool) (x:Word) (a : Lore Panel × ℕ) : Panel :=
    let u:= putter b x a.1
    let i:= p.after.f x (u.1,u.2.1,a.2)
    (if p.chk b x a.1 ≤ 1 then decide (i=u.2.2+1) else decide (a.2=1),
     a.1.2.2)

lemma printK (b): Kn (p.printx b) := by
   have hp := (putK b).comp (Kn.first (β:=ℕ))
   have hg := p.after.runs.comp (hp.left.tuple (hp.right.left.tuple Kn.next))
   exact (((p.chkK b).comp Kn.first).cond_le (Kn.fix _) (hg.eq hp.right.right.succ) (Kn.next.eq (Kn.fix _))).tuple Kn.first.right.right

def pureq (b:Bool) (x:Word) (a:Lore Panel) := p.printx b x (a,0)
lemma pureK (b) : Kn (p.pureq b) := (p.printK b).comp (Kn.identity.tuple (Kn.fix _))

def script (b:Bool) (x:Word) (a:Slip) := (p.stem b).f x (putter b x (a.1,dec a.2))
lemma scriptK (b) : Kn (p.script b) :=
   (p.stem b).runs.comp ((putK b).comp (Kn.first.tuple (Kn.unpack.comp Kn.next)))

def heedx (b:Bool) (x:Word) (a:Drain) : Site :=
   Pause (p.printx b x ((a.1.1,dec a.1.2),a.2.1)) a.2.2
lemma heedK (b): Kn (p.heedx b) := (Kn.wash.comp ((p.printK b).comp
    ((Kn.first.left.tuple (Kn.unpack.comp Kn.first.right)).tuple Kn.next.left))).tuple Kn.next.right

def tackle (b:Bool):Cog :=
   .bif (gear (p.gate b) (p.allow.runs.comp (putK b)))
         (.bif (gear (fun x a=> decide (p.chk b x a=0)) ((p.chkK b).eq (Kn.fix _)))
           (etch (p.pureq b) (p.pureK b))
           (.toss ⟨_,p.scriptK b⟩ ⟨_,p.heedK b⟩))
         (.edit ⟨_,Kn.next⟩)

def showall : Shows:= ⟨p.rad,p.mark,p.tackle⟩

end Bud
end ExactDerandomization.Swirl

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_AllocationPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Guarded allocation and finite instruction interfaces for recursive queries.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Generate allocation guards in LF. -/
namespace ExactDerandomization.Mint
open Relay Swirl Counter Finset
abbrev Node := Lore ℕ
abbrev Bean := Lore Seat

structure Rune where
   mode : Cub Node ℕ
   slip : Cub Node ℕ
   next : Cub Bean ℕ
   token : Cub Bean ℕ
   initMark : Cub Bean Bool

structure Valve where
   W : Cub ℕ ℕ
   T : Cub ℕ ℕ
   D : Cub ℕ ℕ
   depth : Cub ℕ ℕ
   clock : Cub ℕ ℕ
   tap : Cub ℕ Bool
   voted : Cub Node Bool
   reach : Bool → Cub Node ℕ
   storeU : Cub ℕ ℕ

structure Mill where
    A : ℕ
    r : Rune
    v : Valve
namespace Mill
variable (p:Mill)
def O (x:Word) (q:ℕ):Level:= ⟨p.v.W.f x q,p.v.T.f x q⟩
def E0 (x:Word) (q:ℕ):Level:=⟨p.v.depth.f x q,p.v.clock.f x q⟩
def shoot (_:Mill)(A:ℕ)(_:Word)(a:Node) := (caplen a.2)^A
lemma shootK : Kn (p.shoot p.A) := Kn.power _ (Kn.caplenK.comp Kn.next)
def total (x:Word)(q:ℕ):ℕ := min (p.v.storeU.f x q) (2^charge p.A (p.v.W.f x q) (p.v.T.f x q))
lemma totalK : Kn p.total :=
   Kn.cap p.v.storeU.runs (Kn.fix 2) (((Kn.fix p.A).times p.v.T.runs).add
                                                  ((Kn.fix (p.A*p.A)).times p.v.W.runs))

def loanP (x:Word) (a:Bean):Prop :=
    let q:=a.1
    let v:=a.2.1
    let z:=a.2.2
    let u:=p.O x q
    let L:=p.E0 x z
    L.w + p.v.D.f x q≤u.w ∧ span p.A (u.w-L.w) u.t L.t (lb v+1)
instance loanD (x:Word) (a:Bean):Decidable (p.loanP x a):=by unfold loanP span; infer_instance
def loan (x:Word)(a:Bean):Bool:= decide (p.loanP x a)

lemma conj {α} [Wire α] (h j : PT α Bool) (he:Kn h) (hs:Kn j):
   Kn (fun x a=> h x a&&j x a):=by
   convert he.cond hs (Kn.fix false) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; cases e:h x a <;> simp []
lemma loanK : Kn p.loan:= by
   have ht: Kn (fun (_:Word)(a:Bean)=>a.1):=Kn.first
   have hv: Kn (fun (_:Word)(a:Bean)=>a.2):=Kn.next
   have hf:=p.v.W.runs.comp ht; have he:=p.v.D.runs.comp ht
   have hz:=p.v.depth.runs.comp hv.right; have ha := p.v.clock.runs.comp hv.right
   have hc: Kn (fun (_:Word)(_a:Bean)=>p.A):=Kn.fix _
   have hl:= ((hv.left.bl.succ).add (hc.times ha)).le
             ((hc.times (p.v.T.runs.comp ht)).add (((hc.times hc).times (hf.sub hz))))
   convert conj _ _ ((hz.add he).le hf) hl using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   simp only [loan, loanP, span, O, E0]
   exact Bool.decide_and ..

def axis (_:Word)(a:Bean):Node :=(a.1,a.2.1)
lemma axisK : Kn axis:=Kn.first.tuple Kn.next.left

def road (b:Bool) (x:Word) (a:Bean) :=
    let n:=axis x a
    let s:=p.r.slip.f x n
    if p.r.mode.f x n ≤ 1 then s else p.v.reach b |>.f x (s,p.r.token.f x a)
lemma roadK (b) : Kn (p.road b):=
    (p.r.mode.runs.comp axisK).cond_le (Kn.fix 1) (p.r.slip.runs.comp axisK)
       ((p.v.reach b).runs.comp ((p.r.slip.runs.comp axisK).tuple p.r.token.runs))

def limits (x:Word) (a:Bean):Bool :=
   decide (a.2.2< p.total x a.1) && decide (a.2.2 < p.shoot p.A x (axis x a))
lemma limitsK: Kn p.limits := conj _ _ (Kn.next.right.lt (p.totalK.comp Kn.first))
                                                   (Kn.next.right.lt (p.shootK.comp axisK))
def good0 (x:Word)(a:Bean):Bool:=
  let m:=p.r.mode.f x (axis x a)
  let t:=p.r.slip.f x (axis x a)
  let b:=p.r.token.f x a
  let z:= fun u=>p.loan x (a.1,a.2.1,p.road u x a)
  if m=0 then true else
   (z true && z false) && (if m=1 then p.v.tap.f x t else
          p.v.voted.f x (t,b) && decide (p.r.next.f x (a.1,a.2.1,b)=a.2.2+1))
lemma good0K : Kn p.good0:= by
   have ha : Kn (fun (_:Word)(a:Bean)=>a.1):=Kn.first
   have hb : Kn (fun (_:Word)(a:Bean)=>a.2):=Kn.next
   have h:=p.r.mode.runs.comp axisK; have he:=p.r.slip.runs.comp axisK
   have hv(b:Bool) := p.loanK.comp (ha.tuple (hb.left.tuple (p.roadK b)))
   exact h.cond_eq (Kn.fix 0) (Kn.fix _) (conj _ _ (conj _ _ (hv true) (hv false))
        (h.cond_eq (Kn.fix 1) (p.v.tap.runs.comp he)
           (conj _ _ (p.v.voted.runs.comp (he.tuple p.r.token.runs))
            ((p.r.next.runs.comp (ha.tuple (hb.left.tuple p.r.token.runs))).eq (hb.right.succ)))))
def permit (x:Word)(a:Bean):Bool:= (p.limits x a && p.limits x (a.1,a.2.2,a.2.1)) && p.good0 x a
lemma permitK : Kn p.permit:=conj _ _ (conj _ _ p.limitsK
          (p.limitsK.comp (Kn.first.tuple (Kn.next.right.tuple Kn.next.left)))) p.good0K

def bud :Bud :=⟨⟨_,p.shootK⟩, p.r.initMark,⟨_,p.permitK⟩,p.r.mode,p.r.next,p.r.token,fun b=>⟨_, p.roadK b⟩⟩

/-- semantic call responses -/
structure Fuel where
    l:Lot
    q:ℕ
    domain: Finset ℕ
    hand:ℕ→ℕ
    echo:ℕ→ℕ→ℕ
    stream:ℕ→ℕ→Bool→ℕ→Option ℕ
abbrev price := p.A*(2*p.A+40)
abbrev slipk (s:Fuel)(x) := p.r.slip.f s.l.x (s.q,x)
def clay (s:Fuel):Clay:=
   ⟨s.l,p.O s.l.x s.q,p.v.D.f s.l.x s.q,s.q,p.price,
       range (p.total s.l.x s.q),s.domain,s.hand,
       fun v x=>s.echo (p.slipk s v) x, fun v=>s.stream (p.slipk s v)⟩
abbrev entitled (s:Fuel)(q:ℕ) := ∃ v,p.loanP s.l.x (s.q,v,q)

def motor (s:Fuel) (q z:ℕ) (b:Bool) (c:ℕ): Site :=
    match s.stream q z b c with
    | none=> (0,s.hand c)
    | some w=> (1,s.hand w)
structure Fires (s:Fuel):Prop where
   ax: 1≤ p.A
   wp : 1 ≤ (p.O s.l.x s.q).w
   openL : ∀ q,s.l.book q=p.E0 s.l.x q
   hands : ∀ i∈s.domain,s.hand i ≤ s.l.F.limit
   ring : ∀ t,p.v.tap.f s.l.x t=true → entitled p s t → ∀ i∈s.domain,
       Boots s.l.x s.l.F s.l.P t s.l.P (0,s.hand i) (s.echo t i,s.hand i)
   rout : ∀ t z,p.v.voted.f s.l.x (t,z)=true →
      (∀ b,entitled p s ((p.v.reach b).f s.l.x (t,z))) →
      ∀ i∈s.domain,∀ b, Boots s.l.x s.l.F s.l.P ((p.v.reach b).f s.l.x (t,z)) s.l.P (0,s.hand i)
                          (motor s t z b i) ∧
                        ∀ j,s.stream t z b i=some j → j∈s.domain ∧ s.stream t z (!b) j=some i
   uniq : ∀ {t i z y a b}, s.stream t z true i=some a → s.stream t y true i=some b →
          z=y

lemma plusbase {a b:ℕ} (x:Bool) :
   lb (enc ((x,a,b):Panel))+1≤lb a*2+lb b+7:=by
   have hx:=measure_pair x (a,b)
   have hv:= measure_pair a b
   have he : Relay.measure x=1 := by cases x<;> rfl
   change Relay.measure (x,a,b)+1 ≤ Relay.measure a*2+Relay.measure b+7
   omega
lemma lumax {v i}(_:1≤p.A)
    (h:i≤ (caplen v)^p.A) :
    lb i≤ lb v*p.A+1 := by
   have he:=lb_mono h
   rw [caplen,← pow_mul,lb_shift] at he
   exact he
lemma cheaply {i v}(hA:1≤p.A) (h:i≤ (caplen v)^p.A) (b y:Bool) :
   lb (enc ((y,Bud.invert b (v,i)):Panel))+1 ≤ (2*p.A+40)*lb v:= by
   have hs:=p.lumax hA h
   cases b
   · change lb (enc (y,i,v))+1≤_

     have he:= plusbase (a:=i) (b:=v) y
     nlinarith [lb_pos v]
   change lb (enc (y,v,i))+1≤_
   have he:=plusbase (a:=v) (b:=i) y
   nlinarith [lb_pos v]

end Mill
end ExactDerandomization.Mint

end

section

namespace ExactDerandomization.Mint
open Relay Swirl Counter Finset
namespace Mill
variable (p:Mill) (s:Fuel)

abbrev view (v i:ℕ):Bean :=(s.q,v,i)
abbrev compo (v) := p.r.mode.f s.l.x (s.q,v)
abbrev label (v _ z:ℕ) := p.r.next.f s.l.x (view s v z)
abbrev wherep (v i) := p.r.token.f s.l.x (view s v i)

abbrev faith (v t) := p.loanP s.l.x (view s v t)
abbrev afoot (v) :=
    p.v.tap.f s.l.x (p.slipk s v)=true ∧ p.faith s v (p.slipk s v)
abbrev swept (v i:ℕ)(b:Bool) :=
   (p.v.reach b).f s.l.x (p.slipk s v,i)
abbrev swift (v z:ℕ) :=
      p.v.voted.f s.l.x (p.slipk s v,z)=true ∧ ∀ b,p.faith s v (p.swept s v z b)

lemma bright {v i} (h:p.compo s v=1) :
    p.good0 s.l.x (view s v i)=true ↔ p.afoot s v:= by
   unfold compo at h
   simp [view,afoot,good0,axis,h,road,slipk,loan,faith,and_comm]
lemma abroad {v i} (h:2≤ p.compo s v) :
    p.good0 s.l.x (view s v i)=true ↔
       p.swift s v (p.wherep s v i) ∧ p.label s v i (p.wherep s v i)=i+1 := by
   unfold compo at h; let x:=p.r.mode.f s.l.x (s.q,v)
   change 2 ≤ x at h
   have he:p.r.mode.f s.l.x (s.q,v)≠0:=by change x≠0; omega
   have hk:p.r.mode.f s.l.x (s.q,v)≠1:=by change x≠1; omega
   have hm:¬ p.r.mode.f s.l.x (s.q,v)≤1:=by change ¬ x≤1; omega
   simp [view,wherep,label,good0,road,axis,loan,swift,hm,he,hk,swept,faith,slipk]
   tauto

lemma stamp (b:Bool) {v i} (h:p.compo s v=1) :
    p.road b s.l.x (view s v i)=p.slipk s v:=by simp_all [road,compo,axis,slipk]
lemma stampm (b:Bool) {v i} (h:2≤p.compo s v) :
    p.road b s.l.x (view s v i)=p.swept s v (p.wherep s v i) b := by
   unfold road; exact ite_eq_right (by change ¬ p.compo s v ≤ 1; omega)

lemma approved {v i} :
    p.bud.ready (p.clay s) v i=true ↔
     (v∈(p.clay s).raw ∧ i∈(p.clay s).raw ∧ i < caplen v ^ p.A ∧ v < caplen i ^ p.A) ∧
      p.good0 s.l.x (view s v i)=true:= by
   change (((decide (i < p.total s.l.x s.q) && decide (i < caplen v ^ p.A)) &&
     (decide (v < p.total s.l.x s.q) && decide (v < caplen i ^ p.A))) &&
     p.good0 s.l.x (s.q, v, i)) = true ↔ _
   simp only [Bool.and_eq_true, decide_eq_true_eq, clay, mem_range]
   tauto

namespace Fires
variable {p s}
lemma tilt (h:Fires p s): p.bud.Wall (p.clay s):= by
   let w:=p.O s.l.x s.q
   let v:=p.clay s
   change p.bud.Wall v
   have hc := h.ax; have hw: 1≤ w.w:=h.wp
   refine ⟨fun {a b} hz=>(p.approved s).1 hz|>.1,fun {a c} ha hs i hi b=>?_,fun {a b} hs he dir=>?_,
           fun {a b} hs he x hx dir=>?_, fun {a b} hs he=>?_, ?_⟩
   · change i ≤ caplen a ^p.A at hi
     refine ⟨h.hands _ hs,?_⟩
     replace ha: a<2^(charge p.A w.w w.t) :=
       lt_of_lt_of_le (mem_range.1 ha) (min_le_right ..)
     have hh : lb a≤ charge p.A w.w w.t:=modest ha (by unfold charge; nlinarith)
     have he:lb (enc ((b,a,i):Panel))+1≤(2*p.A+40)*lb a:=p.cheaply hc hi true b
     have hl:=span_mono (show span p.A w.w w.t 0 (lb a) by unfold span charge at *; omega)
                   (D:=p.price) (by unfold price; nlinarith) hc
     have hz:=lax (show span p.A w.w w.t 0 (lb a) by unfold span charge at *; omega) (m:=2*p.A+40)
               (D:=p.price) (by unfold price; nlinarith) hc
     change span p.price w.w w.t 0 (lb (enc ((b,a,i):Panel))+1)
     have hv : p.price*p.A ≤ p.price*p.price:=by unfold price; nlinarith
     unfold span; nlinarith [Nat.mul_le_mul_right w.w hv]
   · let f:=p.road dir s.l.x (view s a b)
     let u:=p.E0 s.l.x f
     obtain ⟨hh,ht⟩:= (p.approved s).1 hs
     change p.compo s a≠0 at he
     have hl: p.faith s a f:=by
        by_cases hx:p.compo s a=1
        · rw [show f=p.slipk s a from p.stamp s dir hx]
          exact ((p.bright s hx).1 ht).2
        have hg:2≤ p.compo s a:=by omega
        rw [show f=p.swept s a (p.wherep s a b) dir from p.stampm s dir hg]
        exact ((p.abroad s hg).1 ht).1.2 dir
     change u.w+v.d≤w.w ∧ span p.A (w.w-u.w) w.t u.t (lb a+1) at hl
     change s.l.jump p.price w v.d (enc ((false,(if dir then (a,b) else (b,a))):Panel)) f
     unfold Lot.jump; rw [h.openL]; change u.w+v.d≤w.w ∧ _
     have hz:= lax hl.2 (m:=2*p.A+40) (D:=p.price) (by unfold price; nlinarith) hc
     have hv : p.price*p.A ≤ p.price*p.price:=by unfold price; nlinarith
     have hh1:= p.cheaply hc hh.2.2.1.le dir false
     refine ⟨hl.1,?_⟩

     change span p.price (w.w-u.w) w.t u.t (lb (enc ((false,Bud.invert dir (a,b)):Panel))+1)
     unfold span; nlinarith [Nat.mul_le_mul_right (w.w-u.w) hv]
   · change p.compo s a=1 at he
     have hl:= (p.bright s he).1 ((p.approved s).1 hs).2
     have hs := h.ring (p.slipk s a) hl.1 ⟨_,hl.2⟩ x hx
     change Boots s.l.x s.l.F s.l.P (p.road dir s.l.x (view s a b)) _ _ _
     rw [p.stamp s dir he]
     exact hs
   · change 2 ≤ p.compo s a at he
     have hp:= (p.abroad s he).1 ((p.approved s).1 hs).2
     refine ⟨hp.2,fun x hx dir=>?_⟩
     have hy:=h.rout _ _ hp.1.1 (fun b=> ⟨_,hp.1.2 b⟩) x hx dir
     refine ⟨?_,hy.2⟩
     change Boots s.l.x _ _ (p.road dir s.l.x (view s a b)) _ _ _
     rw [p.stampm s dir he]; exact hy.1
   · intro v i j _ _ _ x _ y z g e
     exact h.uniq g e
end Fires

end Mill
end ExactDerandomization.Mint

end

section

namespace ExactDerandomization.Mint
open Relay Swirl Finset
namespace Mill
variable (p:Mill) (s:Fuel)
abbrev prize := charge p.A (p.O s.l.x s.q).w (p.O s.l.x s.q).t
def Reserve := 2^prize p s ≤ p.v.storeU.f s.l.x s.q
def fitting (x y:ℕ) := lb x≤ prize p s ∧ lb y≤prize p s ∧
                           lb x ≤ lb y*p.A ∧ lb y ≤ lb x*p.A
abbrev minted:=p.bud.Hill (p.clay s)

abbrev mate (v:Dot) := ∀ y,¬ p.minted s v y
end Mill
end ExactDerandomization.Mint

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_Amplification
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Two independent finite-coin trials and the inclusion of one-sided in two-sided randomized logspace.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Interleaved parallel two-run one-sided-error amplification for concrete
tables. There is no reset pass: both copies start in fresh configurations.
The input heads and work tapes are duplicated. Each pair of fresh coin bits
supplies one step of each copy; a halted copy stutters and ignores its bits.
-/

namespace ExactDerandomization.Table.TM

variable {S W H : Type} (P : TM S W H)

abbrev PS (S : Type) := (S × S) × Option Bool

def ans (a b : Option Bool) : Option Bool :=
  match a,b with
  | some c, some d => some (c || d)
  | _, _ => none

def combineAct (a b : Act S W H) : Act (PS S) (W⊕W) (H⊕H) :=
  { next := ((a.next, b.next), none)
    write := Sum.elim a.write b.write
    workMove := Sum.elim a.workMove b.workMove
    inputMove := Sum.elim a.inputMove b.inputMove }

def twice : TM (PS S) (W⊕W) (H⊕H) :=
  { start := ((P.start,P.start), none)
    out := fun s => match s.2 with
      | some _ => none
      | none => ans (P.out s.1.1) (P.out s.1.2)
    go := fun s i v coin => match s.2 with
      | none => idle (s.1, some coin) v
      | some c => combineAct
          (P.goStutter s.1.1 (fun j => i (.inl j)) (fun k => v (.inl k)) c)
          (P.goStutter s.1.2 (fun j => i (.inr j)) (fun k => v (.inr k)) coin) }

def join {n : ℕ} (c d : Conf S W H n) (p : Option Bool) : Conf (PS S) (W⊕W) (H⊕H) n :=
  ⟨((c.state,d.state),p), Sum.elim c.inputPos d.inputPos, Sum.elim c.workPos d.workPos,
    Sum.elim c.work d.work⟩

def pend (a b : S) (p : Bool) : Option Bool :=
  if ans (P.out a) (P.out b) = none then some p else none

def ev (coins : CoinTape) : CoinTape := fun t => coins (t*2)
def od (coins : CoinTape) : CoinTape := fun t => coins (t*2+1)

abbrev Flips (t : ℕ) := Fin t → Bool

def flipSplit (t : ℕ) : Flips (t*2) ≃ Flips t × Flips t where
  toFun f := (fun i => f ⟨i*2, by omega⟩, fun i => f ⟨i*2+1, by omega⟩)
  invFun g := fun i =>
    if i.val % 2 = 0 then g.1 ⟨i.val/2, by omega⟩ else g.2 ⟨i.val/2, by omega⟩
  left_inv f := by
    funext i
    dsimp
    split
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  right_inv g := by
    apply Prod.ext
    · funext i; simp
    · funext i
      have he (i : ℕ) : (i*2+1)%2 = 1 := by omega
      have hd (i : ℕ) : (i*2+1)/2 = i := by omega
      simp [he, hd]

abbrev wins (x : Word) (t : ℕ) : Flips t → Prop :=
  fun f => P.out (P.run x (Machine.extendCoins f) t).state = some true

abbrev Losers (x : Word) (t : ℕ) := { f // ¬ P.wins x t f }

end ExactDerandomization.Table.TM

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ContourPrograms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Canonical contour queries and bounded path selection.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Sub
open Relay Swirl Mint Counter

/-- Common path-table scripts. The prefix of the digit stream attached
to an endpoint will be assembled with repeated stationary queries from
the initiation. use steps=0 for the plain cap kernel. -/
structure Bow where
    alpha : Cub ℕ ℕ
    clipA : Cub ℕ ℕ
    ports : Cub ℕ ℕ
    steps : Cub ℕ ℕ
    dress : Cub Bean ℕ
    scent : Cub Node ℕ
    padding : Cub ℕ ℕ
    ask : Cub Node ℕ
    before : Cub Bean ℕ
    knot : Cub Bean ℕ
    other : Cub Bean ℕ
    passp : Cub Bean ℕ
    haskid : Cub Bean Bool

abbrev Jet := ℕ×ℕ×ℕ×ℕ×ℕ
namespace Jet
abbrev band (v:Jet):= v.1
abbrev port (v:Jet):= v.2.1
abbrev rune (v:Jet):=v.2.2.1
abbrev invp (v:Jet):=v.2.2.2.1
abbrev sizeJ (v:Jet):=v.2.2.2.2
def jik (v:Jet) (b h e:ℕ) :Jet:=(b,port v,h,e,sizeJ v)
def turn (v:Jet) (b:ℕ):Jet:=jik v b (rune v) (invp v)

def cap (s:ℕ):Jet:= dec (fore s)
lemma capK {α} [Wire α] (v:PT α ℕ) (h:Kn v):Kn (fun x a=>cap (v x a)):=
                 Kn.unpack.comp h.top
lemma jikK {α} [Wire α] (v:PT α Jet) (b h e:PT α ℕ) (hv:Kn v) (hb:Kn b) (hh:Kn h) (he:Kn e):
     Kn (fun x a=> jik (v x a) (b x a) (h x a) (e x a)) :=
      hb.tuple (hv.right.left.tuple (hh.tuple (he.tuple hv.right.right.right.right)))
lemma turnK {α} [Wire α] (v:PT α Jet) (b:PT α ℕ) (hv:Kn v) (hb:Kn b):
     Kn (fun x a=>turn (v x a) (b x a)) :=
       jikK _ _ _ _ hv hb hv.right.right.left hv.right.right.right.left
def tug (s:ℕ)(v:Jet):ℕ:= cord (enc v) s
lemma tugK {α} [Wire α] (s:PT α ℕ) (v:PT α Jet) (hs:Kn s)(hv:Kn v):
   Kn (fun x a=>tug (s x a) (v x a)) := (Kn.wash.comp hv).push hs
@[simp] lemma cap_tug (v:Jet ) (s): cap (tug s v)=v:= by simp [cap,tug]
@[simp] lemma aft_tug (v:Jet ) (s): aft (tug s v)=s:= by simp [tug]
end Jet
abbrev Card := ℕ×ℕ×ℕ×ℕ

def cname (b p i s:ℕ): ℕ := enc ((b,p,i,s):Card)
abbrev prime (p) :=cname 0 p 0 0
abbrev tell (p i s):=cname 1 p i s
abbrev going (p s):=cname 2 p 0 s
abbrev done (p) :=cname 3 p 0 0
lemma cnameK {α} [Wire α] (b p i s:PT α ℕ) (h:Kn b) (hp:Kn p) (hi:Kn i) (hs:Kn s):
    Kn (fun x a=>cname (b x a ) (p x a ) (i x a ) (s x a)) :=
       Kn.wash.comp (h.tuple (hp.tuple (hi.tuple hs)))
@[simp] lemma decname (b p i s):dec (cname b p i s)=((b,p,i,s):Card) := Wire.eq _

namespace Bow
variable (p:Bow)

def readyJ (x:Word) (a:Node):Jet:=(0,a.2,0,0,p.padding.f x a.1)
lemma readyK : Kn p.readyJ :=
    (Kn.fix _).tuple (Kn.next.tuple ((Kn.fix _).tuple ((Kn.fix _).tuple (p.padding.runs.comp Kn.first))))

def hint (α:ℕ)(f:Jet):Bean:=(α,Jet.port f,Jet.rune f)

abbrev Xtra := Node×ℕ×ℕ
def along (x:Word) (a:Xtra) :=
   p.other.f x (hint a.2.2 (dec a.2.1))
def journey : PT Node ℕ :=
    sweep p.along (fun x a=> windback x a.2) (fun x a=>p.alpha.f x a.1)
               (fun x a=>p.clipA.f x a.1)
lemma hintK {α} [Wire α] (f:PT α ℕ)(v:PT α Jet)(h:Kn f)(e:Kn v):
    Kn (fun x a=> hint (f x a) (v x a)):=h.tuple (e.right.left.tuple e.right.right.left)
lemma journeyK : Kn p.journey:= Kn.sweepK _ _ _ _
        (p.other.runs.comp (hintK _ _ Kn.next.right (Kn.unpack.comp Kn.next.left)))
        (Kn.windbackK.comp Kn.next) (p.alpha.runs.comp Kn.first)
              (p.clipA.runs.comp Kn.first)

abbrev Cap := ℕ×ℕ×ℕ
abbrev Lift := ℕ×ℕ×ℕ×ℕ
abbrev purec (i:ℕ):Cap :=(0,0,i)
def inprog (x:Word) (a:Lift) : Cap :=
   let (q,o,s,i):=a
   let v:=Jet.cap s
   let t:=aft s
   let α:=p.journey x (q,t)
   let H:= hint α v
   let work := fun z=> going o (Jet.tug t z) + 1
   if Jet.band v=0 then (1,p.ask.f x (α,Jet.port v), if i=0 then 0 else work (Jet.jik v 1 i 0))
   else if Jet.band v=1 then (2,p.before.f x H,work (Jet.jik v 2 (Jet.rune v) i))
   else if Jet.band v=2 then
      if p.haskid.f x H then
         purec (going o (Jet.tug (Jet.tug t (Jet.turn v 3)) (p.readyJ x (p.other.f x H,p.passp.f x H)))+1)
      else purec (work (Jet.turn v 4))
   else if Jet.band v=4 then (2,p.knot.f x H,work (Jet.turn v 5))
   else if Jet.band v=5 then
         if t≤1 then purec (done o+1)
         else purec (going o (Jet.tug (aft t) (Jet.turn (Jet.cap t) 4))+1)
   else purec 0

lemma pureK {α} [Wire α] (x:PT α ℕ) (h:Kn x) : Kn (fun w a=>purec (x w a)) :=
   (Kn.fix _).tuple ((Kn.fix _).tuple h)
lemma goingK {α} [Wire α] (x y:PT α ℕ)(h:Kn x)(g:Kn y) :
    Kn (fun w a=> going (x w a ) (y w a)+1) :=
            (cnameK _ _ _ _ (Kn.fix 2) h (Kn.fix 0) g).succ

set_option maxRecDepth 2048 in
lemma progK: Kn p.inprog:=by
    have h:Kn (fun (_:Word) (a:Lift)=>a.1):=Kn.first
    have e:Kn (fun (_:Word)(a:Lift)=>a.2):=Kn.next
    let o:PT Lift ℕ:=fun _ a=>a.2.1
    let T:PT Lift ℕ:=fun _ a=> aft a.2.2.1
    let F:PT Lift Jet:=fun _ a=> Jet.cap a.2.2.1
    let A:PT Lift ℕ:=fun x a=> p.journey x (a.1,T x a)
    have hs:Kn o:=e.left
    have hw:Kn T:=e.right.left.tail
    have hf:Kn F:=Jet.capK _ e.right.left
    have ha:Kn A:=p.journeyK.comp (h.tuple hw)
    have hp:=hintK A F ha hf
    let work (z:PT Lift Jet):PT Lift ℕ:=fun x a=>going (o x a) (Jet.tug (T x a) (z x a))+1
    have hk (v : PT Lift Jet) (h:Kn v):Kn (work v):=goingK _ _ hs (Jet.tugK _ _ hw h)
    have hi:=e.right.right
    have hc:=hf.left
    let xik (k b:ℕ) (u:PT Lift ℕ) := fun x a=>Jet.jik (F x a) k (u x a) b
    let w2 : PT Lift Jet:=fun x a=>Jet.jik (F x a) 2 (Jet.rune (F x a)) (a.2.2.2)
    have hy : Kn w2:=Jet.jikK _ _ _ _ hf (Kn.fix _) hf.right.right.left hi
    let turn (i:ℕ):PT Lift Jet:= fun x a=>Jet.turn (F x a) i
    have hx(i):Kn (turn i):=Jet.turnK _ _ hf (Kn.fix _)
    exact hc.cond_eq (Kn.fix 0)
       ((Kn.fix _).tuple ((p.ask.runs.comp (ha.tuple hf.right.left)).tuple
                (hi.cond_eq (Kn.fix 0) (Kn.fix _) (hk (xik 1 0 _) (Jet.jikK _ _ _ _ hf (Kn.fix _) hi (Kn.fix _))))))
       (hc.cond_eq (Kn.fix 1)
          ((Kn.fix _).tuple ((p.before.runs.comp hp).tuple (hk _ hy)))
       (hc.cond_eq (Kn.fix 2)
         ((p.haskid.runs.comp hp).cond
            (pureK _ (goingK _ _ hs (Jet.tugK _ _ (Jet.tugK _ _ hw (hx 3))
                    (p.readyK.comp ((p.other.runs.comp hp).tuple (p.passp.runs.comp hp))))))
            (pureK _ (hk _ (hx 4))))
       (hc.cond_eq (Kn.fix 4)
          ((Kn.fix _).tuple ((p.knot.runs.comp hp).tuple (hk _ (hx 5))))
       (hc.cond_eq (Kn.fix 5)
          (hw.cond_le (Kn.fix 1)
             (pureK _ ((cnameK _ _ _ _ (Kn.fix 3) hs (Kn.fix 0) (Kn.fix 0)).succ))
             (pureK _ (goingK _ _ hs (Jet.tugK _ _ hw.tail
                (Jet.turnK _ _ (Jet.capK _ hw) (Kn.fix 4))))))
          (Kn.fix _)))))

end Bow
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter
namespace Bow
variable (p:Bow)

abbrev Cover:= ℕ×Card×ℕ
def air (x:Word)(a:Cover):Cap :=
   let (q,v,h):=a
   let (b,o,i,w):=v
   if b=0 then purec (if o<p.ports.f x q then tell o 0 1+1 else 0)
   else if b=1 then
     if i<p.steps.f x q then (1,p.dress.f x (q,o,i),tell o (i+1) (cord h w)+1)
     else
       let z:=p.scent.f x (q,w)
       purec (going z (Jet.tug 1 (p.readyJ x (p.alpha.f x q,o)))+1)
   else if b=2 then p.inprog x (q,o,w,h)
   else purec 0

def loom (x:Word)(a:Bean) := p.air x (a.1,dec a.2.1,a.2.2)
lemma airK : Kn p.air:= by
   have hp:Kn (fun (_:Word)(a:Cover)=>a.2) :=Kn.next
   have h:Kn (fun (_:Word)(a:Cover)=>a.1) :=Kn.first
   have hv:=hp.left
   have hb:=hv.left
   have ho:=hv.right.left
   have hi:=hv.right.right.left
   have hw:=hv.right.right.right
   exact hb.cond_eq (Kn.fix 0)
       (pureK _ (ho.cond_lt (p.ports.runs.comp h)
            ((cnameK _ _ _ _ (Kn.fix 1) ho (Kn.fix 0) (Kn.fix 1)).succ) (Kn.fix 0)))
       (hb.cond_eq (Kn.fix 1)
          (hi.cond_lt (p.steps.runs.comp h)
             ((Kn.fix 1).tuple ((p.dress.runs.comp (h.tuple (ho.tuple hi))).tuple
                  ((cnameK _ _ _ _ (Kn.fix 1) ho hi.succ (hp.right.push hw)).succ)))
             (pureK _ (goingK _ _ (p.scent.runs.comp (h.tuple hw)) (Jet.tugK _ _ (Kn.fix 1)
                                     (p.readyK.comp ((p.alpha.runs.comp h).tuple ho))))))
       (hb.cond_eq (Kn.fix 2)
            (p.progK.comp (h.tuple (ho.tuple (hw.tuple hp.right))))
            (Kn.fix _)))
lemma loomK : Kn p.loom:=p.airK.comp (Kn.first.tuple ((Kn.unpack.comp Kn.next.left).tuple Kn.next.right))

/-- token extraction (destination) -/
def peel (v:Card):ℕ :=
   let f:=Jet.cap v.2.2.2
   if Jet.band f=2 then Jet.invp f else 0
def peel0 (_:Word)(a:Bean):ℕ:=
    let v:= (dec a.2.2:Card)
    if v.1=2 then peel v else 0
lemma peelK : Kn peel0:=by
    let d (_:Word) (a:Bean):= (dec a.2.2:Card)
    have he:Kn d:=Kn.unpack.comp Kn.next.right
    have hf:= Jet.capK _ he.right.right.right
    exact he.left.cond_eq (Kn.fix 2)
       (hf.left.cond_eq (Kn.fix 2) hf.right.right.right.left (Kn.fix 0)) (Kn.fix 0)

def stripe0 (x:Word)(a:Bean):Bool :=
    let (q,v,i):=a
    let t:= (dec v:Card).2.1
    if i=0 then if v=done t then true else if v=Sub.prime t then decide (t < p.ports.f x q) else false
    else false
lemma stripeK : Kn p.stripe0:= by
    let d (_:Word) (a:Bean):= (dec a.2.1:Card)
    have he:Kn d:=Kn.unpack.comp Kn.next.left
    have hi:Kn (fun (_:Word) (a:Bean)=>a.2):=Kn.next
    have ht:=he.right.left
    exact hi.right.cond_eq (Kn.fix 0)
       (hi.left.cond_eq (cnameK _ _ _ _ (Kn.fix 3) ht (Kn.fix 0) (Kn.fix 0))
              (Kn.fix _) (hi.left.cond_eq (cnameK _ _ _ _ (Kn.fix 0) ht (Kn.fix 0) (Kn.fix 0))
                      (ht.lt (p.ports.runs.comp Kn.first)) (Kn.fix _)))
       (Kn.fix _)

def reader (x:Word)(a:Node) := p.loom x (a.1,a.2,0)
lemma readerK : Kn p.reader := p.loomK.comp (Kn.first.tuple (Kn.next.tuple (Kn.fix _)))

def Rune0 (p:Bow): Rune :=
    ⟨⟨fun x a=> (p.reader x a).1, p.readerK.left⟩,⟨fun x a=> (p.reader x a).2.1, p.readerK.right.left⟩,
       ⟨fun x a=> (p.loom x a).2.2,p.loomK.right.right⟩,
       ⟨_,peelK⟩,⟨_,p.stripeK⟩⟩

end Bow
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter

/-- Settings for local correctness at a contour invocation. -/
structure Quill where
    b : Bow
    v : Valve
    s : Mill.Fuel
    k : ℕ
    A : ℕ
    grit : ℕ→ℕ
    bulk : ℕ→ℕ

namespace Quill
variable (u:Quill)
def p : Mill:=⟨u.A,u.b.Rune0,u.v⟩
abbrev x0 :=u.s.l.x
abbrev q:=u.s.q
abbrev B:=u.p.O u.x0 u.q
abbrev H:=u.b.steps.f u.x0 u.q
abbrev child:=u.b.alpha.f u.x0 u.q
abbrev ceiling:=u.b.clipA.f u.x0 u.q

structure Tidy : Prop where
    run : u.p.Fires u.s
    gain : 100 ≤ u.k
    reach : 1000*u.k^2 ≤ u.A
    reserve : Mill.Reserve u.p u.s
    gap0 : u.v.D.f u.x0 u.q=1
    early : u.H ≤ u.B.t+u.k
    steady : u.grit u.child =1
    openR : u.bulk u.child≤u.B.w

def Cush (v i : ℕ) := lb v≤20*u.k*i ∧ i≤4*lb v

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter
namespace Quill
variable (u:Quill)

abbrev Cr (x y : Swirl.Dot) := u.p.minted u.s x y
abbrev Track := Relation.ReflTransGen u.Cr

abbrev Aq (b p i s : ℕ) (j) := u.b.air u.x0 (u.q,(b,p,i,s),j)

abbrev garnish (p i) := u.b.dress.f u.x0 (u.q,p,i)
def chainR (p c:ℕ) (i:ℕ):ℕ := forNat (fun k v=> cord (u.s.echo (u.garnish p k) c) v) 1 i
abbrev scent (p c) := u.b.scent.f u.x0 (u.q,u.chainR p c u.H)

def Stringent (z:ℕ):=u.H ≤ lb z ∧ lb z ≤ u.k*(u.H+1)

structure Gown (p c:ℕ):Prop where
    lengthp : lb p≤ u.k
    known : p < u.b.ports.f u.x0 u.q
    lens : ∀ i < u.H,lb (u.s.echo (u.garnish p i) c) ≤ u.k
    law0 : ∀ i < u.H, i+u.v.clock.f u.x0 (u.garnish p i) ≤ u.B.t+u.k ∧
                 u.v.depth.f u.x0 (u.garnish p i)+1 ≤ u.B.w ∧
                 u.v.tap.f u.x0 (u.garnish p i)=true
    hair : u.Stringent (u.scent p c)

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter
namespace Quill
variable (u:Quill)

abbrev fill (a p) := u.b.readyJ u.x0 (a,p)
abbrev hear (a p) := u.b.ask.f u.x0 (a,p)
abbrev tagH (a p h:ℕ):Bean:=(a,p,h)
abbrev callB (a p h) := u.b.before.f u.x0 (tagH a p h)
abbrev callP (a p h) := u.b.knot.f u.x0 (tagH a p h)
abbrev lower (a p h) := u.b.other.f u.x0 (tagH a p h)
abbrev portD (a p h) := u.b.passp.f u.x0 (tagH a p h)
abbrev dives (a p h) := u.b.haskid.f u.x0 (tagH a p h)
def kidJ (a p h e b:ℕ) : Jet:= (u.fill a p).jik b h e

def calm (a t:ℕ):= u.v.clock.f u.x0 t=0 ∧ u.v.depth.f u.x0 t+u.grit a ≤ u.bulk a

def Orders (a q v:ℕ):Prop :=
    u.v.voted.f u.x0 (q,v)=true ∧ ∀ b,u.calm a ((u.v.reach b).f u.x0 (q,v))

def little (a:ℕ) (f:Jet) :=
   u.grit a≤lb (enc f) ∧ lb (enc f) ≤u.k*u.grit a

structure Rating (a p:ℕ) : Prop where
   insured : a≤u.ceiling
   positive : 1≤u.grit a
   reach : u.grit a ≤ u.bulk a
   littleR : u.little a (u.fill a p)
   get : u.v.tap.f u.x0 (u.hear a p)=true
   heat : u.calm a (u.hear a p)

structure Bolts (a p h e :ℕ) : Prop where
    before0 : u.little a (u.kidJ a p h 0 1)
    passed : ∀ i ≤ 5, u.little a (u.kidJ a p h e i)
    forward0 : u.Orders a (u.callB a p h) e
    post : u.Orders a (u.callP a p h) 0

/-- canonical path selection supplies a coherent and costed path, not just a
validity bit. -/
structure Chess (a p h e c z y w:ℕ) : Prop where
    hr : u.Rating a p
    kin : u.Bolts a p h e
    hx : c∈u.s.domain
    hz : z∈u.s.domain
    hy : y∈u.s.domain
    hw : w∈u.s.domain
    chosen : u.s.echo (u.hear a p) c=h
    extant : h≠0
    peak : u.s.stream (u.callB a p h) e true c=some z
    erode : u.s.stream (u.callP a p h) 0 true y=some w

/-- Valid terminal program coherence/cost trace -/
inductive Herd : ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Prop

   | solo {a p h e c z w} (h0:u.Chess a p h e c z z w) (hd:u.dives a p h=false):
                         Herd a p c h e w
   | pair {a p h e c z y w f g} (hr:u.Chess a p h e c z y w) (hv:u.dives a p h=true)
            (hd:u.bulk (u.lower a p h)+u.grit a ≤ u.bulk a)
            (hy:u.grit (u.lower a p h) ≤ 2*u.grit a)
            (he:Herd (u.lower a p h) (u.portD a p h) z f g y):
                          Herd a p c h e w

inductive Lane (a p c:ℕ) : Option ℕ→Prop
   | dry (hr:u.Rating a p) (hc:c∈u.s.domain) (hh:u.s.echo (u.hear a p) c=0) :
               Lane a p c none
   | born {h e w} (hs:u.Herd a p c h e w) : Lane a p c (some w)

abbrev wagon (l:List ℕ)(f:Jet) := mesh (enc f::l)
def cart (o:ℕ)(l:List ℕ)(f:Jet) := going o (wagon l f)

structure Course (l:List ℕ) (a m:ℕ):Prop where
    dimensional : m+u.bulk a ≤ u.B.w
    room0 : m ≤ lb (mesh l)
    room1 : lb (mesh l) ≤ 1+4*u.k*m
    link : Scan u.ceiling (fun j k=> u.b.along u.x0 ((u.q,0),j,k)) u.child l.reverse a

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter Relation
namespace Quill
variable (u:Quill)

abbrev future1 (o:ℕ)(l:List ℕ)(f:Jet) :ℕ:= cart o l f+1

end Quill
end ExactDerandomization.Sub

end

section

namespace ExactDerandomization.Sub
open Relay Mint Swirl Counter Relation Finset

def helmet (_:Word)(x:Lore Panel) :Bool := decide ((dec x.2.2.1:Card).1=3)
lemma helmetK : Kn helmet := ((Kn.unpack (α:=Card)).comp Kn.next.right.left).left.eq (Kn.fix 3)
def snag (p: Mill): Rake := ⟨p.bud.showall,gear _ helmetK⟩

abbrev gem0 (v c:ℕ):Gem := ((v,c),0)

namespace Quill
noncomputable section
variable (u:Quill)
abbrev forge (h:u.Tidy) := h.run.tilt
def hall (h:u.Tidy) := Bud.arena (u.forge h)

abbrev upG (u:Quill)(h:u.Tidy):= (u.hall h).trees

def Budded (h:u.Tidy) (r v:Dot): Prop:= ∃ n,(u.upG h).Flight r n v

def ent (f:ℕ→ℕ→Option ℕ)(o c:ℕ)(y:Gem) :=
    ∃ a∈u.s.domain,∃ i < u.b.ports.f u.x0 u.q,
             y=gem0 (prime i) a ∧ f a i=some c ∧ o=u.scent i a
structure Suite (f:ℕ→ℕ→Option ℕ) : Prop where
    row : ∀ a∈u.s.domain,∀ i < u.b.ports.f u.x0 u.q,
            u.Lane u.child i a (f a i) ∧ u.Gown i a

structure Wheel (h:u.Tidy)(f:ℕ→ℕ→Option ℕ)(o c:ℕ)(l:List Gem): Prop where
   front : Stripe (Flare ((u.upG h).march true) ((snag u.p).p.check (u.hall h)))
                       (gem0 (done o) c) l (gem0 (done o) c)
   aft : Stripe (Flare ((u.upG h).march false) ((snag u.p).p.check (u.hall h)))
                       (gem0 (done o) c) l.reverse (gem0 (done o) c)
   unique : l.Nodup
   members : ∀ y,y∈l↔u.ent f o c y

/-- The contour order is an invariant of the effective graph. -/
def gloved (w:ℕ→ℕ) : Quill:={u with s:={u.s with hand:=w}}

end
end Quill
end ExactDerandomization.Sub

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DyadicArithmetic
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Sub.decname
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

def slate (a:ℤ):ℕ := bead a.toNat (-a).toNat
def stone (a b:ℕ):ℤ := (a:ℤ)-b
def scree (n:ℕ) :ℤ := stone (heed n) (readt n)

lemma screenp (x:ℤ) : scree (slate x)=x:=by
   unfold slate scree stone; rw [heed_eq,read_eq]; omega
lemma slate_stone (a b:ℕ): slate (stone a b) = bead (a-b) (b-a) :=by
   unfold slate stone; congr <;>omega
instance instWireInt : Wire ℤ where
   enc:=slate
   dec:=scree
   eq:=screenp
   tidy:=by
     intro v h
     have hu:E (fun x a=> heed (v x a)):=foreE h
     have he:E (fun x a=> readt (v x a)):=(aftE h).pred
     simp only [scree,slate_stone]
     exact cordE (hu.sub he) (he.sub hu).succ

def pairInt (x:ℤ) :ℕ×ℕ :=(x.toNat,(-x).toNat)
variable {α} [Wire α]
namespace Kn
lemma splitZ : Kn (fun (_:Word) (x:ℤ)=> pairInt x):=by
   intro v h
   have he:= @identity (α:=ℤ) _ _ h
   exact he
lemma topNat {f:PT α ℤ}(h:Kn f): Kn (fun x a=>(f x a).toNat):=
   (splitZ.comp h).left
lemma negNat {f:PT α ℤ}(h:Kn f): Kn (fun x a=>(-(f x a)).toNat):=
   (splitZ.comp h).right

lemma ZofN {f:PT α ℕ}(h:Kn f): Kn (fun x a=>(f x a:ℤ)):= by
    intro v e
    have hu:= h e
    change E (fun x a=> slate (f x (dec (v x a)):ℤ))
    simp only [slate, Int.toNat_natCast]
    have he(k:ℕ):(-(k:ℤ)).toNat=0:=by omega
    simp only [he]; exact cordE hu (E.const (0+1))
lemma rock {f g:PT α ℕ}(h:Kn f)(e:Kn g): Kn (fun x a=>stone (f x a) (g x a)):=by
   intro v he
   have hu := h he; have ht:=e he
   change E (fun x a=> slate (stone _ _))
   simp only [slate_stone]
   exact cordE (hu.sub ht) (ht.sub hu).succ
variable {f g:PT α ℤ}
lemma plusZ (h:Kn f)(e:Kn g):Kn (fun x a=> f x a+g x a):=by
    convert (h.topNat.add e.topNat).rock (h.negNat.add e.negNat) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; unfold stone; omega
lemma negZ (h:Kn f):Kn (fun x a=> -(f x a)):=by
    convert h.negNat.rock h.topNat using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; unfold stone; omega
lemma absN (h:Kn f):Kn (fun x a=> (f x a).natAbs):=by
    convert h.topNat.add h.negNat using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; omega
lemma leZ (h:Kn f)(e:Kn g):Kn (fun x a=> decide (f x a≤g x a)):=by
    let z:=h.plusZ e.negZ
    convert z.topNat.eq (Kn.fix 0) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; simp only [decide_eq_decide]; omega
lemma prodZ (h:Kn f)(e:Kn g):Kn (fun x a=> f x a*g x a):=by
    have ha:=h.topNat; have hb:=h.negNat; have hc:=e.topNat; have hd:=e.negNat
    convert (((ha.times hc).add (hb.times hd)).rock ((ha.times hd).add (hb.times hc))) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a
    let u:=f x a; let v:=g x a
    have he1:u=(u.toNat:ℤ)-(-u).toNat:=by omega
    have he2:v=(v.toNat:ℤ)-(-v).toNat:=by omega
    unfold stone
    push_cast
    change u*v=_
    rw [show u*v=((u.toNat:ℤ)-(-u).toNat)*((v.toNat:ℤ)-(-v).toNat) by rw [← he1,← he2]]
    ring

lemma down_eq (a:ℕ) (d:ℕ) : (-(a:ℤ))/(d+1:ℕ)= -(((a+d)/(d+1):ℕ):ℤ) :=by
    let r:ℕ:=(a+d)/(d+1)
    have h1:r*(d+1)≤a+d:=Nat.div_mul_le_self _ _
    have h2:a+d < (r+1)*(d+1):=(Nat.div_lt_iff_lt_mul (by omega)).1 (by change r < r+1; omega)
    have he1:(r:ℤ)*(d+1)≤a+d:=by exact_mod_cast h1
    have he2:(a:ℤ)+d<(r+1)*(d+1):=by exact_mod_cast h2
    change _= -(r:ℤ)
    push_cast
    have he : (0:ℤ)<d+1:=by omega
    apply le_antisymm
    · apply Int.le_of_lt_add_one
      apply (Int.ediv_lt_iff_lt_mul he).mpr
      nlinarith
    apply (Int.le_ediv_iff_mul_le he).mpr
    nlinarith

lemma chop {s:PT α ℕ} (h:Kn f)(e:Kn s):
    Kn (fun x a=> f x a / ((s x a+1:ℕ):ℤ)):= by
   convert (h.topNat.div e.succ).rock ((h.negNat.add e).div e.succ) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; let u:=s x a; let z:=f x a
   change z/ ((u+1:ℕ):ℤ) = stone _ _
   by_cases hz:0≤z
   · have he:(-z).toNat=0:=by omega
     change _=stone (z.toNat/(u+1)) (((-z).toNat+u)/(u+1))
     rw [he,zero_add,Nat.div_eq_of_lt (show u<u+1 by omega)]
     unfold stone; rw [Int.natCast_ediv, Int.toNat_of_nonneg hz]; simp
   have he:z.toNat=0:=by omega
   change _=stone (z.toNat/(u+1)) (((-z).toNat+u)/(u+1))
   rw [he,Nat.zero_div]; unfold stone
   rw [show z / ((u+1:ℕ):ℤ) = (-(((-z).toNat:ℕ):ℤ))/((u+1:ℕ):ℤ) by congr 1; omega,down_eq]; simp

lemma modulus {s:PT α ℕ} (h:Kn f)(e:Kn s):
    Kn (fun x a=> f x a % ((s x a+1:ℕ):ℤ)):= by
   convert h.plusZ ((e.succ.ZofN.prodZ (h.chop e)).negZ) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   have he:=Int.emod_add_mul_ediv (f x a) ((s x a+1:ℕ):ℤ)
   omega

end Kn

end ExactDerandomization.Relay

end

section

/-! Finite-horizon redundant digit contract. -/
namespace ExactDerandomization.Rill
open Relay Counter Finset

abbrev Tape := ℕ→ℤ
def dsign (w:Tape) (t:ℕ):ℤ:= if t=0 then w t else w t- 2*w (t-1)

def Checked (w:Tape)(V:ℝ)(H:ℕ) : Prop := |V| ≤1 ∧ ∀ i≤ H,|(w i:ℝ)-2^i*V|≤2

abbrev capD := bead 6 6

abbrev History := ℕ×ℕ
def postcard (q t:ℕ): ℕ := enc ((q,t):History)
structure Port where
   l:Lot
   w:ℕ
   d:ℕ
   src:ℕ
   info:ℕ
namespace Port
variable (p:Port)

def OK:= 0<p.d ∧ p.d≤p.w ∧ p.src≤p.l.F.limit
abbrev comp (t c:ℕ):= Lot.Mane p.l c ⟨p.w,t⟩ p.d (postcard p.info t)
abbrev s (h:ℕ):Site:=(h,p.src)

structure Uses (P:Cog) (c H:ℕ)(w:Tape):Prop where
   digits: ∀ t≤ H,p.comp t c P (p.s 0) (p.s (enc (dsign w t)))
def Feeds (P:Cog)(c H:ℕ)(w:Tape)(V:ℝ):=Checked w V H ∧ Uses p P c H w
abbrev Tells (P: Cog)(c H:ℕ)(V:ℝ):= ∃ w,p.Feeds P c H w V

end Port

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
abbrev Wgt := ℤ×ℤ
abbrev Comb := ℕ×ℕ×ℕ×Wgt
abbrev Ream := Lore Comb
abbrev DW := Bool →ℕ→Tape
abbrev EV := Bool→ℕ→ℝ
structure Oven where
    n : Bool → Cub ℕ ℕ
    route : Bool → Cub (ℕ×ℕ) ℕ
    margin : Cub ℕ ℕ
    scans : Bool → Cog

namespace Oven
variable (p:Oven)
def era (x:Word)(q:ℕ):ℕ:=let z:History:=dec q;
                           z.2+p.margin.f x z.1
lemma eraK:Kn p.era:=by
   have hz:Kn (fun (_:Word)(q:ℕ)=>(dec q:History)):=Kn.unpack
   exact hz.right.add (p.margin.runs.comp hz.left)
def still (x:Word)(a:Ream):Bool := decide (a.2.1≤ p.era x a.1)
lemma stillK:Kn p.still := Kn.next.left.le (p.eraK.comp Kn.first)
def test (b:Bool)(x:Word)(a:Ream):Bool :=
    decide (a.2.2.2.1 < (p.n b).f x (dec a.1:History).1)
lemma testK (b):Kn (p.test b):= Kn.next.right.right.left.lt
        ((p.n b).runs.comp ((Kn.unpack (α:=History)).comp Kn.first).left)

def pointer (b:Bool) (x:Word) (a:Slip) :=
    let h:Comb:=dec a.2
    postcard ((p.route b).f x ((dec a.1:History).1,h.2.2.1))
                (p.era x a.1-h.1)
lemma pointerK (b):Kn (p.pointer b):=by
   have ht : Kn (fun (_:Word)(a:Slip)=> (dec a.2:Comb)):=Kn.unpack.comp Kn.next
   have hp : Kn (fun (_:Word)(a:Slip)=> (dec a.1:History)):=Kn.unpack.comp Kn.first
   exact Kn.wash.comp (((p.route b).runs.comp (hp.left.tuple ht.right.right.left)).tuple
                      ((p.eraK.comp Kn.first).sub ht.left))

def inflate (a:Comb): ℕ×ℕ := (enc a,0)
lemma inflateK: Kn (fun (_:Word)(a:Ream)=> inflate a.2) :=
          (Kn.wash.comp Kn.next).tuple (Kn.fix _)
def plusone (b:Bool)(w:Wgt)(x:ℤ):Wgt:= if b then (w.1+x,w.2) else (w.1,w.2+x)
def score (b:Bool)(a:Comb)(d:ℤ) :Comb :=
   let (x,y,i,w):=a
   (x,y,i+1, plusone b w (y*d))
def backq (b:Bool)(_ : Word)(a:Lore (ℕ×ℕ)) :Comb :=
   score b (dec a.2.1) (dec a.2.2)
lemma backK (b): Kn (backq b) := by
    have h:Kn (fun (_:Word)(a:Lore (ℕ×ℕ))=>(dec a.2.1:Comb)):=Kn.unpack.comp Kn.next.left
    have hp:Kn (fun (_:Word)(a:Lore (ℕ×ℕ))=>(dec a.2.2:ℤ)):=Kn.unpack.comp Kn.next.right
    have hz:=h.right.left
    have hw:=h.right.right.right
    have hc := hz.ZofN.prodZ hp
    cases b
    · exact h.left.tuple (hz.tuple (h.right.right.left.succ.tuple
                   (hw.left.tuple (hw.right.plusZ hc))))
    exact h.left.tuple (hz.tuple (h.right.right.left.succ.tuple
                   ((hw.left.plusZ hc).tuple hw.right)))

def march (_:Word) (a:Ream):Comb :=
   let (i,f,_,r):=a.2
   (i+1,f*2,0,r)
lemma marchK:Kn march:=Kn.next.left.succ.tuple
                ((Kn.next.right.left.times (Kn.fix 2)).tuple ((Kn.fix _).tuple Kn.next.right.right.right))

def hoop (_:Word)(a:Ream):Comb:=(a.2.1,a.2.2.1,0,a.2.2.2.2)
lemma hoopK: Kn hoop:=Kn.next.left.tuple (Kn.next.right.left.tuple
                       ((Kn.fix _).tuple Kn.next.right.right.right))

def per (b:Bool):Cog:=
   .seq (etch _ inflateK) (.seq (Cog.focus ⟨_,p.pointerK b⟩ (p.scans b)) (etch _ (backK b)))
def throughout (b:Bool):Cog:= .loop (gear _ (p.testK b)) (p.per b)
def coal :Cog:= .seq (p.throughout true) (.seq (etch _ hoopK)
                        (.seq (p.throughout false) (etch _ marchK)))
abbrev start: Comb:=(0,1,0,(0,0))
def cold :Cog:= .loop (gear _ p.stillK) p.coal
def astir :Cog:= .seq (etch (α:=ℕ) (fun _ _=> start) (Kn.fix _)) p.cold

end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven
variable (p:Oven)(a:Port)

abbrev ext (t:ℕ):ℕ := t+p.margin.f a.l.x a.info
abbrev labels (b:Bool):= (p.n b).f a.l.x a.info
def rel (p:Oven)(a:Port)(b:Bool)(i:ℕ):Port := {a with info:=(p.route b).f a.l.x (a.info,i)}
structure Thaw (k T:ℕ) (w:DW)(F:EV) : Prop where
    pos:100≤k
    ht:a.OK
    low:p.margin.f a.l.x a.info≤ k*a.d
    count:∀ b,p.labels a b< (2:ℕ)^(k*a.d)
    child : ∀ b i, i<p.labels a b →
          (p.rel a b i).Feeds (p.scans b) k (p.ext a T) (w b i) (F b i)

def bank (w:ℕ→Tape)(t i z:ℕ):ℤ :=
   ∑ j∈range z, ((2:ℤ)^i)*dsign (w j) (t-i)
def sums (w:ℕ→Tape)(n t i:ℕ):ℤ :=
   ∑ r∈range i, bank w t r n
def evenH (w:DW)(b:Bool)(H i:ℕ):ℤ :=
   sums (w b) (p.labels a b) H i
def chart (w:DW) (H x :ℕ)(j i:ℕ) : Comb :=
    (x,2^x,i,
       p.evenH a w true H x+ bank (w true) H x j, p.evenH a w false H x+
                                             bank (w false) H x i)

def chT (w:DW)(H x:ℕ)(j:ℕ):Comb :=
   let (u,y,_,r):=p.chart a w H x j 0
   (u,y,j,r)
def chF (w:DW)(H x:ℕ)(i:ℕ):Comb:=p.chart a w H x (p.labels a true) i

def perch (w:DW)(H x:ℕ)(b:Bool)(i:ℕ):Comb:= if b then p.chT a w H x i else p.chF a w H x i

end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven

def bill (k:ℕ):=500*k
abbrev price (k:ℕ):=4*bill k
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

def codeQ (z:ℤ) := (z%32).toNat
def diffd (n m:ℕ):ℤ :=
   (((n:ℤ)-2*m+16)%32)-16
lemma codeK {α} [Wire α] {f:PT α ℤ}(h:Kn f):Kn (fun x a=>codeQ (f x a)):=
   ((Kn.modulus h (Kn.fix 31))).topNat

lemma sandK : Kn (fun (_:Word)(a:ℕ×ℕ)=> diffd a.1 a.2):= by
   have ht:Kn (fun (_:Word)(a:ℕ×ℕ)=>a.1):=Kn.first
   have h1 := ht.ZofN.plusZ ( ((Kn.fix 2).prodZ (Kn.ZofN Kn.next)).negZ)
   have hh := (h1.plusZ (Kn.fix 16)).modulus (Kn.fix 31)
   convert hh.plusZ (Kn.fix (-(16:ℤ))) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; simp [diffd, sub_eq_add_neg]

def earlier (_:Word)(a:Slip):ℕ:=let (u,v):History:= dec a.1;
                                  postcard u (v-1)
lemma earlyK:Kn earlier:= by
   have h:= (Kn.unpack (α:=History)).comp (Kn.first (β:=ℕ))
   exact Kn.wash.comp (h.left.tuple h.right.pred)

def highZ (_:Word)(a:Lore ℕ):Bool:=decide ((dec a.1:History).2=0)
lemma highK: Kn highZ := ((Kn.unpack (α:=History)).comp Kn.first).right.eq (Kn.fix 0)

abbrev fromQ (_:Word)(a:Lore ℕ):ℕ×ℕ := (a.2,0)
lemma fromK : Kn fromQ:= Kn.tuple (Kn.next (α:=ℕ)) (Kn.fix 0)
def aheadQ (x:Word)(a:Lore ℕ) := let b:=fromQ x a; diffd b.1 b.2
lemma prev0K:Kn aheadQ:= Kn.comp (g:=fun _ (a:ℕ×ℕ)=>diffd a.1 a.2) sandK fromK

def liftarm (q:Cog):Cog :=
    .seq q (.bif (gear _ highK) (etch _ prev0K)
             (.seq (etch (α:=ℕ) (fun _ a=>((a.2,0):ℕ×ℕ)) (Kn.next.tuple (Kn.fix _)))
             (.seq (Cog.focus ⟨_,earlyK⟩ q) (etch _ (sandK.comp Kn.next)))))

def Raised (p:Port)(c H:ℕ)(q:Cog)(w:Tape):Prop :=
   ∀ t≤H,p.comp t c q (p.s 0) (p.s (codeQ (w t)))
def powder (c:ℕ):=c+40

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

abbrev Coin := ℤ×ℕ
namespace Coin
noncomputable def v (a:Coin):ℝ:=a.1/(a.2+1:ℕ)
def ofZ (a:ℤ):Coin:=(a,0)
def place (a:ℤ)(b:ℕ):Coin:=(a,b-1)
def neg (a:Coin):Coin:=(-a.1,a.2)
def join (a b:Coin):Coin:=
   place (a.1*((b.2+1:ℕ):ℤ)+ b.1*((a.2+1:ℕ):ℤ)) ((a.2+1)*(b.2+1))
def mult (a b:Coin):Coin:=place (a.1*b.1) ((a.2+1)*(b.2+1))
def inv (a:Coin) : Coin :=
    if a.1=0 then ofZ 0 else place
              (if 0≤a.1 then ((a.2+1:ℕ):ℤ) else -((a.2+1:ℕ):ℤ)) a.1.natAbs
def low (a b:Coin) := decide (a.1*((b.2+1:ℕ):ℤ) ≤ b.1*((a.2+1:ℕ):ℤ))
def minimum (a b:Coin):Coin:= if low a b then a else b
def maximum (a b:Coin):Coin:= if low a b then b else a

@[simp] lemma ofv (a):v (ofZ a)=(a:ℝ):=by simp [v,ofZ]
@[simp] lemma neg0 (a):v (neg a)=-v a:=by simp [v,neg,neg_div]

def floor0 (a:Coin):ℤ:= a.1 / ((a.2+1:ℕ):ℤ)

variable {α} [Wire α] {f g: PT α Coin}
lemma ofK {f:PT α ℤ}(h:Kn f): Kn (fun x a=>ofZ (f x a)) := h.tuple (Kn.fix 0)
lemma placeK {f:PT α ℤ}{g:PT α ℕ}(h:Kn f)(e:Kn g): Kn (fun x a=>place (f x a) (g x a)):=
    h.tuple e.pred
lemma negK (h:Kn f): Kn (fun x a=>neg (f x a)):= h.left.negZ.tuple h.right
lemma addaK (h:Kn f)(e:Kn g):Kn (fun x a=>join (f x a) (g x a)) :=
    placeK ((h.left.prodZ e.right.succ.ZofN).plusZ (e.left.prodZ h.right.succ.ZofN))
                  (h.right.succ.times e.right.succ)
lemma multK (h:Kn f)(e:Kn g):Kn (fun x a=>mult (f x a) (g x a)) :=
    placeK (h.left.prodZ e.left) (h.right.succ.times e.right.succ)
lemma lowerK (h:Kn f)(e:Kn g):Kn (fun x a=>low (f x a) (g x a)) :=
    (h.left.prodZ e.right.succ.ZofN).leZ (e.left.prodZ h.right.succ.ZofN)
lemma minK(h:Kn f)(e:Kn g):Kn (fun x a=>minimum (f x a) (g x a)):=(lowerK h e).cond h e
lemma maxK(h:Kn f)(e:Kn g):Kn (fun x a=>maximum (f x a) (g x a)):=(lowerK h e).cond e h
lemma floorK(h:Kn f):Kn (fun x a=>floor0 (f x a)):=h.left.chop h.right
lemma invK (h:Kn f):Kn (fun x a=> inv (f x a)):= by
   have he:= h.right.succ.ZofN
   convert h.left.absN.cond_eq (Kn.fix 0) (Kn.fix (ofZ 0))
           (placeK (((Kn.fix (α:=α) 0).leZ h.left).cond he he.negZ) h.left.absN) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a <;> simp [inv]
end Coin
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset

structure Meld where
   P:Oven
   f:Cub (ℕ×Coin×Coin) Coin

namespace Meld
variable (p:Meld)
open Oven
def result (x:Word)(a:Ream):Coin :=
   let (q,b):History:=dec a.1
   let s:=a.2.2.2.2
   let f:=a.2.2.1
   let u:=p.f.f x (q,Coin.place s.1 (f/2), Coin.place s.2 (f/2))
   Coin.mult (Coin.ofZ ((min f (2^b):ℕ):ℤ)) u

lemma resultK: Kn p.result:=by
   have ht:Kn (fun (_:Word)(a: Ream)=> (dec a.1:History)):=Kn.unpack.comp Kn.first
   have hz:Kn (fun (_:Word)(a:Ream)=>a.2):=Kn.next
   have hu:= hz.right.left
   have h1:= hu.div (Kn.fix 2)
   have h:= hz.right.right.right
   have hc:= p.f.runs.comp (ht.left.tuple ((Coin.placeK h.left h1).tuple (Coin.placeK h.right h1)))
   exact Coin.multK (Coin.ofK ((Kn.cap hu (Kn.fix 2) ht.right).ZofN)) hc

def word (x:Word)(a:Ream):ℕ := codeQ (Coin.floor0 (p.result x a))
lemma wordK:Kn p.word := codeK (Coin.floorK p.resultK)
def ran0: Cog := .seq p.P.astir (etch _ p.wordK)
def cooked := liftarm p.ran0

variable (a:Port)
def tally (F:EV)(b:Bool):ℝ :=
    ∑ i∈range (p.P.labels a b), F b i
def fp (w:DW)(H:ℕ)(b:Bool) :Coin :=
   Coin.place (∑ i∈range (p.P.labels a b),w b i H) (2^H)
abbrev plug (w:DW)(t:ℕ):Coin :=
   p.result a.l.x (postcard a.info t, p.P.chT a w (p.P.ext a t) (p.P.ext a t+1) 0)
abbrev out (w:DW):Tape := fun t=> Coin.floor0 (p.plug a w t)

structure Lip (L V:ℝ)(F:EV):Prop where
   on : |V|≤1
   ht : 1 ≤ L
   rate : L*4*(p.P.labels a true+p.P.labels a false+1:ℕ) ≤ 2^p.P.margin.f a.l.x a.info
   met : ∀ x y:Coin,
       |x.v-p.tally a F true|≤1 →
       |y.v-p.tally a F false|≤1 →
       |(p.f.f a.l.x (a.info,x,y)).v-V|≤L*(|x.v-p.tally a F true|+|y.v-p.tally a F false|)

end Meld
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Analysis Finset

abbrev countgt (S:Finset ℕ)(p:ℕ→ℕ)(v:ℕ):ℕ:= (S.filter fun i=> v < p i).card
abbrev countge (S:Finset ℕ)(p:ℕ→ℕ)(v:ℕ):ℕ:= (S.filter fun i=> v ≤ p i).card

def emin (S:Finset ℕ)(p:ℕ→ℕ)(k i:ℕ):Prop :=
    0<p i ∧ countgt S p (p i) ≤ k ∧ k < countge S p (p i)

lemma existsN (S:Finset ℕ)(p:ℕ→ℕ)(k:ℕ) :∃ v:ℕ, (v:ℝ)=rank S (fun i=>(p i:ℝ)) k := by
    classical
    let r:= fun i=>(p i:ℝ)
    have h:= rank_member S r k
    rw [rkSet,mem_insert] at h
    rcases h with h|h
    · exact ⟨0,by change (↑(0:ℕ):ℝ)=rank S r k; rw [h]; norm_num⟩
    obtain ⟨i,hi,e⟩:=mem_image.1 (mem_filter.1 h).1
    exact ⟨p i,e⟩
noncomputable def rankN (S:Finset ℕ)(p:ℕ→ℕ)(k:ℕ) := Classical.choose (existsN S p k)

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Analysis Counter Finset

abbrev Exam:= ℕ×ℕ×ℕ
abbrev Hoard:= ℕ×ℕ×Exam×ℕ
structure Survey where
   n : Cub ℕ ℕ
   K : Cub ℕ ℕ
   goal : Cub (ℕ×ℕ) ℕ
   c : Cog

namespace Survey
variable (p:Survey)
def scrutiny (A B:ℕ):Exam:=(if A<B then 1 else 0, if A≤B then 1 else 0,
                                  if A=0 then 0 else codeQ A+1)
lemma scrK {α} [Wire α](f g:PT α ℕ)(h:Kn f)(e:Kn g) :
    Kn (fun x a=> scrutiny (f x a) (g x a)) :=
       (h.cond_lt e (Kn.fix _) (Kn.fix _)).tuple ((h.cond_le e (Kn.fix _) (Kn.fix _)).tuple
                  (h.cond_eq (Kn.fix 0) (Kn.fix _) (codeK h.ZofN).succ))

abbrev Fuse:= ℕ×ℕ×ℕ
def startP (b:Bool) (x:Word)(a:ℕ×ℕ) :=
   let q:Fuse:=dec a.1
   p.goal.f x (q.1,if b then q.2.1 else q.2.2)
lemma originK (b): Kn (p.startP b):=by
   have h:= (Kn.unpack (α:=Fuse)).comp (Kn.first (β:=ℕ))
   cases b
   · exact p.goal.runs.comp (h.left.tuple h.right.right)
   exact p.goal.runs.comp (h.left.tuple h.right.left)
def light : Oven := ⟨fun _=>⟨_,Kn.fix 1⟩,fun b=>⟨_,p.originK b⟩, ⟨_,Kn.fix 0⟩, fun _=>p.c⟩
def asses (_:Word)(a:Ream): Exam :=
    let v:=a.2.2.2.2
    scrutiny v.1.toNat v.2.toNat
lemma assesK:Kn asses:=scrK _ _
          Kn.next.right.right.right.left.topNat Kn.next.right.right.right.right.topNat
def fetchOne : Cog := .seq p.light.astir (etch _ assesK)

def passQ (_:Word)(a:Slip) :=
    let r:History:=dec a.1
    let s:Hoard:=dec a.2
    postcard (enc ((r.1,s.1,s.2.1):Fuse)) r.2
lemma passK:Kn passQ:= by
   have h:Kn (fun (_:Word)(a:Slip)=> (dec a.1:History)):=Kn.unpack.comp Kn.first
   have hz:Kn (fun (_:Word)(a:Slip)=> (dec a.2:Hoard)):=Kn.unpack.comp Kn.next
   exact Kn.wash.comp ((Kn.wash.comp (h.left.tuple (hz.left.tuple hz.right.left))).tuple h.right)
def held0 (_:Word)(a:Lore Hoard):ℕ×ℕ := (enc a.2,0)
lemma held0K:Kn held0:=(Kn.wash.comp Kn.next).tuple (Kn.fix _)

def chargeQ (a:Hoard)(b:Exam):Hoard:=
   let (i,j,(u,v,_),s):=a
   (i,j+1,(u+b.1,v+b.2.1,b.2.2),s)
def regain (_:Word)(a:Lore (ℕ×ℕ)):= chargeQ (dec a.2.1) (dec a.2.2)
lemma regainK:Kn regain:= by
    have h1:Kn (fun (_:Word)(a:Lore (ℕ×ℕ))=>(dec a.2.1:Hoard)):=Kn.unpack.comp Kn.next.left
    have h2:Kn (fun (_:Word)(a:Lore (ℕ×ℕ))=>(dec a.2.2:Exam)):=Kn.unpack.comp Kn.next.right
    have he:= h1.right.right.left
    exact h1.left.tuple (h1.right.left.succ.tuple
         (((he.left.add h2.left).tuple ((he.right.left.add h2.right.left).tuple h2.right.right)).tuple
             h1.right.right.right))
def moreB (b:Bool)(x:Word)(a:Lore Hoard) :=
    decide ((if b then a.2.1 else a.2.2.1)< p.n.f x (dec a.1:History).1)
lemma moreK (b):Kn (p.moreB b) := by
   have h := p.n.runs.comp ((Kn.unpack (α:=History)).comp (Kn.first (β:=Hoard))).left
   cases b
   · exact Kn.next.right.left.lt h
   exact Kn.next.left.lt h

def totalize (p:Survey)(x:Word)(a:Lore Hoard): Hoard :=
   let (i,_,(g,h,r),s):=a.2
   let k:=p.K.f x (dec a.1:History).1
   (i+1,0,(0,0,0), if g≤ k then if k<h then if r=0 then s else r-1 else s else s)
lemma totalK: Kn p.totalize:=by
    have h:= p.K.runs.comp ((Kn.unpack (α:=History)).comp (Kn.first (β:=Hoard))).left
    have hz:=Kn.next (α:=ℕ) (β:=Hoard)
    have he:=hz.right.right.left
    have hu:=hz.right.right.right
    exact hz.left.succ.tuple ((Kn.fix 0).tuple ((Kn.fix ((0,0,0):Exam)).tuple
        (he.left.cond_le h (h.cond_lt he.right.left (he.right.right.cond_eq (Kn.fix 0)
                          hu he.right.right.pred) hu) hu)))
def per : Cog := .seq (etch _ held0K) (.seq (Cog.focus ⟨_,passK⟩ p.fetchOne) (etch _ regainK))
def pane : Cog:= .loop (gear _ (p.moreK false)) p.per
def bulb : Cog:= .loop (gear _ (p.moreK true)) (.seq p.pane (etch _ p.totalK))
abbrev zeroQ:Hoard :=(0,0,(0,0,0),0)
def rtest :Cog := .seq (etch (α:=ℕ) (fun _ _=>zeroQ) (Kn.fix _))
             (.seq p.bulb (etch (α:=Hoard) (fun _ a=>a.2.2.2.2) Kn.next.right.right.right))
def poll:= liftarm p.rtest
end Survey
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset Analysis
namespace Survey
variable (p:Survey)(a:Port)
abbrev topC:=p.n.f a.l.x a.info
abbrev targetK:=p.K.f a.l.x a.info
def oper (i:ℕ) :Port:={a with info:=p.goal.f a.l.x (a.info,i)}
def nest (_:Survey)(a:Port)(i j :ℕ):Port:={a with info:=enc ((a.info,i,j):Fuse)}
def priceB (k:ℕ):=100*Oven.price k
structure Clue (c T:ℕ) (F:ℕ→ℝ) (w:ℕ→Tape):Prop where
   cp:100≤ c
   ok:a.OK
   amp:p.topC a < 2^(c*a.d)
   bench:∀ i<p.topC a,(p.oper a i).Feeds p.c c T (w i) (F i)

end Survey
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill.Survey
open Relay Counter Finset Analysis

def residue (A:ℕ):ℕ := if A=0 then 0 else codeQ A+1
def sec (N:ℕ→ℕ)(i j:ℕ):Exam:=(countgt (range j) N (N i),countge (range j) N (N i),
                                       if j=0 then 0 else residue (N i))
lemma swing {w:ℕ→Prop}[DecidablePred w] (j:ℕ):
    ((range (j+1)).filter w).card=((range j).filter w).card+(if w j then 1 else 0):=by
   rw [range_add_one,filter_insert]
   split
   · next hx=> simp [hx]
   next hx=> simp []

namespace Clue
variable {p:Survey} {a:Port} {c:ℕ} { T F w}(h:p.Clue a c T F w)
include h

abbrev N (w:ℕ→Tape) (t i:ℕ) := (w i t).toNat

noncomputable def car (p:Survey)(a:Port)(w:ℕ→Tape)(t i:ℕ):ℕ := by
    classical
    exact if ∃ j < i, emin (range (p.topC a)) (N w t) (p.targetK a) j then
       codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)) else 0
end Clue
end ExactDerandomization.Rill.Survey

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_BoundedTours
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded tours, paired path operations, and finite traversal programs.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Plaza
open Relay Mint Swirl Counter Relation Finset _root_.OAI.ExactDerandomization.Sub

def pledge (a p:ℕ):= gem0 (Sub.prime p) a

def sealG (u:Quill) := u.b.scent.f u.x0 (u.q,1)
structure Deck where
    u:Quill
    f:ℕ→ℕ→Option ℕ
    trace : ℕ→List Gem
namespace Deck
variable (p:Deck)
abbrev dom:=p.u.s.domain
abbrev slots:=p.u.b.ports.f p.u.x0 p.u.q

structure Licence (h:p.u.Tidy):Prop where
    began:p.u.H=0
    well : p.u.Stringent (sealG p.u)
    suit0:p.u.Suite p.f
    wheels : ∀ c∈p.dom,p.u.Wheel h p.f (sealG p.u) c (p.trace c)

def rim (xs:List Gem)(x:Gem)(r:ℕ) := ∃ a b,xs=a++x::b ∧ r=a.length+1
def takes (k i r a b:ℕ) := b∈p.dom ∧ (p.trace b).length≤k ∧ rim (p.trace b) (pledge a i) r

end Deck
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Relay Swirl Mint _root_.OAI.ExactDerandomization.Sub Counter

abbrev pan (v:ℕ):Panel:= (false,v,0)
def pr (v:ℕ):Cog:= etch (α:=ℕ) (fun _ _=> pan (Sub.prime v)) (Kn.fix _)
abbrev tags (p:Sub.Bow)(x:Word)(a:Lore ℕ):=p.scent.f x (a.1,1)
def opn (p:Sub.Bow):Cog :=
   let ht:= p.scent.runs.comp (Kn.first.tuple (Kn.fix (α:=Lore ℕ) 1))
   etch (α:=ℕ) (fun x a=>pan (Sub.done (tags p x a))) ((Kn.fix false).tuple
       ((Sub.cnameK _ _ _ _ (Kn.fix 3) ht (Kn.fix 0) (Kn.fix 0)).tuple (Kn.fix 0)))
def clearp (i:ℕ):Cog:= etch (α:=Panel) (fun _ _=>i) (Kn.fix _)

def launch (m: Mill) (p r k:ℕ) : Cog :=
   .seq (pr p) ((snag m).surf k
      (fun i=> if i=r then clearp 1 else Rake.ply (snag m).forth i (clearp 0))
         (clearp 0))
def screen (p:Sub.Bow) (v:ℕ) : Cog :=
    .toss ⟨fun x u=>p.ask.f x (p.alpha.f x u.1,v), p.ask.runs.comp
                ((p.alpha.runs.comp Kn.first).tuple (Kn.fix v))⟩
          ⟨fun _ u=>(if u.2.1=0 then 0 else 1,u.2.2),
             (Kn.next.left.cond_eq (Kn.fix 0) (Kn.fix 0) (Kn.fix 1)).tuple Kn.next.right⟩
def forwardp (p:Sub.Bow)(m:Mill)(k i r:ℕ):Cog :=
    .seq (screen p i)
       (.bif (gear (α:=ℕ) (fun _ a=> decide (a.2=0)) (Kn.next.eq (Kn.fix 0)))
          (.edit ⟨_,Kn.next⟩) (launch m i r k))

abbrev rowFlag (p:ℕ) : Flag :=
    gear (α:=Panel) (fun _ a=> decide (a.2.2.1=Sub.prime p))
        (Kn.next.right.left.eq (Kn.fix (Sub.prime p)))
def reversep (p:Sub.Bow)(m:Mill)(k i r:ℕ):Cog :=
    .seq (opn p) ((snag m).dune k r
        (.bif (rowFlag i) (clearp 1) (Rake.ply (snag m).back r (clearp 0)))
                (clearp 0))

namespace Deck
variable (p:Deck)
noncomputable section
abbrev at0 (i a : ℕ): Site:= (i,p.u.s.hand a)
abbrev hq (h:p.u.Tidy):=p.u.hall h
abbrev angi (h:p.u.Tidy)(x b:ℕ):= (p.hq h).tag (gem0 x b) false
abbrev ctg:=gem0 (Sub.done (sealG p.u))
abbrev net (h:p.u.Tidy):= (p.hq h).acts
abbrev now (h:p.u.Tidy):= p.u.s.l.state (p.hq h).cost (p.hq h).b
abbrev atpred (P: ℕ→Prop) (v:Option ℕ) := ∀ y,P y↔ v=some y
def berth (b: ℕ):Option ℕ→Site
    | none=>p.at0 0 b
    | some c=>p.at0 1 c

end
end Deck
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Rill Swirl _root_.OAI.ExactDerandomization.Sub Mint Relay Counter Finset

abbrev PowerTop := Cub ℕ ℕ

structure WheelTop where
   p:Mill
   pin:PowerTop
   k:ℕ
namespace WheelTop
variable (p:WheelTop)

abbrev Eqpt:= ℕ×ℕ
abbrev minPt (Q o:ℕ):Eqpt := (Q,enc (pan (Sub.done o)))
def headQ (x:Word)(a:Lore ℕ):Eqpt:= minPt 0 (p.pin.f x a.1*2)
def point (z:ℕ) := (dec ((dec z:Panel).2.1):Sub.Card).2.1
lemma minK {α} [Wire α] (f g:PT α ℕ) (h:Kn f)(e:Kn g) :
   Kn (fun x a=>minPt (f x a) (g x a)) :=
    h.tuple (Kn.wash.comp ((Kn.fix false).tuple
        ((cnameK _ _ _ _ (Kn.fix 3) e (Kn.fix 0) (Kn.fix 0)).tuple (Kn.fix 0))))
lemma pointK {α} [Wire α] {f:PT α ℕ}(h:Kn f):
   Kn (fun x a=>point (f x a)):= by
   have he:=(Kn.unpack (α:=Panel)).comp h
   exact ((Kn.unpack (α:=Sub.Card)).comp he.right.left).right.left

lemma headK:Kn p.headQ:=minK _ _ (Kn.fix 0) ((p.pin.runs.comp Kn.first).times (Kn.fix 2))
def busy (x:Word)(a:Lore Eqpt):Bool :=
    if a.2.1 ≤ p.k then decide (p.pin.f x a.1< point a.2.2) else false
lemma busyK:Kn p.busy :=
    Kn.next.left.cond_le (Kn.fix _) ((p.pin.runs.comp Kn.first).lt (pointK Kn.next.right))
                 (Kn.fix _)

def full (i:ℕ):Cog := etch (α:=Panel)
     (fun _ a=>((i,enc a.2):Eqpt)) ((Kn.fix i).tuple (Kn.wash.comp Kn.next))
def ang :Cub Slip ℕ:=⟨fun _ a=>a.1,Kn.first⟩
def update (p:WheelTop)(_ :Word)(a:Lore Eqpt) :Eqpt :=
   let w:Eqpt:=dec a.2.2
   let z:=a.2.1+w.1
   if z≤p.k then minPt z (point w.2-1) else (p.k+1,w.2)
lemma updateK:Kn p.update:=by
   have hz:Kn (fun (_:Word)(a:Lore Eqpt)=> (dec a.2.2:Eqpt)) := Kn.unpack.comp Kn.next.right
   have h:=Kn.next.left.add hz.left
   exact h.cond_le (Kn.fix _) (minK _ _ h (pointK hz.right).pred) ((Kn.fix _).tuple hz.right)

def chart (x:Word)(a:Lore Eqpt):ℕ:= codeQ ((point a.2.2-p.pin.f x a.1:ℕ):ℤ)
lemma chartK:Kn p.chart:=codeK (((pointK Kn.next.right).sub (p.pin.runs.comp Kn.first)).ZofN)
def per :Cog:= .seq (Cog.focus ang ((snag p.p).gather (p.k+1) full)) (etch _ p.updateK)
def hunt :Cog:=.loop (gear _ p.busyK) p.per
def track: Cog:=.seq (etch _ p.headK) (.seq p.hunt (etch _ p.chartK))

end WheelTop

def tinc (S:Finset ℕ)(f:ℕ→ℕ)(o:ℕ) := (S.filter fun i=> f i=o).card

structure Isle where
   u:Quill
   f:ℕ→ℕ→Option ℕ
   wheel:ℕ→List Gem
   pos:ℕ
   S:Finset ℕ
   tag:ℕ→ℕ
   stem:PowerTop
   k:ℕ
namespace Isle
variable (s:Isle)
abbrev p : WheelTop:=⟨s.u.p,s.stem,s.k⟩
abbrev P:=s.stem.f s.u.x0 s.u.q
abbrev slot (i:ℕ):=gem0 (Sub.done (s.P+i)) s.pos
structure Wrap (h:s.u.Tidy):Prop where
    fixedc:s.pos∈s.u.s.domain
    orbit:∀ i ≤ s.P,s.u.Wheel h s.f (s.P+i) s.pos (s.wheel i)
    ok:∀ i ≤ s.P,s.u.Stringent (s.P+i)
    sites:∀ i ≤ s.P,0 < i → tinc s.S s.tag i=(s.wheel i).length
    boundt:∀ i∈s.S,s.tag i ≤ s.P

abbrev speed (s:Isle):= s.k+50
abbrev pay1(s:Isle):= s.u.p.price+3*s.speed
abbrev pay(s:Isle):=s.pay1+3*s.speed
abbrev way (s:Isle)(c:ℕ):= Lot.Mane s.u.s.l c s.u.B 1 s.u.q
abbrev line (s:Isle)(c:ℕ):Site:= (c,s.u.s.hand s.pos)
abbrev term (s:Isle)(o k:ℕ):Site :=
           s.line (enc (WheelTop.minPt k (s.P+o)))
end Isle
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Rill Swirl _root_.OAI.ExactDerandomization.Sub Mint Relay Counter Finset
namespace Isle
noncomputable section
abbrev ball (s:Isle)(h:s.u.Tidy)(o:ℕ) :=(s.u.hall h).tag (s.slot o) false
abbrev hall2 (s:Isle) (h:s.u.Tidy) :Arena := {s.u.hall h with cost:=s.pay1}

abbrev cur (s:Isle)(v:ℕ):=countgt s.S s.tag v
end
end Isle
end ExactDerandomization.Plaza

end

section

namespace ExactDerandomization.Plaza
open Relay Mint _root_.OAI.ExactDerandomization.Sub Swirl Counter Rill Finset

def rakeword (w:Tape):ℕ→List ℕ
   | 0=>[enc (dsign w 0)]
   | n+1=> rakeword w n ++ [enc (dsign w (n+1))]

def neigh (t d:ℕ):ℕ:= enc ((2*(dec d:ℤ)+ (dec t:ℤ)):ℤ)
lemma neighK {α} [Wire α] {t d:PT α ℕ} (ht:Kn t)(hd:Kn d):
    Kn (fun x a=>neigh (t x a) (d x a)) :=
   Kn.wash.comp (((Kn.fix (2:ℤ)).prodZ (Kn.unpack.comp hd)).plusZ (Kn.unpack.comp ht))

abbrev pot (k:ℕ):ℕ := caplen k ^ 40
def cutter : PT ℕ ℕ := sweep
     (fun (_:Word)(a:ℕ×ℕ×ℕ)=>neigh a.2.1 a.2.2) (fun _ x=>x) (fun _ _=>enc (0:ℤ))
            (fun _ x=> pot x)
lemma cutterK:Kn cutter:= Kn.sweepK _ _ _ _ (neighK Kn.next.left Kn.next.right) Kn.identity
                    (Kn.fix _) (Kn.power _ Kn.caplenK)

def padValue (p:PowerTop)(x:Word)(a:Node):ℕ := p.f x a.1+
    min (p.f x a.1) ((dec (cutter x a.2):ℤ).toNat)
lemma padK(p): Kn (padValue p):= (p.runs.comp Kn.first).add
           ((p.runs.comp Kn.first).small ((Kn.unpack.comp (cutterK.comp Kn.next)).topNat))

def tagsA (n:ℕ)(w:Tape)(t:ℕ):ℕ:=min n (w t).toNat

end ExactDerandomization.Plaza

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CatalyticComparison
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Sub.decname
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

abbrev dig (b a k:ℕ) := a/b^k % b
def record (b:ℕ) (z:ℕ→ℕ)(k:ℕ):ℕ:= forNat (fun j a=> a+z j*b^j) 0 k
lemma next (b z k): record b z (k+1)=record b z k+z k*b^k := rfl
lemma under {b z k}(h:∀ j<k,z j<b): record b z k<b^k:=by
   induction k with
   | zero=> simp [record,forNat]
   | succ k ih=>
     have hz:=ih (fun j hj=>h j (by omega))
     have hv:=h k (by omega)
     rw [next,pow_succ,mul_comm (b^k)]
     have hx:=Nat.mul_le_mul_right (b^k) (show z k+1≤b from hv)
     nlinarith

lemma dial_eq {b x k} (_:0<b):x/min (x+1) (b^k)=x/(b^k):=by
    by_cases he:b^k≤x+1
    · rw [min_eq_right he]
    rw [min_eq_left (by omega),Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
lemma digK {α} [Wire α] {b x k:PT α ℕ}(h:Kn b)(e:Kn x)(f:Kn k):
    Kn (fun w a=> dig (b w a) (x w a) (k w a)):=by

    convert (e.div (Kn.cap e.succ h f)).mod h using 1
    all_goals try with_reducible_and_instances rfl
    ext w a
    by_cases he:b w a=0
    · unfold dig; rw [he]
      cases k w a <;> simp
    unfold dig; rw [dial_eq (by omega)]
end NatD

structure Rod where
   peak :ℕ

namespace Rod
variable (p:Rod)
def B:=lb p.peak
def e:=lb p.B
def n:=2^p.e
def L:=p.B/p.e+1
def M:=p.n^4
def F:=p.M^p.L
def Q:= (2:ℕ)^p.n
lemma b0 :0< p.B:=lb_pos _
lemma e0 :0< p.e:=lb_pos _
lemma e2: p.e ≤ 2*p.B:=by
   have h:=p.b0; have he:=lb_le_inc p.B
   change lb p.B≤_; omega
lemma n2:2 ≤ p.n:=by
   have h:=p.e0; simpa [n] using Nat.pow_le_pow_right (n:=2) Nat.zero_lt_two (show 1≤p.e from h)
lemma n_low: p.n≤ 2*p.B:=above p.b0
lemma L_price:p.e*p.L ≤ 3*p.B ∧ p.B ≤ p.e*p.L:=by
    unfold L; rw [left_distrib]
    have he:= p.e2; have ht:= Nat.mod_add_div p.B p.e; have hk:=Nat.mod_lt p.B p.e0
    omega
lemma M4 :4≤p.M:= by
   have he:=Nat.pow_le_pow_left p.n2 4
   exact le_trans (by norm_num) he
lemma costs : p.F ≤ caplen p.peak ^ 12:=by
   have ht:=p.L_price.1
   unfold F M n caplen
   change ((2^p.e)^4)^p.L ≤ (2^p.B)^12
   rw [←pow_mul,←pow_mul,←pow_mul]; apply Nat.pow_le_pow_right (by omega)
   nlinarith
lemma costs2: p.Q ≤ caplen p.peak ^ 2:=by
   have he:=p.n_low
   unfold Q caplen; rw [←pow_mul]
   exact Nat.pow_le_pow_right Nat.zero_lt_two (show p.n ≤ p.B*2 by omega)
end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter Finset NatD

def shove (m:ℕ)(b:Bool)(x y:ℕ):ℕ :=
    if b then (x+y)%m else (x+m-y%m)%m
lemma enoughS {m y x} (b:Bool)(he:0< m): shove m b x y< m:=by
    unfold shove; split <;> exact Nat.mod_lt _ he

namespace Rod
variable (p:Rod)
instance nzM : NeZero p.M:=⟨Nat.ne_of_gt (by have:=p.M4; omega)⟩

def mix (b:Bool) (u x:ℕ) :=
   record p.M (fun i=>shove p.M b (dig p.M u i) (dig p.n x i)) p.L

def hinge (x y:ℕ):=∑ i∈ range p.L, dig p.n x i*dig p.n y i
def aloft (u x:ℕ):=∑ i∈range p.L,dig p.M u i*dig p.n x i

abbrev Pane := ℕ×ℕ×ℕ
def proper (v:Pane):=v.1 < p.F ∧ v.2.1 < p.M ∧ v.2.2 < p.Q

def first (b:Bool)(x:ℕ)(v:Pane):Pane :=
    (p.mix b v.1 x, shove p.M b v.2.1 (p.hinge x x),v.2.2)
def second (b:Bool)(y:ℕ)(v:Pane):Pane :=
   (v.1,shove p.M (!b) (shove p.M b v.2.1 (p.hinge y y)) (2*p.aloft v.1 y), v.2.2)
def pointR (b:Bool)(x:ℕ)(v:Pane):Pane:= (p.mix (!b) v.1 x,v.2)
def pointZ (b:Bool)(x:ℕ)(v:Pane):Pane := (v.1, shove p.M b v.2.1 (2*p.aloft v.1 x),v.2.2)

def fair (x y:ℕ)(v:Pane):Pane:=p.pointZ true y (p.pointR true x (p.second true y (p.first true x v)))
def dark (x y:ℕ)(v:Pane):Pane:=p.first false x (p.second false y (p.pointR false x (p.pointZ false y v)))

def moat (a b i:ℕ):=dig p.n a i-dig p.n b i+(dig p.n b i-dig p.n a i)
def hugs (a b: ℕ):=∑ i∈range p.L,(p.moat a b i)^2

end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter NatD Finset
namespace Rod
variable (p:Rod)

def line (u i:ℕ):Bool:= decide (dig 2 u i=1)
def foil (u i:ℕ)(j:ℕ):ℕ:= if j=i then 1- dig 2 u j else dig 2 u j
lemma foil_lt (u i j):foil u i j<2:=by
   unfold foil; have hx:dig 2 u j<2:=Nat.mod_lt _ (by omega); split <;> omega
def frosting (u i:ℕ):ℕ:= record 2 (foil u i) p.n

def glaze (v:Pane)(j:ℕ):Pane:=
   (v.1,v.2.1,p.frosting v.2.2 (dig p.n v.2.1 j))
def ask (v:Pane)(j:ℕ):Bool:=line v.2.2 (dig p.n v.2.1 j)

end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter Finset NatD
namespace Rod

variable {α} [Wire α] {p v u t:PT α ℕ}
abbrev toR (p:PT α ℕ ) (x:Word ) (a:α):Rod:=⟨p x a⟩
lemma nFun (h:Kn p):Kn (fun x a=> (toR p x a).n):=Kn.caplenK.comp (Kn.bl h)
lemma lFun (h:Kn p):Kn (fun x a=> (toR p x a).L) := by
   have hp := h.bl; exact (hp.div hp.bl).succ
lemma mFun (h:Kn p):Kn (fun x a=>(toR p x a).M):=Kn.power 4 (nFun h)
lemma fFun (h:Kn p):Kn (fun x a=>(toR p x a).F):=by
   convert (Kn.cap (Kn.power 12 (Kn.caplenK.comp h)) (mFun h) (lFun h)) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; exact (min_eq_right (Rod.costs _)).symm
lemma qFun (h:Kn p):Kn (fun x a=>(toR p x a).Q):=by
   convert (Kn.cap (Kn.power 2 (Kn.caplenK.comp h)) (Kn.fix 2) (nFun h)) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; exact (min_eq_right (Rod.costs2 _)).symm

lemma shoveK (b:Bool) {f:PT α ℕ}(hf:Kn f ) (h:Kn v ) (e:Kn u):
   Kn (fun x a=> shove (f x a) b (v x a) (u x a)):= by
   cases b
   · exact ((h.add hf).sub (e.mod hf)).mod hf
   · exact (h.add e).mod hf
lemma drew {f k g:PT α ℕ}(r:PT (α×ℕ) ℕ) (hr:Kn r ) (hf:Kn f ) (hk:Kn k ) (hg:Kn g)
   (hz : ∀ x a, g x a=(f x a)^(k x a)) (hs:∀ x a,2≤ f x a)
   (hh:∀ x a j,r x (a,j) < f x a):
   Kn (fun x a=> record (f x a) (fun j=> r x (a,j)) (k x a)):=by
    let A:PT (α×ℕ×ℕ) ℕ:= fun x i=> i.2.2+r x (i.1,i.2.1)*min (g x i.1 ) ((f x i.1)^(i.2.1))
    have he(x a j ) (hi:j≤k x a):
        record (f x a) (fun j=>r x (a,j)) j= forNat (fun k v=>A x (a,k,v)) 0 j:=by
       induction j with
       | zero=> rfl
       | succ j ih=>
         rw [next,ih (by omega), forNat]
         dsimp only [A]; rw [hz,min_eq_right (Nat.pow_le_pow_right (by have:=hs x a; omega) (by omega))]
    have hu:=Kn.stroll A _ _ g
            (Kn.next.right.add ((hr.comp (Kn.first.tuple Kn.next.left)).times
                 (Kn.cap (hg.comp Kn.first) (hf.comp Kn.first) Kn.next.left)))
              hk (Kn.fix 0) hg (by
           intro x a j hi; rw [← he x a j hi,hz]
           exact (under (fun k h=> hh x a k)).le.trans (Nat.pow_le_pow_right (by have:=hs x a; omega) hi))
    convert hu using 1
    all_goals try with_reducible_and_instances rfl
    ext x a
    exact he x a _ le_rfl

lemma mixK (b:Bool ) (h:Kn p ) (e:Kn v ) (f:Kn u):Kn (fun x a=> (toR p x a).mix b (v x a ) (u x a)):=by
   let m:PT α ℕ:=fun x a=>(toR p x a).M
   have hs:Kn m:=mFun h
   refine drew (fun x (w:α×ℕ)=> let a:=w.1; shove (m x a) b (dig (m x a) (v x a) w.2) (dig (toR p x a).n (u x a) w.2))
                ?_ hs (lFun h) (fFun h) (fun _ _=>rfl) (fun x a=>(Nat.le_trans (by omega) (M4 (toR p x a))))
      (fun x a j=>enoughS _ (lt_of_lt_of_le (by omega) (M4 (toR p x a))))
   exact shoveK b (hs.comp Kn.first)
       (digK (hs.comp Kn.first) (e.comp Kn.first) Kn.next)
       (digK ((nFun h).comp Kn.first) (f.comp Kn.first) Kn.next)
lemma glazeK {a:PT α Pane}(h:Kn p ) (e:Kn a ) (f:Kn u): Kn (fun x i=> (toR p x i).glaze (a x i ) (u x i)):=by
   have hf:=e.right.left; have he:= e.right.right
   let r (x i):=dig (toR p x i).n ((a x i).2.1) (u x i)
   have hr:Kn r:=digK (nFun h) hf f
   apply Kn.tuple e.left
   apply hf.tuple
   refine drew (fun x (w:α×ℕ)=> foil (a x w.1).2.2 (r x w.1) w.2)
                ?_ (Kn.fix 2) (nFun h) (qFun h) (fun _ _=>rfl)
          (fun _ _=>by omega) (fun x i j=>foil_lt ..)
   have hz := digK (Kn.fix 2) (he.comp Kn.first) Kn.next
   exact Kn.next.cond_eq (hr.comp Kn.first) ((Kn.fix _).sub hz) hz
lemma askK {a:PT α Pane}(h:Kn p ) (e:Kn a ) (f:Kn u): Kn (fun x i=> (toR p x i).ask (a x i ) (u x i)) :=
   (digK (Kn.fix 2) e.right.right (digK (nFun h) e.right.left f)).eq (Kn.fix 1)

lemma sumFun {n t:PT α ℕ} (hn:Kn n ) (hr:Kn t ) (f:PT (α×ℕ) ℕ ) (hf:Kn f)
    (hz:∀ x a j, f x (a,j)≤ t x a) :
     Kn (fun x a=> ∑ j∈range (n x a), f x (a,j)):=by
    let g:PT (α×ℕ×ℕ) ℕ:=fun x a=>a.2.2+ f x (a.1,a.2.1)
    have hs(x a j) : forNat (fun i v=>g x (a,i,v)) 0 j=∑ i∈range j,f x (a,i):=by
       induction j <;> simp_all only [forNat,sum_range_succ,g] <;> simp
    simpa only [hs] using Kn.stroll g n (fun _ _=>0) (fun x a=> n x a*t x a)
             (Kn.next.right.add (hf.comp (Kn.first.tuple Kn.next.left))) hn (Kn.fix 0) (hn.times hr) (by
          intro x a i hi
          rw [hs]
          have he: ∑ j∈range i,f x (a,j)≤ ∑ _∈range i,t x a:=sum_le_sum fun j _=> hz x a j
          apply he.trans
          simpa using Nat.mul_le_mul_right (t x a) hi)
lemma shadeSumK {f g: PT α ℕ}(hf:Kn f ) (hg:Kn g)
    (he:∀ x a,1≤f x a∧1≤g x a ) (h:Kn p ) (hz:Kn v ) (hm:Kn u):
   Kn (fun x a=>∑ i∈range ((toR p x a).L),
                dig (f x a) (v x a) i * dig (g x a) (u x a) i):=
   sumFun (lFun h) (hf.times hg) _
          ((digK (hf.comp Kn.first ) (hz.comp Kn.first) Kn.next).times
                  (digK (hg.comp Kn.first ) (hm.comp Kn.first) Kn.next))
          (fun x a _=> Nat.mul_le_mul (Nat.mod_lt _ (he x a).1).le (Nat.mod_lt _ (he x a).2).le)
lemma hingeK (h:Kn p ) (hz:Kn v ) (hm:Kn u): Kn (fun x a=> (toR p x a).hinge (v x a ) (u x a)) :=
    shadeSumK (nFun h) (nFun h) (fun x a=>by have:= n2 (toR p x a); exact ⟨by omega,by omega⟩) h hz hm
lemma aloK (h:Kn p ) (hz:Kn v ) (hm:Kn u): Kn (fun x a=> (toR p x a).aloft (v x a ) (u x a)) :=
    shadeSumK (mFun h) (nFun h)
           (fun x a=>⟨Nat.le_trans (by omega) (M4 _), Nat.le_trans (by omega) (n2 _)⟩) h hz hm
lemma firstK (b:Bool ) (h:Kn p) (hs:Kn v) {g:PT α Pane} (he:Kn g):
   Kn (fun x a=> (toR p x a).first b (v x a) (g x a)) :=
    (mixK b h he.left hs).tuple ((shoveK b (mFun h) he.right.left (hingeK h hs hs)).tuple he.right.right)
lemma upzK (b:Bool ) (h:Kn p) (hs:Kn v) {g:PT α Pane} (he:Kn g):
   Kn (fun x a=> (toR p x a).pointZ b (v x a) (g x a)) :=
       he.left.tuple ((shoveK b (mFun h) he.right.left ((Kn.fix 2).times (aloK h he.left hs))).tuple
                           he.right.right)
lemma svK (b:Bool ) (h:Kn p) (hs:Kn v) {g:PT α Pane} (he:Kn g):
   Kn (fun x a=> (toR p x a).pointR b (v x a) (g x a)) :=
          (mixK (!b) h he.left hs).tuple he.right
lemma secondK (b:Bool ) (h:Kn p) (hs:Kn v) {g:PT α Pane} (he:Kn g):
   Kn (fun x a=> (toR p x a).second b (v x a) (g x a)) :=
      he.left.tuple ((shoveK (!b) (mFun h) (shoveK b (mFun h) he.right.left (hingeK h hs hs))
                              ((Kn.fix 2).times (aloK h he.left hs))).tuple he.right.right)

end Rod
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter NatD Rod

abbrev Foot:=ℕ×Pane

inductive Mode where
  | push | step2 | ret | dial
  deriving DecidableEq
def pivot: Mode→Bool
  | .push| .ret=>true
  | _=>false
def pigment (p:Rod) : Mode→ Bool→ℕ→Pane→Pane
   | .push=>p.first
   | .step2=>p.second
   | .ret=>p.pointR
   | .dial=>p.pointZ

structure Eye where
    peak:Cub ℕ ℕ
    visit : Mode→Bool → Cog

namespace Eye
variable (p:Eye)
def eye (_:Word)(a:Plot):Foot:= dec a.2.2
def peg (x:Word)(a:Plot):Rod:=⟨p.peak.f x a.1⟩
def flip (k:ℕ)(x:Word)(a:Plot):Site :=
    let u:=eye x a
    (0,enc ((u.1,(p.peg x a).glaze u.2 k):Foot))
lemma flipK (k):Kn (p.flip k):=by
    have he:= p.peak.runs.comp (Kn.first (β:=Site))
    have hc:= (Kn.unpack (α:=Foot)).comp (Kn.next (α:=ℕ) (β:=Site)).right
    exact (Kn.fix _).tuple (Kn.wash.comp (hc.left.tuple (glazeK he hc.right (Kn.fix _))))
def glare (k:ℕ)(x:Word)(a:Plot):Bool:= (p.peg x a).ask (eye x a).2 k
lemma glareK (k):Kn (p.glare k):=
    askK (p.peak.runs.comp Kn.first) ((Kn.unpack (α:=Foot)).comp Kn.next.right).right (Kn.fix _)
def fairp (p:Eye)(c:Cog):Cog :=
   .seq (p.visit .push true) (.seq (p.visit .step2 true) (.seq (p.visit .ret true)
         (.seq (p.visit .dial true) c)))
def fairm (p:Eye)(c:Cog):Cog :=
   .seq (p.visit .dial false) (.seq (p.visit .ret false) (.seq (p.visit .step2 false)
           (.seq (p.visit .push false) c)))
def Glare (p:Eye)(k:ℕ):Flag:=⟨_,p.glareK k⟩
def Toggle (p:Eye)(k:ℕ):Cog:= .edit ⟨_,p.flipK k⟩
def after (p:Eye)(k:ℕ)(b:Bool)(yes no: Cog):Cog:=
    .seq (.edit ⟨_,Kn.next⟩)
     (p.fairm (.seq (p.Toggle k) (p.fairp (.bif (p.Glare k)
                        (p.fairm (if b then no else yes))
                        (p.fairm (if b then yes else no))))))
def block (p:Eye) (k:ℕ)(yes no:Cog):Cog:=
    .seq (p.Toggle k) (p.fairp (.bif (p.Glare k) (p.after k true yes no) (p.after k false yes no)))
def nexts (p:Eye) : ℕ→ Cog→ Cog→ Cog
   | 0,y,_=>y
   | k+1,y,n=>p.block k (p.nexts k y n) n

structure Mantle where
   l : Lot
   q :ℕ
   v :Level
   k:ℕ
   d:ℕ
   id:ℕ
namespace Mantle
variable (m:Mantle)
abbrev param:Rod:=⟨p.peak.f m.l.x m.q⟩
abbrev knot (v:Pane):Site:=(0,enc ((m.id,v):Foot))
abbrev wants : Cog→Site→Site→ Prop:= Lot.Mane m.l m.k m.v m.d m.q
end Mantle

structure Twirl (p:Eye)(m:Mantle)(x y:ℕ):Prop where
    walk : ∀ v,(Mantle.param p m).proper v → ∀ M b,
               m.wants (p.visit M b) (m.knot v) (m.knot
                  (pigment (Mantle.param p m) M b (if pivot M then x else y) v))

namespace Twirl
variable {p m x y} (h:p.Twirl m x y)
include h
abbrev rod (p:Eye)(m:Mantle):Rod:=Mantle.param p m

abbrev condH (r:Rod)(x y i:ℕ)(v:Pane):Prop:=
    r.ask (r.fair x y (r.glaze v i)) i≠r.ask (r.fair x y v) i

end Twirl
end Eye
end ExactDerandomization.Glass

end

section

namespace ExactDerandomization.Glass
open Relay Counter

/-- A visit whose (single) optional subterminal path is delegated.
The hop tokens forward/back are determined by the selector's code,
which belongs to a short range. Its pure action compiled at leaves
can incorporate post label maps. -/
structure Vase where
    ask:Cub ℕ ℕ
    probe:Bool→ Cub Slip ℕ
    dives:Cub Slip Bool
    bud:Cub Slip ℕ
    next:Cub Plot Site

namespace Vase
variable (v:Vase)
def start :Cog:=.toss ⟨fun x a=>v.ask.f x a.1,v.ask.runs.comp Kn.first⟩
                           ⟨_,Kn.next⟩
def fork :Flag:=⟨fun x a=>v.dives.f x (a.1,a.2.1),v.dives.runs.comp (Kn.first.tuple Kn.next.left)⟩
def ahead : Cog := .toss (v.probe true)
               ⟨fun _ a=>(a.1.2,a.2.2), Kn.first.right.tuple Kn.next.right⟩
abbrev Belt:=ℕ×ℕ
def budfeed (_:Word) (a:Drain):Site := (enc ((a.1.2,a.2.1):Belt),a.2.2)
lemma budK:Kn budfeed:=(Kn.wash.comp (Kn.first.right.tuple Kn.next.left)).tuple Kn.next.right
def seed (x:Word ) (a:Plot):Site:=
   budfeed x ((a.1,a.2.1),v.next.f x a)
lemma seedK:Kn v.seed:=budK.comp ((Kn.first.tuple Kn.next.left).tuple v.next.runs)
def lance: Cog:= .bif v.fork (.toss v.bud ⟨_,budK⟩) (.edit ⟨_,v.seedK⟩)
def headQ (x:Word ) (a:Slip):ℕ:=(v.probe false).f x (a.1,(dec a.2:Belt).1)
def lastQ (_:Word ) (a:Drain):Site:= ((dec a.1.2:Belt).2,a.2.2)
lemma headK:Kn v.headQ:= (v.probe false).runs.comp
                           (Kn.first.tuple ((Kn.unpack (α:=Belt)).comp Kn.next).left)
lemma lastK:Kn lastQ := (((Kn.unpack (α:=Belt)).comp Kn.first.right).right).tuple Kn.next.right
def dawn: Cog:=.seq v.ahead (.seq v.lance (.toss ⟨_,v.headK⟩ ⟨_,lastK⟩))
def cold0:Cub Plot Bool:=⟨fun _ a=> decide (a.2.1=0), Kn.next.left.eq (Kn.fix 0)⟩
def play:Cog:=.seq v.start (.bif cold0 (.edit ⟨_,Kn.next⟩) v.dawn)

structure Den where
   l:Lot
   w:ℕ
   d:ℕ
   q:ℕ
   k:ℕ
namespace Den
variable (a:Den)
abbrev charge:=10*a.k
def good:= 4 ≤ a.k∧1 ≤ a.d∧ a.d ≤ a.w
def pull (q:ℕ):= (a.l.book q).w + a.d ≤ a.w ∧ (a.l.book q).t=0
abbrev rootD(a:Den):Level:=⟨a.w,0⟩
abbrev meets:=Lot.Mane a.l a.charge a.rootD a.d a.q
def bit (z:ℕ):=lb z ≤ a.k*a.d
abbrev atCall (q h:ℕ ) (u:Site) := Boots a.l.x a.l.F a.l.P q a.l.P (0,h) u
end Den

end Vase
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

/-! The exact hierarchy. Nat IDs, ordered (strictly forward). -/
namespace ExactDerandomization
noncomputable section
open Finset Analysis
namespace Hie

abbrev Domain := Finset ℕ
abbrev Vec := ℕ → ℝ
abbrev Mat := ℕ → Vec
def mv (S : Domain) (C : Mat) (v : Vec) : Vec := fun x=> ∑ y∈S,C x y*v y
def mm (S : Domain) (C D : Mat) : Mat := fun x y=> ∑ z∈S,C x z * D z y
def wt (S : Domain) (C : Mat) x := ∑ y∈S, C x y

def nodes (S : Domain) (C : Mat) :=
  S.filter fun x=> ∃ y∈S, 0<C x y ∨ 0<C y x

/-- support restricted to active set S' -/
structure SB (S S' : Domain) (f : ℝ) (k : ℝ) (C : Mat) : Prop where
 nn : ∀ x y, 0≤ C x y
 key : ∀ x y, C x y≤k*f
 row : ∀ x, wt S C x ≤ k
 loc : ∀ x y, 0<C x y → x∈S' ∧ y∈S' ∧ x<y

abbrev Step (S) (f) (C) := SB S S f 1 C

def zero : Mat := fun _ _=>0

def combine (S : Domain) (C F : Mat) := C+mm S F C

abbrev A : ℝ := 1/4096
def Q := shoulder A A

def correct (f : ℝ) (G : Mat) (g : Vec) : Mat := fun x y=> f*Q (G x y/f)*g y

def adjust (S : Domain) (f : ℝ) (g : Vec) (C : Mat) : ℕ → Mat
 | 0=>zero
 | n+1=>correct f (combine S C (adjust S f g C n)) g

def residual (S : Domain) (C F : Mat) :=
   combine S C F-F

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

abbrev diff (S : Domain) (f : ℝ) (g : Vec) (C : Mat) (n : ℕ) :=
    adjust S f g C (n+1) - adjust S f g C n

def sub (S : Domain) (y : ℕ) := S.filter (fun x=>x<y)

def kOK (T : ℕ) := 0<T ∧ (5/A)^T/T.factorial ≤ (1/1024:ℝ)

abbrev good : ℝ := 1/256

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

abbrev delta : ℝ := A/400
abbrev eta (z : ℝ) := z/1000

def gate (z : ℝ) (v : ℝ) := 1-rising (eta z) (2*eta z) v
def light (v : ℝ) := rising delta (2*delta) v

variable {n : ℕ} [Fact n.Prime]

def retain (l) (S : Domain) (s : Channel n) := S.filter fun i : ℕ=>hit l i s
def tally (l : ℕ) (S : Domain) (s : Channel n) : ℝ := (retain l S s).card

abbrev legal (n) (S : Domain) := S⊆range n

def panel_rank (S : Domain) (G : Mat) (l K x) (s : Channel n) :=
   rank (retain l S s) (fun y=>G x y / rate l) K
def throttle (S : Domain) (G : Mat) (l K x) (s : Channel n) (z : ℝ) :=
   gate z (panel_rank S G l K x s)
def cost (S : Domain) (G : Mat) (l K x : ℕ) (z : ℝ) (s : Channel n) : ℝ :=
   if throttle S G l K x s z=1 then 0 else 1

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

def mark (S G l K x y) (s : Channel n) :=
    light (G x y/rate l)*throttle S G l K x s delta

def score (S G l K J y) (s t : Channel n) :=
    rank (retain l S s) (fun i=> mark S G l K i y t) J

def U (n : ℕ) [Fact n.Prime] (S G) (l K J y : ℕ) :=
    atP l (↑y:ZMod n) (fun t=>av (fun s=> score S G l K J y s t))

def rowhi (S : Domain) (G : Mat) l y :=
    S.filter fun i=> 2*delta*rate l ≤ G i y
def rowlo (S : Domain) (G : Mat) l y :=
    S.filter fun i=> delta*rate l < G i y

/-- A threshold usable for incoming normalization. -/
abbrev limitJ (J : ℕ) := 128 + 4*(J+1:ℝ)

end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization
noncomputable section
namespace Hie
open Analysis Finset

structure Const where
  T : ℕ
  K : ℕ
  J : ℕ
  M : ℕ
  tOK : kOK T
  KOK : (1+32*(T+1)/eta delta)*128 ≤ (K+1:ℝ)
  mOK : 16*(T+1)<M
  jOK : 64*M*(T+1:ℝ)^2 ≤ delta*(J+1)

structure Pilot where
  V : Vec
  E : Mat

variable (n : ℕ) [Fact n.Prime]

def gamma (x : ℝ) := 1-rising (1/2) (4/5) x

structure Stg where
  p : Const
  i : ℕ
  S : Domain
  C : Mat

namespace Stg
variable {n} (P : Stg)

abbrev f := rate P.i

variable (n)
def update (w : Pilot) : Pilot :=
  let G:=combine P.S P.C w.E
  let v x:= max (w.V x) (U n P.S G P.i P.p.K P.p.J x)
  ⟨v,correct P.f G (fun x=> gamma (v x))⟩

def pilots : ℕ → Pilot
 | 0 => ⟨fun _=>0,zero⟩
 | k+1 => P.update n (pilots k)

def testG (k : ℕ) := combine P.S P.C (P.pilots n k).E
def testU (k) (x) := U n P.S (P.testG n k) P.i P.p.K P.p.J x
def probed (k : ℕ) := (P.pilots n k).V
def gm (k : ℕ) := fun x => gamma (P.probed n k x)
def corr (k) := adjust P.S P.f (P.gm n P.p.T) P.C k
def nextG (k) := combine P.S P.C (P.corr n k)
def D := residual P.S P.C (P.corr n P.p.T)

def active := P.S.filter fun i=>1/4<P.probed n P.p.T i

end Stg
end Hie
end
end ExactDerandomization

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

abbrev radix (M x z : ℕ) := z+M*x
def copyZone (M) (S : Domain) := (S ×ˢ range M).image fun i=>radix M i.1 i.2

abbrev bound0 : ℝ := 1/128
abbrev bound1 : ℝ := 1/64
def slice (t : ℝ) := rising bound0 bound1 t
def share (M i : ℕ) (t : ℝ) :=
    (if i=0 then 1-slice t else 0)+slice t / M

abbrev boost (x : ℝ) := rising (1/4) (1/2) x

namespace Stg
variable (P : Stg) (n : ℕ) [Fact n.Prime]

def fac (x j : ℕ) := if j=0 then 1 else boost (P.probed n P.p.T x)
def newMat (x y : ℕ) :=
   let M:=P.p.M
   let w:=P.D n (x/M) (y/M)
   P.fac n (x/M) (x%M) *w*share M (y%M) (w/P.f)
def next := Stg.mk P.p (P.i+1) (copyZone P.p.M P.S) (P.newMat n)
def project (f : Vec) (x) :=
   let M:=P.p.M
   P.fac n (x/M) (x%M)*f (x/M)

end Stg
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

structure Prize where
 P : Stg
 W : Vec
 /-- conceptual transported true probability -/
 v : Vec

namespace Prize

variable (n : ℕ) [Fact n.Prime]

def plus (H : Prize) :=
  {P:=H.P.next n
   W:=H.P.project n (H.W+mv H.P.S (H.P.corr n H.P.p.T) H.W)
   v:=H.P.project n H.v : Prize}

structure Correct (H : Prize) : Prop where
  step : Step H.P.S H.P.f H.P.C
  Wnn : 0≤H.W
  v01 : ∀ x,in01 (H.v x)
  eq : H.v=H.W+mv H.P.S H.P.C H.v

def iterate (H : Prize) : ℕ→Prize
 | 0=>H
 | k+1=>plus n (iterate H k)

def child (H : Prize) (x : ℕ) : ℕ→ℕ
 | 0=>x
 | k+1=>radix H.P.p.M (child H x k) 0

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

namespace ExactDerandomization.Analysis
noncomputable section

def clip (a b x : ℝ) := min b (max a x)
def sat (u : ℝ) := clip (-u) u

/-- Building block with bounded fourth-root Lipschitz norm and bounded
sensitivity range. The constants here need not be the algorithmic
clamp coefficients. -/
structure Frag (c : ℝ) (f : ℝ → ℝ) : Prop where
  one : 1≤ c
  nn : ∀ x,0 ≤ f x
  ub : ∀ x,fourth (f x) ≤ c
  lip : Lip c (fun x=>fourth (f x))
  flat : ∀ x,f (sat c x)=f x

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

abbrev cut := rising (1/2) 1

def highcut (k : ℕ) (d : ℝ) := if k=0 then 1 else 1-cut (d/16)
def sw (k : ℕ) (d : ℝ) := cut d * highcut k d
def bin (k : ℕ) (x : ℝ) := x*sw k (x/rate k)

def cap (P : Const) : ℝ := P.T+32
def tone (P : Const) := clip (1/2) (cap P)
def dirShare (P : Const) (i : Option ℕ) (x : ℝ) :=
   match i with
   | none=>1
   | some i=> share P.M i x
def bfrag (P) (k l) (i : Option ℕ) (d : ℝ) :=
   tone P d * sw k (tone P d)*dirShare P i (rate k/rate l*tone P d)

def Qc (P : Const) (x : ℝ) := Q (clip 0 (cap P) x)

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

abbrev small : ℝ := delta/1000000
abbrev zeta : ℝ := small/1000

/-- use identically clipped denominators on any input -/
def den (x : ℝ) := clip (zeta/2) zeta x/zeta
def divisor (x : ℝ) := (den x)⁻¹

/-- Uniform finite list of pre-incoming figures; product of independent
scalar pieces. -/
structure Trio where
  start : ℝ→ℝ
  row : ℝ→ℝ
  quo : ℝ→ℝ

def Trio.eval (f : Trio) (x r q : ℝ) := f.start x*f.row r*f.quo q

structure TS (z C : ℝ) (f : Trio) : Prop where
  start : Frag C f.start
  row : Frag C f.row
  quo : Frag C f.quo
  shut : ∀ x≤z/8,f.start x=0
  off : ∀ x≥z/40,f.row x=0
  full : ∀ x≤eta z,f.row x=1

def mainT (t : ℝ) (phi : ℝ→ℝ) (q : Bool) : Trio :=
  { start:=phi,row:=gate t,quo:= if q then divisor else fun _=>1 }
def prep (t : ℝ) := rising (t/2) (3*t/4)
def prepT (t) := mainT t (prep t) false

/-- auxiliary and all-purpose witness. -/
def suppT (t : ℝ) (b : Bool) : Trio :=
  if b then ⟨rising (t/8) (t/6),fun x=>1-rising (t/50) (t/40) x,fun _=>1⟩
  else ⟨rising (t/4) (t/3),fun x=>1-rising (t/200) (t/100) x,fun _=>1⟩

end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

abbrev Pt := ℝ × ℝ
structure Blob where
   base : ℝ
   ts : ℕ → Pt

namespace Blob

def rk (S : Domain) (K : ℕ) (u : Blob) :=
    max (rank S (fun i=>(u.ts i).1) K) u.base
def val (S : Domain) (K : ℕ) (u : Blob) (f : Trio) (i) :=
    f.eval (u.ts i).1 (rk S K u) (u.ts i).2

/-- Consistency with deterministic finite approximations for access. -/
structure Guess where
  first : ℕ → ℝ
  kth : ℝ

def acc (g : Guess) (u : Blob) (S : Domain) (K) (t : ℝ) :=
     (∀ i∈S, |(u.ts i).1-g.first i|≤t/10000) ∧
           |u.rk S K-g.kth|≤t/10000

/-- b=false exposes main, true exposes the first (precursor) witness
(for purposes of rank). -/
def expose (t : ℝ) (g : Guess) (b : Bool) (S : Domain) :=
   if b then S.filter (fun i=> t/5 < g.first i ∧ g.kth < t*(15/1000))
        else S.filter (fun i=> 5*t/12 < g.first i ∧ g.kth < t*(35/10000))

end Blob
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

/-- choose incoming cap after pilot column thresholds. Use ranking with same
convention (zero-based; cap at c, c+1st score gate). -/
def clim (p : Const) := (1+32*(128 + 4*(p.J+1)))*128

structure Grid where
  p : Const
  z : ℝ
  src : Domain
  dst : Domain
  narrow : Domain
  sp : Bool

def shutoff (x : ℝ) := 1-rising (1/4) (1/2) x

namespace Grid

variable (t : Grid) (g : ℕ → Blob)

def pre (h : Trio) (mask : Bool) (x y : ℕ) :=
   if x∈ t.src ∧ y∈ t.dst ∧ (mask=false ∨ y∈ t.narrow) then
      (g x).val t.dst t.p.K h y
   else 0
def witness (b) := t.pre g (suppT t.z b) false
def rankin (y) := rank t.src (fun x=> t.witness g false x y) (clim t.p)
def incG (y) := if t.sp then shutoff (t.rankin g y) else 1
def result (f : Trio) (b) (col : ℕ → ℝ) (x y) :=
    t.pre g f b x y*t.incG g y*col y

def present (f : ℕ→Blob.Guess) (b : Bool) (x) :=
    if x∈t.src then Blob.expose t.z (f x) b t.dst else ∅
def inc (f : ℕ→Blob.Guess) (y) :=
    t.src.filter fun x=>y∈t.present f false x
def paired (f : ℕ→Blob.Guess) (x) :=
    if t.sp then (t.present f false x).filter fun y=> (t.inc f y).card ≤ clim t.p
     else t.present f false x
def Agree (f : ℕ→Blob.Guess) : Prop :=
    ∀ x∈t.src, Blob.acc (f x) (g x) t.dst t.p.K t.z

end Grid
end
end ExactDerandomization.At

end

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

structure Ask where
    p : Const
    S : Domain
    G : Mat
    u : ℕ
    a : ℕ
    t : ℕ
    z : ℝ
    sp : Bool

namespace Ask
variable (q : Ask)
variable {n : ℕ} [Fact n.Prime]

def hand (s t : Channel n) : Grid :=
   ⟨q.p,q.z,retain q.u q.S s,retain q.a q.S t,retain q.t q.S t,q.sp⟩
def d (x y) := q.G x y / rate q.a
def raw (x : ℕ) (s : Vec) : Blob :=
   ⟨0,fun y=>(q.d x y,s y)⟩
def botRow (x) := q.raw x fun _=>0
def bath (s t : Channel n) (x y) :=
    (q.hand s t).result q.botRow (prepT q.z) false (fun _=>1) x y

/-- two independent retentions at rates u and t -/
def two (x y : ℕ) (f : Channel n → Channel n → ℝ) :=
   atP q.u (x:ZMod n) (fun s=> atP q.t (y:ZMod n) (f s))

def tooth (q) (n : ℕ) [Fact n.Prime] (x y) :=
   two (n:=n) q x y (fun s t=> bath q s t x y)

def rawplus (s : Channel n) (x) :=
   q.raw x fun y=> if y∈ retain q.t q.S s then zeta* q.tooth n x y else 0

def atomTrue (f : ℝ → ℝ) (col : Vec) (s t : Channel n) (x y) :=
    (q.hand s t).result (q.rawplus t) (mainT q.z f true) true col x y

structure Valid (q : Ask) (col : Vec) (n : ℕ) [Fact n.Prime] : Prop where
   adm : legal n q.S
   lo : delta≤ q.z
   src : 2^q.u≤n
   tok : q.a≤q.t
   entry : 2^q.a≤n
   nonneg : ∀ i j,0≤ q.G i j
   row : ∀ x, wt q.S q.G x ≤ q.p.T+1
   sparse : q.sp=true → q.z=A ∧ q.a≤q.u ∧ ∀ y∈q.S,col y≠0 →
      (rowhi q.S q.G q.a y).card*(rate q.a) ≤ limitJ q.p.J

def lbad (s t : Channel n) (y : ℕ) : ℝ :=
    if (q.hand s t).incG q.botRow y=1 then 0 else 1

end Ask
end
end ExactDerandomization.At

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionBounds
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

/-- Compression coordinate binary vector helpers. -/
abbrev Row := ℕ → Pt
def ht (p : Pt) := max |p.1| |p.2|
def near (c : ℝ) (v w : Pt) := |v.1-w.1| ≤ c ∧ |v.2-w.2| ≤ c
def clp (r : ℝ) (p : Pt) : Pt := (sat r p.1, sat r p.2)

abbrev line (z : ℝ) : Pt := (z,0)

def suit (S : Domain) (a : ℝ) (w v : Blob) :=
   |w.base-v.base|≤a ∧ ∀ i∈S, near a (w.ts i) (v.ts i)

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

structure Params where
    S : Domain
    K : ℕ
    n : ℕ
    rho : ℝ

namespace Params
variable (p : Params)
def U (v : Blob) := min 4 (max p.rho (max v.base (rank p.S (fun i=> ht (v.ts i)) p.n)))
def Z (v : Blob) := min 4 (max (p.U v) (min (v.rk p.S p.K) (3*p.U v)))

def push (v : Blob) : Blob :=
   let u:=p.U v
   let z:=p.Z v
   ⟨z,fun i=>
       let r:=v.ts i
       let b:=line z
       b + clp (7*max 0 (ht r-2*u)) (r-b)⟩

def Between (x y z : ℝ) := min x z ≤ y ∧ y ≤ max x z

end Params

def struck (L : ℝ) (v : Blob) : Blob := ⟨v.base,fun i=>clp L (v.ts i)⟩

end
end ExactDerandomization.Buf

end

section

/-! Compression remaining stationary on a nearly nonnegative reference array. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

abbrev mist := 10*At.small

def Calm (S : Domain) (v : Blob) : Prop :=
    0 ≤ v.base ∧ v.base≤4 ∧ ∀ i∈S, -mist ≤ (v.ts i).1 ∧ |(v.ts i).2|≤ mist

def trim (F : Domain) (v:Blob) : Blob :=
    ⟨0,fun i=>if i∈F then v.ts i else 0⟩

end
end ExactDerandomization.Buf

end

section

/-! Compression run, preloss and beginning of the comparison. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

structure Run where
    L : ℕ
    S : Domain
    K : ℕ
    n : ℕ→ℕ
    rho : ℕ→ℝ
    inc : ℕ→Row
    aim : Row

namespace Run
variable (r : Run)
abbrev pm (i : ℕ) : Params := ⟨r.S,r.K,r.n i,r.rho i⟩

def pile (r:Run) : ℕ→Row
 | 0=>0
 | i+1=>r.pile i+r.inc i
def shifted (i : ℕ) (v : Blob) : Blob := ⟨v.base,v.ts+r.inc i⟩
def mid (r:Run) : ℕ→Blob
 | 0=>⟨0,0⟩
 | i+1=>(r.pm i).push (r.shifted i (r.mid i))
def enter (i) := r.shifted i (r.mid i)
def loss (i) := (r.mid i).ts-r.pile i

def epi (i x : ℕ) :=
   let p:=r.aim x
   let q:=r.pile (i+1) x
   min 1 (max (|q.1-p.1|/(1+p.1)) |q.2-p.2|)
def bad (i) := rank r.S (r.epi i) 0

def dust (j) := ∑ i ∈ range j, 6*r.rho i
def rain (j) := ∑ i ∈ range j, 24/small*r.rho i*r.bad i
def overflow (i : ℕ) : Prop := r.rho i < (r.pm i).U (r.enter i)
def pre (i : ℕ) := ∀ j< i,¬r.overflow j

structure Good (r:Run) : Prop where
    pos : ∀ i < r.L, 0 < r.rho i
    tiny : r.dust r.L≤ small
    ahead : ∀ i < r.L, r.dust i ≤ r.rho i/100
    cap : ∀ i < r.L, r.K ≤ r.n i
    target_nn : ∀ i∈r.S, 0≤(r.aim i).1
    target_s : ∀ i∈r.S, |(r.aim i).2|≤zeta
    target_flat : ∀ i∈r.S, (r.aim i).1≤ small → (r.aim i).2=0

def origin : Blob := ⟨0,r.aim⟩
def corrected (i : ℕ) : Blob := ⟨(r.mid i).base,r.aim+r.loss i⟩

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
def die (v : Blob) : Blob := ⟨v.base,fun _=>line v.base⟩
def actual (r : Run) (R : ℕ→ℝ) (kap : ℕ→Bool) : ℕ→Blob
   | 0=>r.mid 0
   | i+1=>
     let w:=struck (R i) ((r.pm i).push (r.shifted i (r.actual R kap i)))
     if kap i then die w else w
abbrev taken (i : ℕ) (v : Blob) (R:ℝ) (b:Bool) :=
  let w:=struck R ((r.pm i).push (r.shifted i v))
  if b then die w else w

def bridged (L:ℝ) (v w:Blob) :=
    suit r.S 0 (struck L v) (struck L w) ∨ 1≤v.base∧ 1≤w.base

end Run

end
end ExactDerandomization.Buf

end

section

namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

/-- A comparison replacing very positive first coordinates by a bounded
comparison sentinel. -/
def ears (F : Domain) (L : ℝ) (v : Blob) : Blob :=
    ⟨v.base, fun x=> if x∈F then (L,(v.ts x).2) else v.ts x⟩
def tall (F : Domain) (L : ℝ) (v : Blob) := ∀ i∈F,L≤(v.ts i).1

namespace Run
variable (r : Run)
def wide (B : ℝ) : Domain := r.S.filter fun x=>4*B < (r.aim x).1

def steady (r : Run) (j : ℕ) : ℕ → Blob
   | 0=> r.corrected j
   | i+1=> if j≤ i then (r.pm i).push (r.steady j i) else r.corrected j

/-- Known large first values don't cross the capped thresholds when
relative prefix errors are small. Keep track of the discrepancy from
the raw prefix at such locations. -/
def Mild (j) := ∀ i, j≤ i → i < r.L → r.bad i≤1/4

end Run
end
end ExactDerandomization.Buf

end

section

/-! Comparison using the relative prefix errors, beginning at group j. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

def blast (F : Domain) (i : ℕ) (t : Pt) : Pt :=
   if i∈F then (0,t.2) else t

namespace Run
variable (r : Run)

/-- Absolute bounds when ears are sentinels. -/
abbrev wideK (B : ℝ) := 1+4*B

/-- Envelope for propagation coefficient. -/
def cloud (j i) := ∑ k ∈ Ico j (i+1),(32:ℝ)^(i-k)*r.bad k
def tail (j) := ∑ k ∈ Ico j r.L,(32:ℝ)^(r.L-k)*r.bad k

/-- Final pointwise estimate after starting before group j. -/
abbrev charge (C : ℝ) := 16*C^3 * wideK (C+12)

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
def fatties (j : ℕ) := r.S.filter (fun x=> r.rho j/4<(r.aim x).1)
def binge (j : ℕ) : Prop := r.n j ≤ 2*(r.fatties j).card
def hap (j : ℕ) : Prop := r.pre j∧r.overflow j

end Run
end
end ExactDerandomization.Buf

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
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
abbrev unitB (d:ℕ):ℝ:=(2:ℝ)^d
abbrev massB (r d:ℕ):ℝ:= (2:ℝ)^(r*d)

structure Knob where
    height:Cub ℕ ℕ
    bank:Cub ℕ ℕ
    store:Cub ℕ ℕ

def Align (p:Port)(k:Knob) := p.OK ∧ k.height.f p.l.x p.info=p.d ∧ k.bank.f p.l.x p.info=2^p.d
def Live (p:Port)(k:Knob)(T:ℕ) := 2^T  ≤  k.store.f p.l.x p.info

def Ears (p:Port)(c T i:ℕ)(f:Cog)(v:ℝ) :=
   p.Tells f c T (v / massB i p.d)

def amount (p:Knob)(i:ℕ) (x:Word)(v:ℕ):ℕ:=(p.bank.f x v)^i
lemma amountK (p:Knob)(i): Kn (amount p i):= Kn.power _ p.bank.runs
def scaleC (k:Knob)(i:ℕ) (x:Word)(v:ℕ):Coin:=Coin.ofZ (amount k i x v)
lemma scaleK(k i): Kn (scaleC k i):=Coin.ofK (amountK k i).ZofN

structure Bid where
    gate:Coin×Coin → Coin
    gn:Kn (fun (_:Word) a=>gate a)
    truef:ℝ → ℝ → ℝ

namespace Bid

variable (p:Bid)
abbrev arm := ℕ×Coin×Coin
def remote (s:Knob)(i j o:ℕ)(x:Word)(a:arm):Coin :=
   let A:=Coin.mult a.2.1 (scaleC s i x a.1)
   let B:=Coin.mult a.2.2 (scaleC s j x a.1)
   Coin.mult (p.gate (A,B)) (Coin.inv (scaleC s o x a.1))
lemma remoteK (s i j o) : Kn (p.remote s i j o):= by
    have hp:Kn (fun (_:Word)(a:arm)=>a.1):=Kn.first
    have ha:=Coin.multK Kn.next.left ((scaleK s i).comp hp)
    have hb:=Coin.multK Kn.next.right ((scaleK s j).comp hp)
    exact Coin.multK (p.gn.comp (ha.tuple hb)) (Coin.invK ((scaleK s o).comp hp))

structure Fit (e i j:ℕ) : Prop where
   goodC:∀ a b,(p.gate (a,b)).v=p.truef a.v b.v
   sturdy:∀ {d:ℕ},1 ≤ d  →  ∀ {x y z w:ℝ},
        |x| ≤ 2*massB i d  →  |y| ≤  2*massB j d  →  |z| ≤ 2*massB i d  →  |w| ≤ 2*massB j d  →
             |p.truef x y-p.truef z w|  ≤  massB e d*(|x-z|+|y-w|)

def uPair (p:Bid)(k:Knob)(i j o e:ℕ)(f g:Cog):Meld :=
   let M:=e+i+j+6
   { P:={ n:=fun _=>⟨_,Kn.fix 1⟩, route:=fun _=>⟨_,Kn.first⟩,
          margin:=⟨fun x a=>M*k.height.f x a, (Kn.fix _).times k.height.runs⟩,
          scans:=fun b=> if b then f else g }
     f:=⟨_,p.remoteK k i j o⟩ }

abbrev joinCost (e i j c:ℕ):= e+i+j+6+100+c
end Bid

end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

inductive Doop where
  | plus| minus| prod| lesser| greater| flip
deriving DecidableEq

namespace Doop

def gate : Doop  →  Coin×Coin  →  Coin
   | .plus=>fun p=> Coin.join p.1 p.2
   | .minus=>fun p=> Coin.join p.1 (Coin.neg p.2)
   | .prod=>fun p=> Coin.mult p.1 p.2
   | .lesser=>fun p=> Coin.minimum p.1 p.2
   | .greater=>fun p=> Coin.maximum p.1 p.2
   | .flip => fun p=> Coin.inv (Coin.maximum p.1 (Coin.ofZ 1))

lemma gateK (p:Doop):Kn (fun (_:Word) a=> p.gate a):= by
   cases p
   · exact Coin.addaK Kn.first Kn.next
   · exact Coin.addaK Kn.first (Coin.negK Kn.next)
   · exact Coin.multK Kn.first Kn.next
   · exact Coin.minK Kn.first Kn.next
   · exact Coin.maxK Kn.first Kn.next
   exact Coin.invK (Coin.maxK Kn.first (Kn.fix (Coin.ofZ 1)))

noncomputable def val : Doop  →  ℝ → ℝ → ℝ
   | .plus=>fun x y=>x+y
   | .minus=>fun x y=>x-y
   | .prod=>fun x y=>x*y
   | .lesser=> fun x y=> min x y
   | .greater=> fun x y=>max x y
   | .flip=> fun x _=>(max x 1)⁻¹
noncomputable def ration(p:Doop):Bid:=⟨p.gate,p.gateK,p.val⟩
def fast (i j:ℕ) := i+j+2

end Doop

abbrev CoinQuery := ℕ×ℕ

namespace Brick
def center (p:Knob) (f:Cub CoinQuery Coin) (i:ℕ)(x:Word)(a:Plot):Coin :=
   let q:History:=dec a.1
   let u:=p.store.f x q.1
   let s:=Coin.ofZ ((min u (2^q.2):ℕ):ℤ)
   Coin.mult s (Coin.mult (f.f x (q.1,a.2.2)) (Coin.inv (scaleC p i x q.1)))

set_option maxHeartbeats 1000000 in
lemma centerK (p f i):Kn (center p f i):=by
   have h:Kn (fun (_:Word)(a:Plot)=> (dec a.1:History)):=Kn.unpack.comp Kn.first
   have hz:=Coin.ofK ((Kn.cap (p.store.runs.comp h.left) (Kn.fix 2) h.right).ZofN)
   exact Coin.multK hz (Coin.multK (f.runs.comp (h.left.tuple Kn.next.right))
                                  (Coin.invK ((scaleK p i).comp h.left)))

def solop (p:Knob) (f:Cub CoinQuery Coin)(i:ℕ):Cog:=
   .edit ⟨fun x a=>(codeQ (Coin.floor0 (center p f i x a)),a.2.2),
      (codeK (Coin.floorK (centerK p f i))).tuple Kn.next.right⟩
def solo (p:Knob)(f:Cub CoinQuery Coin)(i:ℕ):Cog:=liftarm (solop p f i)
def tapeR (p:Knob)(f:Cub CoinQuery Coin)(i:ℕ)(s:Port)(t:ℕ):ℤ:=
   Coin.floor0 (center p f i s.l.x (postcard s.info t,0,s.src))

end Brick
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

structure Branch where
    n : Cub ℕ ℕ
    route : Cub (ℕ×ℕ) ℕ
    k : Cub ℕ ℕ
    e : ℕ

namespace Branch
variable (p:Branch)
def port (s:Port)(i:ℕ):Port := {s with info:=p.route.f s.l.x (s.info,i)}
abbrev S (s:Port) := range (p.n.f s.l.x s.info)
abbrev key (s: Port):=p.k.f s.l.x s.info

def bowl (f:Cog): Survey := ⟨p.n,p.k,p.route,f⟩

def collect (f:Cog)(k:Knob) (r:ℕ): Meld :=
    let o:=r+p.e
    let M:=p.e+6
    let even1 (x:Word)(a:Bid.arm):Coin:= Coin.mult (Coin.mult a.2.1 (scaleC k r x a.1))
                                                            (Coin.inv (scaleC k o x a.1))
    have he:Kn even1 := Coin.multK
       (Coin.multK Kn.next.left ((scaleK k r).comp Kn.first))
       (Coin.invK ((scaleK k o).comp Kn.first))
    { P:={ n:= fun b=> if b then p.n else ⟨_,Kn.fix 0⟩, route:=fun _=>p.route,
           margin:=⟨fun x a=>M*k.height.f x a,(Kn.fix _).times k.height.runs⟩,scans:=fun _=>f }
      f:=⟨_,he⟩ }
abbrev reserve : ℕ := p.e+6
abbrev foldC(p:Branch)(c:ℕ):= c+p.e+106
end Branch
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

inductive Lyric where
   | solo (i:ℕ) (f:Cub CoinQuery Coin)
   | use (i:ℕ) (p:Cog)
   | duet (p:Doop)(x y:Lyric)(o:ℕ)
   | heap (sum0:Bool)(p:Branch)(f: Lyric)

namespace Lyric
def weight: Lyric  → ℕ
   | .solo i _| .use i _=>i
   | .duet _ _ _ o=> o
   | .heap b p f=> if b then weight f+p.e else weight f

def pulse (i j:ℕ):= Doop.fast i j+i+j+6
def tail : Lyric → ℕ
   | .solo ..| .use ..=>0
   | .duet _ x y _=> pulse (weight x) (weight y)+max (tail x) (tail y)
   | .heap b p f=> (if b then p.reserve else 0)+tail f

def operate (e i j c:ℕ):= powder (Oven.price (Bid.joinCost e i j c))
def cost (p: Lyric)(c:ℕ): ℕ := match p with
   | .solo ..=> powder 100
   | .use ..=>c
   | .duet _ x y _=> operate (Doop.fast (weight x) (weight y)) (weight x) (weight y)
                                      (max (cost x c) (cost y c))
   | .heap b p f=> if b then powder (Oven.price (p.foldC (cost f c))) else
                                      powder (Survey.priceB (cost f c+p.e+100))

noncomputable def choir (s:Knob) (p:Lyric):Cog:= match p with
   | .solo i f=> Brick.solo s f i
   | .use _ f=>f
   | .duet p x y o=>
      let i:=weight x
      let j:=weight y
      (p.ration.uPair s i j o (Doop.fast i j) (choir s x) (choir s y)).cooked
   | .heap b p f=>
        let q:=choir s f
        if b then (p.collect q s (weight f)).cooked else (p.bowl q).poll

inductive Lethe (p:Knob)(c T:ℕ) : Port →  Lyric  → ℝ → Prop where
   | byear {s r f V} :
       Ears s c T r f V  →  Lethe p c T s (.use r f) V
   | played {s i f}(h:Align s p)(e:Live s p T)
       (hb: |(f.f s.l.x (s.info,s.src)).v|  ≤  massB i s.d):
          Lethe p c T s (.solo i f) (f.f s.l.x (s.info,s.src)).v
   | doo {s i j A B u o} (h:Align s p)
       (ha:Lethe p c T s i A) (hb:Lethe p c T s j B) (hr:|u.val A B| ≤ massB o s.d):
              Lethe p c T s (.duet u i j o) (u.val A B)
   | little {s q f V b} (h:Align s p)
       (he:q.n.f s.l.x s.info<(2:ℕ)^(q.e*s.d)) (hg:∀ i∈q.S s,Lethe p c T (q.port s i) f (V i)):
               Lethe p c T s (.heap b q f) (if b then ∑ i∈q.S s,V i else rank (q.S s) V (q.key s))

abbrev bi (p:Doop)(x y:Lyric):Lyric:= .duet p x y (Doop.fast x.weight y.weight)

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
namespace Branch
variable (p:Branch)
structure Faith (s:Port)(i:ℕ)(V:ℕ→ℝ)(c H:ℕ)(f:Cog)(w:ℕ→Tape):Prop where
    cheaply : p.n.f s.l.x s.info < (2:ℕ)^(p.e*s.d)
    tick :∀ j∈p.S s,(p.port s j).Feeds f c H (w j) (V j/massB i s.d)

end Branch
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Cog
variable (q:Cub ℕ ℕ)

abbrev repx {α} (q:Cub ℕ ℕ)(x:Word)(a:ℕ×α) := (q.f x a.1,a.2)
lemma repK {α} [Wire α] : Kn (repx (α:=α) q):= (q.runs.comp Kn.first).tuple Kn.next

def stampT (q:Cub ℕ ℕ) {α β:Type}[Wire α][Wire β](v:Cub (ℕ×α) β) :Cub (ℕ×α) β:=
   ⟨fun x a=>v.f x (repx q x a),v.runs.comp (repK ..)⟩
def outerQ (q:Cub ℕ ℕ)(v:Cub Drain Site): Cub Drain Site:=
   ⟨fun x a=>v.f x ((q.f x a.1.1,a.1.2),a.2),
           v.runs.comp (((q.runs.comp Kn.first.left).tuple Kn.first.right).tuple Kn.next)⟩
def ren : Cog→ Cog
    | edit f=> edit (stampT q f)
    | toss p e=> toss (stampT q p) (outerQ q e)
    | seq a b=> seq (ren a) (ren b)
    | Cog.bif p a b=> Cog.bif (stampT q p) (ren a) (ren b)
    | loop p a=> loop (stampT q p) (ren a)

end Cog
end ExactDerandomization.Relay

end

section

/-! Scratch-control algebra. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill

abbrev Punct (p:Port)(c v:ℕ) := lb v +1 ≤ c*p.d
namespace Cargo
def mint (P:Cub History ℕ)
    (x:Word)(q:Slip):ℕ:=
   let a:History:= dec q.1
   postcard (P.f x (a.1,q.2)) a.2
lemma mintK(P):Kn (mint P):= by
   have h:= (Kn.unpack (α:=History)).comp (Kn.first (β:=ℕ))
   exact Kn.wash.comp ((P.runs.comp (h.left.tuple Kn.next)).tuple h.right)
def openx (_:Word)(a:Lore ℕ):History:=(a.2,0)
lemma openK:Kn openx:=Kn.next.tuple (Kn.fix _)
def encase (P:Cub History ℕ) (q:Cog):Cog:=
   .seq (etch _ openK) (Cog.focus ⟨_,mintK P⟩ q)

def transit (f:Cub History ℕ)(p:Port)(i:ℕ) : Port:={p with info:=f.f p.l.x (p.info,i)}

def switch (k:Cub ℕ ℕ)(x:Word)(v:ℕ):ℕ:=
   let a:History:=dec v
   postcard (k.f x a.1) a.2
lemma switchK(k):Kn (switch k):=by
   have h:= (Kn.unpack (α:=History))
   exact Kn.wash.comp ((k.runs.comp h.left).tuple h.right)

def strip (_:Word)(n:ℕ):ℕ:= postcard (dec n:History).1 0
lemma stripK : Kn strip :=Kn.wash.comp ((Kn.unpack (α:=History)).left.tuple (Kn.fix _))

abbrev only0 (p:Port)(c:ℕ):=p.comp 0 c
def flag0:Flag := ⟨fun _ a=>decide (a.2.1=0),Kn.next.left.eq (Kn.fix 0)⟩
def knock : Cog:= etch (α:=ℕ) (fun _ _=>(0:ℕ)) (Kn.fix _)

def choose (hint A B:Cog) := Cog.seq (Cog.ren ⟨_,stripK⟩ hint) (.bif flag0
                                (.seq knock A) (.seq knock B))

def combine (hint B:Cog)(C:Cub History ℕ):Cog:=
   .seq (Cog.ren ⟨_,stripK⟩ hint)
        (.seq (encase C B)
           (etch (α:=History) (fun _ h=>h.2.2) Kn.next.right))

end Cargo
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

/-- transparent query/list iteration -/
structure Camp where
   n : Cub ℕ ℕ
   recipe : Cub History ℕ
   prog : Cog
   post : Cub (Lore (ℕ×ℕ)) ℕ

namespace Camp
variable (r:Camp)
abbrev Info:=Lore (ℕ×ℕ)
def cond0 (x:Word)(a:Info): Bool:= decide (a.2.1 < r.n.f x (dec a.1:History).1)
lemma condK:Kn r.cond0:=Kn.next.left.lt (r.n.runs.comp ((Kn.unpack (α:=History)).comp Kn.first).left)

def work0 (x:Word)(a:Info):ℕ×ℕ:= ((dec a.2.1:ℕ×ℕ).1+1,r.post.f x ((dec a.1:History).1,a.2))
lemma workK:Kn r.work0:= ((Kn.unpack (α:=History)).comp Kn.next.left).left.succ.tuple
                 (r.post.runs.comp (((Kn.unpack (α:=History)).comp Kn.first).left.tuple Kn.next))

def solve :Cog:= .loop (gear _ r.condK) (.seq (Cargo.encase r.recipe r.prog) (etch _ r.workK))
def walk0 :Cog:= .seq (etch (α:=ℕ) (fun _ a=> ((0,a.2):ℕ×ℕ)) ((Kn.fix _).tuple Kn.next))
                         (.seq r.solve (etch (α:=ℕ×ℕ) (fun _ a=>a.2.2) Kn.next.right))

variable (p:Port)(t:ℕ)
def n0 := r.n.f p.l.x p.info
def poster (a b c:ℕ) := r.post.f p.l.x (p.info,enc ((a,b):ℕ×ℕ),c)

end Camp
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Finset
/-- Probe an actual finite-margin numerical question. -/
structure Badge where
   p : Cog
   k:Knob
   i:ℕ
   m:ℕ
   test:Cub (ℕ×Coin) ℕ

namespace Badge
variable (p:Badge)
def one : Oven:=
   ⟨fun b=>if b then ⟨_,Kn.fix 1⟩ else ⟨_,Kn.fix 0⟩,fun _=>⟨_,Kn.first⟩,⟨_,Kn.fix 0⟩,fun _=>p.p⟩

def dispatch (x:Word)(q:ℕ):ℕ:=
   let v:History:=dec q
   postcard v.1 (p.m*p.k.height.f x v.1)
lemma dispatchK: Kn p.dispatch:=by
    have hp:= (Kn.unpack (α:=History)).left
    exact Kn.wash.comp (hp.tuple ((Kn.fix _).times (p.k.height.runs.comp hp)))

abbrev cell (p:Badge)(x:Word)(q:ℕ)(v:Comb):Coin :=
    Coin.mult (scaleC p.k p.i x q) (Coin.place v.2.2.2.1 (v.2.1/2))
def valuep (x:Word)(a:Ream):ℕ:=
    let v:=(dec a.1:History).1
    p.test.f x (v,p.cell x v a.2)
lemma valueK : Kn p.valuep:= by
    have hp:= ((Kn.unpack (α:=History)).comp (Kn.first (β:=Comb))).left
    have ht:= Kn.next (α:=ℕ) (β:=Comb)
    exact p.test.runs.comp (hp.tuple (Coin.multK ((scaleK p.k p.i).comp hp)
            (Coin.placeK ht.right.right.right.left (ht.right.left.div (Kn.fix 2)))))

def check : Cog := .seq (Cog.ren ⟨_,p.dispatchK⟩ p.one.astir)
                                         (etch _ p.valueK)

def tariffStart(c:ℕ):= c+p.m+100
def tariff(c:ℕ):= 4*Oven.price (p.tariffStart c)
end Badge
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

/-! Uniform simultaneous assurance across all permitted catalytic windings. -/
structure Seats where
    head : Port
    pass0 : ℕ → Prop
    hm : pass0 head.src

namespace Seats
variable (s:Seats)
abbrev d := s.head.d
abbrev l := s.head.l
abbrev info := s.head.info
abbrev seat (x:ℕ):Port:={s.head with src:=x}
def hasOK :=∀ x,s.pass0 x→(s.seat x).OK
def stable (k:Knob) :=∀ x,s.pass0 x → Align (s.seat x) k
abbrev panelx (v:ℕ):Seats:={s with head:={s.head with info:=v}}
abbrev bench (p:Branch)(i:ℕ):Seats:={s with head:=p.port s.head i}

@[simp] lemma home : s.seat s.head.src=s.head := rfl
lemma stable_home {s k} (h:stable s k):Align s.head k:=h _ s.hm

def loud (c T i:ℕ)(f:Cog)(V:ℝ)(w:Tape):= ∀ x,s.pass0 x→(s.seat x).Feeds f c T w (V/massB i s.d)
def band (c T i:ℕ)(f:Cog)(V:ℝ) :=∃ w,s.loud c T i f V w
abbrev freq (s:Seats) (p:Branch):=p.S s.head
def full (s:Seats)(p:Branch)(V:ℕ→ℝ)(i c H:ℕ)(f:Cog):=
      p.n.f s.l.x s.info < (2:ℕ)^(p.e*s.d) ∧ ∀ j∈ s.freq p,(s.bench p j).band c H i f (V j)

def hear (t c:ℕ)(q:Cog)(v y:ℕ):=∀ x,s.pass0 x→(s.seat x).comp t c q (v,x) (y,x)
abbrev rite (s:Seats)(c:ℕ)(q:Cog)(u:ℕ):=s.hear 0 c q 0 u

abbrev berth (C:Cub History ℕ)(s:Seats)(b:ℕ):Seats:=s.panelx (C.f s.l.x (s.info,b))

end Seats

namespace Lyric
open Seats
inductive Chor (p:Knob)(c T:ℕ) : Seats → Lyric → ℝ → Prop where
   | byear {s r f V} :
       s.band c T r f V → Chor p c T s (.use r f) V
   | played {s i f v}(h:stable s p)(e:Live s.head p T)
       (hz:∀ x,s.pass0 x→ f.f s.l.x (s.info,x)=v)
       (hb: |v.v| ≤ massB i s.d):
          Chor p c T s (.solo i f) v.v
   | doo {s i j A B u o} (h:stable s p)
       (ha:Chor p c T s i A) (hb:Chor p c T s j B) (hr:|u.val A B| ≤ massB o s.d):
              Chor p c T s (.duet u i j o) (u.val A B)
   | little {s q f V b} (h:stable s p)
       (he:q.n.f s.l.x s.info<(2:ℕ)^(q.e*s.d)) (hg:∀ i∈s.freq q,Chor p c T (s.bench q i) f (V i)):
               Chor p c T s (.heap b q f) (if b then ∑ i∈ s.freq q,V i else rank (s.freq q) V (q.key s.head))

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Seats
abbrev nothingX := Cargo.knock
abbrev transformed (P:Cub ℕ ℕ)(f:Cog) := Cog.ren ⟨_,Cargo.switchK P⟩ f

end Seats

open Seats

/-- Pick the zero-based kth nonzero answer; the pair of index and answer is positive, or 0 if none. -/
structure Seek where
    b:Branch
    mask:Cog

namespace Seek
variable (s:Seek)
abbrev bin (i z:ℕ):ℕ := enc (i,z)
abbrev SeqN := ℕ×ℕ
def transfer (k i x:ℕ) (v:SeqN):SeqN:=
   if x=0 then v else (v.1+1,if v.1=k then bin i x else v.2)

def relief (v:ℕ→ ℕ)(k:ℕ):ℕ→SeqN
    | 0=>(0,0)
    | i+1=>transfer k i (v i) (relief v k i)
def part (v:ℕ→ℕ)(i:ℕ): Finset ℕ:= (range i).filter fun j=>v j≠0

abbrev grainK {α} [Wire α] {p g f:PT α ℕ} {q:PT α SeqN}
   (hp:Kn p)(hg:Kn g)(hf:Kn f)(hq:Kn q): Kn (fun x a=> transfer (p x a) (g x a) (f x a) (q x a)):= by
    have hi:=Kn.wash (α:=SeqN)
    have hh:Kn (fun x a=> if (q x a).1=p x a then bin (g x a) (f x a) else (q x a).2):=
       by simpa only [decide_eq_true_eq] using ((hq.left.eq hp).cond (hi.comp (hg.tuple hf)) hq.right)
    simpa only [transfer,decide_eq_true_eq] using ((hf.eq (Kn.fix 0)).cond hq (hq.left.succ.tuple hh))

def fill (x:Word)(a:Camp.Info):ℕ:=
   let (i,r):History:=dec a.2.1
   binBoth (transfer (s.b.k.f x a.1) i a.2.2 (dec r))
 where binBoth (v:SeqN) := enc v
lemma fillK:Kn s.fill:= by
   have h:= (Kn.unpack (α:=History)).comp (Kn.next (β:=History) (α:=ℕ)).left
   exact Kn.wash.comp (grainK (s.b.k.runs.comp Kn.first) h.left Kn.next.right (Kn.unpack.comp h.right))

def road (x:Word)(a:History):ℕ:= s.b.route.f x (a.1,(dec a.2:History).1)
lemma roadK:Kn s.road:=
   s.b.route.runs.comp (Kn.first.tuple ((Kn.unpack (α:=History)).comp Kn.next).left)

def tent :Camp:=⟨s.b.n,⟨_,s.roadK⟩,s.mask,⟨_,s.fillK⟩⟩
def latch := Cog.seq (etch (α:=ℕ) (fun _ _=>((0,0):SeqN)) (Kn.fix _)) (.seq s.tent.walk0
                (etch (α:=SeqN) (fun _ a=>a.2.2) Kn.next.right))
variable (p:Seats)
abbrev N:=s.b.n.f p.l.x p.info

end Seek
end ExactDerandomization.Fret

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Sub.decname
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
structure Poolx where
   p:Buf.Params
   raw:Blob
   m:ℕ
   tag:ℕ→ℕ
   place:ℕ→ℕ
   chip:ℕ→ Pt

namespace Poolx
variable (v:Poolx)
abbrev P:=range v.m
abbrev valid (i:ℕ):Prop:=v.tag i≠0
abbrev joins(i y:ℕ):Prop:=v.valid i∧v.place i=y
abbrev pals(i j:ℕ):Prop:=v.valid i∧ v.joins j (v.place i)
abbrev mayor (i:ℕ):Prop:=v.valid i ∧ ∀ j∈range i,¬v.pals i j
abbrev b:=v.raw.base
abbrev S:=v.p.S
def grainp (i j:ℕ): Pt:=if v.pals i j then v.chip j else 0
def meal (i:ℕ): Pt:= line v.b + ∑ j∈v.P,v.grainp i j

structure Nice (v:Poolx):Prop where
   baseM : 0  ≤  v.b ∧ v.b  ≤  4
   atS : ∀ i∈v.P,v.valid i→v.place i∈v.S
   plan : ∀ y∈v.S, v.raw.ts y=line v.b + ∑ j∈v.P,if v.joins j y then v.chip j else 0

namespace Nice
variable {v:Poolx}(h:Nice v)
include h

def listP (v:Poolx)(f:Pt→ℝ)(i:ℕ):ℝ:= if v.mayor i then f (v.meal i) else 0

abbrev U (v:Poolx):=v.p.U v.raw
abbrev Z (v:Poolx):=v.p.Z v.raw
end Nice
end Poolx
end
end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats
open Poolx
abbrev Stool:=ℕ × ℕ× ℕ
def film (s:Seats)(i j:ℕ):Seats:= s.panelx (enc ((s.info,i,j):Stool))
abbrev V (_:Word)(i:ℕ):Stool:=dec i
lemma VK:Kn V:=Kn.unpack

def rootsD (k:Cub ℕ ℕ): Cub ℕ ℕ:=
   ⟨fun x a=> k.f x (V x a).1,k.runs.comp VK.left⟩
def leftQ :Cub ℕ ℕ:=⟨fun x a=>(V x a).2.1,VK.right.left⟩
def stairs (rise:Bool)(x:Word)(a:History):ℕ:=
    let b:=V x a.1
    enc (if rise then ((b.1,a.2,0):Stool) else (b.1,b.2.1,a.2))
lemma stairK (b):Kn (stairs b):=by
    have h:=VK.comp (Kn.first (β:=ℕ))
    cases b
    · exact Kn.wash.comp (h.left.tuple (h.right.left.tuple Kn.next))
    exact Kn.wash.comp (h.left.tuple (Kn.next.tuple (Kn.fix _)))
def centra (x:Word)(i:ℕ):ℕ:= enc (((V x i).1,0,0):Stool)
lemma centerK:Kn centra:=Kn.wash.comp (VK.left.tuple (Kn.fix _))
def campk (p:Knob):Knob:=⟨rootsD p.height,rootsD p.bank,rootsD p.store⟩

def sideq (p:Pt)(b:Bool) := if b then p.1 else p.2
structure Board where
    n: Cub ℕ ℕ
    kth: Bool→Cub ℕ ℕ
    I:Knob
    equal0: Cog
    pigment: Cog
    baseC:Cog
    reserveC:Cog
    pot:Bool → Cog
    inp:ℕ
    lid:ℕ
    lips:ℕ
    cup:ℕ

namespace Board
noncomputable section
variable (p:Board)
def bridgeQ (b:Bool)(k:Cub ℕ ℕ):Branch:=⟨rootsD p.n,⟨_,stairK b⟩,k,p.cup⟩

@[simp] lemma numbers (s:Seats) (c:Cub ℕ ℕ) (i j): (rootsD c).f s.l.x (film s i j).info=c.f s.l.x s.info:=by
    simp [rootsD,film,info,panelx]
@[simp] lemma centeral (s:Seats) (i j) : centra s.l.x (film s i j).info=(film s 0 0).info:=by
    simp [centra,film,info,panelx]

abbrev R (p:Board)(s:Seats):=massB p.lid s.d
def gcat (v:Poolx)(i j:ℕ):ℕ:=if v.pals i j then 1 else 0

abbrev address (v:Poolx)(i:ℕ):Prop:=i=0∨i<v.m
/-- Supply over all seats and a common work horizon. Carry lip & reservoir budget abstract. -/
structure Holds (s:Seats)(c T:ℕ)(v:Poolx):Prop where
   pri : 4  ≤  c
   ball: v.Nice
   good: s.stable p.I
   horizon:Live s.head p.I T
   N : p.n.f s.l.x s.info=v.m
   cap : (p.kth true).f s.l.x s.info=v.p.K
   carry:(p.kth false).f s.l.x s.info=v.p.n
   volume : v.m<2^(p.cup*s.d)
   coverM:Punct s.head c v.m
   clampR: 4  ≤  p.R s
   costrho:(massB p.lips s.d)⁻¹  ≤  v.p.rho ∧ v.p.rho ≤  1
   baseU :∀ i,address v i→ (film s i 0).band c T p.inp p.baseC v.raw.base
   rhoQ :∀ i,address v i→ (film s i 0).band c T p.inp p.reserveC v.p.rho
   tagM :∀ i < v.m, (film s i 0).rite c p.pigment (v.tag i)∧ Punct s.head c (v.tag i)
   both :∀ i < v.m,∀ j < v.m, (film s i j).rite c p.equal0 (gcat v i j)
   glow :∀ i < v.m,∀ j < v.m,v.pals i j → ∀ b,(film s i j).band c T p.inp (p.pot b) (sideq (v.chip j) b)

def pollStack:Branch:={p.bridgeQ false ⟨_,Kn.fix 0⟩ with n:=leftQ}
def detective:Seek:= ⟨p.pollStack,p.equal0⟩
def offer:Cog:=Cargo.choose p.detective.latch p.pigment Seats.nothingX

abbrev postC(c:ℕ):=16*(16*c)
def solar(v:Poolx)(i:ℕ):ℕ:= if v.mayor i then v.tag i else 0
end
end Board
end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Board
open Fret.Lyric

namespace Lu
def son (n i:ℕ):Lyric:=.solo i ⟨_,Kn.fix (Coin.ofZ n)⟩
abbrev psum:= bi .plus
abbrev diff:= bi .minus
abbrev times:=bi .prod
abbrev sup:=bi .greater
abbrev inf:=bi .lesser
abbrev zeroE:=son 0 0
def kohn(n:ℕ):Lyric:=son n n
abbrev absE (x:Lyric):=Lu.sup x (diff zeroE x)
abbrev clippy (R x:Lyric):=Lu.inf R (Lu.sup (diff zeroE R) x)
abbrev reset (x:Lyric)(w:ℕ):= Lyric.duet .plus x zeroE w
noncomputable section
structure Standard (s:Seats)(p:Knob)(T:ℕ): Prop where
    st : stable s p
    he : Live s.head p T
end
end Lu

namespace Board
noncomputable section
open Lu
variable (p:Board)

def music (q:Cog):Cog:=Cargo.choose q
                     (Brick.solo (campk p.I) ⟨_,Kn.fix (Coin.ofZ 0)⟩ 0)
                     (Brick.solo (campk p.I) ⟨_,Kn.fix (Coin.ofZ 1)⟩ 0)
def warmth (p:Board):Lyric:= .use 0 (p.music p.offer)
def pit0 (p:Board):Cog:= Brick.solo (campk p.I) ⟨_,Kn.fix (Coin.ofZ 0)⟩ p.inp
def pit (p:Board)(b:Bool): Cog:= Cargo.choose p.equal0 p.pit0 (p.pot b)
abbrev goalCost (c:ℕ):=postC c+200
namespace Holds
variable {s:Seats}{p c T v}(h:Holds p s c T v)
include h
abbrev Cext (p:Board)(s:Seats)(c T i j:ℕ):= Chor (campk p.I) (goalCost c) T (film s i j)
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

def rowB (b:Bool):Lyric:= if b then .use p.inp p.baseC else zeroE
def bites (b:Bool):Lyric:=psu b
 where psu b:= Lu.psum (p.rowB b)
                  (.heap true (p.bridgeQ false ⟨_,Kn.fix 0⟩) (.use p.inp (p.pit b)))
abbrev rawP:= p.bites true
abbrev sight:= Lu.sup (absE p.rawP) (absE (p.bites false))
abbrev starsR (b:Bool):Lyric:=
    Lu.sup (p.rowB true) (.heap false (p.bridgeQ true (rootsD (p.kth b)))
                          (Lu.times p.warmth (if b then p.rawP else p.sight)))
abbrev riseR :Lyric:= Lu.inf (kohn 4) (Lu.sup (.use p.inp p.reserveC) (p.starsR false))
abbrev zenith :Lyric:= Lu.inf (kohn 4) (Lu.sup p.riseR (Lu.inf (p.starsR true)
                                                                      (Lu.times (kohn 3) p.riseR)))
abbrev border (b:Bool):Lyric := if b then p.zenith else zeroE
abbrev shore :Lyric := Lu.times (kohn 7) (Lu.sup zeroE (Lu.diff p.sight (Lu.times (kohn 2) p.riseR)))
abbrev surf (b:Bool):Lyric:=Lu.psum (p.border b) (clippy p.shore (Lu.diff (p.bites b) (p.border b)))
def topE:Lyric:= .solo p.lid ⟨fun x a=> scaleC (campk p.I) p.lid x a.1,
                                                        (scaleK (campk p.I) p.lid).comp Kn.first⟩
abbrev guardE (b:Bool):Lyric:=reset (clippy p.topE (p.surf b)) p.lid
abbrev borderE (b:Bool):Lyric:= reset (p.border b) p.lid
abbrev harsh : Lyric:=Lu.diff (Lu.times (kohn 2) p.sight) (Lu.times (kohn 3) p.riseR)

namespace Holds
variable {s:Seats}{p c T v}(h:Holds p s c T v)
include h

abbrev paid (p:Board)(s:Seats)(v:Poolx):Blob:= struck (p.R s) (v.p.push v.raw)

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
def heated (y:ℕ) : Cub (ℕ×Coin) ℕ:=
    ⟨fun _ a=>if Coin.low a.2 (Coin.ofZ y) then 0 else 1,
                  (Coin.lowerK Kn.next (Kn.fix _)).cond (Kn.fix 0) (Kn.fix 1)⟩
abbrev draw (f:Lyric)(j:ℕ):ℕ:= f.weight+j+6
def arm (f:Lyric)(k:Knob)(u j:ℕ): Badge:=⟨choir k f,k,f.weight,draw f j,heated u⟩

abbrev extra (f:Lyric)(j) := draw f j + f.tail

def seatC(f:Lyric) (c):=f.cost c +100

end Test

namespace Board
variable (p:Board)
abbrev heatp:Badge:=Test.arm p.riseR (campk p.I) 2 0
abbrev touchp:Badge:=Test.arm p.harsh (campk p.I) 0 p.lips
def melt := transformed ⟨_,centerK⟩ p.heatp.check
abbrev keep0 :Cog:=Cargo.choose p.touchp.check nothingX p.offer

def jack :Seek:=⟨p.bridgeQ true leftQ,p.keep0⟩
def shift :Cog:=Cargo.choose p.melt p.jack.latch nothingX

def bankC (c:ℕ) := p.heatp.tariff (Test.seatC p.riseR (goalCost c)) +
         p.touchp.tariff (Test.seatC p.harsh (goalCost c)) +goalCost c
abbrev burn :=Test.extra p.riseR 0 + Test.extra p.harsh p.lips
abbrev payC(c:ℕ):=16*(16*(p.bankC c))

structure Broom (p:Board)(s:Seats)(c:ℕ)(v:Poolx) where
   hot:ℕ
   marked:ℕ → ℕ
namespace Broom
variable {p:Board}{s:Seats}{v:Poolx}{c}
def reach (b:Broom p s c v):Finset ℕ:= if b.hot=0 then Seek.part b.marked v.m else ∅
def answer (b:Broom p s c v)(i:ℕ):ℕ:= if b.hot=0 then (Seek.relief b.marked i v.m).2 else 0
structure Fell (b:Broom p s c v):Prop where
   matches0 :∀ i∈v.P,b.marked i≠0→ b.marked i=v.tag i∧v.mayor i∧U v<ht (v.meal i)
   total :∀ i∈v.P,v.mayor i→2*U v<ht (v.meal i) → b.marked i≠0
   lands :b.hot≠0→1 ≤ U v
   crests :b.hot=0→U v<4
   arrival :∀ i:ℕ, (film s i 0).rite (p.payC c) p.shift (b.answer i) ∧ Punct s.head (p.payC c) (b.answer i)

end Broom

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

/-- Routes the packed choice back to the walk head (outer i replaced by the packed rep index). -/
def rearm (x:Word)(a:History):ℕ:= stairs true x (a.1,(dec a.2:History).1)
lemma rearmK:Kn rearm:=(stairK true).comp (Kn.first.tuple (((Kn.unpack (α:=History)).comp Kn.next).left))
abbrev scoreMood (p:Board)(b:Bool):Cog:=choir (campk p.I) (p.guardE b)
abbrev plaza (b:Bool): Cog:= transformed ⟨_,centerK⟩ (choir (campk p.I) (p.borderE b))
abbrev primary := p.plaza true
def rateMood (b:Bool):Cog:=Cargo.choose p.shift (p.plaza b)
            (Cargo.combine p.shift (scoreMood p b) ⟨_,rearmK⟩)
abbrev hills(b:Bool):=(p.guardE b).tail+(p.borderE b).tail
abbrev prompt :=p.hills true+p.hills false+p.burn
abbrev vibes (c)(b:Bool):= (p.guardE b).cost (goalCost c) + (p.borderE b).cost (goalCost c)
abbrev tuneC (c:ℕ):=p.payC c + c + p.vibes c true + p.vibes c false
abbrev totalC(c:ℕ):=4*(p.tuneC c)

namespace Broom
variable {p:Board}{s:Seats}{v:Poolx}{c}
def product (b:Broom p s c v): Blob := if b.hot=0 then paid p s v else Run.die (paid p s v)
abbrev who (b:Broom p s c v)(i:ℕ):ℕ:=Relay.mark (b.answer i)
abbrev spot (b:Broom p s c v)(i:ℕ):ℕ:= v.place (b.who i)
def valueq (b:Broom p s c v)(i:ℕ)(a:Bool):ℝ:= if b.answer i=0 then sideq (line (Z v)) a else
                                           sideq (b.product.ts (b.spot i)) a

end Broom

/-- Package for a single executable prefix update, all higher-precision probes. -/
structure Page (s:Seats)(c T:ℕ)(v:Poolx)(b:Broom p s c v):Prop where
    fell: b.Fell
    iex:1  ≤  p.totalC c
    transact :∀ i, Punct s.head (p.totalC c) (b.answer i) ∧ (film s i 0).rite (p.totalC c) p.shift (b.answer i)
    wave :∀ i a H,H+p.prompt*s.d ≤  T →
                 (film s i 0).band (p.totalC c) H p.lid (p.rateMood a) (b.valueq i a)
    baseP :∀ i H,H+p.prompt*s.d ≤  T → (film s i 0).band (p.totalC c) H p.lid p.primary (Z v)

end
end ExactDerandomization.Reed.Board

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInterfaces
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

/-- Each statistical unit offers several opaque services. -/
structure Scheme where
    mass : Cub ℕ ℕ
    slack : Cub ℕ ℕ
    admiss : Cub ℕ Bool
    listen : Cub ℕ Bool
    vote : Cub History Bool
    loc : Bool → Cub History ℕ
    hoard : Cub ℕ ℕ
namespace Scheme

def hole (u v:ℕ):ℕ:= enc ((u,v):History)
def bell (u v t:ℕ):ℕ:=postcard (hole u v) t
def token (q:ℕ):History:=dec q
def cell (r:ℕ): ℕ:=(dec r:History).1
def inside (r:ℕ):ℕ:=(dec r:History).2
def unitK (q:ℕ):ℕ:=cell (token q).1
def which (q:ℕ):ℕ:= inside (token q).1
def date (q:ℕ):ℕ:= (token q).2
lemma tokenK : Kn (fun (_:Word) q=>token q):=Kn.unpack
lemma cellK : Kn (fun (_:Word) q=>cell q):= tokenK.left
lemma unitK0:Kn (fun (_:Word) q=>unitK q):=cellK.comp tokenK.left

@[simp] lemma markB (u v t):token (bell u v t)=(enc ((u,v):History),t):=by simp [token,bell,postcard,hole]
@[simp] lemma bellU (u v t):unitK (bell u v t)=u:=by simp [unitK,markB,cell]
@[simp] lemma bellT (u v t):date (bell u v t)=t:=by simp [date,markB]
@[simp] lemma bellV (u v t):which (bell u v t)=v:=by simp [which,markB,inside]
variable (p:Scheme)
def ofclock (_:Word)(q:ℕ):ℕ:=date q
def ofword (x:Word)(q:ℕ):ℕ:=p.mass.f x (unitK q)
def based (x:Word)(q:ℕ):Level:=⟨p.ofword x q,ofclock x q⟩
def before (b:Bool)(x:Word)(r:History):ℕ:=bell (cell r.1) ((p.loc b).f x r) 0
lemma beforeK (b):Kn (p.before b):= Kn.wash.comp
       ((Kn.wash.comp ((cellK.comp Kn.first).tuple (p.loc b).runs)).tuple (Kn.fix 0))

def vent : Valve :=
    let h: Cub ℕ ℕ:= ⟨_,p.mass.runs.comp unitK0⟩
    let c: Cub ℕ ℕ:=⟨_,tokenK.right⟩
    ⟨h,c,⟨_,Kn.fix 1⟩,h,c,p.listen,p.vote,fun b=>⟨_,p.beforeK b⟩,p.hoard⟩
lemma born (u v t x) : p.based x (bell u v t)=⟨p.mass.f x u,t⟩:=by
    unfold based ofclock ofword; simp

end Scheme
open Scheme

structure Dome where
    spec : Scheme
    l:Lot
    peak:ℕ
    slope:ℕ
    H:ℕ
namespace Dome
variable (p:Dome)
abbrev s := p.spec
abbrev F:=p.l.F
abbrev x:=p.l.x
abbrev r:Rod:=⟨p.peak⟩
abbrev P:= range (p.peak+1)
abbrev active (u:ℕ):=p.s.admiss.f p.x u=true
abbrev W (u:ℕ):ℕ:=p.s.mass.f p.x u
abbrev D (u:ℕ):ℕ:=p.s.slack.f p.x u
abbrev loadC (u t:ℕ):ℕ:= t+p.slope*p.W u
abbrev won (u t:ℕ):Prop:=p.loadC u t  ≤  p.H
abbrev high (u:ℕ):ℕ:=p.H-p.slope*p.W u

lemma till (u t):p.won u t ↔ t ≤ p.high u∧ p.won u 0:=by unfold won loadC high; omega

open Rod
abbrev glove (a:Pane)(i:ℕ):ℕ:= enc ((i,a):Foot)
abbrev clearG :Pane:= (0,0,0)
lemma cleared:p.r.proper clearG:=by
   have he:=p.r.M4; refine ⟨?_,?_,?_⟩
   · change 0 < p.r.M ^ _; positivity
   · change 0 < p.r.M; exact lt_of_lt_of_le (by omega) he
   change 0 < 2 ^ _; positivity
abbrev audible (q:ℕ):Prop := p.s.listen.f p.x q=true
abbrev dual (q z:ℕ):Prop:= p.s.vote.f p.x (q,z)=true

/-- analytic clocks and polynomial choices are separated from the running program. -/
structure Shape : Prop where
    strut: ∀ q,p.l.book q=p.s.based p.x q
    rateC: ∀ q,p.F.meter q=charge p.slope (p.l.book q).w (p.l.book q).t
    price: 2  ≤  p.slope
    auth:∀ q,p.audible q→ p.active (unitK q)
    may :∀ q z,p.dual q z→ p.active (cell q)
    account:∀ i∈p.P,∀ a,p.r.proper a → glove a i  ≤  p.F.limit

lemma Shape.migrate {p}(h:Shape p){u t c k q d a}
    (hp:p.won u t)(he:p.l.jump c ⟨p.W u,t⟩ d a q)
    (hq:k=unitK q)(hz:1 ≤ c)(hw:c  ≤  p.slope): p.won k (date q):=by
    rcases he with ⟨hk,hb⟩; rw [h.strut q] at hk hb
    have hr:=acock hb hz
    subst k
    change p.W (unitK q)+d ≤ p.W u at hk
    have hx :(p.W u-p.W (unitK q))+p.W (unitK q)=p.W u:=by omega
    change date q  ≤  t+c*(p.W u-p.W (unitK q)) at hr
    unfold won loadC at *; nlinarith [Nat.mul_le_mul_right (p.W u-p.W (unitK q)) hw]

abbrev talk (q h:ℕ)(u:Site):Prop:= Boots p.x p.F p.l.P q p.l.P (0,h) u

lemma aon {x F P q f a b}(h:Boots x F P q f a b){z}(e:Boots x F P q f a z):b=z:=by
    induction h generalizing z <;> cases e <;> grind
noncomputable def cand (q v:ℕ):Site := by
    classical
    exact if h:∃ w,p.talk q v w then Classical.choose h else (0,0)
lemma grab {q v w}(h:p.talk q v w):p.cand q v=w:=by
    unfold cand; have he : ∃ w,p.talk q v w:=⟨_,h⟩
    rw [dite_eq_left he]
    exact aon (Classical.choose_spec he) h

noncomputable def echo (q i:ℕ):ℕ:=(p.cand q (glove clearG i)).1
def swears(q i v:ℕ):=∀ a,p.r.proper a → p.talk q (glove a i) (v,glove a i)
lemma identity {q i v} (h:p.swears q i v):p.echo q i=v:=congrArg Prod.fst (grab p (h clearG p.cleared))

end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod
namespace Dome
variable (p:Dome)

abbrev pulseQ(t i:ℕ)(b:Bool):ℕ:=p.s.before b p.x (t,i)
lemma pulseB (t i:ℕ)(b):unitK (p.pulseQ t i b)=cell t := bellU ..
lemma day(t i:ℕ)(b):date (p.pulseQ t i b)=0:= bellT ..

noncomputable section
open scoped Classical
abbrev Tide:=ℕ→Bool→ℕ→Option ℕ
def pour(t:ℕ):Tide:=fun z b i=>
    if p.dual t z ∧ i∈p.P then
       let r:=p.cand (p.pulseQ t z b) (glove clearG i)
       if r.1=0 then none else some (dec r.2:Foot).1
    else none
def curve(t:ℕ):Tide:=fun z b i=>
    if !b ∨ ∀ u w,p.pour t u b i=some w→u=z then p.pour t z b i
    else none
lemma uniquely {t i z y a b} (he:p.curve t z true i=some a)(hv:p.curve t y true i=some b): z=y:=by
    unfold curve at *
    split at he <;> split at hv <;> grind

def AtM (v:Option ℕ)(a:Pane)(i:ℕ):Site :=
    match v with
    | none=>(0,glove a i)
    | some q=>(1,glove a q)

structure Streams (t:ℕ)(f:Tide):Prop where
    runs:∀ z,p.dual t z→∀ i∈p.P,∀ b a,p.r.proper a→p.talk (p.pulseQ t z b) (glove a i)
                                     (AtM (f z b i) a i)
    swaps:∀ z,p.dual t z→∀ i∈p.P,∀ b u,f z b i=some u→ u∈p.P ∧ f z (!b) u=some i
    uniq:∀ i∈p.P,∀ z,p.dual t z→∀ y,p.dual t y→∀ a b,f z true i=some a→f y true i=some b→ z=y

namespace Streams
variable {p:Dome}{t f} (h:p.Streams t f)
include h
lemma throve {z}(hz:p.dual t z){i}(hi:i∈p.P)(b:Bool):p.pour t z b i=f z b i:=by
   unfold pour
   rw [ite_eq_left ⟨hz,hi⟩,p.grab (h.runs z hz i hi b clearG p.cleared)]
   cases he:f z b i <;> simp [AtM]
lemma lines {z}(hz:p.dual t z){i}(hi:i∈p.P)(b:Bool):p.curve t z b i=f z b i:=by
   unfold curve
   by_cases he : f z b i=none
   · rw [h.throve hz hi,he]; split<;> rfl
   rw [ite_eq_left ?_,h.throve hz hi]
   cases b
   · left; rfl
   right; intro u w hh
   by_cases hm : p.dual t u
   · rw [h.throve hm hi] at hh
     cases h0:f z true i with
     | none=> contradiction
     | some a=> exact h.uniq i hi u hm z hz w a hh h0
   unfold pour at hh; rw [ite_eq_right (fun e=>hm e.1)] at hh; contradiction
lemma canonicalS : p.Streams t (p.curve t):=by
   constructor
   · intro z hz i hi b a ha; rw [h.lines hz hi]; exact h.runs z hz i hi b a ha
   · intro z hz i hi b u he
     rw [h.lines hz hi] at he; obtain ⟨hk,hA⟩:=h.swaps z hz i hi b u he; exact ⟨hk,(h.lines hz hk _).trans hA⟩
   intro i hi z hz j hj a b ha hb; exact p.uniquely ha hb
end Streams

def fuel (q:ℕ)(a:Pane): Mill.Fuel :=
   ⟨p.l,q,p.P,glove a,p.echo,p.curve⟩

structure Ears0 (u:ℕ):Prop where
   hum :∀ q,unitK q=u→p.audible q→date q  ≤  p.high u→∀ i∈p.P,∃ v,p.swears q i v
   rate :∀ t,cell t=u→ (∃ z,p.dual t z)→ ∃ f,p.Streams t f
/-- Artificial terminal configurations get only replies already covered
by the W induction. -/
def Heard (u:ℕ): Prop:= ∀ v:ℕ,p.active v→p.W v<p.W u→p.won v 0→p.Ears0 v
lemma ascent (r:Rune){A q t:ℕ}{w:Pane} (h:p.Shape) (ha:1  ≤  A)(hb:A  ≤  p.slope)
      (hp:p.won (unitK q) (date q))(he:(Mill.mk A r p.s.vent).entitled (p.fuel q w) t):
    p.won (unitK t) (date t) ∧ p.W (unitK t) < p.W (unitK q):=by
   rcases he with ⟨v,hk,hl⟩
   have hu:p.l.jump A ⟨p.W (unitK q),date q⟩ 1 v t:=by
       unfold Lot.jump; rw [h.strut]; exact ⟨hk,hl⟩
   change p.W (unitK t)+1  ≤  p.W (unitK q) at hk
   exact ⟨h.migrate hp hu rfl ha hb,hk⟩
lemma fires (r:Rune){A q:ℕ} (h:p.Shape) (ha:1 ≤ A)(hb:A ≤ p.slope)
      (he:p.won (unitK q) (date q)) (hp:p.Heard (unitK q))(hh:1 ≤ p.W (unitK q))
      {a}(hw:p.r.proper a):
    (Mill.mk A r p.s.vent).Fires (p.fuel q a) := by
    refine ⟨ha,hh,(fun q=>h.strut q),fun i hi=>h.account i hi a hw,?_ ,?_,fun {_ _ _ _ _ _} e f =>p.uniquely e f⟩
    · intro t ht hu i hi
      obtain ⟨hk,hl⟩:=p.ascent r h ha hb he hu
      have hP:=p.till (unitK t) (date t)|>.1 hk
      obtain ⟨v,hv⟩:= (hp _ (h.auth t ht) hl hP.2).hum t rfl ht hP.1 i hi
      change p.talk t (glove a i) (p.echo t i,glove a i)
      rw [p.identity hv]; exact hv a hw
    intro t z hz ht i hi b
    obtain ⟨hk,hl⟩:=p.ascent r h ha hb he (ht b)
    change p.won (unitK (p.pulseQ t z b)) (date (p.pulseQ t z b)) at hk
    change p.W (unitK (p.pulseQ t z b)) < _ at hl
    rw [p.pulseB,p.day] at hk; rw [p.pulseB] at hl
    obtain ⟨f,hp⟩:= (hp _ (h.may t z hz) hl hk).rate t rfl ⟨z,hz⟩
    have he0:= hp.canonicalS
    exact ⟨he0.runs z hz i hi b a hw,he0.swaps z hz i hi b⟩
end
end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod
open Seats
namespace Dome
variable (p:Dome)

def chord (u:ℕ)(i x:ℕ) : Seats :=
      { head:={l:=p.l,w:=p.W u,d:=p.D u,src:=glove clearG i,info:=x}
        pass0:=fun n=>∃ a,p.r.proper a∧n=glove a i
        hm:= ⟨clearG,p.cleared,rfl⟩ }
abbrev orch (u i x:ℕ):Seats:=p.chord u i (hole u x)
structure Suite (u:ℕ):Prop where
    shape:p.Shape
    stage:p.active u
    paid:p.won u 0
    well:0 < p.D u∧p.D u ≤  p.W u

structure StageW (u i x H j:ℕ)(V:ℝ)(w:Tape): Prop where
   scored:Checked w (V/(2:ℝ)^j) H
   glad:∀ t ≤ H,p.swears (bell u x t) i (enc (dsign w t))
abbrev Voice (p:Dome)(u i x H j:ℕ)(V:ℝ):= ∃ w,p.StageW u i x H j V w

namespace Suite
variable {p:Dome}{u}(h:p.Suite u)
include h
lemma pit {i}(hi:i∈p.P)(q):hasOK (p.chord u i q):=by
    rintro n ⟨a,hp,rfl⟩
    exact ⟨h.well.1,h.well.2,h.shape.account i hi a hp⟩

end Suite

/- virtual underlying p.chord, map info to hole for the external shot. -/
namespace Bullet
def lookup (P:Cub ℕ ℕ)(x:Word)(a:Slip):ℕ :=
   let v:History:=dec a.1
   postcard (P.f x v.1) v.2
lemma lookupK(P):Kn (lookup P):=by
   have h:= (Kn.unpack (α:=History)).comp (Kn.first (β:=ℕ))
   exact Kn.wash.comp ((P.runs.comp h.left).tuple h.right)
def snap (f:Cub ℕ ℕ) : Cog := .toss ⟨_,lookupK f⟩ ⟨_,Kn.next⟩

abbrev roomS:=lb capD+4

end Bullet
end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome _root_.OAI.ExactDerandomization.Sub

/-- Shared interface of the instructions at a pointer. alpha is the
unit ultimately offering the visit (test tag offered by another unit).
Knot is a pure capped append on designated paths. -/
structure Cone where
   limit : Cub ℕ ℕ
   pad : Cub ℕ ℕ
   spur : Cub Mint.Node ℕ
   head : Cub Bean ℕ
   tail0 : Cub Bean ℕ
   bud : Cub Bean ℕ
   nest : Cub Bean ℕ
   splitQ : Cub Bean Bool
   tip : Cub Bean ℕ
   ispath0 : Cub ℕ Bool
   shift : Cub Bean History
structure Road where
   start:Cub ℕ ℕ
   ports:Cub ℕ ℕ
   steps:Cub ℕ ℕ
   chant:Cub Bean ℕ
   clockG:Cub Mint.Node ℕ

namespace Cone
variable (p:Cone)
def bow (v:Road):Sub.Bow:=⟨v.start,p.limit,v.ports,v.steps,v.chant,v.clockG,p.pad,p.spur,p.head,p.tail0,p.bud,p.nest,p.splitQ⟩

structure ConeX where
    D:Dome
    N:ℕ
    e:ℕ
namespace ConeX
variable (r:ConeX)
abbrev ear (a i:ℕ):ℕ:=p.spur.f r.D.x (a,i)
abbrev stem (a i h:ℕ) :Bean:= (a,i,h)
abbrev h0 (a i h:ℕ):=p.head.f r.D.x (stem a i h)
abbrev f0 (a i h:ℕ):=p.tail0.f r.D.x (stem a i h)
abbrev s1 (a i h:ℕ):=p.bud.f r.D.x (stem a i h)
abbrev i1 (a i h:ℕ):=p.nest.f r.D.x (stem a i h)
abbrev b1 (a i h:ℕ):=p.splitQ.f r.D.x (stem a i h)
abbrev ip (a i h:ℕ):=p.tip.f r.D.x (stem a i h)
abbrev n (a:ℕ):=r.D.D a
def GoodX (a:ℕ) := r.D.active a ∧ 1 ≤ r.n a ∧ r.n a ≤ r.D.W a ∧ a ≤ r.N
abbrev less (a q:ℕ):=r.D.W (unitK q)+r.n a ≤ r.D.W a
abbrev wideQ (a v:ℕ):=lb v ≤ r.e*r.n a

structure BaseX (a i:ℕ):Prop where
   posX :4 ≤  r.e
   lowp : r.GoodX a
   under0:r.wideQ a i
   value:p.pad.f r.D.x a=2^(r.n a)
   onQ : r.D.audible (r.ear p a i)
   clock0 : date (r.ear p a i)=0
   cheap:r.less a (r.ear p a i)
   tokenpoint:p.ispath0.f r.D.x a=true
def Allow(a t h:ℕ):=r.D.dual t h ∧ r.D.W (cell t)+r.n a ≤ r.D.W a
noncomputable section
structure Point (a i h x m m' y:ℕ):Prop where
   baseX :BaseX p r a i
   bornD:h≠0
   spoken:r.D.echo (r.ear p a i) x=h
   wid0:r.wideQ a h
   lid:r.wideQ a (r.ip p a i h)
   vHead:r.Allow a (r.h0 p a i h) (r.ip p a i h)
   vTail:r.Allow a (r.f0 p a i h) 0
   hx:x∈r.D.P
   hm:m∈r.D.P
   hm':m'∈r.D.P
   hy:y∈r.D.P
   face:r.D.curve (r.h0 p a i h) (r.ip p a i h) true x=some m
   left:r.D.curve (r.f0 p a i h) 0 true m'=some y
   station:min r.D.peak ((p.shift.f r.D.x (stem a i h)).1*m'+(p.shift.f r.D.x (stem a i h)).2)=y

inductive Pond : ℕ→ℕ→ℕ→ℕ→ℕ→Prop
    | leaf {a i h x m y} (h0:r.Point p a i h x m m y) (h1:r.b1 p a i h=false): Pond a i h x y
    | born {a i h h' x m m' y} (h0:r.Point p a i h x m m' y)(h1:r.b1 p a i h=true)
             (hp:r.D.W (r.s1 p a i h)+r.n a  ≤  r.D.W a)
             (he:r.n (r.s1 p a i h)  ≤  2*r.n a)
             (hh:Pond (r.s1 p a i h) (r.i1 p a i h) h' m m') : Pond a i h x y
def dry(a i x:ℕ):=r.BaseX p a i∧ x∈r.D.P∧ r.D.echo (r.ear p a i) x=0
inductive Flora (a i x:ℕ):Option (ℕ×ℕ)→Prop
   | abs (h:r.dry p a i x):Flora a i x none
   | wet {h y}(hz:r.Pond p a i h x y):Flora a i x (some (h,y))

def pen (v:Road)(A k q:ℕ)(f:Pane): Quill:= ⟨p.bow v, r.D.s.vent,r.D.fuel q f,k,A,r.n,r.D.W⟩
abbrev ambient (a i h z j:ℕ):Jet:=(j,i,h,z,p.pad.f r.D.x a)

end
end ConeX
end Cone
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX
/-! A visit can apply a pure lamp at its endpoint. The affine suffix
is threaded through its delegation. Saturating in the composition here
means all absolute requests use a fixed polynomial ceiling. -/
abbrev Arch:=ℕ×ℕ
abbrev NoteM:= Arch×ℕ
abbrev Face:=ℕ×NoteM
abbrev Pr:=History × Pane
def ray0 (M:ℕ)(a:Arch)(x:ℕ):ℕ:=min M (a.1*x+a.2)
def concatJ (M:ℕ)(a b:Arch):Arch:=(min M (a.1*b.1), ray0 M a b.2)
structure Harp where
   p:Cone
   S:Scheme
   cap: Cub ℕ ℕ
   lamp : Cub Pr (Bool × Pane)

namespace Harp
variable (v:Harp)
abbrev quoteQ(a i:ℕ)(q:NoteM):ℕ := bell a (enc ((i,q):Face)) 0
def keys (_:Word)(q:ℕ):Face:=dec (which q)
lemma keysK:Kn keys:=Kn.unpack.comp ((((Kn.unpack (α:=History)).comp tokenK.left)).right)
def rim0 (_:Word)(q:ℕ):Mint.Node:=(unitK q,(keys [] q).1)
lemma rimK:Kn rim0:= unitK0.tuple keysK.left
def fillQ(x:Word)(q:ℕ):ℕ:=v.p.spur.f x (rim0 x q)
lemma fillK:Kn v.fillQ:=v.p.spur.runs.comp rimK
def roads (x:Word)(q:Slip):Bean:=(unitK q.1,(keys x q.1).1,q.2)
lemma roadsK:Kn roads:=(unitK0.comp Kn.first).tuple ((keysK.comp Kn.first).left.tuple Kn.next)
def hopX(b:Bool)(x:Word)(q:Slip):ℕ:=v.S.before b x (v.p.head.f x (roads x q),v.p.tip.f x (roads x q))
lemma hopK(b):Kn (v.hopX b):=(v.S.beforeK b).comp ((v.p.head.runs.comp roadsK).tuple (v.p.tip.runs.comp roadsK))

variable {α}[Wire α]
lemma rayK {i:PT α ℕ}{p:PT α Arch}{j:PT α ℕ}(hi:Kn i)(hs:Kn p)(hj:Kn j):
   Kn (fun x a=>ray0 (i x a) (p x a) (j x a)):=hi.small ((hs.left.times hj).add hs.right)
lemma concatK {i:PT α ℕ}{p q:PT α Arch}(hi:Kn i)(hs:Kn p)(ht:Kn q):
   Kn (fun x a=>concatJ (i x a) (p x a) (q x a)):=(hi.small (hs.left.times ht.left)).tuple (rayK hi hs ht.right)
def port (x:Word):ℕ:=v.cap.f x 0
lemma portK : Kn (fun x (_:α)=> v.port x):= v.cap.runs.comp (Kn.fix 0)
def thru (x:Word)(a:Bean)(m:NoteM):NoteM:=(concatJ (v.port x) m.1 (v.p.shift.f x a),m.2)
def mapJ (x:Word)(q:Slip):NoteM:= v.thru x (roads x q) (keys x q.1).2
lemma mapK:Kn v.mapJ:=by
   have h:= (keysK.comp (Kn.first (β:=ℕ))).right
   exact (concatK v.portK h.left (v.p.shift.runs.comp roadsK)).tuple h.right
def pen0 (x:Word)(q:Slip):ℕ:=quoteQ (v.p.bud.f x (roads x q)) (v.p.nest.f x (roads x q)) (v.mapJ x q)
lemma penK:Kn v.pen0:=by
   have h:= Kn.wash.comp ((v.p.bud.runs.comp roadsK).tuple (Kn.wash.comp ((v.p.nest.runs.comp roadsK).tuple v.mapK)))
   exact Kn.wash.comp (h.tuple (Kn.fix _))

def lit(x:Word)(q:NoteM)(i:ℕ)(p:Pane):Bool×Pane:=v.lamp.f x ((q.2,ray0 (v.port x) q.1 i),p)
def handle (x:Word)(q:Plot):Site:=
    let a:=v.mapJ x (q.1,q.2.1)
    let (i,p):Foot:= dec q.2.2
    let b:=v.lit x a i p
    (enc b.1, glove b.2 i)
lemma handleK:Kn v.handle:=by
   have h:= v.mapK.comp ((Kn.first (β:=Site)).tuple Kn.next.left)
   have hp:= (Kn.unpack (α:=Foot)).comp (Kn.next (α:=ℕ) (β:=Site)).right
   have he:= v.lamp.runs.comp ((h.right.tuple (rayK v.portK h.left hp.left)).tuple hp.right)
   exact (Kn.wash.comp he.left).tuple (Kn.wash.comp (hp.left.tuple he.right))

def cueV : Vase :=
    ⟨⟨_,v.fillK⟩,fun b=>⟨_,v.hopK b⟩,⟨_,v.p.splitQ.runs.comp roadsK⟩,⟨_,v.penK⟩,⟨_,v.handleK⟩⟩

@[simp] lemma keyp (x a i p): keys x (quoteQ a i p)=(i,p):=by simp [keys,quoteQ]
@[simp] lemma path0 (x a i p z) : roads x (quoteQ a i p,z)=stem a i z:=by simp [roads,quoteQ]
end Harp
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX

namespace Harp
noncomputable section
variable (p:Harp)
structure Wick where
    r:ConeX
    admit0:ℕ
namespace Wick
variable (z:Wick)
abbrev d:=z.r.D
def Ok(q:NoteM):=q.2  ≤  z.admit0 ∧q.1.1  ≤  z.d.peak∧ q.1.2  ≤  z.d.peak
def state (q:NoteM)(i:ℕ) (h:Option (ℕ×ℕ))(a:Pane):Site:=
    match h with
    | none=>(0,glove a i)
    | some v=>
       let b:=p.lit z.d.x q v.2 a
       (enc b.1,glove b.2 i)
def Veil (a:ℕ) :=∀ i q,z.Ok q→∀ x n,z.r.Flora p.p a i x n→∀ f,z.d.r.proper f→
         z.d.talk (quoteQ a i q) (glove f x) (z.state p q x n f)
abbrev den0 (a i:ℕ)(q:NoteM):Vase.Den :=
    ⟨z.d.l,z.d.W a,z.d.D a,quoteQ a i q,z.r.e⟩
structure Life : Prop where
    stage0 : z.d.Shape
    peak : p.port z.d.x=z.d.peak
    sig : p.S=z.d.s
    sober : ∀ q,z.Ok q→∀ i∈z.d.P,∀ a,z.d.r.proper a→ z.d.r.proper (p.lit z.d.x q i a).2

end Wick
end
end Harp
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub
noncomputable section

structure Ember where
    r:ConeX
    p:Cone
    R:Road
    a:ℕ
    slots:ℕ
    k:ℕ
    A:ℕ
    u:ℕ
    slotv:ℕ
    φ: ℕ → ℕ → Option (ℕ×ℕ)
namespace Ember
variable (e:Ember)
abbrev D:=e.r.D
abbrev Q(t:ℕ):=bell e.u e.slotv t
abbrev q(t)(b:Pane):=e.r.pen e.p e.R e.A e.k (e.Q t) b
abbrev fav :ℕ → ℕ → Option ℕ:= fun x i=> (e.φ x i).map Prod.snd

/-- Input ring geometry. -/
structure Trust : Prop where
     supply:e.D.Suite e.u
     prepay:e.D.Heard e.u
     face:e.D.D e.u=1
     core:e.D.D e.a=1
     entry:e.D.W e.a  ≤  e.D.W e.u
     skeleton:100  ≤  e.k
     inner:100*e.r.e  ≤  e.k
     budget:1000*e.k^2  ≤  e.A
     ear:e.A ≤ e.D.slope
     boundp:∀ i<e.slots,lb i ≤  e.k
     plan:∀ i∈e.D.P,∀ j<e.slots,e.r.Flora e.p e.a j i (e.φ i j)
structure Bridge (t:ℕ):Prop where
     allowed: t ≤ e.D.high e.u
     anointed:e.R.start.f e.D.x (e.Q t)=e.a
     roomQ:e.r.N  ≤  e.p.limit.f e.D.x (e.Q t)
     slotm:e.R.ports.f e.D.x (e.Q t)=e.slots
     warms:e.R.steps.f e.D.x (e.Q t) ≤ t+e.k
     enc0: 2^(charge e.A (e.D.W e.u) t)  ≤  e.D.s.hoard.f e.D.x (e.Q t)
namespace Bridge
variable {e:Ember}{t:ℕ}(h:e.Bridge t)(p:e.Trust)
include h p

lemma lit (b:Pane)(hb:e.D.r.proper b): (e.q t b).Tidy:=by
    let z:=e.q t b
    have heB:z.B= ⟨e.D.W e.u,t⟩:=e.D.s.born e.u e.slotv t e.D.x
    have hev:z.child=e.a:=h.anointed
    have hA:1 ≤  e.A:=by have h0:=p.budget; have h1:=p.skeleton; nlinarith
    have hz:e.D.won (unitK (e.Q t)) (date (e.Q t)):=by
                rw [bellU,bellT]; exact (e.D.till ..).2 ⟨h.allowed,p.supply.paid⟩
    refine ⟨e.D.fires _ p.supply.shape hA p.ear hz ?_ ?_ hb,p.skeleton,p.budget,?_,rfl,?_,?_,?_⟩
    · rw [bellU]; exact p.prepay
    · rw [bellU]; exact le_trans p.supply.well.1 p.supply.well.2
    · change 2^(charge z.A z.B.w z.B.t)  ≤  _
      rw [heB]; exact h.enc0
    · change z.H  ≤  z.B.t+_
      rw [heB]; exact h.warms
    · change e.D.D z.child=1; rw [hev,p.core]
    change e.D.W z.child ≤ z.B.w; rw [heB,hev]; exact p.entry

end Bridge
end Ember

end
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub Plaza
noncomputable section

namespace Ember
variable (e:Ember)
structure Quilt:Prop where
    h:e.Trust
    p:e.Bridge 0
    level0:e.R.steps.f e.D.x (e.Q 0)=0
    scent0:e.R.clockG.f e.D.x (e.Q 0,1)=0
def pie (l:ℕ→List Gem)(b:Pane):Deck:=⟨e.q 0 b,e.fav,l⟩

abbrev stepC (A:ℕ):= A*(2*A+40)
variable (l:ℕ→List Gem)
structure Mouth (h:e.Quilt):Prop where
   fitL:∀ b:Pane,∀ hb:e.D.r.proper b,(e.pie l b).Licence (h.p.lit h.h b hb)
abbrev cutWay (p:Cone)(r:Road)(v:Scheme)(A:ℕ)(k i j:ℕ)(b:Bool):Cog:=
   let u:= p.bow r
   let m:Mill := ⟨A,u.Rune0,v.vent⟩
   if b then Plaza.forwardp u m k i j else Plaza.reversep u m k i j
def pathOp (b:Bool) (k i j:ℕ)(a c:ℕ):Prop:=
   if b then (e.pie l clearG).takes k i j a c else (e.pie l clearG).takes k i j c a
open scoped Classical
def valueOf (k i:ℕ): Dome.Tide:= fun j b a=>
    if h:∃ c,e.pathOp l b k i j a c then some (Classical.choose h) else none
end Ember
end
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod Dome Cone Cone.ConeX _root_.OAI.ExactDerandomization.Sub Plaza
open Analysis
noncomputable section
namespace Ember

structure Forest (e:Ember) where
    topk : PowerTop
    H:ℕ
    k:ℕ
    F:ℕ → ℕ → ℝ
    w:ℕ → ℕ → Tape
variable {e:Ember}
namespace Forest
variable (v:Forest e)
abbrev q(_v:Forest e)(t i j:ℕ):ℕ:=e.R.chant.f e.D.x (e.Q t,i,j)
structure Archive:Prop where
   h:e.Trust
   p:∀ t ≤ v.H,e.Bridge t
   safe:∀ i< e.slots,∀ a∈e.D.P,0 ≤  v.F a i∧ Checked (v.w a i) (v.F a i) v.H
   lit :∀ t ≤ v.H,v.topk.f e.D.x (e.Q t)=2^t
   crest:∀ t ≤ v.H,e.R.steps.f e.D.x (e.Q t)= t+1
   seals :e.R.clockG.f=padValue v.topk
   space : lb capD  ≤  e.k
   lamp :∀ t ≤ v.H,∀ i<e.slots,∀ j ≤ t,
           let q:=v.q t i j
           e.D.audible q∧ date q ≤ t-j∧ e.D.W (unitK q)<e.D.W e.u ∧
                ∀ x∈ e.D.P,e.D.echo q x= enc (dsign (v.w x i) (t-j))

abbrev S (e:Ember)(c:ℕ):Finset ℕ := ((e.D.P ×ˢ range e.slots).filter
               (fun a=> e.fav a.1 a.2=some c)).image enc
def teaN (t i:ℕ):ℕ:= let a:History:=dec i; tagsA (2^t) (v.w a.1 a.2) t
abbrev V0(i:ℕ):ℝ:= let a:History:=dec i; v.F a.1 a.2
abbrev scoreRank (x:ℕ):ℝ:= rank (S e x) v.V0 v.k
abbrev scoreTape (x:ℕ):Tape:=fun t=> rankN (S e x) (v.teaN t) v.k

abbrev Bcost:= e.A*(2*e.A+40)+6*(v.k+50)
abbrev trackG (p:Cone)(r:Road)(s:Scheme)(A:ℕ)(P:PowerTop)(k:ℕ):Cog:=
    (WheelTop.mk ⟨A,(p.bow r).Rune0,s.vent⟩ P k).track
abbrev engine :=liftarm (trackG e.p e.R e.D.s e.A v.topk v.k)

end Forest
end Ember
end
end ExactDerandomization.Chime

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationGraph
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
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

/-! Configuration reduction: numerical encoding.
Positions on work tapes represented relatively, by two binary stacks. Absolute
head positions are not observed by the machine; space bounds on the original
run give polynomial bounds on these relative encodings.
-/
namespace ExactDerandomization.Base

abbrev front (n : ℕ) : Bool := decide (n%2=1)
def push (b : Bool) (n : ℕ) : ℕ := (if b then 1 else 0)+2*n

@[simp] lemma push_front (n : ℕ) : push (front n) (n/2) = n := by
  simp only [push,front,decide_eq_true_eq]; split <;> omega
@[simp] lemma front_push (n : ℕ) (b : Bool) : front (push b n)=b := by
  unfold push; cases b <;> simp [front,Nat.mul_comm 2]
@[simp] lemma div_push (n : ℕ) (b : Bool) : push b n/2=n := by
  unfold push; split <;> omega

def bit : ℕ → ℕ → Bool
  | a,0 => front a
  | a,k+1 => bit (a/2) k

abbrev Zip := ℕ × ℕ

def Zip.act (a : Zip) (b : Bool) : Direction → Zip
  | .stay => (a.1,push b (a.2/2))
  | .right => (push b a.1,a.2/2)
  | .left => (a.1/2,push (front a.1) (push b (a.2/2)))

/-- Right stack includes current cell. -/
def Zipped (w : ℤ → Bool) (z : ℤ) (A : Zip) :=
  (∀ j : ℕ, bit A.1 j = w (z-1-j)) ∧
  (∀ j : ℕ, bit A.2 j = w (z+j))

end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

/-- Record of numeric registers (time separate from rest). -/
@[ext] structure R (w h : ℕ) where
  tm : ℕ
  st : ℕ
  inp : Fin h → ℕ
  tapes : Fin w → Zip

namespace R
variable {q w h : ℕ} (M : Machine q w h)

def state (A : R w h) (q : ℕ) : Fin (q+1) := ⟨A.st%(q+1), Nat.mod_lt _ (by omega)⟩
def out (A : R w h) : Option Bool := M.output (A.state q)

def minput (x : Word) (i : ℕ) : Direction → ℕ
  | .stay => i
  | .left => i-1
  | .right => if i<x.length+1 then i+1 else i

def action (A : R w h) (x : Word) (b : Bool) : Action q w h :=
  match A.out M with
  | none => M.transition (A.state q) (fun i=> Counter.scan x (A.inp i))
              (fun i=> front (A.tapes i).2) b
  | some _ => ⟨A.state q,fun i=> front (A.tapes i).2,fun _=>.stay,fun _=>.stay⟩

def step (A : R w h) (x : Word) (b : Bool) : R w h :=
  let u := A.action M x b
  { tm := A.tm+1
    st := u.nextState
    inp := fun j=> minput x (A.inp j) (u.inputMove j)
    tapes := fun k=> (A.tapes k).act (u.write k) (u.workMove k) }

def start : R w h := ⟨0,M.initialState.val,fun _=>0, fun _=>(0,0)⟩

def runs (x : Word) (coins : CoinTape) : ℕ → R w h
  | 0 => start M
  | t+1 => step M (runs x coins t) x (coins t)

variable {M}
structure OK {n : ℕ} (t : ℕ) (A : R w h) (c : Configuration q w h n) : Prop where
  tm : A.tm=t
  st : A.st=c.state.val
  inp (i : Fin h) : A.inp i = (c.inputPos i).val
  tapes (k : Fin w) : Zipped (c.work k) (c.workPos k) (A.tapes k)

variable (M)

/-- Work within radix, one chosen polynomial in n. cs: space coefficient,
k,e time coefficient/exponent. -/
def radix (q cs k e n : ℕ) : ℕ := q+2 + polynomialClock k e n +
           (n+2) + 2*(2*(n+2))^(2*cs)

def Small (A : R w h) (m : ℕ) :=
  A.tm < m ∧ A.st < m ∧ (∀ i, A.inp i < m) ∧ (∀ i, (A.tapes i).1 < m ∧ (A.tapes i).2 < m)

/-- Step source determinable from destination and bounded side information. -/
abbrev Hint (q w h : ℕ) := Bool × Fin (q+1) × (Fin h → Fin 3) × (Fin w → Bool)

def hint (A : R w h) (q : ℕ) (b : Bool) : Hint q w h :=
  (b,A.state q,fun i=> ⟨A.inp i%3,by omega⟩, fun k=> front (A.tapes k).2)

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

abbrev Vec (w : ℕ) := Fin w → ℕ

def wrap (m : ℕ) (a z : ℕ) := a+m*z
def enc (m : ℕ) (z : ℕ) : {d : ℕ} → Vec d → ℕ
 | 0,_ => z
 | d+1,f => wrap m (f 0) (enc m z (fun i : Fin d => f i.succ))

def dec (m : ℕ) : (d z : ℕ) → Vec d
 | 0, _ => Fin.elim0
 | d+1,z => Fin.cons (z%m) (dec m d (z/m))

def upper (m : ℕ) : (d z : ℕ) → ℕ
 | 0,z => z
 | d+1,z => upper m d (z/m)

namespace R
variable {w h : ℕ}

def id (A : R w h) (m : ℕ) :=
  enc m (enc m (enc m (wrap m A.st A.tm) A.inp) fun i=> (A.tapes i).1) fun i => (A.tapes i).2

def recov (w h : ℕ) (m n : ℕ) : R w h :=
  let n1 := upper m w n
  let n2 := upper m w n1
  let n3 := upper m h n2
  {tm:= n3/m
   st:= n3%m
   inp:= dec m h n2
   tapes:= fun i=> (dec m w n1 i,dec m w n i)}

def total (w h m : ℕ) := m^w * (m^w * (m^h*(m*m)))

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

/-- Source machines with supplied polynomial clock parameters (need not
be positive for building the graph) and controller space coefficient.
Semantics will justify these externally. -/
structure Source (q w h : ℕ) where
  mach : Machine q w h
  cs : ℕ
  c : ℕ
  k : ℕ

namespace Source
variable {q w h : ℕ} (P : Source q w h)

def clock (x : Word) := polynomialClock P.c P.k x.length
def mrad (x : Word) := R.radix q P.cs P.c P.k x.length
def size (x : Word) := R.total w h (P.mrad x)
def dom (x : Word) := Finset.range (P.size x)

def row (x : Word) (n : ℕ) := R.recov w h (P.mrad x) n
def ident (x : Word) (A : R w h) := R.id A (P.mrad x)
def first (x : Word) := P.ident x (R.start P.mach)

instance decSmall (A : R w h) (m) : Decidable (A.Small m) := by unfold R.Small; infer_instance

def legal (x : Word) (A : R w h) : Prop := A.Small (P.mrad x) ∧ A.st < q+1
instance decLegal (x : Word) (A : R w h) : Decidable (P.legal x A) :=
  inferInstanceAs (Decidable (_ ∧ _))

def fin (x : Word) (n : ℕ) : Bool :=
  decide (P.legal x (P.row x n) ∧ (P.row x n).tm = P.clock x ∧
                  (P.row x n).out P.mach = some true)

def next (x : Word) (n : ℕ) (b : Bool) : Option ℕ :=
  let a := P.row x n
  let v := a.step P.mach x b
  if P.legal x a ∧ a.tm < P.clock x ∧ P.legal x v then some (P.ident x v)
  else none

def reward (x : Word) (n : ℕ) : ℚ := if P.fin x n then 1 else 0

def edge (x : Word) (n j : ℕ) : ℕ :=
  (if P.next x n false=some j then 1 else 0)+(if P.next x n true=some j then 1 else 0)

def S (x : Word) (n j : ℕ) : ℚ := P.edge x n j / (2:ℚ)

def payoff (f : ℕ → ℚ) (p : Option ℕ) : ℚ := p.elim 0 f
def avg (x : Word) (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  (payoff f (P.next x n false) + payoff f (P.next x n true)) / 2

open Finset

/-- potential via bounded recursion. -/
def potential (x : Word) : ℕ → ℕ → ℚ
 | 0 => P.reward x
 | k+1 => fun n=> P.reward x n + P.avg x n (potential x k)

def pr (x : Word) := P.potential x (P.clock x)

abbrev Space (P : Source q w h) :=
  ∀ x coins t, P.mach.spaceThrough x coins t≤P.cs * Nat.clog 2 (x.length+2)
def walker (x : Word) (coins : CoinTape) (t : ℕ) := P.ident x (R.runs P.mach x coins t)

abbrev Tapes (n : ℕ) := Fin n → Bool

def Toggle {n : ℕ} (i : Fin n) : Equiv.Perm (Tapes n) :=
  let f := fun (b : Tapes n) j => if i=j then !b j else b j
  have H : Function.LeftInverse f f := fun b=>by funext j; dsimp [f]; split <;> simp_all
  ⟨f,f,H,H⟩

end Source
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

open Counter

lemma enc_E {w} (m z : NE) (f : Fin w → NE) (hm : E m) (hz : E z)
    (h : ∀ i, E (f i)) : E (fun x a=> enc (m x a) (z x a) (fun i=>f i x a)) := by
  induction w with
  | zero => exact hz
  | succ w ih =>
    exact (h 0).add (hm.mul (ih (fun i=>f i.succ) (fun i=> h i.succ)))

lemma dec_E {m n : NE} (hm : E m) (hn : E n) (d : ℕ) :
    E (fun x a=>upper (m x a) d (n x a)) ∧
      ∀ i, E (fun x a=>dec (m x a) d (n x a) i) := by
  induction d generalizing n with
  | zero => exact ⟨hn,fun i=>Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨h,h'⟩ := ih (hn.div hm)
    refine ⟨h,fun i=> Fin.cases ?_ ?_ i⟩
    · simpa only [dec,Fin.cons_zero] using (hn.mod hm)
    · intro i; simpa only [dec,Fin.cons_succ] using h' i

lemma PickAND {p q : Word → Store → Prop} [∀ x, DecidablePred (p x)] [∀ x, DecidablePred (q x)]
    (h : Pick (fun x a=>decide (p x a))) (k : Pick (fun x a => decide (q x a))) :
    Pick (fun x a => decide (p x a ∧ q x a)) := by
  simpa using h.and k

lemma front_E {n : NE} (h : E n) : Pick (fun x a=>front (n x a)) :=
  Pick.test_eq (h.mod (E.const 2)) (E.const 1)

lemma push_E {n : NE} {f : Word → Store → Bool} (h : E n) (e : Pick f) :
    E (fun x a=>push (f x a) (n x a)) :=
  (e.ite (E.const 1) (E.const 0)).add ((E.const 2).mul h)

variable {w h q : ℕ}

structure RE (f : Word → Store → R w h) : Prop where
  tim : E fun x a=> (f x a).tm
  st : E fun x a=> (f x a).st
  inp (i : Fin h) : E fun x a=> (f x a).inp i
  ll (i : Fin w) : E fun x a=> ((f x a).tapes i).1
  rr (i : Fin w) : E fun x a=> ((f x a).tapes i).2

namespace RE

variable {f : Word → Store → R w h}

lemma code {m : NE} (hf : RE f) (hm : E m) : E (fun x a=>(f x a).id (m x a)) :=
  enc_E _ _ _ hm (enc_E _ _ _ hm (enc_E _ _ _ hm (hf.st.add (hm.mul hf.tim)) hf.inp)
    hf.ll) hf.rr

lemma recover {m n : NE} (hm : E m) (hn : E n) :
    RE (fun x a=>R.recov w h (m x a) (n x a)) := by
  obtain ⟨he0,h0⟩ := dec_E hm hn w
  obtain ⟨he1,h1⟩ := dec_E hm he0 w
  obtain ⟨he2,h2⟩ := dec_E hm he1 h
  exact ⟨he2.div hm,he2.mod hm,h2,h1,h0⟩

lemma small {m : NE} (hf : RE f) (hm : E m) :
    Pick (fun x a=> decide ((f x a).Small (m x a))) :=
  PickAND (Pick.test_lt hf.tim hm) (PickAND (Pick.test_lt hf.st hm)
    (PickAND (Pick.all _ (fun i=> Pick.test_lt (hf.inp i) hm))
       (Pick.all _ (fun i=> PickAND (Pick.test_lt (hf.ll i) hm)
             (Pick.test_lt (hf.rr i) hm)))))

lemma stPick (hf : RE f) (q) : Pick (fun x a => (f x a).state q) :=
  Pick.pos (hf.st.mod (E.const _))

lemma choose (hf : RE f) (M : Machine q w h) (b : Bool) :
    Pick (fun x a => (f x a).action M x b) := by
  let v x a := fun i => Counter.scan x ((f x a).inp i)
  let z x a := fun i=> front ((f x a).tapes i).2
  have hv : Pick v := Pick.tuple (fun i=> Pick.read (hf.inp i))
  have hz : Pick z := Pick.tuple (fun i=> front_E (hf.rr i))
  let doIt := fun (s : Fin (q+1)) (u : Fin h → InputSymbol) (n : Fin w → Bool) =>
     match M.output s with
     | none=> M.transition s u n b
     | some _=> ⟨s,n,fun _=> .stay,fun _=>.stay⟩
  exact (hf.stPick q).bind (g:=fun s x a=>doIt s (v x a) (z x a))
      (fun s=> hv.bind (g:=fun u x a => doIt s u (z x a)) (fun u => hz.map (doIt s u)))

lemma step (hf : RE f) (M : Machine q w h) (b : Bool) :
    RE (fun x a => (f x a).step M x b) := by
  have he := hf.choose M b
  constructor
  · exact hf.tim.succ
  · exact he (fun z _ _=>z.nextState.val) (fun _=> E.const _)
  · intro i
    refine (he.map (fun z=>z.inputMove i))
       (fun d x a=> R.minput x ((f x a).inp i) d) (fun d=>?_ )
    cases d
    · exact (hf.inp i).pred
    · exact hf.inp i
    · exact E.ite_lt (hf.inp i) E.length.succ (hf.inp i).succ (hf.inp i)
  · intro i
    apply he (fun z x a => (((f x a).tapes i).act (z.write i) (z.workMove i)).1)
    intro z
    cases H : z.workMove i with
    | stay => exact hf.ll i
    | right => exact push_E (hf.ll i) (Pick.const _)
    | left => exact (hf.ll i).div (E.const 2)
  · intro i
    apply he (fun z x a => (((f x a).tapes i).act (z.write i) (z.workMove i)).2)
    intro z
    cases H : z.workMove i with
    | stay => exact push_E ((hf.rr i).div (E.const 2)) (Pick.const _)
    | right => exact (hf.rr i).div (E.const 2)
    | left => exact push_E (push_E ((hf.rr i).div (E.const 2)) (Pick.const _)) (front_E (hf.ll i))
end RE

namespace Source

variable (P : Source q w h)

lemma eClock : E (fun x _=>P.clock x) :=
  (E.const _).mul ((E.length.add (E.const 2)).pow_const _)

lemma eRad : E (fun x _=>P.mrad x) :=
  (((E.const (q+2)).add P.eClock).add (E.length.add (E.const 2))).add
    ((E.const 2).mul (((E.const 2).mul (E.length.add (E.const 2))).pow_const _))

lemma eSize : E (fun x _=>P.size x) := (P.eRad.pow_const _).mul
   ((P.eRad.pow_const _).mul ((P.eRad.pow_const _).mul (P.eRad.mul P.eRad)))

lemma eLegal {v : Word → Store → R w h} (hv : RE v) :
    Pick (fun x a=> decide (P.legal x (v x a))) :=
  PickAND (hv.small P.eRad) (Pick.test_lt hv.st (E.const (q+1)))

lemma eReward {f : NE} (hf : E f) :
    Pick (fun x a=> P.fin x (f x a)) := by
  have hk : RE (fun x a=> P.row x (f x a)) := RE.recover P.eRad hf
  exact PickAND (P.eLegal hk) (PickAND (Pick.test_eq hk.tim P.eClock)
    ((hk.stPick q).map (fun s=>decide (P.mach.output s=some true))))

lemma eWeight {f g : NE} (hf : E f) (hg : E g) :
    E (fun x a=> P.edge x (f x a) (g x a)) := by
  let v x a := P.row x (f x a)
  have hk : RE v := RE.recover P.eRad hf
  have he (b : Bool) : E (fun x a=> if P.next x (f x a) b=some (g x a) then 1 else 0) := by
    let z x a := R.step P.mach (v x a) x b
    have hz : RE z := hk.step P.mach b
    have hc := hz.code P.eRad
    have ht := PickAND (P.eLegal hk) (PickAND (Pick.test_lt hk.tim P.eClock) (P.eLegal hz))
    convert ht.ite (hc.ite_eq hg (E.const 1) (E.const 0)) (E.const 0) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a
    simp [next,v,z,ident] ; grind
  exact (he false).add (he true)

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

def box (i : ℕ) : ℝ := 2^i
def dry (i : ℕ) : ℝ := (box i)⁻¹

/-- d-index of slack group number i, descending. -/
def gapD (L i : ℕ) := 2^(L-1-i)

/-- Abstract compression exponent packet with abundant room for both
masked mean and false positives charges. -/
def fexpo (b : ℕ) := b+100
def cexpo (b K : ℕ) := fexpo b+b+10+K

def floorR (b L i : ℕ) := dry (fexpo b*gapD L i)
def capacity (b K L i : ℕ) := 2^(cexpo b K*gapD L i*4)
def liftB (b L i : ℕ) := box (b*gapD L i)
def decay (L i : ℕ) := dry (8*gapD L i)
def firm (b _ L i : ℕ) := dry ((b+10)*gapD L i)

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

abbrev X (n w : ℕ) := Env n w
abbrev src (S : Domain) (u : ℕ) (s : X n w) := retain u S s.1
abbrev dst (S : Domain) (a : ℕ) (s : X n w) := retain a S s.2.1

abbrev Vertex (n w : ℕ) := X n w → Vec
abbrev TableF (n w : ℕ) := X n w → Mat

def scaleM (N u : ℕ) := (N*rate u)⁻¹
lemma scaleM_nn (N u) : 0 ≤ scaleM N u := by unfold scaleM; have := rate_pos u; positivity

structure Axis where
   S : Domain
   N : ℕ
   u : ℕ
   a : ℕ

namespace Axis
variable (d : Axis)

def VM : Meter (X n w × ℕ) :=
   Meter.Scale (Meter.Along Meter.Avg (fun s=>Meter.Sum (src d.S d.u s)))
       (scaleM d.N d.u) (scaleM_nn ..)
def TM : Meter ((X n w × ℕ) × ℕ) :=
   d.VM.Along (fun (s,_)=>Meter.Sum (dst d.S d.a s))

def vi (f : Vertex n w) := d.VM.I fun (s,x)=> f s x
def ti (f : TableF n w) := d.TM.I fun ((s,x),y)=> f s x y
def von (f : Vertex n w) := d.VM.L fun (s,x)=> f s x
def ton (f : TableF n w) := d.TM.L fun ((s,x),y)=>f s x y
def terr (f g : TableF n w) :=
   d.ton (fun s i j=>fourth (f s i j)-fourth (g s i j))

end Axis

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

/-- Evaluate head of a row (L4 sum over columns), a convenient
alternative to suprema that still bounds them. -/
def head (f : TableF n w) : Vertex n w :=
   fun s i=> (Meter.Sum (dst d.S d.a s)).L (f s i)

/-- mask a deterministic array to possibly narrower terminal slices. -/
abbrev narrowed (a : ℕ) : Axis := {d with a:=a}
def wmask (a : ℕ) (f : TableF n w) : TableF n w :=
   fun s i j=> if j∈ dst d.S a s then f s i j else 0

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
abbrev Pool (n : ℕ) := Env n 0
abbrev Pics (n) := TableF n 0
abbrev Paint (n) := Vertex n 0

namespace Axis
variable (d : Axis)

def fm (f : Pics n) : Mat :=
   fun i j=> Env.cond d.u d.a (↑i:ZMod n) (↑j:ZMod n) (fun s=>f s i j)
def vm (f : Paint n) : Vec :=
   fun i=> Env.cond d.u 0 (↑i:ZMod n) 0 (fun s=>f s i)

def fw (l : ℕ) (f : Pics n) : Pics n :=
   fun s i j=> Env.sampling d.u d.a (↑i:ZMod n) (↑j:ZMod n) (d:=0) (w:=0) le_rfl l
                          (fun s'=>f s' i j) s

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

abbrev nar (a k : ℕ) := max a k
def salary (a k : ℕ) := if k≤a then box (a-k) else dry (k-a)^3
def loaded (n a k : ℕ) := rate k/rate a*(pct n a/pct n (nar a k))
def distn (a b : ℕ) := (a-b)+(b-a)

/-- uniformly bounded, in roots -/
def RCap (K : ℝ) (f : Pics n) := ∀ s i j,0≤ f s i j ∧ fourth (f s i j) ≤ K

namespace Axis
variable (d : Axis)
def carry (k : ℕ) (f : Pics n) : Pics n :=
    fun s i j=> loaded n d.a k*f s i j

def pinned (a : ℕ) (f : Pics n) := d.wmask a f=f

abbrev paycheck (K : ℝ) := 64*K^4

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

def ebb := 1-loss Env.Choice (10*gap0)
/-- lam = walk length per unit statistical slack. -/
def Wind (e lam : ℕ) : Prop := ebb^lam*16≤dry e^4

namespace Axis
variable (d:Axis)

def fluke (l : ℕ) (f : Pics n) : Pics n :=
    fun s i j=> d.fw l f s i j - d.fm f i j

end Axis

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

structure StepKey where
    a : ℕ
    u : ℕ
    r : ℕ

def allowance (A M : ℕ) (t : StepKey) : ℝ :=
    dry (M / 8) * box (2*t.a+2*t.u+A*t.r)
def active (A M : ℕ) (t : StepKey) := 2*t.a+2*t.u+A*t.r < M / 8

namespace StepKey
variable (t : StepKey)

def allowanceStep (A m k : ℕ) := allowance A m ⟨k,t.u,t.r-1⟩
def token (A M : ℕ) := allowance A M t * dry A
end StepKey

abbrev lull (a k : ℕ) := dry (distn a k/2)

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

/-- Recipe-independent additive schedule. -/
structure Stair where
    M : ℕ
    A : ℕ
    key : StepKey
    lam : ℕ

namespace Stair

variable (s : Stair)
def L := s.M.log2 + 1
def gap (i) := gapD s.L i
def cut (k) := distn s.key.a k+1
/-- budget reached by group i. Difference indices m denote the paired
evaluation at m+1 and m. -/
def reach (k i : ℕ) := s.M-max (s.gap i) (s.cut k)
def yoke (k : ℕ) : ℕ→ℕ
 | 0=>0
 | i+1=>s.reach k i

def layers (k i : ℕ) := Ico (s.yoke k i) (s.reach k i)
def slack (m : ℕ) := s.M-(m+1)
def theta (L k : ℕ) := s.key.allowanceStep s.A L k
def wide := s.key.token s.A s.M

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
def toll (b:Bool) (w d:ℝ) := if b then rel w d else |w|

structure Line (n : ℕ) where
   seq : ℕ→ Pics n
   account : Mat

namespace Line

variable (f : Line n)
def shake (m : ℕ) : Pics n:=fun s i j=> f.seq (m+1) s i j-f.seq m s i j
def pick (s : Stair) (d:Axis) (m) := d.fw (s.lam*s.slack m) (f.shake m)
def wear (s : Stair) (d : Axis) (m) := d.fluke (s.lam*s.slack m) (f.shake m)
def waveR (s : Stair) (d:Axis) (k i : ℕ) : Pics n :=
    fun u x y=> ∑ m∈ s.layers k i, f.pick s d m u x y
def weatherR (s : Stair) (d:Axis) (k i : ℕ) : Pics n :=
    fun u x y=> ∑ m∈range (s.yoke k i),f.wear s d m u x y

/-- Guarantees for one additive ray. -/
structure Due (s : Stair) (k : ℕ) (d : Axis) (D : Mat)
     (b : Bool) (c : ℝ) (f : Line n) : Prop where
    pos : 0 ≤ c
    eve : f.seq 0=fun _ _ _=>0
    accuracy : ∀ m≤ s.M-s.cut k, d.ton (n:=n) (w:=0)
        (fun _ i j=> toll b (d.fm (f.seq m) i j - f.account i j) (D i j))
              ≤ c * salary s.key.a k*s.theta m k
    progress : ∀ m, m+1 ≤ s.M-s.cut k → d.ton (f.shake m)
                ≤ c * box (4*distn s.key.a k)*(s.theta m k+s.theta (m+1) k)

end Line
end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

abbrev Ray := ℕ × ℕ

structure Flame (n : ℕ) where
   rays : Finset Ray
   lines : Ray→Line n
   lamp : Mat
   base : Mat

namespace Flame
variable {n : ℕ} [Fact n.Prime]
variable (f : Flame n)

def first (i : ℕ) := if i=0 then (fun _ _=>(0:ℝ)) else f.base
def portion (s : Stair) (d : Axis) (i : ℕ) : Pics n :=
   fun u x y=> ∑ t∈f.rays,(f.lines t).waveR s d t.1 i u x y+
                          (if i=0 then f.base x y else 0)
def bundle (s : Stair) (d : Axis) (i : ℕ) : Pics n :=
   fun u x y=> if x∈src d.S d.u u ∧ y∈dst d.S d.a u then f.portion s d i u x y else 0

def prefixR (s : Stair) (d : Axis) (i:ℕ) : Pics n :=
   fun u x y=> ∑ t∈f.rays,∑ m∈range (s.yoke t.1 i),(f.lines t).pick s d m u x y
                  + f.first i x y
def central (s : Stair) (d:Axis) (i:ℕ) : Mat :=
   fun x y=> ∑ t∈f.rays,d.fm ((f.lines t).seq (s.yoke t.1 i)) x y + f.first i x y
def smoke (s : Stair) (d:Axis) (i:ℕ) : Pics n :=
   fun u x y=> ∑ t∈f.rays,(f.lines t).weatherR s d t.1 i u x y

def tail (x y : ℕ) :=
    f.lamp x y-f.base x y-∑ t∈f.rays,(f.lines t).account x y

structure Owes (s : Stair) (d : Axis) (b : Bool) (c : ℝ) (f : Flame n) : Prop where
    on : 0< s.key.r
    breeze : Wind 18 s.lam
    coef : 1 ≤ c
    due : ∀ t∈ f.rays,Line.Due s t.1 d f.lamp b c (f.lines t)
    gone : d.ton (n:=n) (w:=0) (fun _=> f.tail) ≤ c*s.wide
    heat : ∑ t∈f.rays,lull s.key.a t.1 ≤ c
    positive : ∀ x∈d.S,∀ y∈d.S,0≤ f.lamp x y

abbrev contract (s:Stair) (c:ℝ) := (4*c^2)*s.wide

def picture (s : Stair) (d : Axis) (b : Bool) (i : ℕ) : Mat :=
   fun x y=>toll b (f.central s d (i+1) x y-f.lamp x y) (f.lamp x y)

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
/-- Inputs to the compression estimate. -/
structure Spray (n w : ℕ) [Fact n.Prime] where
    d : Axis
    t : ℕ
    L : ℕ
    K : ℕ
    b : ℕ
    a : Mat
    q : Mat
    inc : ℕ → X n w→ℕ → Buf.Row
    lead : ℕ → Mat
    seedB : ℕ → Mat
    fog : ℕ → TableF n w

namespace Spray
variable (s : Spray n w)
abbrev dst0 (i : X n w) := dst s.d.S s.d.a i
abbrev dst1 (i : X n w) := dst s.d.S s.t i
abbrev src0 (i : X n w) := src s.d.S s.d.u i
def go (u : X n w) (i : ℕ) : Run :=
   ⟨s.L,s.dst0 u,s.K,capacity s.b s.K s.L,floorR s.b s.L,fun j=>s.inc j u i,
       fun x=>(s.a i x, if x∈s.dst1 u then s.q i x else 0)⟩
def s1 (j : ℕ) : TableF n w := fun _=> s.lead j
def s2 (j:ℕ) : TableF n w := s.d.wmask s.t (fun _=>s.seedB j)
def pay (j:ℕ) : TableF n w := fun u i x=> s.s1 j u i x+s.s2 j u i x+s.fog j u i x

structure Works (p M : ℝ) : Prop where
    pos : 0≤ p
    mass : 1≤ M
    len : 0 < s.L
    legal : Hie.legal n s.d.S
    kind : s.d.a≤ s.t
    window : 2^s.d.a ≤ n
    side : ∀ i∈s.d.S, ∀ j∈s.d.S,0≤ s.a i j ∧ |s.q i j|≤zeta ∧
                         (s.a i j ≤ At.small → s.q i j=0)
    row : ∀ i∈s.d.S,(∑ j ∈ s.d.S,s.a i j)*rate s.d.a ≤M
    error : ∀ j < s.L,∀ u,∀ i∈s.src0 u,∀ x∈s.dst0 u,(s.go u i).epi j x≤ s.pay j u i x
    h1 : ∀ j < s.L,s.d.ton (s.s1 j) ≤ p*liftB s.b s.L j
    h2 : ∀ j < s.L,s.d.ton (s.s2 j) ≤ p*liftB s.b s.L j
    noise : ∀ j < s.L,s.d.ton (s.fog j) ≤ p*decay s.L j

def heavy (i x : ℕ) :=
   s.d.S.filter fun j=> floorR s.b s.L i/4 < s.a x j
def busy (j i : ℕ) (u : Channel n) : Prop :=
   capacity s.b s.K s.L j ≤ 2*(retain s.d.a (s.heavy j i) u).card
instance instDecidableBusy (j i : ℕ) (u : Channel n) : Decidable (s.busy j i u) := by unfold busy; infer_instance

abbrev hefty (M : ℝ) := 1024*M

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
def mh (j : ℕ) : Vertex n w := fun u i=> s.d.head (s.s1 j) u i+s.d.head (s.s2 j) u i
def nh (j : ℕ) := s.d.head (s.fog j)
def both (j : ℕ) : Vertex n w := fun u i=> s.mh j u i+s.nh j u i

def phantom (j : ℕ) : Vertex n w :=
    fun u i=> if (s.go u i).hap j ∧ ¬(s.go u i).binge j then 1 else 0
abbrev fc (s : Spray n w) (i : ℕ) := firm s.b s.K s.L i

def chip (j : ℕ) (f : TableF n w) : TableF n w :=
    fun u i k=> if s.busy j i u.2.1 then f u i k else 0
def chipV (j : ℕ) (f : Vertex n w) : Vertex n w :=
    fun u i=> if s.busy j i u.2.1 then f u i else 0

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

def sky (j : ℕ) : Vertex n w :=
   fun u i => (24/small * floorR s.b s.L j)*s.both j u i
def clouds : Vertex n w :=
   fun u i=>∑ j∈range s.L,s.sky j u i
def trail (j : ℕ) : Vertex n w :=
   fun u i=>∑ k∈Ico j s.L,(32:ℝ)^(s.L-k)*s.chipV j (s.mh k) u i
def march : Vertex n w :=
   fun u i=>∑ j∈range s.L,s.trail j u i
def rim : Vertex n w :=
   fun u i=>32*s.mh (s.L-1) u i
def thunder : Vertex n w :=
   fun u i=>∑ j∈range s.L,(32:ℝ)^(s.L-j)*s.nh j u i
def beasts : Vertex n w :=
   fun u i=> ∑ j∈range s.L,s.phantom j u i
def sumB : Vertex n w :=
   fun u i=> s.clouds u i+s.march u i+s.rim u i+s.thunder u i+s.beasts u i

def diff (f : Trio) : TableF n w :=
    fun u i k=> let r:=s.go u i
                fourth ((r.mid s.L).val r.S r.K f k)-fourth (r.origin.val r.S r.K f k)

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

abbrev droplets := (24/At.small)*3

def Bprice (b : ℕ) (M : ℝ) :=
    droplets*2+hefty M*2*2+32*2*box b+2+64*2
def localP (K b : ℕ) (C M : ℝ) :=
   (1+2*K:ℝ)*Run.charge C*Bprice b M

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

def spill (s : Stair) (d : Axis) (a : ℕ) (K : ℕ) (v w : Flame n) : Spray n 0 :=
   let p:=d.narrowed a
   let tint (i : ℕ) := fun (q:Pool n) x y=> |w.smoke s p (i+1) q x y|
   let fog:=fun i q x y=> |v.smoke s d (i+1) q x y| + d.wmask a (tint i) q x y
   { d:=d,t:=a,L:=s.L,K:=K,b:=2
     a:=v.lamp,q:=w.lamp
     inc:=fun i q x y=>(v.bundle s d i q x y,w.bundle s p i q x y)
     lead:=v.picture s d true,seedB:=w.picture s p false,fog:=fog }

end Flame
end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset
set_option synthInstance.maxSize 4096

variable {n : ℕ} [Fact n.Prime]
/-- Use only diagonal of a picture as one vertex. Y conditioned
nominally at rate 1, also pin at the diagonal for the mix. -/
def ridge (f : Vec) : Mat := fun x y=> if x=y then f x else 0
def core (f : Paint n) : Pics n := fun s=>ridge (f s)
def diagP (f : Pics n) : Paint n := fun s x=> f s x x

namespace Axis
variable (d : Axis)

def color (s:Stair) (v:Flame n) : Paint n :=
    fun u i => if i∈src d.S d.u u then smooth (v.prefixR s (d.narrowed 0) s.L u i i) else 0

end Axis
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorOperations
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
def crossP : Equiv.Perm (Pool n) :=
    let t : Pool n→ Pool n := fun ⟨x,y,w⟩=> (y,x,w)
    ⟨t,t,fun _=>rfl,fun _=>rfl⟩
def leftP : Equiv.Perm (Pool n) :=
    let t : Pool n→ Pool n := fun ⟨x,y,z,w⟩=> (x,z,y,w)
    ⟨t,t,fun _=>rfl,fun _=>rfl⟩
def rightP : Equiv.Perm (Pool n) :=
    let t : Pool n→ Pool n := fun ⟨x,y,z,w⟩=> (z,y,x,w)
    ⟨t,t,fun _=>rfl,fun _=>rfl⟩

def ratioN (k l) := box (k-l)

structure Tile (d : Axis) (K : ℝ) (D : ℕ) (f : Pics n) : Prop where
   cap : RCap K f
   falls : ∀ s x y,f s x y≠0 → x∈src d.S d.u s ∧ y∈dst d.S d.a s
   rows : ∀ s x (S : Domain), (S.filter fun y=> f s x y≠0).card≤D

def Shelf (D : ℕ) (f : Pics n) := ∀ s y (S:Domain),(S.filter fun x=> f s x y≠0).card≤D

abbrev flaw (f g : Pics n) : Pics n :=
    fun s i j=> fourth (f s i j)-fourth (g s i j)
abbrev flawV (f g : Paint n) : Paint n := fun s i=>fourth (f s i)-fourth (g s i)

namespace Axis
variable (d : Axis)

abbrev startd (a : ℕ) : Axis := {d with u:=a}

end Axis

structure Builder (d : Axis) where
   p : Const
   t : ℕ
   tau : ℝ
   c : Bool

namespace Builder
variable {d : Axis} (f : Builder d)
abbrev Block (n:ℕ) := Pool n→ℕ→Blob
def sess (u:Pool n) : Grid := ⟨f.p,f.tau,src d.S d.u u,dst d.S d.a u,dst d.S f.t u,f.c⟩
def coins (g:Block n) (v:Trio) (b:Bool) : Pics n := fun u=> (f.sess u).pre (g u) v b
def wrapped (g:Block n) (v:Trio) (b:Bool) (w:Paint n) : Pics n :=
    fun u=> (f.sess u).result (g u) v b (w (crossP u))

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

def peeler (n k : ℕ) := rate k / pct n k

namespace Axis
variable (d : Axis)
abbrev deckX (k : ℕ) := d.narrowed k
abbrev deckY (k l : ℕ) := ((d.startd k).narrowed l)
abbrev midpoint (k : ℕ) (s : Pool n) := dst d.S k (leftP s)
def pass (k : ℕ) (f g : Pics n) : Pics n :=
    fun s x y=> peeler n k * ∑ i∈d.midpoint k s,f (leftP s) x i*g (rightP s) i y
def spotL (k : ℕ) (f g : Pics n) : Pics n :=
    fun s x y=> ∑ i∈d.midpoint k s, if g (rightP s) i y≠0 then f (leftP s) x i ^ 4 else 0
def spotR (k : ℕ) (f g : Pics n) : Pics n :=
    fun s x y=> ∑ i∈d.midpoint k s, if f (leftP s) x i≠0 then g (rightP s) i y ^ 4 else 0

abbrev fare (K : ℝ) (D : ℕ) := 2*K*(1+D:ℝ)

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

def Surf (i j:ℕ) (s:Pool n) := Env.mask d.u d.a (↑i:ZMod n) (↑j:ZMod n) s
def BothPin (f : Pics n) := ∀ i∈d.S,∀ j∈d.S, ∃ p:Channel n→Channel n→ℝ,
                    ∀ s,d.Surf i j s → f s i j=p s.1 s.2.1
def SinglePin (f : Pics n) := ∀ i∈d.S,∀ j∈d.S,∃ p:Channel n→ℝ,
                    ∀ s,d.Surf i j s → f s i j=p s.2.1

def through (k i:ℕ) (f g : Pics n) : Pics n :=
    fun s x y=> if hit k (i:ZMod n) s.2.2.1 then f (leftP s) x i*g (rightP s) i y else 0

end Axis

/- exact atoms directly inserted by Ask into canonical Panel. -/
namespace bed
def pat (q : Ask) (f : ℝ→ℝ) (col : Vec) : Pics n :=
    fun s=>q.atomTrue f col s.1 s.2.1
def bath (q : Ask) : Pics n := fun s=>q.bath s.1 s.2.1
def dfix (q : Ask) (N:ℕ):Axis:=⟨q.S,N,q.u,q.a⟩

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

/-- A part is shared over one copy-symbol pair. -/
def replica (M i : ℕ) : Equiv.Perm (Channel n) :=
    if h:(↑M : ZMod n)=0 then Equiv.refl _
    else affineChannel (M:ZMod n) (i:ZMod n) h
def pane (M i j : ℕ) : Equiv.Perm (Pool n) :=
    Equiv.prodCongr (replica M i) (Equiv.prodCongr (replica M j) (Equiv.refl _))

def mint (M i : ℕ) (p:Vec) : Vec := fun x=> if x%M=i then p (x/M) else 0
def markM (M i j : ℕ) (p:Mat) : Mat :=
    fun x y=> if x%M=i ∧ y%M=j then p (x/M) (y/M) else 0

def pep (M i j : ℕ) (p: Pics n) : Pics n :=
   fun s=>markM M i j (p (pane M i j s))
def vim (M i : ℕ) (p: Paint n) : Paint n :=
   fun s=> mint M i (p (pane M i 0 s))

namespace Axis
variable (d:Axis)

abbrev nextd (M : ℕ) : Axis := {d with S:=copyZone M d.S}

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
abbrev Fwd (n:ℕ) := Pool n→ℕ→ℕ→Prop

namespace Axis
variable (d:Axis)

def spout (p:Pics n) (K : ℕ) : Paint n :=
   fun s y=> rank (src d.S d.u (crossP s)) (fun i=> p (crossP s) i y) K

abbrev focus (u : Fwd n) (v : Paint n) : Pics n :=
   fun s i j=> if u s i j then v (crossP s) j else 0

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

namespace Builder
def confl (u v:Pics n) : Fwd n := fun s i j=> u s i j≠0∨v s i j≠0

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
def Maxer {n} (u : ℕ→Paint n) : ℕ→Paint n
  | 0 => fun _ _=>0
  | i+1=>fun s x=> max (Maxer u i s x) (u i s x)

def Leader (g : ℝ→ℝ) (i:ℕ) (u:ℕ→Paint n) : Paint n :=
   fun s x=>g (Maxer u i s x)

def honor (u : Paint n) (f : Pics n) : Pics n := fun s i j=>f s i j*u s i
def fame (u v : Paint n) : Paint n:=fun s i=> u s i*v s i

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
def passV (k : ℕ) (p:Pics n) (v:Paint n) : Paint n :=
   fun s x=>peeler n k*∑ y∈d.midpoint k s,p (leftP s) x y*v (rightP s) y

end Axis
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

structure Scene (n : ℕ) [Fact n.Prime] where
   H : Prize
   N : ℕ
   height : ℕ
   roof : ℕ
   gap : ℕ
   lam : ℕ

namespace Scene
variable (v : Scene n)
def P := v.H.P.p
def frame (i : ℕ) : Prize := v.H.iterate n i
def stage (i : ℕ) : Stg := (v.frame i).P
def mode (i u a : ℕ) : Axis := ⟨(v.stage i).S,v.N,u,a⟩

/-- Uniform hypotheses supplied for the whole finite stage range. -/
structure SetUp : Prop where
   correct : v.H.Correct
   init : v.H.P.i=0
   radix_small : v.P.M<n
   fuel : 2^v.roof≤n
   count : ∀ i ≤v.height, ((v.stage i).S).card≤v.N
   ids : ∀ i ≤v.height,Hie.legal n (v.stage i).S
   wind : Est.Wind 18 v.lam

end Scene

def pad (p : Const) := p.T+10

/-- Echo labels have k as the predecessor iteration number. -/
inductive Kind where
 | chip
 | slot (j:ℕ)
 | echo (b:Bool) (k:ℕ)
 | score (k:ℕ)
 deriving DecidableEq

structure Quest where
   i : ℕ
   u : ℕ
   a : ℕ
   t : ℕ
   tag : Kind
   main : Bool

structure Peek where
    i : ℕ
    u : ℕ
    ask : Option ℕ

namespace Kind

def theta : Kind → ℝ
 | chip => 1/2
 | slot _=>1/2
 | echo _ _=> Hie.A
 | score _=> delta
def depth (p : Const) : Kind → ℕ
 | chip => 3
 | slot _=> 20+8*p.T
 | echo true k=> 13+6*k
 | echo false k=> 16+6*p.T+2*k
 | score k=> 10+6*k

def matrix (n : ℕ) [Fact n.Prime] (p : Stg) : Kind → Mat
 | chip => p.C
 | slot _=> p.D n
 | echo true k=> p.testG n k
 | echo false k=> p.nextG n k
 | score k=>p.testG n k

def piece (p:Const) (k l : ℕ) : Kind → ℝ→ℝ
 | chip => bfrag p k l none
 | slot i=> bfrag p k l (some i)
 | score _=> light
 | echo _ _=> Qc p

def narrow : Kind→Bool
 | echo _ _=>true
 | _ => false
def paired : Kind→Bool
 | score _=>false
 | _=>true

def sane (p : Const) (i a:ℕ) : Kind→ Prop
 | chip=> i≤a+pad p
 | slot j=> i≤a+pad p ∧ j<p.M
 | echo _ k=> i=a∧k<p.T
 | score k=>i=a∧ k<p.T

end Kind

def lag (p : Const) := 50+8*p.T
def coreR (p:Const) (i : ℕ) := lag p*i

namespace Quest
variable (p:Quest)

def plan (s : Scene n) := s.mode p.i p.u p.a
def key (s : Scene n) : StepKey :=
    ⟨p.a,p.u, 1+coreR s.P p.i + Kind.depth s.P p.tag + (if p.main then 1 else 0)⟩
def stair (s : Scene n) (M:ℕ) : Stair := ⟨M,s.gap,p.key s,s.lam⟩

def ready (s : Scene n) (M:ℕ) :=
    p.i≤ s.height∧p.i≤p.u∧p.a≤p.t∧p.u+M≤ s.roof∧p.t+M≤ s.roof∧p.tag.sane s.P p.i p.a

def question (s : Scene n) : Ask :=
   ⟨s.P,(s.stage p.i).S,p.tag.matrix n (s.stage p.i),p.u,p.a,p.t,p.tag.theta,p.tag.narrow⟩

def builder (s : Scene n) : Builder (p.plan s) :=
   ⟨s.P,p.t,p.tag.theta,p.tag.narrow⟩

def two := p.main && p.tag.paired
def phi (s : Scene n) : ℝ→ℝ :=
   if p.main then p.tag.piece s.P p.a p.i else prep p.tag.theta
def trio (s:Scene n) : Trio :=
    mainT p.tag.theta (p.phi s) p.two

def steps (s : Scene n) : ℕ :=
   match p.tag with
   | .echo b k=> if b then k+1 else s.P.T
   | _=>0

def damp (s : Scene n) : Vec :=
    if p.main && p.tag.narrow then (s.stage p.i).gm n (p.steps s) else fun _=>1
def guardP (s : Scene n) := fun (_:Pool n)=>p.damp s

/-- true stochastic row represented by the same building blocks. -/
def truth_second (s : Scene n) : Mat :=
   let q:=p.question s
   if p.two then fun i j=> zeta * (q.tooth n i j)
   else fun _ _=>0
def origin (s : Scene n) : Builder.Block n :=
    fun u x=>let q:=p.question s
             ⟨0,fun y=>(q.d x y, if y∈retain p.t (p.plan s).S u.2.1 then
                               p.truth_second s x y else 0)⟩
def need (s : Scene n) := (p.builder s).wrapped (p.origin s) (p.trio s) p.two (p.guardP s)

end Quest

namespace Peek
variable (p : Peek)
def plan (s:Scene n) : Axis := s.mode p.i p.u p.i
def key (s:Scene n) : StepKey := ⟨p.i,p.u,1+coreR s.P p.i+(match p.ask with | none=>0| some k=>12+6*k)⟩
def stair (s:Scene n) (M:ℕ) : Stair := ⟨M,s.gap,p.key s,s.lam⟩
def ready (s:Scene n) (M:ℕ) := p.i≤ s.height∧p.i≤p.u∧p.u+M≤ s.roof∧
                match p.ask with
                | some k=> p.i=p.u∧ k< s.P.T
                | none=>True

def pursue (s:Scene n) : Vec :=
    match p.ask with
    | none => (s.frame p.i).W
    | some k=> (s.stage p.i).testU n k
def wear (s:Scene n) : Paint n:=fun _=>p.pursue s

end Peek
end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset
variable {n : ℕ} [Fact n.Prime]

structure Surround (v C A:ℝ) : Prop where
   pre : ∀ b, TS v A (mainT v (prep v) b)
   main : ∀ f, Frag C f → (∀ x≤v,f x=0) → ∀ b,TS v A (mainT v f b)
   more : TS v A (suppT v false)

structure Tonic (p : Const) where
    R : ℝ
    one : 1 ≤ R
    entry : ∀ (v : Kind) i k a b, i≤ k+pad p →
          TS v.theta R (mainT v.theta (if a=true then v.piece p k i else prep v.theta) b)
    support : ∀ v:Kind, TS v.theta R (suppT v.theta false)
    boostR : Lip R (fun x=>fourth (boost x))
    gammaR : Lip R (fun x=>fourth (gamma x))
    shutR : Lip R (fun x=>fourth (shutoff x))

def width (p : Const) := p.K+clim p
namespace Tonic
variable {p : Const} (u : Tonic p)
abbrev size:=u.R^3
end Tonic

namespace Quest
variable (q:Quest) (s:Scene n)

abbrev axle (q : Quest) (s:Scene n) (x) := (s.stage q.i).gm n (q.steps s) x

end Quest
end
end ExactDerandomization.Net

end

section

/-! The estimates as mathematical values by well-founded additive recursion.
There is no salt; the restoring implementation uses deterministic catalytic
endpoint equality. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

structure Tick (n : ℕ) where
   outR : Quest→ Pics n
   outV : Peek→ Paint n
abbrev Roll (n) := ℕ→Tick n

def Tick.empty (n : ℕ) : Tick n := ⟨fun _ _ _ _=>0,fun _ _ _=>0⟩
abbrev detector (i u : ℕ) : Peek := ⟨i,i,some u⟩
abbrev prizep (i u : ℕ) : Peek := ⟨i,u,none⟩

def oracle {n} (r: Roll n) (m i : ℕ) (v : ℝ→ℝ) (k) :=
    Leader v k fun j=> (r m).outV (detector i j)
def carrier (s : Scene n) (r:Roll n) (m l j : ℕ) : Paint n :=
    if j=0 then fun _ _=>1 else oracle r m l boost s.P.T

namespace Quest
variable (s:Scene n) (q : Quest)
def tower (r : Roll n) (M : ℕ) : Paint n :=
   if q.main && q.tag.narrow then oracle r (M-1) q.i gamma (q.steps s) else fun _ _=>1

def tray (l M : ℕ) := (range (q.a+M+1)).filter fun k=> l ≤ k+pad s.P

structure Batch where
   pilot : Bool
   count : ℕ
   trim : Bool
def previous (b : Batch) (v:Stg) : Mat :=
   if b.pilot then (v.pilots n b.count).E else v.corr n b.count

def binReq (q : Quest) (u k : ℕ) : Quest := ⟨q.i,u,k,nar q.a k,.chip,true⟩
def bend (q : Quest) (b : Batch) (t:ℕ) : Quest :=
    ⟨q.i,q.u,q.i,t,.echo b.pilot (b.count-1),true⟩

def binsV (v : Stg) (k x y:ℕ) := bin k (v.C x y)

def localR (r : Roll n) (k : ℕ) : Line n :=
   ⟨fun m=> (q.plan s).carry k ((r m).outR (binReq q q.u k)),
      fun x y=> binsV (s.stage q.i) k x y / rate q.a⟩
def shareR (r:Roll n) (b:Batch) (k : ℕ) : Line n :=
   let a:=q.plan s
   let p:=s.stage q.i
   ⟨fun m=> a.carry k (a.pass q.i ((r m).outR (bend q b q.i))
                                        ((r m).outR (binReq q q.i k))),
    fun x y => mm p.S (previous (n:=n) b p) (binsV p k) x y / rate q.a⟩
def cutR (r:Roll n) (b:Batch) : Line n :=
    ⟨fun m u i j=> -((q.plan s).carry q.i
             ((r m).outR (bend q b (nar q.a q.i))) u i j),
         fun x y=> -(previous (n:=n) b (s.stage q.i) x y / rate q.a)⟩

def company (b : Batch) (M : ℕ) : Finset Ray :=
    q.tray s q.i M ×ˢ range (if b.count=0 then 1 else 2) ∪
                 (if b.trim then {(q.i,2)} else ∅)

def sign (r:Roll n) (b : Batch) (t:Ray) : Line n :=
    if t.2=0 then q.localR s r t.1
    else if t.2=1 then q.shareR s r b t.1
    else q.cutR s r b
def pipe (r:Roll n) (b:Batch) (M:ℕ) : Flame n :=
   ⟨q.company s b M, q.sign s r b,(q.question s).d,fun _ _=>0⟩

def briq (q:Quest) (l j k:ℕ) : Quest := ⟨l,q.u,k,nar q.a k,.slot j,true⟩

def divided (s:Scene n) (l i j k:ℕ) : Mat :=
   let p:=s.stage l
   let D:=p.D n
   fun x y=> p.fac n x i * (bin k (D x y) * share s.P.M j (D x y/rate l))

def fleet (l M:ℕ) := q.tray s l M ×ˢ range (s.P.M*s.P.M)
def inbound (r:Roll n) (l : ℕ) (t:Ray) : Line n :=
   let b:=s.P.M
   let i:=t.2/b
   let j:=t.2%b
   ⟨fun m=> (q.plan s).carry t.1 (pep b i j (honor (carrier s r m l i)
                                                 ((r m).outR (briq q l j t.1)))),
         fun x y=> markM b i j (divided s l i j t.1) x y/rate q.a⟩
def agency (r:Roll n) (l M : ℕ) : Flame n :=
   ⟨q.fleet s l M, q.inbound s r l,(q.question s).d,fun _ _=>0⟩

def blankLine (n:ℕ) : Line n := ⟨fun _ _ _ _=>0,fun _ _=>0⟩
def start (r:Roll n) (M:ℕ) : Flame n :=
   match q.tag with
   | .chip =>
     match q.i with
     | 0=>⟨∅,fun _=>blankLine n,(q.question s).d,(q.question s).d⟩
     | l+1=> q.agency s r l M
   | .echo b k=>q.pipe s r ⟨b,k,false⟩ M
   | .score k=>q.pipe s r ⟨true,k,false⟩ M
   | .slot _=> q.pipe s r ⟨false,s.P.T,true⟩ M

def fore (q : Quest) : Quest:= {q with main:=false}
def companion (r:Roll n) : Flame n :=
    let p:= q.truth_second s
    ⟨if q.two then {(q.a,0)} else ∅,
        fun _=> ⟨fun m u x y=> zeta*(r m).outR q.fore u x y,p⟩,p,fun _ _=>0⟩

def flame (r:Roll n) (M:ℕ) : Spray n 0 :=
    Flame.spill (q.stair s M) (q.plan s) q.t s.P.K (q.start s r M) (q.companion s r)
def rowBlock (r:Roll n) (M : ℕ) : Builder.Block n :=
   let v:=q.flame s r M
   fun u i=>(v.go u i).mid v.L
def activeR (r:Roll n) (M:ℕ) : Pics n:= (q.builder s).wrapped (q.rowBlock s r M)
                                              (q.trio s) q.two (q.tower s r M)
end Quest

namespace Peek
variable (s:Scene n) (v:Peek)

def score (i k:ℕ) : Quest := ⟨i,i,i,i,.score k,true⟩
def di (r:Roll n) (k : ℕ) : Flame n :=
   let p:= v.plan s
   let w:= ridge (v.pursue s)
   ⟨{(v.i,0)},fun _=>⟨fun m=> core (p.spout ((r m).outR (score v.i k)) s.P.J),w⟩,
        w,fun _ _=>0⟩

def bay (s : Scene n) (l u:ℕ) : Quest := ⟨l,u,l,l, .echo false (s.P.T-1),true⟩
def primeQ (r : Roll n) (l i : ℕ) : Line n :=
    let p:=s.frame l
    ⟨fun m=> core (vim s.P.M i (fame (carrier s r m l i)
                    ((r m).outV (prizep l v.u)))), ridge (mint s.P.M i (fun x=>p.P.fac n x i * p.W x))⟩
def syncQ (r:Roll n) (l i : ℕ) : Line n :=
    let p:=s.frame l
    let b:=bay s l v.u
    let d:= b.plan s
    let A:= mv p.P.S (p.P.corr n s.P.T) p.W
    ⟨fun m=> core (vim s.P.M i (fame (carrier s r m l i)
                        (d.passV l ((r m).outR b)
                                   ((r m).outV (prizep l l))))),
       ridge (mint s.P.M i (fun x=>p.P.fac n x i * A x))⟩
def roy (r:Roll n) (l:ℕ) : Flame n :=
    ⟨({v.i} : Finset ℕ) ×ˢ range (2*s.P.M),fun t=> if t.2 < s.P.M then v.primeQ s r l t.2 else
                                               v.syncQ s r l (t.2-s.P.M),
       ridge (v.pursue s),fun _ _=>0⟩
def weave (r : Roll n) : Flame n :=
    match v.ask with
    | none =>
      match v.i with
      | 0=> ⟨∅,fun _=>Quest.blankLine n,ridge (v.pursue s), ridge (v.pursue s)⟩
      | l+1=> v.roy s r l
    | some k=>v.di s r k
def activeV (r : Roll n) (M : ℕ) :=
    (v.plan s).color (v.stair s M) (v.weave s r)
end Peek

def onQ (A M : ℕ) (k:StepKey) := decide (2*k.a+2*k.u+A*k.r < M/8)
def current (s : Scene n) (r : Roll n) (M:ℕ) : Tick n :=
   ⟨fun q => if onQ s.gap M (q.key s) then q.activeR s r M else fun _ _ _=>0,
     fun v=> if onQ s.gap M (v.key s) then v.activeV s r M else fun _ _=>0⟩

def rolls (s : Scene n) : ℕ → Roll n
   | 0=> fun _=>Tick.empty n
   | m+1=> fun k=> if k=m then current s (rolls s m) m else rolls s m k
def forecast (s : Scene n) (M) := current s (rolls s M) M

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

namespace Tonic
variable {p : Const} (v : Tonic p)
def bank := 4+2*v.size*(width p+1:ℝ)
def ticket := v.bank*Est.box (2*pad p)
def clergy := v.R*p.T*v.ticket
def natural := 4*v.size^3

end Tonic

structure Purse {p : Const} (v:Tonic p) where
    ceil : ℝ
    peak : v.size ≤ ceil
    peakP : (width p+1:ℝ)*v.size^2 ≤ ceil
    peakD : 1+2*p.T/Hie.A ≤ ceil
    slip : ℝ
    slips : v.ticket ≤ slip
    slipP : Axis.fare v.size (width p)*(2*v.ticket) ≤ slip
    slipH : v.ticket+v.size*(width p+1:ℝ)*v.clergy≤ slip
    toll : ℝ
    toll1 : 20 ≤ toll
    tollC : 8*(p.M:ℝ)*p.M≤toll
    tollM : 2*(p.M:ℝ)≤toll
    tollD : 4*(p.T+1:ℝ)≤toll
    drives : Axis.paycheck ceil * slip ≤ toll
    baths : zeta*v.natural*v.ticket≤toll
    rankT : v.natural*v.ticket≤toll
    oneT : v.ticket+4*v.clergy ≤toll
    hugeT : 2*width p*v.natural*v.ticket + (width p+1:ℝ)^2*v.size^4*v.ticket+
                      (width p*v.size^4)*4*v.clergy≤ toll

namespace Purse
variable {p : Const} {v:Tonic p} (u:Purse v)

def prize := Spray.localP p.K 2 v.R (p.T+1:ℝ)*(2*(4*u.toll^2))
def venture := u.prize+
   v.size*(1+2*clim p:ℝ)*(v.R*v.natural*u.prize+4*v.clergy)
def askFor (A0:ℕ) :=
   u.prize* dry A0 ≤ v.bank ∧ u.venture*dry A0≤v.bank ∧ (24*u.toll^2)*dry A0≤v.bank

end Purse

variable {n : ℕ} [Fact n.Prime]

structure Trust {s : Scene n} (T:Tonic s.P) (M : ℕ) (q:Tick n) : Prop where
    r {x:Quest} (hr:x.ready s M) :
       Tile (x.plan s) T.size (width s.P) (q.outR x) ∧
       (x.tag.narrow=true→Shelf (width s.P) (q.outR x)) ∧
       (x.two=true → (x.plan s).pinned x.t (q.outR x)) ∧
       (x.plan s).terr (x.need s) (q.outR x) ≤ T.bank * allowance s.gap M (x.key s)
    v {y:Peek} (hr:y.ready s M) :
       (∀ p i, in01 (q.outV y p i)) ∧
       (y.plan s).von (fun p i=> y.wear s p i-q.outV y p i)≤T.bank*allowance s.gap M (y.key s)

structure Tuned {s : Scene n} (T:Tonic s.P) (M : ℕ) (r: Roll n) : Prop where
    hM : 0<M
    history : ∀ m<M,Trust T m (r m)
    zero : r 0= Tick.empty n

namespace Tuned
variable {s : Scene n} {T:Tonic s.P} {M : ℕ} {r:Roll n}

structure Connection (u : StepKey) (k : ℕ) (p : Const) (v:StepKey) : Prop where
   rank : v.r < u.r
   epoch : v.a ≤ k+pad p
   turn : v.u ≤ u.u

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
abbrev goal := (q.plan s).narrowed q.t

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

def Befit (s:Scene n) (q : Quest) (b:Batch) :=
    (b.trim=false ∧ (q.tag=.echo b.pilot b.count ∨ q.tag=.score b.count∧ b.pilot=true)) ∨
    (b.trim=true ∧ b.pilot=false ∧ b.count=s.P.T ∧ ∃ j,q.tag=.slot j)

end Quest
end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned

variable {n : ℕ} [Fact n.Prime] {s : Scene n} {M : ℕ} {T:Tonic s.P}

namespace Quest
variable {q : Quest}

abbrev ideal (q:Quest) (s : Scene n) := (q.question s).d
abbrev grant (q : Quest) (v:Purse T) (M k : ℕ) :=
    Est.Line.Due (n:=n) (q.stair s M) k (q.plan s) (q.ideal s) true v.toll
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

def scrap (S : Domain) (x:ℝ) := x-∑ j∈S,bin j x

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

def candidate (s:Scene n) (i j:ℕ) : Paint n := fun _ x=>(s.stage i).fac n x j

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
set_option synthInstance.maxSize 4096
variable {n:ℕ} [Fact n.Prime] {s:Scene n} {q:Peek} {M:ℕ} {r: Roll n} {T:Tonic s.P}
namespace Peek

abbrev envtarget (s :Scene n) (q:Peek) := ridge (q.pursue s)

abbrev owed (s:Scene n) (q : Peek) (c : ℝ) M := Est.Line.Due (n:=n) (q.stair s M) q.i
               ((q.plan s).narrowed 0) (envtarget s q) false c

end Peek
end
end ExactDerandomization.Net

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityDecision
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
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

/-- constants chosen once for the analytic part of the algorithm. -/
structure Wares where
    p : Const
    A0 : ℕ
    ell : ℕ

namespace Wares

def density (w:Wares) (B : ℕ) := (1+w.p.M)*B
def levels (w:Wares) (B:ℕ):=2^w.density B
def tolls (w:Wares) (B : ℕ):=4*B+w.A0*(1+coreR w.p B)
def top (w:Wares) (B : ℕ):=8*(w.tolls B+w.density B+2*B)
def ceiling (w:Wares) (B : ℕ):= w.top B+B + w.density B+1
structure Proof (w:Wares) where
   T : Tonic w.p
   v : Purse T
   credit : v.askFor w.A0
   wind : Wind 18 w.ell

end Wares

namespace Raw
variable {q w h : ℕ} (P : Base.Source q w h) (x : Word) (u : Wares)
def H : Hie.Prize := ⟨⟨u.p,0,P.dom x,fun i j=>↑(P.S x i j)⟩,
                      fun i=>↑(P.reward x i),fun i=>↑(P.pr x i)⟩

end Raw

variable {q w h n : ℕ} [Fact n.Prime]
structure Matter (q w h n :ℕ) [Fact n.Prime] where
    P : Base.Source q w h
    w0 : Wares
    x : Word
    B : ℕ

namespace Matter
variable (m : Matter q w h n)
def s : Scene n :=
   ⟨Raw.H m.P m.x m.w0,m.w0.levels m.B, m.B,m.w0.ceiling m.B, m.w0.A0,m.w0.ell⟩
def x0 := m.P.first m.x
def i := m.s.H.child m.x0 m.B
def view := prizep m.B m.B
def top := m.w0.top m.B
def d := m.view.plan m.s

def ready (e:m.w0.Proof) :=
   6 ≤ m.B ∧ m.P.size m.x≤ 2^m.B∧ e.T.bank ≤ Est.box m.B ∧
               m.w0.p.M<n ∧ 2^m.s.roof≤n

end Matter
end
end ExactDerandomization.Stage

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Stage
noncomputable section
open Hie Est At Analysis Buf Net Finset

variable {q w h n : ℕ} [Fact n.Prime]
namespace Matter
variable (m : Matter q w h n) {p : m.w0.Proof}
abbrev oracleV : Paint n :=
   (Net.forecast m.s m.top).outV m.view
abbrev polls (u : Pool n) := hit m.B (↑m.i:ZMod n) u.1

def jury (f:Pool n→ℝ) := m.d.vm (fun s _=>f s) m.i

def evidence (f: Pool n → ℝ) := m.jury f
end Matter

end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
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
open Relay Counter Finset
namespace Prime

def tube {α} (f:PT (α×ℕ) Bool) (x:Word)(a:α)(n:ℕ):ℕ :=
    forNat (fun j v=>if f x (a,j) then j+1 else v) 0 n
lemma tube_hi {α}(f:PT (α×ℕ) Bool) (x a n):tube f x a n≤n:=by
   induction n <;> simp only [tube,forNat] at *
   · exact le_rfl
   split <;> omega

lemma unique_small {α} {f:PT (α×ℕ) Bool} {x a n} :
    tube f x a n=0 ↔ ∀ j < n, f x (a,j)=false :=by
   induction n with
   | zero=> simp [tube,forNat]
   | succ n ih=>
     have he : (∀ j<n+1,f x (a,j)=false) ↔ f x (a,n)=false ∧ (∀ j<n,f x (a,j)=false) :=by
        constructor
        · exact fun h=>⟨h n (by omega),fun i he=> h i (by omega)⟩
        intro h i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
        · simpa [he] using h.1
        · exact h.2 i he
     rw [he]; change (if f x (a,n) then n+1 else _)=0 ↔ _
     cases h:f x (a,n) <;> simp [← ih,tube]
lemma uniquely {α} {f:PT (α×ℕ) Bool} {x a n i}
    (h:tube f x a n=i+1) : i < n ∧ f x (a,i)=true:=by
   induction n with
   | zero=> simp [tube,forNat] at h
   | succ n ih=>
     change (if f x (a,n) then n+1 else tube f x a n)=i+1 at h
     split at h
     · have he:i=n:=by omega
       subst i; exact ⟨by omega,by assumption⟩
     obtain ⟨ht,hh⟩:=ih h; exact ⟨by omega,hh⟩

lemma tubeK {α} [Wire α] {f:PT (α×ℕ) Bool}{n:PT α ℕ}(h:Kn f)(he:Kn n):
     Kn (fun x a=>tube f x a (n x a)):=
   Kn.stroll (fun x (b:α×ℕ×ℕ)=>if f x (b.1,b.2.1) then b.2.1+1 else b.2.2)
       n (fun _ _=>0) n ((h.comp (Kn.first.tuple Kn.next.left)).cond Kn.next.left.succ Kn.next.right)
         he (Kn.fix 0) he (fun _ _ _ hv=> le_trans (tube_hi ..) hv)

def test (_:Word)(a:ℕ×ℕ):Bool :=
    if a.2 < 2 then false else decide (a.1%a.2=0)

def primex (x:Word)(k:ℕ):Bool :=
    if k<2 then false else decide (tube test x k k=0)

lemma divK : Kn test:= Kn.next.cond_lt (Kn.fix _) (Kn.fix _) ((Kn.first.mod Kn.next).eq (Kn.fix _))
lemma pxK : Kn primex:= Kn.identity.cond_lt (Kn.fix _) (Kn.fix _)
            ((tubeK divK Kn.identity).eq (Kn.fix _))

lemma px_eq (x n): primex x n=true↔n.Prime:=by
   unfold primex
   by_cases ht:n<2
   · simp only [ht,ite_true, if_true,Bool.false_eq_true,false_iff]
     intro h; have he:=h.two_le; omega
   rw [ite_eq_right ht,decide_eq_true_eq,unique_small]
   constructor
   · intro h
     rw [Nat.prime_def_lt]
     refine ⟨by omega,?_⟩
     intro m hm he
     have hs:= h _ hm
     have h0 : m≠0:= by rintro rfl; simp at he; omega
     by_cases hb:m<2
     · omega
     simp [test,hb,Nat.mod_eq_zero_of_dvd he] at hs
   intro h m hm
   unfold test; split
   · rfl
   next hh=>
      by_contra! hv
      have hz:m∣n:= Nat.dvd_of_mod_eq_zero (by simpa using hv)
      have he:= (Nat.dvd_prime h).1 hz; omega

def atp (x:Word) (a:ℕ×ℕ):Bool :=
    if a.1 < a.2 then primex x a.2 else false
def last (x:Word) (n:ℕ) := tube atp x n (2*n+1)-1
lemma last_prime (x n)(h:0<n) : (last x n).Prime ∧ n < last x n ∧ last x n≤ 2*n:= by
    obtain ⟨p,hp,ht,hk⟩:= Nat.bertrand n (by omega)
    have hl: atp x (n,p)=true:=by rw [atp]; simp [ht,(px_eq ..).2 hp]
    unfold last
    cases hh:tube atp x n (2*n+1) with
    | zero=> have he:=unique_small.1 hh p (by omega); simp_all
    | succ i=>
      have he:=uniquely hh
      simp only [Nat.add_sub_cancel]
      unfold atp at *; split at he
      · exact ⟨(px_eq ..).1 he.2,by assumption,by omega⟩
      · grind

lemma lastK : Kn last:=(tubeK (Kn.first.cond_lt Kn.next (pxK.comp Kn.next) (Kn.fix _))
                     (((Kn.fix 2).times Kn.identity).succ)).pred
end Prime
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Stage Hie
variable {q w h:ℕ}
structure Rock (q w h:ℕ) where
   P:Base.Source q w h
   w:Wares
   pad:ℕ

namespace Rock
variable (p:Rock q w h)
def B (x:Word):ℕ:= p.pad+lb (p.P.size x)+ lb (x.length+2)
def lamp (x:Word):ℕ:=2^(p.w.ceiling (p.B x))+p.w.p.M
def n (x:Word):ℕ:=Prime.last x (p.lamp x)
instance primed (x:Word) : Fact (p.n x).Prime:=⟨(Prime.last_prime x (p.lamp x)
        (by unfold lamp; positivity)).1⟩
noncomputable def matter0 (x:Word):Matter q w h (p.n x):=⟨p.P,p.w,x,p.B x⟩

lemma sizeE :E (fun x _=>p.B x):= ((E.const p.pad).add (lbE p.P.eSize)).add
                  (lbE (E.length.add (E.const 2)))
lemma codeE : E (fun x _=>2^p.B x):= by
    have hh:= ((E.const (2^p.pad)).mul (digitsE p.P.eSize)).mul
                       (digitsE (E.length.add (E.const 2)))
    simpa only [B,pow_add] using hh

section
variable {α} [Wire α]
lemma BKn:Kn (fun x (_:α)=>p.B x):=Kn.word _ p.sizeE
lemma codeKn:Kn (fun x (_:α)=> (2:ℕ)^p.B x):=Kn.word _ p.codeE

abbrev linE (a b:ℕ) (x:Word) := a + b*p.B x
lemma exprKn (i j):Kn (fun x (_:α)=>(2:ℕ)^p.linE i j x):=by
    simpa only [linE, mul_comm j, pow_add,pow_mul] using
                  (Kn.fix (α:=α) (2^i)).times (Kn.power j p.codeKn)
lemma affine :∃ a b,∀ x,p.w.ceiling (p.B x)=p.linE a b x:=by
   let m:=p.w.p.M
   let g:=p.w.A0
   use 8*g+1,8*(4+g*(Net.lag p.w.p)+(1+m)+2)+1+(1+m)
   intro x; unfold Wares.ceiling Wares.top Wares.tolls Wares.density linE Net.coreR m g; ring
lemma lampK:Kn (fun x (_:α)=>p.lamp x):=by
   obtain ⟨a,b,h⟩:=p.affine
   unfold lamp; simp only [h]
   exact (p.exprKn a b).add (Kn.fix _)
lemma nKn :Kn (fun x (_:α)=> p.n x):= Prime.lastK.comp p.lampK

end
end Rock
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset

abbrev Page := Four ℕ
abbrev Stamp:= Page×Page
abbrev Issue:=Stamp×Stamp×Stamp
variable {n:ℕ} [Fact n.Prime]

namespace Print
set_option synthInstance.maxSize 4096
noncomputable section

def ncard (x:V n):Page := vmap (fun i=> i.val) x
def den (n:ℕ)(x:Page) : V n := vmap (fun (i:ℕ)=> (i: ZMod n)) x
def badge (s:Channel n):Stamp :=(ncard s.1.val,ncard s.2)
def issued (s:Env n 0):Issue:=(badge s.1,badge s.2.1,badge s.2.2.1)
lemma nr (x:V n):den n (ncard x)=x:= by simp [den,ncard,vmap]
instance instSubsingletonSaltOfNatNat : Subsingleton (Salt 0):=inferInstanceAs (Subsingleton (V 1))

def barr (a ℓ:ℕ×ℕ):Prop:=a.1<ℓ.1∧a.2<ℓ.2
def brief (a:Page)(n:ℕ):Prop:=barr a.1 (n,n) ∧ barr a.2 (n,n)
def on (a:Stamp)(n:ℕ):Prop:= brief a.1 n ∧ a.1≠0 ∧ brief a.2 n
def revealed (a:Issue)(n:ℕ):Prop:=on a.1 n ∧ on a.2.1 n ∧ on a.2.2 n
instance instDecidableBrief (a:Page)(n):Decidable (brief a n):=by unfold brief barr;infer_instance
instance instDecidableOn (a:Stamp)(n):Decidable (on a n):=by unfold on;infer_instance
instance instDecidableRevealed (a:Issue)(n):Decidable (revealed a n):=by unfold revealed;infer_instance
lemma nsmall (x:V n): brief (ncard x) n := by simp [ncard,vmap,brief,barr,ZMod.val_lt]
lemma valid (s:Channel n):on (badge s) n:= by
   refine ⟨nsmall _,?_,nsmall _⟩
   change ncard s.1.val≠_
   intro he
   apply s.1.prop
   rw [← nr s.1.val,he]; simp [den,vmap,Prod.ext_iff]
lemma constit (s:Env n 0):revealed (issued s) n :=⟨valid _,valid _,valid _⟩

def wallP (n:ℕ):Page:=((n,n),(n,n))
def ink (n:ℕ):Stamp:=(wallP n,wallP n)
def pages (n:ℕ):ℕ:=enc ((ink n,ink n,ink n):Issue)+1
lemma boxbound (s:Env n 0):enc (issued s)< pages n:=by
   have he(q:V n):enc (ncard q)≤enc (wallP n):= by
      obtain ⟨⟨ha,hb⟩,hc,hd⟩:=nsmall q
      exact bead_mono (pair_mono ha.le hb.le) (pair_mono hc.le hd.le)
   have hp(x:Channel n): enc (badge x) ≤ enc (ink n):= bead_mono (he _) (he _)
   exact Nat.lt_succ_of_le (bead_mono (hp _) (bead_mono (hp _) (hp _)))

def publish (n v:ℕ) : Bool:= decide (revealed (dec v:Issue) n ∧ enc (dec v:Issue)=v)
def spine (n:ℕ) : Finset ℕ:= (range (pages n)).filter (fun i=> publish n i)
lemma entry (s:Env n 0) : enc (issued s)∈spine n:= by
    rw [spine,mem_filter]; exact ⟨mem_range.2 (boxbound _),
                                   by simp [publish,constit]⟩

end
variable {α} [Wire α]
open Kn
lemma both {f g:PT α Bool}(h:Kn f)(k:Kn g):Kn (fun x a=> f x a&&g x a):=by
   convert h.cond k (Kn.fix false) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; cases hx:f x a <;> simp []
lemma bytesK {f:PT α Page}{g:PT α ℕ}(h:Kn f)(k:Kn g):
    Kn (fun x a=> decide (brief (f x a) (g x a))):=by
   convert both (both (h.left.left.lt k) (h.left.right.lt k)) (both (h.right.left.lt k) (h.right.right.lt k))
       using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   rw [Bool.eq_iff_iff]
   simp only [decide_eq_true_eq, Bool.and_eq_true]
   rfl
lemma onK {f:PT α Stamp}{g:PT α ℕ}(h:Kn f)(k:Kn g):
    Kn (fun x a=>decide (on (f x a) (g x a))):=by
   let t:=h.left
   have he:Kn (fun x a=> decide ((f x a).1≠0)):=by
      convert bneg _ ((Kn.wash.comp h.left).eq (Kn.fix (enc (0:Page)))) using 1
      all_goals try with_reducible_and_instances rfl
      ext x a; rw [Bool.eq_iff_iff]; simp; exact ⟨fun e h=>e (by
                              simpa using congrArg (fun n=>(dec n:Page)) h), fun e h=>e (by rw [h])⟩
   convert both (bytesK h.left k) (both he (bytesK h.right k)) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   rw [Bool.eq_iff_iff]
   simp only [decide_eq_true_eq, Bool.and_eq_true]
   rfl
lemma pagesK {f:PT α ℕ}(h:Kn f):
    Kn (fun x a=>pages (f x a)):= by
   have ha:=h.tuple h; have hb:=ha.tuple ha; have ht:=hb.tuple hb
   exact (Kn.wash.comp (ht.tuple (ht.tuple ht))).succ
lemma pubK {f g:PT α ℕ}(h:Kn f)(k:Kn g):
    Kn (fun x a=>publish (f x a) (g x a)):=by
   have he:=(Kn.unpack (α:=Issue)).comp k
   have hz:=both (onK he.left h) (both (onK he.right.left h) (onK he.right.right h))
   convert both hz ((Kn.wash.comp he).eq k) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   rw [Bool.eq_iff_iff]
   simp only [publish, decide_eq_true_eq, Bool.and_eq_true]
   rfl

end Print
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

def ms (n i x y:ℕ) := (x+i*y)%n
def zi (n i:ℕ ) (x y:ℕ×ℕ) := (ms n i x.1 y.1,ms n i x.2 y.2)
def mix (n i:ℕ ) (a b:Page):Page:=(zi n i a.1 b.1,zi n i a.2 b.2)

variable {n:ℕ} [Fact n.Prime]

def shoot (n k x:ℕ ) (p:Stamp):Bool:=decide (brief (mix n x p.2 p.1 ) (side n k))

def stretch (n s t:ℕ) (p:Stamp):Stamp:=(mix n s 0 p.1,mix n t p.2 p.1)

end
variable {α} [Wire α]
variable {x y k p:PT α ℕ}
lemma asideK (h:Kn x ) (e:Kn k):Kn (fun w a=>side (x w a ) (k w a)):= by
    convert (((h.pred.div (Kn.cap h.succ (Kn.fix 2) e)).succ)) using 1
    all_goals try with_reducible_and_instances rfl
    ext w a; unfold side
    by_cases he :2^(k w a) ≤ x w a+1
    · rw [min_eq_right he]
    rw [min_eq_left (by omega),Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]

lemma msK (hr:Kn p) (ht:Kn k ) (h:Kn x ) (e:Kn y):Kn (fun w a=>ms (p w a) (k w a) (x w a) (y w a)):=
    (h.add (ht.times e)).mod hr
lemma ziK (hr:Kn p ) (ht:Kn k){u v:PT α (ℕ×ℕ)}(h:Kn u ) (e:Kn v):
    Kn (fun w a=>zi (p w a ) (k w a ) (u w a ) (v w a)):=
    (msK hr ht h.left e.left).tuple (msK hr ht h.right e.right)
lemma mixK (hr:Kn p ) (ht:Kn k){u v:PT α Page}(h:Kn u ) (e:Kn v):
    Kn (fun w a=>mix (p w a ) (k w a ) (u w a ) (v w a)):=
       (ziK hr ht h.left e.left).tuple (ziK hr ht h.right e.right)
lemma shootK(hr:Kn p ) (ht:Kn k ) (h:Kn x){f:PT α Stamp}(e:Kn f):
    Kn (fun w a=>shoot (p w a ) (k w a ) (x w a ) (f w a)):=bytesK (mixK hr h e.right e.left) (asideK hr ht)
lemma stretchK (hr:Kn p ) (ht:Kn k ) (h:Kn x){f:PT α Stamp}(e:Kn f):
    Kn (fun w a=> stretch (p w a ) (k w a ) (x w a ) (f w a)) :=
       (mixK hr ht (Kn.fix _) e.left).tuple (mixK hr h e.right e.left)
end Print
end ExactDerandomization.Grain

end

section

set_option synthInstance.maxSize 4096

namespace ExactDerandomization.Grain
open Relay Counter Stage Est Analysis Hie Finset
namespace Rock
variable {q w h:ℕ}(p:Rock q w h)
noncomputable section

def camp (x:Word):ℕ:= p.w.p.M^p.B x*p.P.first x

def qualify (x:Word) (a:ℕ) : Bool :=
     Print.publish (p.n x) a && Print.shoot (p.n x) (p.B x) (p.camp x) (dec a:Issue).1

abbrev printid (x:Word)(s:Pool (p.n x)) := enc (Print.issued s)

def sumtop (x:Word)(f:ℕ→ℕ) :ℕ:=
       ∑ i∈range (Print.pages (p.n x)), if p.qualify x i then min 64 (f i) else 0

def census (x:Word):ℕ:=p.sumtop x (fun _=>1)

def survey (f:PT ℕ ℕ)(x)(s:Pool (p.n x)):ℝ:= (↑(min 64 (f x (p.printid x s))):ℝ) /64

def answer (f:PT ℕ ℕ) (x:Word) :ℕ :=
   if p.census x*32 < p.sumtop x (f x) then 1 else 0

end
end Rock
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section
abbrev Z4:=Four ℤ

def zd (a:Page):Z4:=vmap (fun i:ℕ=>(i:ℤ)) a
def red (n:ℕ ) (a:Z4) :Page:=vmap (fun i:ℤ=>(i%(n:ℤ)).toNat) a

def change0 (n:ℕ ) (g:Gen ) (v:Page):Page:=red n (pol false g (zd v))
def change1 (n:ℕ ) (g:Gen ) (v:Page ) (k:ℕ ) (w:W):Page:=
    red n (pol true g (zd v)+addin (side n k) w)
def bare (n:ℕ ) (g:Gen ) (s:Stamp):Stamp:=(change0 n g s.1,red n (pol true g (zd s.2)))
def walkstep (n:ℕ ) (g:Gen ) (k:ℕ ) (w:W ) (s:Stamp):Stamp:=
         (change0 n g s.1,change1 n g s.2 k w)

def reducep (a:Page ) (m:ℕ):Page:= vmap (· % m) a
def fetch (n k i:ℕ ) (g:Gen ) (s:Stamp):W:=
    guess (side n k) (pol true g (zd (reducep (mix n i s.2 s.1) (side n k))))

variable {n m:ℕ} [Fact n.Prime] [NeZero m]

variable {α β γ:Type}[Wire α][Wire β][Wire γ]
lemma quads {s:PT α (Four β)} (h:Kn s ) (f:PT (α×β) γ ) (e:Kn f):
    Kn (fun x a=>vmap (fun i=>f x (a,i)) (s x a)):=by
    exact ((e.comp (Kn.identity.tuple h.left.left)).tuple
                (e.comp (Kn.identity.tuple h.left.right))).tuple
             ((e.comp (Kn.identity.tuple h.right.left)).tuple
                (e.comp (Kn.identity.tuple h.right.right)))
lemma zdK {s:PT α Page}(h:Kn s):Kn (fun x a=>zd (s x a)):=quads h (fun _ (a:α×ℕ)=>(a.2:ℤ)) Kn.next.ZofN

lemma holeK {x:PT α ℤ} {m:PT α ℕ} (h:Kn x ) (e:Kn m) :
    Kn (fun w a=> x w a%((m w a:ℕ):ℤ)):= by
    convert e.cond_eq (Kn.fix 0) h (h.modulus e.pred) using 1
    all_goals try with_reducible_and_instances rfl
    ext w a; split
    · simp_all
    · next hz=> simp [Nat.sub_add_cancel (show 1 ≤ m w a by omega)]

lemma redK {f:PT α Z4} {m:PT α ℕ}(h:Kn f ) (e:Kn m):
    Kn (fun w a=> red (m w a ) (f w a)) :=
       quads h (fun w (a:α×ℤ)=>(a.2%(m w a.1)).toNat) ((holeK Kn.next (e.comp Kn.first)).topNat)
lemma plow (b:Bool ) (g:Affine.Cmd) {s t:PT α (ℤ×ℤ)} (h:Kn s ) (e:Kn t):
    Kn (fun x a => lower b g (s x a) (t x a)):= by
    cases g with
    | inl c=>
      cases c with
      | inl c=>
        rcases c with ⟨w,z⟩; cases w
        · exact h.left.tuple (h.right.plusZ ((Kn.fix (-(amount z:ℤ))).prodZ h.left))
        exact (h.left.plusZ ((Kn.fix (-(amount z:ℤ))).prodZ h.right)).tuple h.right
      | inr c=>
        cases b
        · exact h
        cases c
        · exact h.left.tuple (h.right.plusZ (Kn.fix _))
        exact (h.left.plusZ (Kn.fix _)).tuple h.right
    | inr c=>
      rcases c with ⟨i,j⟩; cases i <;> cases j
      · exact h.left.tuple (h.right.plusZ e.right)
      · exact h.left.tuple (h.right.plusZ e.left)
      · exact (h.left.plusZ e.right).tuple h.right
      exact (h.left.plusZ e.left).tuple h.right

lemma polK {f:PT α Z4}(h:Kn f ) (b:Bool ) (g:Gen):Kn (fun w a=> pol b g (f w a)):= by
   rcases g with ⟨i,j⟩; cases i
   · exact (plow b j h.left h.right).tuple h.right
   exact h.left.tuple (plow b j h.right h.left)

lemma plusK {f g:PT α Z4}(h:Kn f ) (e:Kn g): Kn (fun w a=> f w a+g w a):=
    ((h.left.left.plusZ e.left.left).tuple (h.left.right.plusZ e.left.right)).tuple
               ((h.right.left.plusZ e.right.left).tuple (h.right.right.plusZ e.right.right))

lemma addK {f:PT α ℕ}(h:Kn f ) (v:W):Kn (fun w a=> addin (f w a) v):=by
    have he(i:Fin 11):Kn (fun w a=> (f w a:ℤ)*((i.val:ℤ)-5)) := h.ZofN.prodZ (Kn.fix _)
    exact ((he _).tuple (he _)).tuple ((he _).tuple (he _))

lemma bareK {f:PT α Stamp}(h:Kn f ) (g:Gen){p:PT α ℕ}(he:Kn p):
    Kn (fun x a=> bare (p x a) g (f x a)) :=
    (redK (polK (zdK h.left) false g) he).tuple (redK (polK (zdK h.right) true g) he)
lemma zoomK {f:PT α Stamp}(h:Kn f ) (g:Gen){p k:PT α ℕ}(hp:Kn p ) (hk:Kn k ) (v:W):
    Kn (fun x a=>walkstep (p x a) g (k x a) v (f x a)) :=
   (redK (polK (zdK h.left) false g) hp).tuple
     (redK (plusK (polK (zdK h.right) true g) (addK (asideK hp hk) v)) hp)

lemma dropK {x:PT α ℤ} {m:PT α ℕ}(h:Kn x ) (e:Kn m):Kn (fun w a=> x w a/(m w a:ℕ)):=by
   convert e.cond_eq (Kn.fix 0) (Kn.fix 0) (h.chop e.pred) using 1
   all_goals try with_reducible_and_instances rfl
   ext w a; split
   · next hz=> simp [show m w a=0 from hz]
   next hz=> simp [Nat.sub_add_cancel (show 1 ≤ m w a by omega)]
lemma pickK {f:PT α Z4}(h:Kn f) {m:PT α ℕ}(e:Kn m):
    Kn (fun w a=> vmap (fun i:Fin 11=>i.val) (guess (m w a ) (f w a))):=by
    have hp {s:PT α ℤ}(hs: Kn s):Kn (fun w a=>(chooseOne (m w a) (s w a)).val) :=
        (Kn.fix 10).small (((Kn.fix 5).plusZ ((dropK hs e).negZ)).topNat)
    exact ((hp h.left.left).tuple (hp h.left.right)).tuple
          ((hp h.right.left).tuple (hp h.right.right))
lemma fetchK0 {p k z:PT α ℕ}{f:PT α Stamp}(h:Kn f ) (g:Gen ) (hp:Kn p ) (hk:Kn k ) (hz:Kn z):
    Kn (fun x a=>vmap (fun i:Fin 11=>i.val)
                       (fetch (p x a ) (k x a) (z x a) g (f x a))):=by
   have he:= asideK hp hk
   let u (x a):=mix (p x a ) (z x a) ((f x a).2) ((f x a).1)
   have ht:Kn u:= mixK hp hz h.right h.left
   have hv := quads ht _ (Kn.next.mod (he.comp Kn.first))
   exact pickK (polK (zdK hv) true g) he
lemma fetchK {p k z:PT α ℕ}{f:PT α Stamp}(h:Kn f ) (g:Gen ) (hp:Kn p ) (hk:Kn k ) (hz:Kn z ) (v):
    Kn (fun x a=>decide (fetch (p x a ) (k x a ) (z x a) g (f x a)=v)):=by
   let glyph (v:W):=enc (vmap (fun i:Fin 11=>i.val) v)
   have he : Function.Injective glyph:=by
     intro a b hx
     have hp:=congrArg (fun n=>(dec n:Page)) hx; unfold glyph at hp
     simp [vmap,Prod.ext_iff] at *
     exact ⟨⟨Fin.ext hp.1.1,Fin.ext hp.1.2⟩,Fin.ext hp.2.1,Fin.ext hp.2.2⟩
   let s x a:=fetch (p x a ) (k x a ) (z x a) g (f x a)
   convert (Kn.wash.comp (fetchK0 h g hp hk hz)).eq (Kn.fix (glyph v)) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a
   change decide (s x a=v)=decide (glyph (s x a)=glyph v)
   simp [he.eq_iff]

end
end Print
end ExactDerandomization.Grain

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section
abbrev Token:= Atom×Roller

def checkS (v:Token)(n k _ x:ℕ)(s:Issue):Bool :=
   if v.1.1 then match v.1.2 with
     | .inl i=> decide (fetch n k x i s.1=v.2)
     | .inr (.inl _)=>true
     | _=> decide (v.2=0)
   else decide (v.2=0)
def checkD (v:Token)(n _ j x:ℕ)(s:Issue):Bool :=
   if v.1.1 then match v.1.2 with
     | .inr (.inl i)=> decide (fetch n j x i s.2.1=v.2)
     | _=>true
   else true
def arch (v:Token)(n k j:ℕ)(s:Issue):Issue:=
   if v.1.1 then match v.1.2 with
     | .inl i=> (walkstep n i k v.2 s.1,s.2)
     | .inr (.inl i)=> (s.1,walkstep n i j v.2 s.2.1,s.2.2)
     | .inr (.inr (.inl i))=> (s.1,s.2.1,bare n i s.2.2)
     | _=>s
   else s
abbrev Bundle:=(ℕ×ℕ×ℕ)×ℕ×Issue
def tossR (b:Bool)(v:Token)(_ :Word)(a:Bundle):Bool×Issue:=
    let (n,k,j):=a.1
    let (x,s):=a.2
    (if b then checkS v n k j x s else checkD v n k j x s, arch v n k j s)

variable {n:ℕ} [Fact n.Prime]

lemma S_K(v:Token):
   Kn (fun (_:Word)(a:Bundle)=>checkS v a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2):=by
    rcases v with ⟨⟨b,i|i|i|i⟩,v⟩ <;> cases b
    all_goals first| exact Kn.fix _ |
        exact fetchK Kn.next.right.left i Kn.first.left Kn.first.right.left Kn.next.left v
lemma D_K(v:Token):
   Kn (fun (_:Word)(a:Bundle)=>checkD v a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2):=by
    rcases v with ⟨⟨b,i|i|i|i⟩,v⟩ <;> cases b <;> first| exact Kn.fix _ |
       exact fetchK Kn.next.right.right.left i Kn.first.left Kn.first.right.right Kn.next.left v

lemma A_K(v:Token):
   Kn (fun (_:Word)(a:Bundle)=> arch v a.1.1 a.1.2.1 a.1.2.2 a.2.2):=by
   have hz:Kn (fun (_:Word)(a:Bundle)=>a.2.2):=Kn.next.right
   rcases v with ⟨⟨b,i|i|i|i⟩,v⟩ <;> cases b
   · exact hz
   · exact (zoomK hz.left i Kn.first.left Kn.first.right.left v).tuple hz.right
   · exact hz
   · exact hz.left.tuple
                     ((zoomK hz.right.left i Kn.first.left Kn.first.right.right v).tuple hz.right.right)
   · exact hz
   · exact hz.left.tuple (hz.right.left.tuple (bareK hz.right.right i Kn.first.left))
   · exact hz
   · exact hz
lemma tossed(b:Bool)(v) : Kn (tossR b v):= by
   cases b
   · exact Kn.tuple (D_K v) (A_K v)
   · exact Kn.tuple (S_K v) (A_K v)

abbrev rad:=Fintype.card Token
lemma rad_pos:0 < rad:= Fintype.card_pos
def number : Fin rad≃Token := (Fintype.equivFin Token).symm
def mark (i:ℕ):Token:=number ⟨i%rad,Nat.mod_lt _ rad_pos⟩

lemma mintK {α β} [Wire α][Wire β](f:Token→ PT α β) (h:∀ v,Kn (f v))
   (k:PT α ℕ)(hp:Kn k):Kn (fun x a=> f (mark (k x a)) x a):= by
  let u(v:Fin rad):= v.val
  let m:Fin rad := ⟨0,rad_pos⟩
  classical
  have he (s: ℕ):
    Kn (fun x a=> let n:= (k x a)%rad
                  if n < s then f (mark n) x a else f (mark 0) x a):=by
     induction s with
     | zero=> simpa using h (mark 0)
     | succ s ih =>
       convert ((hp.mod (Kn.fix rad)).cond_eq (Kn.fix s) (h (mark s)) ih) using 1
       all_goals try with_reducible_and_instances rfl
       ext x a
       dsimp only
       generalize k x a % rad=n
       by_cases he:n=s
       · subst s
         rw [ite_eq_left (by omega),ite_eq_left rfl]
       rw [ite_eq_right he]
       by_cases ht:n < s
       · rw [ite_eq_left (by omega),ite_eq_left ht]
       rw [ite_eq_right (by omega),ite_eq_right ht]
  have ht (v):v%rad < rad:=Nat.mod_lt v rad_pos
  convert he rad using 1
  all_goals try with_reducible_and_instances rfl
  ext x a
  dsimp only
  rw [ite_eq_left (ht _)]
  simp only [mark,Nat.mod_mod]

def queue : (l c:ℕ) → Paths Atom l×Paths Roller l
   | 0,_=>((),())
   | l+1,c=>
     let u:=mark c
     let v:=queue l (c/rad)
     ((u.1,v.1),(u.2,v.2))

end
end Print
end ExactDerandomization.Grain

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

abbrev Guide:= (ℕ×ℕ×ℕ)×ℕ
abbrev MapState:=ℕ×Bool×Issue

def goon (b:Bool ) (x:Word ) (a:Guide × MapState):MapState :=
   let t:= tossR b (mark a.2.1) x (a.1.1,a.1.2,a.2.2.2)
   (a.2.1/rad, a.2.2.1 && t.1, t.2)

lemma goonK (b):Kn (goon b):=by
   let f (v:Token ) (x:Word ) (a:Guide×MapState):=
       tossR b v x (a.1.1,a.1.2,a.2.2.2)
   have hp(v):Kn (f v):= (tossed b v).comp (Kn.first.left.tuple
                                       (Kn.first.right.tuple Kn.next.right.right))
   have he:=mintK f hp _ Kn.next.left
   exact (Kn.next.left.div (Kn.fix rad)).tuple ((both Kn.next.right.left he.left).tuple he.right)

abbrev Lap:=Guide × MapState × ℕ
def capz (a:Lap) :ℕ:=
   bead a.2.1.1 (bead 1 (pages a.1.1.1))
lemma capzK:Kn (fun (_:Word ) (a:Lap)=>capz a):=by
   have h1:= (Kn.first (α:=Guide ) (β:=MapState×ℕ)).left.left
   have he:= pagesK h1
   have hz:= Kn.wash.comp ((Kn.fix (1:ℕ)).tuple he)
   exact Kn.wash.comp (Kn.next.left.left.tuple hz)
def spin (b:Bool ) (x:Word ) (a:Lap):MapState:=
   let L:=capz a
   dec (forNat (fun _ (v:ℕ)=> min L (enc (goon b x (a.1,dec v))))
        (min L (enc a.2.1)) a.2.2)

lemma spinK (b):Kn (spin b):=by
   let f:PT (Lap×ℕ×ℕ) ℕ:=fun x a=>min (capz a.1) (enc (goon b x (a.1.1,dec a.2.2)))
   have ht := Kn.stroll f _ _ _ ((capzK.comp Kn.first).small
       (Kn.wash.comp ((goonK b).comp (Kn.first.left.tuple (Kn.unpack.comp Kn.next.right)))))
          (Kn.next (α:=Guide ) (β:=MapState×ℕ)).right
          (capzK.small (Kn.wash.comp Kn.next.left)) capzK (by
             intro x a j _
             cases j <;> exact min_le_left _ _)
   exact Kn.unpack.comp ht

variable {n:ℕ}[Fact n.Prime]

def scoreQ (b:Bool ) (k j x:ℕ) :
       {l:ℕ}→Paths Atom l → Paths Roller l→ Env n 0→ Bool
   | 0,_,_,_=>true
   | _+1,(t,a),(v,w),s=>
      (if b then checkS (t,v) n k j x (issued s) else checkD (t,v) n k j x (issued s)) &&
                   scoreQ b k j x a w (rol k j (d:=0 ) (w:=0) le_rfl t v s)

def stepout (n k j l a:ℕ ) (s:Issue):Issue:= (spin true [] (((n,k,j),0),(a,true,s),l)).2.2
def touched (b:Bool ) (n k j i l a:ℕ ) (s:Issue):Bool:=
                         (spin b [] (((n,k,j),i),(a,true,s),l)).2.1

lemma stepK {α} [Wire α]{n k j l c :PT α ℕ}{s:PT α Issue}
   (hn:Kn n ) (hk:Kn k ) (hj:Kn j ) (hl:Kn l ) (hc:Kn c ) (hs:Kn s):
   Kn (fun x a=>stepout (n x a ) (k x a ) (j x a ) (l x a ) (c x a ) (s x a)) :=
   ((spinK true).comp (((hn.tuple (hk.tuple hj)).tuple (Kn.fix 0)).tuple
                                      ((hc.tuple ((Kn.fix _).tuple hs)).tuple hl))).right.right
lemma touchedK {α} [Wire α]{n k j i l c:PT α ℕ}{s:PT α Issue}
   (b ) (hn:Kn n ) (hk:Kn k ) (hj:Kn j ) (hi:Kn i ) (hl:Kn l ) (hc:Kn c ) (hs:Kn s):
   Kn (fun x a=> touched b (n x a ) (k x a ) (j x a ) (i x a ) (l x a ) (c x a ) (s x a)):=
   ((spinK b).comp (((hn.tuple (hk.tuple hj)).tuple hi).tuple
                                      ((hc.tuple ((Kn.fix _).tuple hs)).tuple hl))).right.left

end
end Print
end ExactDerandomization.Grain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_SparseRows
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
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

/-- A row with bounded ports and virtual baseline. -/
structure Depot where
    S:Domain
    y:Blob
    n:ℕ
    tag:ℕ→ℕ
    pos:ℕ→ℕ
namespace Depot
noncomputable section
variable (p:Depot)
abbrev live(i:ℕ):Prop:=p.tag i≠0
def space:= (range p.n).filter p.live
def qpoint(i:ℕ):Pt:= if p.live i then p.y.ts (p.pos i) else line p.y.base
structure Trust:Prop where
    hp:0  ≤  p.y.base
    card0:∀ i,p.live i→ i < p.n
    into:∀ i,p.live i→ p.pos i∈ p.S
    uniq:∀ i j,p.live i→p.live j→p.pos i=p.pos j→i=j
    off:∀ i∈p.S,(∀ j,p.live j→p.pos j≠i) → p.y.ts i=line p.y.base
namespace Trust
variable {p:Depot}(h:p.Trust)
include h

abbrev coast (p:Depot) (K:ℕ) :=
       max (rank (range p.n) (fun i=> (p.qpoint i).1) K) p.y.base

structure ColorF (p:Depot) where
    tau:ℝ
    K:ℕ
    kth:ℝ
    pts:ℕ → ℝ
open scoped Classical
def ColorF.mapG (p:Depot)(c: ColorF p):Blob.Guess:=
    ⟨fun i=> if h:∃ j,p.live j ∧ p.pos j=i then c.pts (Classical.choose h) else (p.y.ts i).1,c.kth⟩
variable {z:ColorF p}
def GoodS(c:ColorF p):= (∀ i,p.live i→|(p.qpoint i).1 - c.pts i|  ≤  c.tau/10000)∧ |coast p c.K-c.kth|  ≤  c.tau/10000
def ColorF.hoot (p:Depot)(v:ColorF p) (b:Bool)(i:ℕ):Prop:=p.live i ∧
   if b then v.tau/5 < v.pts i ∧ v.kth < v.tau*(15/1000) else
             5*v.tau/12 < v.pts i ∧ v.kth < v.tau*(35/10000)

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
structure Cage where
     m: ℕ
     k:ℕ
     powe: ℕ
     lo:ℕ
     kn:Knob
     base:Cog
     ask : Cog
     partR : Bool → Cog
     theta:Cub ℕ Coin
     nest:Bool→ Lyric→Lyric→ Lyric → Lyric
     root : Bool → ℕ

namespace Cage
variable (p:Cage)
abbrev firstC(b:Bool):Lyric:=.use p.powe (p.partR b)
abbrev fellow (k:Cub ℕ ℕ):Branch:=⟨⟨_,Kn.fix p.m⟩,⟨_,stairK true⟩,k,p.m+2⟩
abbrev relay0:=p.fellow ⟨_,Kn.fix p.k⟩
abbrev crown:Lyric:= Lu.sup (.use p.powe p.base) (.heap false p.relay0 (p.firstC true))
abbrev figure (b:Bool):Lyric:=p.nest b (p.firstC true) p.crown (p.firstC false)

variable (s: Seats) (d:Depot)(θ:ℝ)(o:Bool→Trio) (c T:ℕ)
/-- birth chamber precondition -/
structure Ink : Prop where
     ok:d.Trust
     align:s.stable p.kn
     goodF : ∀ i j, (film s i j).stable (campk p.kn)
     hi:s.d=1
     mp:d.n=p.m
     hc:4 ≤ c
     expire:Live s.head p.kn T
     θp : (massB p.lo s.d)⁻¹  ≤  θ/20000
     θq : ∀ i,(p.theta.f s.l.x (film s i 0).info).v=θ
     get:∀ i<p.m,(film s i 0).rite c p.ask (d.tag i) ∧ Punct s.head c (d.tag i)
     srcT :∀ i,i=0∨i<p.m → (film s i 0).band c T p.powe p.base d.y.base
     hues :∀ i<p.m,∀ b,(film s i 0).band c T p.powe (p.partR b) (sideq (d.qpoint i) b)
     seats0:∀ b,(p.figure b).weight=p.root b
     composition :∀ {i} (_:i<p.m),d.live i→ ∀ b,
          Chor (campk p.kn) c T (film s i 0) (p.firstC true) (d.y.ts (d.pos i)).1 →
          Chor (campk p.kn) c T (film s i 0) p.crown (d.y.rk d.S p.k) →
          Chor (campk p.kn) c T (film s i 0) (p.firstC false) (d.y.ts (d.pos i)).2 →
          Chor (campk p.kn) c T (film s i 0) (p.figure b) (d.y.val d.S p.k (o b) (d.pos i))

abbrev ratioX (b f:Bool):Coin:=
    if b then if f then Coin.place 1 5 else Coin.place 15 1000 else
      if f then Coin.place 5 12 else Coin.place 35 10000
def probeX (b f:Bool)(x:Word)(a:ℕ×Coin):ℕ:=
   let k:=Coin.mult (p.theta.f x a.1) (ratioX b f)
   if (if f then Coin.low a.2 k else Coin.low k a.2) then 0 else 1
lemma probeK (b f):Kn (p.probeX b f):=by
    have ht:Kn (fun x (a:ℕ×Coin)=>Coin.mult (p.theta.f x a.1) (ratioX b f)):=
                                  Coin.multK (p.theta.runs.comp Kn.first) (Kn.fix _)
    cases f
    · exact ((Coin.lowerK ht Kn.next).cond (Kn.fix 0) (Kn.fix 1))
    exact ((Coin.lowerK Kn.next (Coin.multK (p.theta.runs.comp Kn.first)
                                        (Kn.fix _))).cond (Kn.fix 0) (Kn.fix 1))
abbrev realkey(f:Bool):Lyric:= if f then p.firstC true else p.crown
abbrev pin (p:Cage)(f:Bool):=Reed.Test.draw (p.realkey f) p.lo
def badge0 (b f:Bool):Badge:=
   let k:=campk p.kn
   let u:=p.realkey f
   ⟨u.choir k,k,u.weight,p.pin f,⟨_,p.probeK b f⟩⟩

abbrev Peer(f:Bool):= Test.extra (p.realkey f) p.lo
abbrev gauge (f:Bool)(c:ℕ):= (Test.seatC (p.realkey f) c)
abbrev goodz (c:ℕ):= c + p.m + 8
abbrev tolls (f:Bool)(c:ℕ):= (p.badge0 false f).tariff (p.gauge f c)
abbrev OutC(c:ℕ) :=p.goodz c+p.tolls false c+p.tolls true c

def voice (p:Cage)(b:Bool) := Cargo.choose
        (transformed ⟨_,centerK⟩ (p.badge0 b false).check)
        Seats.nothingX (Cargo.choose (p.badge0 b true).check Seats.nothingX p.ask)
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

structure Ballot where
    wt : ColorF d
def Game (_:Cage)(d:Depot)(u:Ballot d)(b:Bool)(i:ℕ):ℕ:= if ColorF.hoot d u.wt b i then d.tag i else 0
def shaft (b:Bool):Seek:=⟨p.fellow leftQ,p.voice b⟩
abbrev belt (b:Bool):Cog:=(p.shaft b).latch
abbrev valN(p:Cage)(d:Depot)(u:Ballot d)(b:Bool)(i:ℕ):ℕ:=(Seek.relief (Game p _ u b) i p.m).2

structure Style(u:Ballot d):Prop where
   rightP:u.wt.K=p.k
   height:u.wt.tau=θ
   legally: GoodS u.wt
   serve:∀ i<p.m,∀ b,(film s i 0).rite (p.OutC c) (p.voice b) (Game p d u b i)∧
                                                Punct s.head (p.OutC c) (Game p d u b i)
namespace Ink
variable {p s d θ o c T}(h:Ink p s d θ o c T)
include h

abbrev prepare(p:Cage):=p.Peer false+p.Peer true

abbrev voteC(p:Cage)(c:ℕ):=16*(16*p.OutC c)

end Ink

namespace Style
variable {p s d θ c u}(h:Style p s d θ c u)
include h

abbrev child(p:Cage)(d:Depot)(u:Ballot d)(b:Bool)(i:ℕ):ℕ:=Relay.mark (valN p _ u b i)
def listed(p:Cage)(d:Depot)(u:Ballot d)(b:Bool)(i:ℕ):Prop:= valN p d u b i≠0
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
abbrev zbase (b:Bool):Lyric:= Lu.son 0 (p.root b)
abbrev rearmM(x:Word)(i:History):ℕ:= stairs true x (i.1,Relay.mark i.2)
lemma rearmK : Kn rearmM:= (stairK true).comp (Kn.first.tuple (((Kn.unpack (α:=History)).comp Kn.next).left))
abbrev fruit (b:Bool) :=let v:=campk p.kn
                         let q:=p.belt b
                         Cargo.choose q ((p.zbase b).choir v)
                           (Cargo.combine q ((p.figure b).choir v) ⟨_,rearmK⟩)
abbrev exitP (c:ℕ)(b:Bool):= (p.figure b).cost c
abbrev lastP (c:ℕ):= voteC p c+200+p.exitP c true+p.exitP c false
abbrev totalG(c:ℕ):=4*p.lastP c
abbrev skyG:=prepare p+(p.figure true).tail+(p.figure false).tail

abbrev spice (p:Cage)(d:Depot)(i:ℕ)(o:Bool→Trio)(b:Bool) (u:Ballot d):ℝ:=
    if valN p d u b i=0 then 0 else d.y.val d.S p.k (o b) (d.pos (Style.child p d u b i))

structure Harvest (u:Ballot d):Prop where
    style:Style p s d θ c u
    budget:1 ≤ p.totalG c
    stem :∀ i b, (film s i 0).rite (p.totalG c) (p.belt b) (valN p d u b i) ∧
                                       Punct s.head (p.totalG c) (valN p d u b i)
    song:∀ i b H,H+p.skyG*s.d  ≤  T→
                (film s i 0).band (p.totalG c) H (p.root b) (p.fruit b) (spice p d i o b u)

end
end ExactDerandomization.Stem.Cage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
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
abbrev ID := ℕ × ℕ × ℕ×ℕ
abbrev ChoiceX:= ℕ × ℕ × Bool
abbrev Scout := ID×ChoiceX
abbrev ClockH := ℕ×ℕ
abbrev Crt := ℕ × ClockH × Scout × ℕ
variable {α} [Wire α]

namespace Age
abbrev MV (a:Crt) := a.2.1.1
abbrev g (a:Crt):=a.2.1.2
abbrev styx (a:Crt):=a.2.2.1
abbrev env (a:Crt):=a.2.2.2
abbrev L (n:ℕ):= n.log2+1
abbrev gap (n j:ℕ):=2^(L n-1-j)
def Brole (i:ℕ):Prop:= i  ≤  5
instance roleD (i:ℕ):Decidable (Brole i):=by unfold Brole; infer_instance

abbrev Period (n i:ℕ):= if Brole i then L n else 1
abbrev slackT (n i j:ℕ):=if Brole i then gap n j else 1
def weight (n i j:ℕ):ℕ:=128*(n+1)-(64-i)*slackT n i j
def act (a:Crt):ℕ := weight (MV a) a.1 (g a)
def due (a:Crt):ℕ:= slackT (MV a) a.1 (g a)
lemma gap_pos (n j): 1 ≤ gap n j:=Nat.one_le_pow _ _ (by omega)
lemma gap_le (n j):gap n j ≤  n+1:=by
    by_cases ht:n=0
    · subst n; simp [gap,L]
    have he:= Nat.log2_self_le ht
    apply le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (show _  ≤  n.log2 by unfold L; omega))
                (le_trans he (by omega))
lemma pace (n i j): 1 ≤  slackT n i j ∧ slackT n i j  ≤  n+1:=by
    unfold slackT; split
    · exact ⟨gap_pos ..,gap_le ..⟩
    omega
lemma weights (n i j):64*(n+1) ≤ weight n i j ∧ weight n i j+(64-i)*slackT n i j=128*(n+1):=by
    have hg:=(pace n i j).2
    have he:(64-i)*slackT n i j ≤  64*(n+1):=Nat.mul_le_mul (by omega) hg
    unfold weight; omega
lemma well (a:Crt):1  ≤  due a∧ due a ≤  act a:= by
   have h:=pace (MV a) a.1 (g a)
   have he := weights (MV a) a.1 (g a)
   exact ⟨h.1,h.2.trans (le_trans (by omega) he.1)⟩

lemma sooner {n a i j k:ℕ} (hi:slackT n a i=slackT n j k) (he:a<j) (hk:j ≤ 64):
    weight n a i+slackT n j k ≤ weight n j k := by
   have h1:=(weights n a i).2
   rw [hi] at h1
   have h2:=(weights n j k).2
   have ht:64-j+1  ≤  64-a:=by omega
   nlinarith [Nat.mul_le_mul_right (slackT n j k) ht]

lemma LB (n:PT α ℕ)(h:Kn n): Kn (fun x a=> L (n x a)):=h.bl
lemma gapK {n i:PT α ℕ}(h:Kn n)(g:Kn i):Kn (fun x a=>gap (n x a) (i x a)):=by
    convert Kn.cap h.succ (Kn.fix 2) (((LB n h).pred).sub g) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; exact (min_eq_right (gap_le (n x a) (i x a))).symm
lemma slackK {n i j:PT α ℕ}(h:Kn n)(e:Kn i)(hk:Kn j):Kn (fun x a=>slackT (n x a) (i x a) (j x a)):=
    e.cond_le (Kn.fix 5) (gapK h hk) (Kn.fix _)
lemma actK {v:PT α Crt}(h:Kn v):Kn (fun x a=>act (v x a)) :=
     let n:=h.right.left.left
     let e:=h.left
     (((Kn.fix 128).times n.succ).sub (((Kn.fix 64).sub e).times (slackK n e h.right.left.right)))

def W (q:ℕ):ℕ:= if q=0 then 1 else act (dec q)
def D (q:ℕ):ℕ:= if q=0 then 1 else due (dec q)
lemma WK:Kn (fun (_:Word) (a:ℕ)=> W a):= Kn.identity.cond_eq (Kn.fix _) (Kn.fix _) (actK Kn.unpack)
lemma DK:Kn (fun (_:Word) (a:ℕ)=> D a):= Kn.identity.cond_eq (Kn.fix _) (Kn.fix _)
                       (slackK (Kn.unpack (α:=Crt)).right.left.left (Kn.unpack (α:=Crt)).left
                                           (Kn.unpack (α:=Crt)).right.left.right)
lemma cpos (x:Crt): enc x ≠0:=ne_of_gt (lt_trans Nat.zero_lt_one (cord_fine _ _).2.2)
@[simp] lemma WI (x:Crt): W (enc x)=act x:=by simp [W,cpos]
@[simp] lemma DI (x:Crt): D (enc x)=due x:=by simp [D,cpos]
end Age
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage

namespace Foil
abbrev kit (p:ℕ)(j:ℕ×ℕ)(q:Scout)(x:ℕ):Crt:=(p,j,q,x)
def aspect (a:ℕ×ℕ) : Kind :=
     if a.1=0 then .chip else if a.1=1 then .slot a.2 else if a.1=2 then .echo true a.2
     else if a.1=3 then .echo false a.2 else .score a.2
def shaped : Kind→ℕ×ℕ
     | .chip=>(0,0)
     | .slot b=>(1,b)
     | .echo true b=>(2,b)
     | .echo false b=>(3,b)
     | .score b=>(4,b)
abbrev dataR (p:Scout):= (p.2.1,p.2.2.1)
def claim (p:Scout):Quest :=
     let z:=p.1
     ⟨z.1,z.2.1,z.2.2.1,z.2.2.2,aspect (dataR p),p.2.2.2⟩
def bitR (p:Quest):Scout:=
     let b:=shaped p.tag
     ((p.i,p.u,p.a,p.t),b.1,b.2,p.main)
def gaze (p:Scout):Peek := ⟨p.1.1,p.1.2.1,
                           if p.2.1=5 then none else some p.2.2.1⟩
def bitV (p:Peek):Scout:=
     ((p.i,p.u,0,0),(if p.ask=none then 5 else 6),p.ask.getD 0,false)
@[simp] lemma recovery (q:Quest): claim (bitR q)=q:=by
     cases q with | mk i u a t s b => cases s <;> first | rfl| (rename_i b' n; cases b'; rfl;rfl)
@[simp] lemma recovered (q:Peek): gaze (bitV q)=q:=by cases q with
                                                    | mk i u k=> cases k <;> rfl

def faceR (p:Scout):Prop:= p.2.1 < 5∧ (p.2.1 ≠ 0∨p.2.2.1=0)
def faceV (p:Scout):Prop:=
    ((p.2.1=5∧p.2.2.1=0)∨p.2.1=6)∧p.1.2.2.1=0∧p.1.2.2.2=0∧p.2.2.2=false
lemma rightR (q:Quest):faceR (bitR q):=by
     cases h:q.tag
     · simp [faceR,bitR,h,shaped]
     · simp [faceR,bitR,h,shaped]
     · next b i=> cases b <;> simp [faceR,bitR,h,shaped]
     simp [faceR,bitR,h,shaped]
lemma solely {p:Scout}(h:faceR p):¬ faceV p:=by unfold faceR faceV at *; omega

noncomputable section
variable (w:Wares)
def testR (M L H:ℕ)(q:Scout) : Prop :=
     let p:=claim q
     p.i ≤ L ∧ p.i  ≤ p.u ∧ p.a ≤ p.t ∧ p.u+M ≤ H ∧ p.t+M  ≤ H∧ p.tag.sane w.p p.i p.a
def testV (M L H:ℕ)(q:Scout) : Prop :=
     let p:= gaze q
     p.i  ≤  L∧ p.i  ≤  p.u ∧ p.u+M  ≤ H ∧ match p.ask with | none=>True|some j=>p.i=p.u∧j<w.p.T
def operateR (M:ℕ)(s:Scout):Prop:=
     let q:=claim s
     2*q.a+2*q.u+w.A0*(1+coreR w.p q.i+q.tag.depth w.p+(if q.main then 1 else 0)) < M/8
def operateV (M:ℕ)(s:Scout):Prop:=
     let q:=gaze s
     2*q.i+2*q.u+w.A0*(1+coreR w.p q.i+(match q.ask with| none=>0|some k=>12+6*k)) < M/8

def delta0 (p:Scout):Prop:=p.2.1=2 ∨ p.2.1=3
def redV (p:Scout):Prop:=p.2.1=4∧p.2.2.2=true
def Bob (i m:ℕ) (s:Scout):Prop:= ((1  ≤  i∧i  ≤  4) ∨ (9  ≤  i∧i  ≤  11) ∨ (i=13∧delta0 s))∧operateR w m s
def rowUnit(i m:ℕ)(s:Scout):Prop:= faceR s ∧ (Bob w i m s∨
                (i=12∧delta0 s)∨i=14∨i=15∨(i=16∧redV s))
def vecUnit(i m:ℕ)(s:Scout):Prop:=faceV s ∧ ((i=5∧operateV w m s)∨i=17)
def permit (B n:ℕ)(v:Crt):Prop:=
    let u:=v.2.1.1
    let g:= Age.g v
    let s:= Age.styx v
    let H:=w.ceiling B
    Print.publish n (Age.env v)=true ∧
    u ≤ w.top B ∧ g<Age.Period u v.1 ∧
          (rowUnit w v.1 u s∧testR w u B H s∨vecUnit w v.1 u s∧testV w u B H s)
end
end Foil
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
noncomputable section
variable {α β} [Wire α] [Wire β]
def GK (p:PT α Prop) := ∃ f:PT α Bool, Kn f ∧ ∀ x a, f x a=true ↔ p x a
namespace GK
variable {p q:PT α Prop}
lemma orG (h:GK p)(e:GK q):GK (fun x a=> p x a ∨ q x a):=by
    obtain ⟨f,h,ht⟩:=h; obtain ⟨g,k,hg⟩:=e
    exact ⟨_,h.cond (Kn.fix true) k,fun x a=> by dsimp only; rw [← ht,← hg]; cases f x a <;> simp⟩
lemma andG (h:GK p)(e:GK q):GK (fun x a=> p x a ∧ q x a):=by
    obtain ⟨f,h,ht⟩:=h; obtain ⟨g,k,hg⟩:=e
    exact ⟨_, Print.both h k,fun x a=> by simp [ht,hg]⟩
lemma notG (h:GK p):GK (fun x a=>¬p x a):=by
    obtain ⟨f,h,ht⟩:=h; exact ⟨_,Kn.bneg _ h,fun x a=>by dsimp only; rw [← ht]; cases f x a <;> simp⟩
lemma forth {f:PT α Bool}(h:Kn f):GK (fun x a=> f x a=true):=⟨f,h,fun _ _=>Iff.rfl⟩
lemma backG {f:PT α Bool}(h:Kn f):GK (fun x a=> f x a=false):=by
    convert (forth h).notG using 1 <;> first | (with_reducible_and_instances rfl) | (ext x a; cases f x a <;> simp)
lemma decideK (h:GK p)[∀ x a,Decidable (p x a)] :Kn (fun x a=> decide (p x a)):=by
    obtain ⟨f,h,ht⟩:=h; convert h using 1; ext x a; apply Bool.eq_iff_iff.2; rw [decide_eq_true_eq,ht]
lemma ofdec {p:PT α Prop}[∀ x a,Decidable (p x a)]
    (h:Kn (fun x a=>decide (p x a))):GK p:= ⟨_,h,fun x a=>by simp⟩
variable {f g:PT α ℕ}
lemma eqG (h:Kn f)(e:Kn g):GK (fun x a=> f x a=g x a):=ofdec (h.eq e)
lemma ltG (h:Kn f)(e:Kn g):GK (fun x a=> f x a<g x a):= ofdec (h.lt e)
lemma leG (h:Kn f)(e:Kn g):GK (fun x a=>f x a ≤ g x a):= ofdec (h.le e)
lemma ifG (h:GK p)(e:GK q) {f g: PT α ℕ}(ht:Kn f)(hs:Kn g):
       GK (fun x a=>if f x a=g x a then p x a else q x a):=by
    have he:=eqG ht hs
    convert orG (he.andG h) (he.notG.andG e) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; split <;> simp_all
end GK

namespace Foil
open GK
variable {p:PT α Scout}
lemma faceRK (h:Kn p): GK (fun x a=>faceR (p x a)):=
    let c:=h.right.left
    andG (ltG c (Kn.fix _)) ((notG (eqG c (Kn.fix _))).orG (eqG h.right.right.left (Kn.fix _)))
lemma faceVK (h:Kn p): GK (fun x a=> faceV (p x a)):=
    let c:=h.right.left
    let g:=h.left.right.right
    (((eqG c (Kn.fix _)).andG (eqG h.right.right.left (Kn.fix _))).orG (eqG c (Kn.fix _))).andG
       ((eqG g.left (Kn.fix _)).andG ((eqG g.right (Kn.fix _)).andG (backG h.right.right.right)))

variable {t H M:PT α ℕ}(w:Wares)
lemma testRK (h:Kn p)(he:Kn M)(hr:Kn t)(hv:Kn H):GK (fun x a=> testR w (M x a) (t x a) (H x a) (p x a)):=by
   let i:=h.left.left
   let u:=h.left.right.left
   let j:=h.left.right.right.left
   let k:=h.left.right.right.right
   let v:=h.right.left
   let z:=h.right.right.left
   let e:= leG i (j.add (Kn.fix (pad w.p)))
   let f:= andG (eqG i j) (ltG z (Kn.fix w.p.T))
   let E:= ifG e (ifG (e.andG (ltG z (Kn.fix w.p.M))) (ifG f (ifG f f v (Kn.fix 3)) v (Kn.fix 2)) v
                                (Kn.fix 1)) v (Kn.fix 0)
   let R:= (leG i hr).andG ((leG i u).andG ((leG j k).andG ((leG (u.add he) hv).andG
                                                               ((leG (k.add he) hv).andG E))))
   convert R using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; unfold testR claim aspect
   repeat' first | split | rfl

lemma testVK (h:Kn p)(he:Kn M)(hr:Kn t)(hv:Kn H):GK (fun x a=> testV w (M x a) (t x a) (H x a) (p x a)):=by
   let i:=h.left.left
   let u:=h.left.right.left
   let v:=h.right.left
   let f:= (eqG i u).andG (ltG h.right.right.left (Kn.fix w.p.T))
   have ht:GK (fun (_:Word) (_:α)=>True):=⟨_,Kn.fix true,by simp⟩
   convert (leG i hr).andG ((leG i u).andG ((leG (u.add he) hv).andG (ifG ht f v (Kn.fix 5)))) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; unfold testV gaze; split <;> simp_all
lemma coreK {u:PT α ℕ}(h:Kn u):Kn (fun x a=> coreR w.p (u x a)):= (Kn.fix _).times h

lemma heightK (h:Kn p):
    Kn (fun x a=> (claim (p x a)).tag.depth w.p) := by
   let c:=h.right.left
   let v:= h.right.right.left
   unfold claim; dsimp only
   have hu(c i:ℕ): Kn (fun x a=> c+i*(p x a).2.2.1):= (Kn.fix _).add ((Kn.fix _).times v)
   convert c.cond_eq (Kn.fix 0) (Kn.fix 3) (c.cond_eq (Kn.fix 1) (Kn.fix (20+8*w.p.T))
                       (c.cond_eq (Kn.fix 2) (hu 13 6) (c.cond_eq (Kn.fix 3) (hu (16+6*w.p.T) 2) (hu 10 6))))
           using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; simp only [aspect]
   split
   · next h=> simp [Kind.depth]
   next h0=> split
             · next h=>simp [Kind.depth]
             next h1=> split
                       · next h=>simp [Kind.depth]
                       next h2=> split
                                 · next h=>simp [Kind.depth]
                                 next h=>simp [Kind.depth]

theorem XrankK {u g j h e :PT α ℕ}(hi:Kn u)(hc:Kn g)(hh:Kn j)(ht:Kn h)(hz:Kn e):
     Kn (fun x a=> 2*(j x a)+2*(g x a)+w.A0*(1+coreR w.p (u x a)+h x a+e x a)):=
   let m:Kn (fun (_:Word)(_a:α)=>(2:ℕ)):= Kn.fix 2
   ((m.times hh).add (m.times hc)).add ((Kn.fix _).times ((((Kn.fix 1).add (coreK w hi)).add ht).add hz))
lemma onRK (h:Kn p)(he:Kn M):GK (fun x a=> operateR w (M x a) (p x a)):=
   ltG (XrankK w h.left.left h.left.right.left h.left.right.right.left (heightK w h)
                       (h.right.right.right.cond (Kn.fix _) (Kn.fix _))) (he.div (Kn.fix 8))
lemma onVK (h:Kn p)(he:Kn M):GK (fun x a=> operateV w (M x a) (p x a)):=by
   let i:= h.left.left
   let z:= h.right.left.cond_eq (Kn.fix 5) (Kn.fix 0) ((Kn.fix 12).add ((Kn.fix 6).times h.right.right.left))
   convert ltG (XrankK w i h.left.right.left i z (Kn.fix 0)) (he.div (Kn.fix 8)) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; unfold operateV gaze; split <;> simp_all
lemma bobG (h:Kn p)(he:Kn M){u:PT α ℕ}(hz:Kn u):
    GK (fun x a=> rowUnit w (u x a) (M x a) (p x a)):=
    let v:=h.right.left
    let e:= (eqG v (Kn.fix 2)).orG (eqG v (Kn.fix 3))
    let i:=((leG (Kn.fix _) hz).andG (leG hz (Kn.fix _))).orG
               (((leG (Kn.fix _) hz).andG (leG hz (Kn.fix _))).orG ((eqG hz (Kn.fix _)).andG e))
    andG (faceRK h) ((i.andG (onRK w h he)).orG (((eqG hz (Kn.fix _)).andG e).orG
                          ((eqG hz (Kn.fix _)).orG ((eqG hz (Kn.fix _)).orG ((eqG hz (Kn.fix _)).andG
                                    ((eqG v (Kn.fix 4)).andG (forth h.right.right.right)))))))
lemma topK {t:PT α ℕ}(hr:Kn t): Kn (fun x a=> w.top (t x a)):=by
   have h := (Kn.fix w.A0).times ((Kn.fix 1).add (coreK w hr))
   exact (Kn.fix 8).times (((((Kn.fix 4).times hr).add h).add ((Kn.fix (1+w.p.M)).times hr)).add
                                                      ((Kn.fix 2).times hr))
lemma roofK {t:PT α ℕ}(hr:Kn t): Kn (fun x a=> w.ceiling (t x a)):= by
   exact (((topK w hr).add hr).add ((Kn.fix (1+w.p.M)).times hr)).add (Kn.fix 1)
lemma permitted {B n:PT α ℕ} {t:PT α Crt}(hp:Kn t)(hb:Kn B)(hn:Kn n):
    GK (fun x a=> permit w (B x a) (n x a) (t x a)):=by
   let i:=hp.left
   let v:= hp.right
   let u:=v.right.left
   let k:=v.left.left
   exact (forth (Print.pubK hn v.right.right)).andG
          ((leG k (topK w hb)).andG
            ((ltG v.left.right (i.cond_le (Kn.fix 5) (k.bl) (Kn.fix 1))).andG
             (((bobG w u k i).andG (testRK w u k hb (roofK w hb))).orG
               (((faceVK u).andG (((eqG i (Kn.fix 5)).andG (onVK w u k)).orG (eqG i (Kn.fix 17)))).andG
                              (testVK w u k hb (roofK w hb))))))
end Foil
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
open Foil Age
noncomputable section
variable {q w h:ℕ}(r:Rock q w h)
namespace Moon

/-- Live structure prices and hyperparameters selected before running the program. -/
structure Tags where
    e:ℕ
    A:ℕ
    slope:ℕ
    extra:ℕ
    bonus:ℕ
    payL:ℕ

abbrev M (x:Word):=r.w.top (r.B x)
abbrev planets (x:Word):=128*(M r x+1)
abbrev T (v:Tags)(x):=v.slope*(planets r x+1)+v.extra
lemma Mk {α}[Wire α]:Kn (fun x (_:α)=>M r x):=topK _ r.BKn
abbrev roof (x) := r.w.ceiling (r.B x)
abbrev WaresCap (x) := Print.pages (r.n x)

abbrev hill0 (x) := M r x+roof r x + r.w.p.M + r.w.p.T + 17 + WaresCap r x
abbrev hill (n:ℕ):Scout:= ((n,n,n,n),n,n,true)
abbrev fillA (n:ℕ):Crt:=(n,(n,n),hill n,n)
def topo (x:Word) := enc (fillA (hill0 r x))

section
variable {α}[Wire α]
lemma hillKn:Kn (fun x (_:α)=>hill0 r x):=by
   have hp:= Print.pagesK (r.nKn (α:=α))
   exact (((((Mk r).add (roofK _ r.BKn)).add (Kn.fix _)).add (Kn.fix _)).add (Kn.fix _)).add hp
lemma maxK : Kn (fun x (_:α)=> topo r x):= by
   have hp:= hillKn r (α:=α)
   have hh:=hp.tuple hp
   have he:=hp.tuple (hp.tuple hh); have hz:=hp.tuple (hp.tuple (Kn.fix true))
   exact Kn.wash.comp (hp.tuple (hh.tuple ((he.tuple hz).tuple hp)))

lemma upclock (c:ℕ):Kn (fun x (_:α)=> (2:ℕ)^(planets r x*c)):=by
    have h:∀ x,r.w.top (r.B x) = r.linE (8*r.w.A0)
                          (8*(4+r.w.A0*lag r.w.p +(1+r.w.p.M)+2)) x:=by
         intro x; unfold Wares.top Wares.tolls Wares.density Rock.linE coreR; ring
    let a:=8*r.w.A0; let b:=8*(4+r.w.A0*lag r.w.p+(1+r.w.p.M)+2)
    have he:∀ x,planets r x*c=r.linE (128*(a+1)*c) (128*b*c) x := by
         intro x; unfold planets M; rw [h]; unfold a b Rock.linE; ring
    simp only [he]; exact r.exprKn ..
lemma stationK (v:Tags): Kn (fun x (_:α)=> (2:ℕ)^(T r v x)):=by
    convert ((upclock r (α:=α) v.slope).times (Kn.fix (2^(v.slope+v.extra)))) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a
    rw [← pow_add]; congr 1; unfold T; ring
lemma storageK (v:Tags):
    Kn (fun x (_:α)=> (2:ℕ)^charge v.A (planets r x) (T r v x)):=by
    convert ((stationK r v (α:=α)).power v.A).times (upclock r (v.A*v.A)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; rw [← pow_mul,← pow_add]; congr 1; unfold charge; ring
abbrev Candle := (ℕ×Bool)×(ℕ×ℕ)×(ℕ×ℕ)×ℕ
def capAX(v:Tags)(x:Word):Candle:= ((16,true),(roof r x,roof r x),
                      (r.w.ell * M r x,2^(planets r x*v.e)),WaresCap r x)
def wax (v:Tags)(x:Word) :ℕ:= enc (capAX r v x)
end

end Moon
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
open Foil Age Moon Scheme
noncomputable section
open scoped Classical

namespace Orbit
variable {q w h:ℕ}(r:Rock q w h)

def licensed (x:Word)(v:ℕ):Prop:= v=0 ∨ permit r.w (r.B x) (r.n x) (dec v)∧ enc (dec v:Crt)=v
abbrev post (a o i t:ℕ):ℕ:= bell a (hole o i) t
def opt(q:ℕ):ℕ:= cell (which q)
def posn(q:ℕ):ℕ:= Scheme.inside (which q)
@[simp] lemma optionX(a o i t):opt (post a o i t)=o:=by simp [post,opt,hole,cell]
@[simp] lemma targetX(a o i t):posn (post a o i t)=i:=by simp [post,posn,hole,Scheme.inside]
def omegaQ(o i:ℕ):Prop:= o=0∨ (i=9∧o=3)
def colorQ(o i:ℕ):Prop:= (i=9∧o=4) ∨ (i=14∧o=1)
def taps(i o t:ℕ):Prop:=
       ((i=1∨i=3∨ i=9∨i=14)∧ omegaQ o i ∧ t=0) ∨ colorQ o i

def entitled (v:Tags)(x:Word)(u:ℕ):Prop:=
      let a:= unitK u
      let i:=posn u
      a≠0∧licensed r x a∧u=post a (opt u) i (date u)∧taps (dec a:Crt).1 (opt u) (date u)∧ lb i  ≤  v.e*Age.D a

def paired (v:Tags)(x:Word)(t:History):Prop:=
     let a:= cell t.1
     let z:= t.2
     let i:=Scheme.inside t.1
     t.1=hole a i ∧ if a=0 then i ≤ v.bonus ∧ z  ≤ v.bonus else
         licensed r x a∧ (dec a:Crt).1=12∧ i < r.w.p.K ∧ 1 ≤ z∧ z ≤ At.clim r.w.p
abbrev idx (b:Bool)(i j:ℕ):ℕ:=enc (b,i,j)
def location (b:Bool)(_x:Word)(t:History) := idx b (Scheme.inside t.1) t.2

variable (v:Tags)

open GK
lemma licensedK :GK (licensed r):=by
    have hp := Kn.unpack (α:=Crt)
    exact (eqG Kn.identity (Kn.fix _)).orG ((permitted r.w hp r.BKn r.nKn).andG (eqG (Kn.wash.comp hp) Kn.identity))
lemma entitlementK:GK (entitled r v):= by
    let a:=unitK0
    let j:=tokenK.left
    let Y:=(tokenK.comp j).right
    let o:=cellK.comp Y; let t:= (tokenK.comp Y).right
    let T:=tokenK.right
    let u:=((Kn.unpack (α:=Crt)).comp a).left
    have hl:GK (fun x (b:ℕ)=> licensed r x (unitK b)):=by
       obtain ⟨f,h,hp⟩:= licensedK r; exact ⟨_,h.comp a,fun x b=>hp x (unitK b)⟩
    have hp:=Kn.wash.comp ((Kn.wash.comp (a.tuple (Kn.wash.comp (o.tuple t)))).tuple T)
    have h0 {α} [Wire α] (f:PT α ℕ)(h:Kn f)(i:ℕ):GK (fun x a=> f x a=i):=eqG h (Kn.fix i)
    let A (i):=h0 _ u i; let C (i):=h0 _ o i
    let D:= A 1|>.orG ((A 3).orG ((A 9).orG (A 14)))
    let E:= (C 0).orG ((A 9).andG (C 3))
    let H:= ((A 9).andG (C 4)).orG ((A 14).andG (C 1))
    exact ((eqG a (Kn.fix 0)).notG).andG (hl.andG ((eqG Kn.identity hp).andG
       (((andG D (E.andG (h0 _ T 0))).orG H).andG (leG t.bl ((Kn.fix v.e).times (Age.DK.comp a))))))

lemma pledgeK:GK (paired r v):=by
   have ht:= tokenK.comp (Kn.first (β:=ℕ))
   have hp:=ht.left
   have hz:=Kn.next (α:=ℕ) (β:=ℕ)
   have hl:GK (fun x (a:History)=> licensed r x (cell a.1)):= by
       obtain ⟨f,h,hp'⟩:= licensedK r; exact ⟨_, h.comp hp,fun x b=>hp' x (cell b.1)⟩
   let a:=(leG ht.right (Kn.fix v.bonus)).andG (leG hz (Kn.fix v.bonus))
   have hu:=((Kn.unpack (α:=Crt)).comp hp).left
   let b:= hl.andG ((eqG hu (Kn.fix 12)).andG ((ltG ht.right (Kn.fix r.w.p.K)).andG
                              ((leG (Kn.fix 1) hz).andG (leG hz (Kn.fix (At.clim r.w.p))))))
   exact (eqG Kn.first (Kn.wash.comp ht)).andG (ifG a b hp (Kn.fix 0))

def schedule: Scheme:=
   ⟨⟨_, Age.WK⟩,⟨_, Age.DK⟩,⟨_, GK.decideK (licensedK r)⟩,
     ⟨_, GK.decideK (entitlementK r v)⟩,⟨_, GK.decideK (pledgeK r v)⟩,
     fun b=>⟨location b,Kn.wash.comp ((Kn.fix b).tuple ((tokenK.comp Kn.first).right.tuple Kn.next))⟩,
     ⟨_, storageK r v⟩⟩

lemma licensedW{x a}(he:licensed r x a): Age.W a ≤  planets r x:=by
    rcases he with he|⟨he,hh⟩
    · unfold W; rw [ite_eq_left he]; unfold planets; omega
    rw [←hh,WI]; unfold act weight planets
    have hp : MV (dec a:Crt)  ≤  M r x:= he.2.1
    omega
lemma licensedD{x a}(he:licensed r x a): 1 ≤  Age.D a ∧ Age.D a  ≤ Age.W a:=by
    rcases he with he|⟨he,hh⟩
    · subst a; decide
    rw [← hh,DI,WI]; exact well _
end Orbit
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
abbrev pigmentA (x:Word) : Rod :=⟨r.n x⟩
abbrev qlim (x:Word):ℕ:= 2^(planets r x*v.e)
abbrev tiny :ℕ := r.w.p.K+At.clim r.w.p+v.bonus
def billQ (x:Word):ℕ :=
    let H:=qlim r v x
    let a:=pigmentA r x
    let P:= hole 32 H
    let q:= enc (H,((a.peak,a.peak),wax r v x))
    P+q+idx true (tiny r v) (tiny r v)
def fRock (x:Word):ℕ :=
    let a:= pigmentA r x
    let z:=Dome.glove (a.F,a.M,a.Q) a.peak
    let b:=bell (topo r x) (billQ r v x) (T r v x)
    b+z

def stageC (x:Word) (P:Cog): Dome:=
    let b:=schedule r v
    let B:=b.based x
    { spec:=b, l:=⟨x,P,⟨fRock r v x,fun t=>charge v.slope (B t).w (B t).t⟩,B⟩,
      peak:=r.n x,slope:=v.slope,H:=T r v x }
def field (x:Word) (P:Cog):Cone.ConeX:= ⟨stageC r v x P,topo r x,v.e⟩
def wick (x:Word)(P:Cog): Harp.Wick:=⟨field r v x P,wax r v x⟩
lemma scenic (x:Word) (P:Cog) (he:2 ≤ v.slope): (stageC r v x P).Shape:=by
   let z:=stageC r v x P
   refine ⟨fun _=>rfl,fun _=>rfl,he,?_,?_,?_⟩
   · intro q ha; change decide _=true; change decide (entitled r v x q)=true at ha
     exact decide_eq_true (of_decide_eq_true ha).2.1
   · intro q i ha; change decide _=true; change decide (paired r v x (q,i))=true at ha
     have he0:=(of_decide_eq_true ha).2
     by_cases hm:cell q=0
     · exact decide_eq_true (Or.inl hm)
     rw [ite_eq_right hm] at he0; exact decide_eq_true he0.1
   intro i hi a ha
   have hh:i ≤  z.peak:= Nat.le_of_lt_succ (mem_range.1 hi)
   obtain ⟨h1,h2,h3⟩:=ha
   apply le_trans (bead_mono hh (bead_mono h1.le (bead_mono h2.le h3.le)))
   change Dome.glove ((pigmentA r x).F,(pigmentA r x).M,(pigmentA r x).Q) (r.n x)  ≤  fRock r v x
   exact Nat.le_add_left ..

lemma dawn (x:Word)(P:Cog)(a:ℕ) (he:licensed r x a)(hk:2 ≤  v.slope):
      (stageC r v x P).Suite a:=by
    let q:=stageC r v x P
    refine ⟨scenic r v x P hk,decide_eq_true he,?_,licensedD r he⟩
    change 0+ v.slope*Age.W a ≤  T r v x
    unfold T; nlinarith [Nat.mul_le_mul_left v.slope (licensedW r he)]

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
abbrev innate : Mode → ℕ
   | .push=>0
   | .step2=>1
   | .ret=>2
   | .dial=>3
abbrev denote(i:ℕ):Mode:= if i=0 then .push else if i=1 then .step2 else if i=2 then .ret else .dial
abbrev Part:=(Candle×ℕ)× Pane

def ray (x:Word) (a:Part):Bool × Pane:=
   let ((m,b),(k,j),(L,n),s):=a.1.1
   let t:=a.1.2
   if m<4 then (false, pigment (pigmentA r x) (denote m) b t a.2)
   else
    let v: Issue:=dec s
    if m=4 then (Print.shoot (r.n x) j t v.2.1,a.2)
    else (Print.touched false (r.n x) k j t L n v,a.2)
lemma decorK :Kn (ray r):= by
   have hp:=Kn.first (α:=Candle×ℕ) (β:=Pane)
   have hz:= hp.left; have hh:= hp.right
   have hm:= (r.nKn (α:=Part))
   have he: Kn (fun (_:Word) (a:Part)=> a.2):=Kn.next
   let f(M:Mode)(b:Bool) (x:Word)(a:Part):Pane:= pigment (pigmentA r x) M b a.1.2 a.2
   have hx (M b):Kn (f M b):=by
      cases M
      · exact Rod.firstK _ hm hh he
      · exact Rod.secondK _ hm hh he
      · exact Rod.svK _ hm hh he
      exact Rod.upzK _ hm hh he
   let g(M) (x:Word)(a:Part):Pane:= f M a.1.1.1.2 x a
   have hg (M):Kn (g M):=by
      convert (hz.left.right).cond (hx M true) (hx M false) using 1
      all_goals try with_reducible_and_instances rfl
      funext x a; unfold g; split
      · next h=>rw [h]
      next h=> have he:a.1.1.1.2=false:=by grind
               rw [he]
   let u:=hz.left.left
   have hs:Kn (fun x (a:Part)=>g (denote a.1.1.1.1) x a):=by
      convert u.cond_eq (Kn.fix 0) (hg Mode.push)
           (u.cond_eq (Kn.fix 1) (hg Mode.step2)
                  (u.cond_eq (Kn.fix 2) (hg Mode.ret) (hg Mode.dial))) using 1
      all_goals try with_reducible_and_instances rfl
      funext x a; unfold denote; split <;> first|rfl | (split <;> first | rfl| (split <;> rfl))
   let e:= hz.right.left; let d:= hz.right.right.left
   have hb:=(Kn.unpack (α:=Issue)).comp hz.right.right.right
   exact u.cond_lt (Kn.fix _) ((Kn.fix _).tuple hs)
           (u.cond_eq (Kn.fix _) ((Print.shootK hm e.right hh hb.right.left).tuple he)
                 ((Print.touchedK false hm e.left e.right hh d.left d.right hb).tuple he))
def lamp (x:Word)(a:Pr):Bool ×Pane:= ray r x ((dec a.1.1,a.1.2),a.2)
lemma lampK : Kn (lamp r):= (decorK r).comp (((Kn.unpack.comp Kn.first.left).tuple Kn.first.right).tuple Kn.next)
def harp (p:Cone):Harp:=⟨p,Orbit.schedule r v,⟨_,r.nKn⟩,⟨_,lampK r⟩⟩

abbrev charm(m:Mode)(b:Bool): Candle := ((innate m,b),(0,0),(0,0),0)
abbrev trail(j s:ℕ):Candle:=((4,false),(0,j),(0,0),s)
abbrev measureL(k j H i s:ℕ): Candle:=((5,false),(k,j),(H,i),s)
abbrev waxy(p:Candle):NoteM:=((1,0),enc p)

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

def air (x:Word)(i j:ℕ):Prop:=0 < r.P.edge x i j

def moon0 (x:Word)(b:Bool)(i j:ℕ):Prop:= if b then air r x i j else air r x j i
def bin0 (x:Word) (b:Bool) (i j:ℕ) :Finset ℕ:= (range j).filter (moon0 r x b i)
abbrev bright (x:Word)(b:Bool)(i j:ℕ):= (bin0 r x b i j).card

abbrev Kpre (_p:Rock q w h):= Fintype.card (Base.R.Hint q w h)

abbrev atom(i:ℕ):=hole 0 i
abbrev radixG:=r.w.p.M
abbrev fan(i:ℕ):=3+i
abbrev downX(r:Rock q w h)(i):=fan (i+radixG r)

def Flight (x:Word)(i z a b:ℕ):Prop:=
    a  ≤  r.n x ∧ b  ≤  r.n x ∧
    if i=0 then a=b∧ z=0
    else if i=1∨ i=2 then air r x a b∧ i=bright r x true a b+1 ∧ z=bright r x false b a+1
    else
     let M:= r.w.p.M
     z=0∧ if i-3<M then b=radix M a (i-3) else i-3-M < M∧ a=radix M b (i-3-M)

section
variable {α}[Wire α] {i j n a b: PT α ℕ}
lemma edgeK(hi:Kn i)(hj:Kn j):Kn (fun x u=> r.P.edge x (i x u) (j x u)):=fun _ h=>r.P.eWeight (hi h) (hj h)
lemma moonG(v:Bool)(hi:Kn i)(hj:Kn j):GK (fun x u=>moon0 r x v (i x u) (j x u)):=by
    cases v
    · exact GK.ltG (Kn.fix _) (edgeK r hj hi)
    exact GK.ltG (Kn.fix _) (edgeK r hi hj)
lemma brightK (v:Bool)(hi:Kn i)(hj:Kn j):Kn (fun x u=> bright r x v (i x u) (j x u)):=by
   let f:PT (α×ℕ×ℕ) ℕ:=fun x a=> a.2.2+(if moon0 r x v (i x a.1) a.2.1 then 1 else 0)
   have hf:Kn f:=Kn.next.right.add (by
      let k:=GK.decideK (moonG r v (hi.comp (Kn.first (β:=ℕ×ℕ))) Kn.next.left)
      simpa only [decide_eq_true_eq] using k.cond (Kn.fix (1:ℕ)) (Kn.fix 0))
   have hr(x p a): forNat (fun k u=>f x (a,k,u)) 0 p=bright r x v (i x a) p:=by
        induction p with
        | zero=> simp [forNat,bright,bin0]
        | succ p ih=> rw [forNat,ih]; exact (Survey.swing _).symm
   simpa only [hr] using Kn.stroll f _ _ _ hf hj (Kn.fix 0) hj (by
         intro x a j hj; rw [hr]; apply le_trans _ hj
         unfold bright bin0; exact (card_filter_le ..).trans (le_of_eq (card_range _)))
lemma faf(hi:Kn i)(he:Kn n)(hv:Kn a)(hh:Kn b):GK (fun x u=>Flight r x (i x u) (n x u) (a x u) (b x u)):=by
   let k:= hi.sub (Kn.fix 3)
   let M:= (Kn.fix (α:=α) (radixG r))
   let p:= GK.eqG he (Kn.fix 0)
   let h1:= (moonG r true hv hh).andG ((GK.eqG hi (brightK r true hv hh).succ).andG
                                    (GK.eqG he (brightK r false hh hv).succ))
   have h2:GK (fun x u=> if i x u-3 < radixG r then b x u=radix (radixG r) (a x u) (i x u-3)
              else i x u-3-radixG r < radixG r ∧ a x u=radix (radixG r) (b x u) (i x u-3-radixG r)):=by
      let g:= GK.ltG k M
      convert (g.andG (GK.eqG hh (k.add (M.times hv)))).orG
              (g.notG.andG ((GK.ltG (k.sub M) M).andG (GK.eqG hv ((k.sub M).add (M.times hh))))) using 1
      all_goals try with_reducible_and_instances rfl
      ext x u; dsimp only [radix]; split <;> simp_all
   have hg := (GK.leG hv r.nKn).andG ((GK.leG hh r.nKn).andG (GK.ifG ((GK.eqG hv hh).andG p)
       (GK.ifG h1 (GK.ifG h1 (p.andG h2) hi (Kn.fix 2)) hi (Kn.fix 1)) hi (Kn.fix 0)))
   convert hg using 1
   all_goals try with_reducible_and_instances rfl
   ext x u; unfold Flight
   simp only [radixG,moon0,ite_true, if_true]; split <;> first | rfl| grind
end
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

def map0 (x:Word)(i z:ℕ)(s:Bool)(a b:ℕ):Prop:= if s then Flight r x i z a b else Flight r x i z b a
abbrev Clasp := ((ℕ×ℕ) × Bool)× ℕ
def lastP (x:Word)(t:Clasp)(b:ℕ):Bool:= decide (map0 r x t.1.1.1 t.1.1.2 t.1.2 t.2 b)
def unitN (x:Word)(a:Clasp):ℕ:= Prime.tube (fun x y=>lastP r x y.1 y.2) x a (r.n x+1)
lemma unitKN: Kn (unitN r):= by
    let f:PT (Clasp×ℕ) Prop:=fun x a=>map0 r x a.1.1.1.1 a.1.1.1.2 a.1.1.2 a.1.2 a.2
    have h:Kn (fun x a=>decide (f x a)):= by
       have hp:= (Kn.first (α:=Clasp) (β:=ℕ)).left
       have ht:= hp.left.left
       have hf:= hp.left.right
       have hv1:= Kn.first (α:=Clasp) (β:=ℕ)|>.right
       have he:= (hp.right).cond (GK.decideK (faf r ht hf hv1 Kn.next)) (GK.decideK (faf r ht hf Kn.next hv1))
       convert he using 1
       all_goals try with_reducible_and_instances rfl
       ext x a; unfold f map0; split <;> rfl
    exact Prime.tubeK h (r.nKn.succ)
abbrev walkq(i j:ℕ)(b:Bool)(a:ℕ):Clasp:=(((i,j),b),a)
def stopped (x:Word)(i:ℕ):Tide:= fun z b a=>
    let t:= unitN r x (walkq i z b a)
    if t=0 then none else some (t-1)

abbrev Cube:= Bool × ℕ× ℕ
def wrapP (x:Word)(p:Plot):Site:=
     let (b,i,z):Cube:= dec (Scheme.which p.1)
     let (q,h):Glass.Foot:=dec p.2.2
     let n:=unitN r x (walkq i z b q)
     if n=0 then (0,p.2.2) else (1,Dome.glove h (n-1))
lemma wrapK:Kn (wrapP r):=by
    have h:= ((((tokenK.comp tokenK.left).right)))
    have hh:= ((Kn.unpack (α:=Cube)).comp h).comp (Kn.first (β:=Site))
    have hp:= (Kn.unpack (α:=Foot)).comp (Kn.next (α:=ℕ) (β:=Site)).right
    let H:=(unitKN r).comp ((hh.right.tuple hh.left).tuple hp.left)
    exact H.cond_eq (Kn.fix _) ((Kn.fix _).tuple Kn.next.right) ((Kn.fix _).tuple
                                                          (Kn.wash.comp (H.pred.tuple hp.right)))
def basic := Cog.edit ⟨_,wrapK r⟩

abbrev packB(b:Bool)(i j:ℕ):ℕ:= bell 0 (idx b i j) 0
end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Mold
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Scheme Orbit Rod Torch
noncomputable section

abbrev Aide:=(ℕ×ℕ)×(Bool ×ℕ ×ℕ)× (ℕ × Arch)
abbrev Croft:= Mint.Bean
abbrev lips (g:Crt)(o:ℕ): Crt :=(o,g.2)
abbrev stint(g:Crt)(i m:ℕ):Crt:=(i,(MV g,m),g.2.2)
abbrev pointer (a i:ℕ):ℕ:=enc (lips (dec a) i)
abbrev uphold (a:ℕ):Crt:= dec a
def visitX (_:Word)(a:ℕ):Bool := decide ((uphold a).1=2 ∨ (uphold a).1=4 ∨
                              (uphold a).1=10 ∨ (uphold a).1=11 ∨ (uphold a).1=15)
lemma visitXK : Kn visitX:=by
    let h:= (Kn.unpack (α:=Crt)).left
    unfold visitX uphold
    apply GK.decideK
    let u (i:ℕ):=GK.eqG h (Kn.fix i)
    exact (u 2).orG ((u 4).orG ((u 10).orG ((u 11).orG (u 15))))
abbrev assignT (g:Crt):ℕ := if g.1=11 then 9 else g.1-1
abbrev selop (a:ℕ):ℕ:=if a=11 then 3 else 0
def send (_:Word)(a:Mint.Node):ℕ :=
     let g:= uphold a.1
     post (pointer a.1 (assignT g)) (selop g.1) a.2 0
lemma sendK:Kn send:=by
    let G:= (Kn.unpack (α:=Crt)).comp (Kn.first (β:=ℕ)); let v:=G.left
    let h:= v.cond_eq (Kn.fix 11) (Kn.fix 9) v.pred
    let hp:= v.cond_eq (Kn.fix 11) (Kn.fix 3) (Kn.fix 0)
    have hl:= Kn.wash.comp ((Kn.wash.comp (h.tuple G.right)).tuple (Kn.wash.comp (hp.tuple Kn.next)))
    exact Kn.wash.comp (hl.tuple (Kn.fix _))

def rope (a i:ℕ): Aide := ((Was.atom 0,0),(true,a,i),(Was.atom 0,1,0))
variable {α} [Wire α]
lemma ropeK {f g:PT α ℕ}(h:Kn f)(e:Kn g):Kn (fun x a=> rope (f x a) (g x a)):=
    (Kn.fix _).tuple (((Kn.fix true).tuple (h.tuple e)).tuple (Kn.fix _))
def tailR (g:Crt):ℕ:= enc (stint g 4 (Age.L (Age.MV g)-1))
lemma tailRK {g:PT α Crt}(h:Kn g):Kn (fun x a=> tailR (g x a)):= by
   have hv:=h.right.left.left
   exact Kn.wash.comp ((Kn.fix (4:ℕ)).tuple ((hv.tuple hv.bl.pred).tuple h.right.right))

abbrev Pose:=Cub Croft Aide
def offer (p:Pose)(x:Word)(a:Croft):Aide :=
    let g:= uphold a.1
    let i:= Relay.mark a.2.2
    if g.1=2 then p.f x a else
    if g.1=4 then rope (enc (lips g 2)) i else
    if g.1=15 then rope (enc (lips g 10)) a.2.1 else
           rope (tailR g) i
lemma offerK (p):Kn (offer p):=by
    have hp:= (Kn.unpack (α:=Crt)).comp (Kn.first (β:=History))
    have hf:= cellK.comp (Kn.next (α:=ℕ) (β:=History)).right
    exact hp.left.cond_eq (Kn.fix _) p.runs
        (hp.left.cond_eq (Kn.fix _) (ropeK (Kn.wash.comp ((Kn.fix _).tuple hp.right)) hf)
             (hp.left.cond_eq (Kn.fix _) (ropeK (Kn.wash.comp ((Kn.fix _).tuple hp.right)) Kn.next.left)
                 (ropeK (tailRK hp) hf)))

variable {q w h:ℕ}(r:Rock q w h)(v:Tags)
def flexQ (x:Word)(u:ℕ):ℕ:=min (2^planets r x) (2^Age.D u)
lemma flexK:Kn (flexQ r):=by
    have he:Kn (fun x (_:ℕ)=> (2:ℕ)^planets r x):= by simpa using upclock r (α:=ℕ) 1
    exact Kn.cap he (Kn.fix 2) Age.DK
def coneX (p:Pose) : Cone:=
    let h:=offerK p
    { limit:=⟨_,maxK r⟩, pad:=⟨_,flexK r⟩, spur:=⟨_,sendK⟩, head:=⟨_,h.left.left⟩,
      tail0:=⟨_,h.right.right.left⟩, bud:=⟨_,h.right.left.right.left⟩,
      nest:=⟨_,h.right.left.right.right⟩, splitQ:=⟨_,h.right.left.left⟩,
      tip:=⟨_,h.left.right⟩, ispath0:=⟨_,visitXK⟩,shift:=⟨_,h.right.right.right⟩ }

def knob : Knob:=⟨⟨_,Age.DK⟩,⟨_,flexK r⟩,⟨_,stationK r v⟩⟩

lemma highflex(x)(g)(hx:licensed r x g): flexQ r x g=2^Age.D g :=
   min_eq_right (Nat.pow_le_pow_right Nat.zero_lt_two ((licensedD r hx).2.trans (licensedW r hx)))

abbrev bandD (x:Word)(P:Cog)(u i:ℕ): Fret.Seats:=(stageC r v x P).chord u i u
lemma knows(x P u i) (hq:licensed r x u) (hk:i∈ (stageC r v x P).P)(hs:2 ≤ v.slope):
       (bandD r v x P u i).stable (knob r v):=
   fun b hb=> ⟨(dawn r v x P u hq hs).pit hk u b hb,rfl, highflex r x u hq⟩

structure Stash where
    pave: Pose
    scripted : ℕ → Cog

def codeRank (r:Rock q w h)(v:Tags)(s:Stash)(i:ℕ):Cog:=
   if i=0 then Was.basic r else if i=2 ∨ i=4 ∨ i=10 ∨ i=11 ∨ i=15 then
       (Torch.harp r v (coneX r s.pave)).cueV.play else s.scripted i
def who (a:ℕ):ℕ:= if unitK a=0 then 0 else (uphold (unitK a)).1
lemma whoK : Kn (fun (_:Word)a=>who a):= unitK0.cond_eq (Kn.fix 0) (Kn.fix _)
                   ((Kn.unpack (α:=Crt)).comp unitK0).left
def dust (i:ℕ):Flag:=⟨_,((whoK.comp Kn.first).eq (Kn.fix i))⟩
def visitMain (s:Stash):ℕ → Cog
    | 0=>codeRank r v s 0
    | i+1=> Cog.bif (dust (i+1)) (codeRank r v s (i+1)) (visitMain s i)
abbrev woven (s:Stash):=visitMain r v s 17

variable (s:Stash) {l:Lot}

abbrev unitV (p:Crt):=enc p

end
end ExactDerandomization.Helix.Mold

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorMachine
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

structure Line where
    r:Rock q w h
    v:Tags
    s:Stash
    x:Word
namespace Line

variable (u:Line (q:=q) (w:=w) (h:=h))
abbrev prog:=woven u.r u.v u.s
abbrev D:=stageC u.r u.v u.x u.prog
abbrev eye:=field u.r u.v u.x u.prog
abbrev torch:= Helix.Torch.harp u.r u.v (coneX u.r u.s.pave)
abbrev wick0:= wick u.r u.v u.x u.prog
abbrev n:= u.r.n u.x
abbrev w0 :=u.r.w
abbrev B := u.r.B u.x
abbrev m:=u.r.matter0 u.x
abbrev plotM:= u.m.s
abbrev limitM:= u.w0.top u.B

lemma poss (s:Pool u.n) : Print.publish u.n (enc (Print.issued s))=true:=
        (mem_filter.1 (Print.entry _)).2
def clr (a:Scout)(m p i:ℕ) (x:Pool u.n): ℕ:=
        enc (kit p (m,i) a (enc (Print.issued x)))
def rowL (a:Quest):= u.clr (bitR a)
def vecL (v:Peek):=u.clr (bitV v)

structure Chart : Prop where
   ok : ∃ p:u.w0.Proof, u.m.ready p
   slopeX : max 6 (10*u.eye.e)  ≤  u.v.slope

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma above6 :6  ≤  u.v.slope:=(le_max_left ..).trans h0.slopeX
lemma draft {a:ℕ}(hp:licensed u.r u.x a) : u.D.Suite a:= dawn u.r u.v u.x u.prog _ hp
                                        ((by omega:2 ≤ 6).trans h0.above6)
lemma rent {a}(he:u.D.active a) : u.D.Suite a:= h0.draft ((by classical exact of_decide_eq_true he))
omit h0 in
lemma auth(a): u.D.active a↔ licensed u.r u.x a:= by classical exact decide_eq_true_iff
omit h0 in
lemma cred (c:Scout)(p s a:ℕ)(x:Pool u.n) :
    u.D.active (u.clr c p s a x) ↔
      permit u.w0 u.B u.n (kit s (p,a) c (enc (Print.issued x))):=by
    rw [(auth (u := u))]; simp only [licensed,clr, Age.cpos,dec_round,and_true,false_or]
omit h0 in
lemma courseR {p:Quest}{s a j:ℕ} (x:Pool u.n):u.D.active (u.rowL p s a j x)↔
    s ≤ u.limitM ∧ j<Age.Period s a∧rowUnit u.w0 a s (bitR p)∧p.ready u.plotM s:=by
   unfold rowL; rw [(cred (u := u))]; unfold permit
   have he:¬vecUnit u.w0 a s (bitR p):= fun hv=> solely (rightR p) hv.1
   have hp : testR u.w0 s u.B (roof u.r u.x) (bitR p) ↔ p.ready u.plotM s:=by
        unfold testR; rw [recovery]; rfl
   simp only [Age.g,Age.styx,Age.env,u.poss,hp,he,false_and,true_and,or_false]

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
def smallQ (a i:ℕ):Prop:= u.eye.wideQ a i
lemma spokenC {a}(he:u.D.active a)(hz:a≠0)(o i t:ℕ)(hp:u.smallQ a i)
    (hf:taps (uphold a).1 o t):u.D.audible (post a o i t):=by
    refine decide_eq_true ?_
    change entitled _ u.v u.x _
    unfold entitled
    dsimp only
    rw [optionX,targetX,bellU,bellT]
    exact ⟨hz,of_decide_eq_true he,rfl,hf,hp⟩

/- reusable request-origin signature. all indices in the allotted range, incl holes. -/
structure CageQ where
     dataN:ℕ
     visN:ℕ
     tagop:ℕ
     m:ℕ
namespace CageQ
variable (p:CageQ)
structure Front : Prop where
     pos:u.D.active p.dataN
     path:u.D.active p.visN
     baseC: u.eye.e ≥4
     price:u.D.W p.dataN+u.D.D p.visN ≤ u.D.W p.visN
     grain : u.D.D p.dataN=u.D.D p.visN
     size0 : ∀ i<p.m,u.smallQ p.visN i
     tip : (coneX u.r u.s.pave).ispath0.f u.x p.visN=true
     ear0 : ∀ i,(coneX u.r u.s.pave).spur.f u.x (p.visN,i)=post p.dataN p.tagop i 0
     aloud :∀ i,u.smallQ p.visN i→u.D.audible (post p.dataN p.tagop i 0)

structure Trace (x:ℕ)(tag wherep:ℕ→ℕ) :Prop where
    next :∀ i,u.smallQ p.dataN i → u.D.swears (post p.dataN p.tagop i 0) x (tag i)
    fits :∀ i,u.smallQ p.dataN i → u.smallQ p.visN (tag i)
    maxm:∀ i,p.m ≤ i→ tag i=0
    road:∀ i,u.smallQ p.dataN i→u.eye.Flora u.torch.p p.visN i x
                                            (if tag i=0 then none else some (tag i,wherep i))

structure Offer (x:ℕ)(q k:ℕ)(F:ℕ→ℝ):Prop where
     ready :∀ i,u.smallQ p.dataN i→ u.D.Voice p.dataN x (hole q i) (u.D.high p.dataN) (k*u.D.D p.dataN) (F i)
end CageQ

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
structure MintV where
    coin:ℕ
    vol:ℕ
    sealR:ℕ
    low:ℕ
namespace MintV
def prism (p:MintV) := 20+2*p.coin
abbrev tokenH (p:MintV) := p.vol+p.prism
abbrev inputH (p:MintV) := 3*p.sealR
def rangeN (p:MintV)(d:ℕ):ℕ:=2^(p.vol*d)
abbrev roofX (p:MintV)(d:ℕ):ℝ:=massB p.sealR d

def shellQ(p:MintV)(m i:ℕ):ℝ:=p.roofX (if i=0 then 2*gap m 0 else gap m (i-1))
def fine (p:MintV):Prop:=4  ≤  p.sealR ∧ p.tokenH ≤  p.sealR
end MintV
open MintV
variable {q w h:ℕ}

namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))

@[simp] lemma rolff (a:Scout)(m c i:ℕ)(x:Pool u.n):
      Age.D (u.clr a m c i x)=slackT m c i:= by unfold clr; rw [DI]; rfl
@[simp] lemma rolfe(a m c i x): Age.W (u.clr a m c i x)=weight m c i:=by unfold clr; rw [WI]; rfl

structure Fabric where
     t:Quest
     m:ℕ
     dye:Pool u.n
namespace Fabric
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)
abbrev roll:= rolls u.plotM v.m
abbrev frame := v.t.flame u.plotM v.roll v.m
abbrev c(i g:ℕ):= u.rowL v.t v.m i g v.dye
def activeR:=onQ u.w0.A0 v.m (v.t.key u.plotM)=true
abbrev world := v.frame.d
abbrev S0 := v.frame.src0 v.dye
abbrev S1 := v.frame.dst0 v.dye
abbrev S2 := v.frame.dst1 v.dye
abbrev marathon(x:ℕ): Buf.Run := v.frame.go v.dye x
abbrev govern := v.t.tag.narrow
def Good:= v.m ≤ u.limitM∧v.t.ready u.plotM v.m

lemma workR : v.activeR↔operateR u.w0 v.m (bitR v.t):=by
   unfold operateR; rw [recovery]; unfold activeR onQ Quest.key; simp only [decide_eq_true_eq]; rfl
namespace Good
variable {v:Fabric u}(e:u.Chart)(hu:v.Good)
include e hu
lemma booked {a b:ℕ}(hi:b < Age.Period v.m a)(he:rowUnit u.w0 a v.m (bitR v.t)):
     u.D.Suite (v.c a b):=e.rent (((Line.Chart.courseR (u := u)) v.dye).2 ⟨hu.1,hi,he,hu.2⟩)
end Good

structure HistoryC (v:Fabric u)(p:MintV)(x i:ℕ) where
    kap:ℕ→Bool
namespace HistoryC
variable {p:MintV}{x i:ℕ}
abbrev R (p:MintV)(v:Fabric u)(j:ℕ):ℝ:=p.roofX (gap v.m j)
abbrev actual (a:HistoryC v p x i)(j:ℕ):= (v.marathon x).actual (R p v) a.kap j
structure Compared (a:HistoryC v p x i) : Prop where
   cooling : ∀ j < i,a.kap j=true →1 ≤  ((v.marathon x).pm j).U ((v.marathon x).shifted j (actual v a j))
   shield : ∀ j < i,∀ y∈ (v.marathon x).S, ht ((v.marathon x).inc j y)  ≤  massB p.tokenH (gap v.m j)

end HistoryC
end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX.Line
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV CageQ
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

structure Producer where
    tag : ℕ→ℕ→ℕ
    locate : ℕ→ ℕ→ℕ
namespace Producer
variable (p:Producer)
abbrev awake (x i:ℕ):Prop:=p.tag x i≠0
def coversF(x i:ℕ): Option (ℕ×ℕ):= if p.awake x i then some (p.tag x i,p.locate x i) else none
def scoreF (M:Mat) (x i:ℕ): ℝ:= if p.awake x i then M x (p.locate x i) else 0
structure Light (p:Producer) (M:Mat)(S N:Domain):Prop where
   insured:∀ x i,p.awake x i→x∈S ∧ p.locate x i∈N
   fair:∀ x i j,p.awake x i→p.awake x j→p.locate x i=p.locate x j→i=j
   defend:∀ x y,M x y≠0→∃ i,p.awake x i∧p.locate x i=y
structure Quote (u:Line (q:=q) (w:=w) (h:=h))(v:CageQ)(M:Mat)(which k:ℕ):Prop where
   coil:CageQ.Front u v
   trace:∀ x∈ u.D.P,v.Trace u x (p.tag x) (p.locate x)
   voices:∀ x∈u.D.P,v.Offer u x which k (p.scoreF M x)

structure Certified (u:Line (q:=q) (w:=w) (h:=h))(v:CageQ)(M:Mat)(S N:Domain)(o k:ℕ):Prop where
     light:p.Light M S N
     suit:p.Quote u v M o k

end Producer

namespace Fabric
variable (v:Fabric u)
abbrev α (m:MintV)(i:ℕ) : CageQ:= ⟨v.c 1 i,v.c 2 i,0, m.rangeN (gap v.m i)⟩
abbrev Rslots(_:Fabric u) :=u.w0.p.K
abbrev Snum(i):= capacity 2 v.Rslots (Age.L v.m) i
abbrev β (i:ℕ): CageQ:=⟨v.c 3 i,v.c 4 i,0,v.Snum i⟩
abbrev terminal (b:Bool): CageQ:=⟨v.c 9 0, v.c (if b then 11 else 10) 0,if b then 3 else 0,v.Rslots⟩
abbrev leaveE : CageQ:= ⟨v.c 14 0,v.c 15 0,0,v.Rslots⟩
abbrev finalE := (forecast u.plotM v.m).outR v.t v.dye
abbrev grid := (v.t.builder u.plotM).sess v.dye
abbrev trio(b:Bool):Trio:= if b then suppT v.t.tag.theta false else v.t.trio u.plotM
abbrev grains:= v.t.rowBlock u.plotM v.roll v.m v.dye
abbrev aimE(b:Bool):Mat:=v.grid.pre v.grains (v.trio b) false
abbrev heated (b:Bool):ℕ:= if b then 4 else 1
abbrev Tscale (p:MintV)(b:Bool):ℕ:= if b then 0 else p.coin

def slotWord (v:Fabric u)(i):=hole (v.c 12 0) i

structure Yolk (p:MintV)(i x:ℕ) where
    hist:HistoryC v p x i
    raw : Reed.Poolx
structure YFine (p:MintV)(i x:ℕ)(a:Yolk v p i x):Prop where
    compared:HistoryC.Compared v a.hist
    params:a.raw.p=(v.marathon x).pm i
    posed:a.raw.raw=(v.marathon x).shifted i (HistoryC.actual v a.hist i)
    ns:a.raw.m=(v.α p i).m
    nice:a.raw.Nice

    found:(v.α p i).Trace u x a.raw.tag a.raw.place
    hue:∀ b,(v.α p i).Offer u x (if b then 1 else 2) p.inputH (fun j=> Reed.sideq (a.raw.chip j) b)
    baseX:u.D.Voice (v.c 1 i) x (hole 5 0) (u.D.high (v.c 1 i)) (p.inputH*u.D.D (v.c 1 i)) a.raw.b
    cap : ∀ y∈(v.marathon x).S,ht ((v.marathon x).inc i y)  ≤  massB p.tokenH (gap v.m i)
    night:x∉v.S0→∀ i,a.raw.tag i=0

structure Hinge (p:MintV) (i x:ℕ) where
    hist:HistoryC v p x (i+1)
    depot:Stem.Depot
structure HFine (p:MintV)(i x:ℕ)(a:Hinge v p i x):Prop where
    y0 : HistoryC.Compared v a.hist
    ton : a.depot.y=HistoryC.actual v a.hist (i+1)
    dst : a.depot.S=v.S1
    card0:a.depot.n=v.Snum i
    solid:a.depot.Trust
    found:(v.β i).Trace u x a.depot.tag a.depot.pos
    hue:(∀ b,(v.β i).Offer u x (if b then 1 else 2) p.sealR (fun j=>Reed.sideq (a.depot.qpoint j) b))
    at0:u.D.Voice (v.c 3 i) x (hole 5 0) (u.D.high (v.c 3 i)) (p.sealR*u.D.D (v.c 3 i)) a.depot.y.base
    kill:x∉v.S0→∀ i,¬a.depot.live i

structure Tgood(p:MintV)(f:Bool→Producer):Prop where
   secure:∀ b,(f b).Certified u (v.terminal b) (v.aimE b) v.S0 v.S1 (heated b) (Tscale p b)
   seat :∀ x i,(f false).awake x i→ v.aimE true x ((f false).locate x i)=1

/-- mating on the pre-cap main ports. Captures baseline order by specifying only its needed invariants. -/
structure Profession (f:Producer)(tb:ℕ→ℕ→ℕ) :Prop where
     t1:u.D.active (v.c 12 0)
     bound : ∀ x i,tb x i ≠0 → f.awake x i ∧tb x i  ≤  clim u.w0.p
     quota :∀ x i,f.awake x i →
          (tb x i≠0 ↔ (u.D.P.filter (fun a=>∃ j, f.awake a j ∧ f.locate a j=f.locate x i)).card  ≤ clim u.w0.p)
     guide :∀ x∈ u.D.P,∀ i<v.Rslots,∀ t,0<t→ t ≤ clim u.w0.p→
        u.D.dual (v.slotWord i) t ∧
        u.D.Streams (v.slotWord i) (u.D.curve (v.slotWord i)) ∧
        u.D.curve (v.slotWord i) t true x= if tb x i=t then some (f.locate x i) else none

/-- Final matrix port operations, including paired information for echoes. -/
structure Efine (p:MintV)(f:Producer):Prop where
    sector:f.Certified u v.leaveE v.finalE v.S0 v.S1 1 p.coin
    ticket:u.D.active (v.c 12 0) ∨ v.govern=false
    tin : v.govern=true→∀ x i,f.awake x i→ f.tag x i ≤ clim u.w0.p
    source : v.govern=true→∀ i<v.Rslots,∀ t,0<t→ t ≤ clim u.w0.p→
           u.D.dual (v.slotWord i) t ∧
           u.D.Streams (v.slotWord i) (u.D.curve (v.slotWord i)) ∧
           ∀ x∈ u.D.P,u.D.curve (v.slotWord i) t true x=
                              if f.tag x i=t then some (f.locate x i) else none

end Fabric
end
end ExactDerandomization.SiteX.Line

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section
namespace Label
abbrev gob (v:ℕ)(_:Word)(u:ℕ):ℕ:= pointer (unitK u) v
lemma gobK(v):Kn (gob v):= by
   have hp:=(Kn.unpack (α:=Crt)).comp unitK0
   exact Kn.wash.comp ((Kn.fix _).tuple hp.right)
abbrev PURE :ℕ:=30
variable {q w h:ℕ}(z: Rock q w h) (v:Tags)

def put (x:Word)(t:ℕ):ℕ:= min (2^T z v x) (2^date t)
lemma putK:Kn (put z v):= by
    have hp:= (stationK z v (α:=ℕ))
    exact Kn.cap hp (Kn.fix _) tokenK.right

def followP (l y :ℕ) (x:Word)(a:Mint.Bean):ℕ:=
    post (gob l x a.1) y a.2.1 (date a.1-a.2.2)
lemma followK(l y):Kn (followP l y):= by
    have h:= Kn.first (β:=Rill.History) (α:=ℕ)
    have hp:=Kn.wash.comp (((gobK l).comp h).tuple (Kn.wash.comp ((Kn.fix y).tuple Kn.next.left)))
    exact Kn.wash.comp (hp.tuple (((tokenK.right).comp h).sub Kn.next.right))
def roadX (cap0:Bool) (i l y:ℕ):Road:=
    ⟨⟨_,gobK i⟩,⟨_,Kn.fix z.w.p.K⟩, if cap0 then ⟨_,Kn.fix 0⟩ else ⟨_,tokenK.right.succ⟩,
        ⟨_,followK l y⟩,if cap0 then ⟨_,Kn.fix 0⟩ else ⟨_,padK ⟨_,putK z v⟩⟩⟩
end Label

namespace Line
namespace Fabric
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
open Label
variable (v:Fabric u)

def diva (p:Fabric u) (f:Producer)(κ unitα l v α :ℕ) (cap0:Bool) : Ember:=
      ⟨u.eye,u.torch.p,roadX u.r u.v cap0 v l α,p.c v 0,p.Rslots,κ,u.v.A,p.c unitα 0,
                     hole Label.PURE 0,f.coversF⟩
structure Mantle (κ:ℕ):Prop where
    chart:u.Chart
    k :100  ≤  κ
    space0:lb capD  ≤  κ
    grade: 100*u.eye.e ≤ κ
    grown:1000*κ^2  ≤  u.v.A
    heat:u.v.A  ≤  u.v.slope
    holdp:∀ i<v.Rslots,lb i ≤ κ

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
/-- allocate main's body by operation tags. -/
def stacc (q:ℕ)(u:ℕ):ℕ:=enc ((q,u,0):Reed.Stool)
def collapse (_:Word)(q:ℕ):ℕ:= postcard (stacc (unitK q) (posn q)) (date q)
lemma lidK:Kn (fun (_:Word) q=>posn q):=tokenK.right.comp (tokenK.right.comp tokenK.left)
lemma oK:Kn (fun (_:Word) q=>opt q):=tokenK.left.comp (tokenK.right.comp tokenK.left)
lemma collapseK:Kn collapse:=
   Kn.wash.comp ((Kn.wash.comp (unitK0.tuple (lidK.tuple (Kn.fix 0)))).tuple tokenK.right)
def erode (p:Cog):Cog:=Cog.ren ⟨_,collapseK⟩ p
def enter(p:ℕ):Relay.Flag:= ⟨_,(oK.comp Kn.first).eq (Kn.fix p)⟩
def arrange (f:ℕ → Cog):ℕ → Cog
   | 0=>erode (f 0)
   | i+1=> .bif (enter (i+1)) (erode (f (i+1))) (arrange f i)

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
abbrev dockA (u:Line (q:=q) (w:=w) (h:=h))(r x:ℕ):Seats:= u.D.chord r x r
abbrev stk(u:Line (q:=q) (w:=w) (h:=h))(v x i:ℕ):Seats:=Reed.film (dockA u v x) i 0
@[simp] lemma stalk(v x i:ℕ):stacc v i=(stk u v x i).info:=rfl
/-- direct untransformed data-station program assigned at one valid card. -/
def Parcel (u:Line (q:=q) (w:=w) (h:=h))(a:ℕ)(p:Cog):Prop:=
    ∀ v b c x y,unitK v=a→ u.D.l.Mane c b (u.D.D a) v p x y→
                                  u.D.l.Mane c b (u.D.D a) v u.D.l.P x y

lemma vital {a x}(H:ℕ)(h:H ≤ u.D.H):
     Fret.Live (dockA u a x).head (Mold.knob u.r u.v) H:=
    Nat.pow_le_pow_right Nat.zero_lt_two h

lemma stayedC {a}(he:u.D.Suite a){t c}(hu:t ≤ u.D.high a)(hh:c ≤ u.v.slope): t+c*u.D.D a ≤ u.D.H:=by
    have he0:= (u.D.till a t).2 ⟨hu,he.paid⟩
    unfold Dome.won Dome.loadC at he0
    change c ≤ u.D.slope at hh
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul hh he.well.2) _) he0
end Studio

end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX.Label
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section
open scoped Classical
/- cap invocation program uses a common graph virtual q. -/
def substitute (_:Word)(q:ℕ):ℕ:=post (unitK q) Label.PURE 0 (date q)
lemma substituteK:Kn substitute:=Kn.wash.comp ((Kn.wash.comp (unitK0.tuple (Kn.fix (hole Label.PURE 0)))).tuple tokenK.right)
def renbody(P:Cog):Cog:=Cog.ren ⟨_,substituteK⟩ P

abbrev Ticket := Bool × ℕ × ℕ
def match0(i j:ℕ)(_:Word)(q:Plot):Bool:=
    let b:Ticket:=dec (Scheme.which q.1)
    decide (b.2=(i,j))

lemma match0K(i j:ℕ):Kn (match0 i j):=by
    have hl:= tokenK.comp tokenK.left|>.right
    let g:= ((Kn.unpack (α:=Ticket)).comp (hl.comp (Kn.first (β:=Site)))).right
    convert Print.both (g.left.eq (Kn.fix i)) (g.right.eq (Kn.fix j)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x q
    rw [Bool.eq_iff_iff]
    simp only [match0, decide_eq_true_eq, Bool.and_eq_true, Prod.ext_iff]
    rfl
def outwardP(_:Word)(q:Plot):Bool:=(dec (Scheme.which q.1):Ticket).1
lemma outwardK : Kn outwardP := by
    have hl:= tokenK.comp tokenK.left|>.right
    exact ((Kn.unpack (α:=Ticket)).comp (hl.comp (Kn.first (β:=Site)))).left

abbrev placeholder := Cog.edit ⟨_,Kn.next⟩
variable {q w h:ℕ}
def motionR (z:Rock q w h)(v:Tags)(p:Pose)(i j:ℕ)(otherwise:Cog): Cog:=
    let f(b:Bool):= renbody (Ember.cutWay (coneX z p) (roadX z v true 10 9 0) (schedule z v) v.A
                                            (clim z.w.p) i j b)
    Cog.bif ⟨_,match0K i j⟩ (.bif ⟨_,outwardK⟩ (f true) (f false)) otherwise
def fold0 {r:Rock q w h}(v:Tags)(p:Pose) (l:List (ℕ×ℕ)):Cog:= match l with
    | []=>placeholder
    | f0::l=> motionR r v p f0.1 f0.2 (fold0 (r:=r) v p l)
abbrev neighbors (c:Const) := (range c.K) ×ˢ range (clim c+1)
abbrev fullB (r:Rock q w h)(v:Tags) (p:Pose):Cog:= fold0 (r:=r) v p (neighbors r.w.p).toList
end
end ExactDerandomization.SiteX.Label

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)(p:Producer)(κ:ℕ)
abbrev alongE :=v.diva p κ 12 9 10 0 true
abbrev core12 := v.c 12 0
variable {v p κ}

structure Bloom12 (v:Fabric u)(p:Producer)(κ:ℕ)(l:ℕ→List Swirl.Gem):Prop where
    quilt:(alongE v p κ).Quilt
    mouth:(alongE v p κ).Mouth l quilt
namespace Bloom12
variable {l:ℕ→List Swirl.Gem}(h0:Bloom12 v p κ l)
include h0

abbrev flood (_:Fabric u)(p:Producer)(y:ℕ) : Finset ℕ:=
      u.D.P.filter (fun a=>∃ j, p.awake a j ∧ p.locate a j=y)
end Bloom12

end
end ExactDerandomization.SiteX.Line.Fabric

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)(f:Producer)
/- B rank roles station. -/
structure Stand where
     a:ℕ
     i:ℕ
     l:ℕ
     o:ℕ
     t:ℕ
     k:ℕ
namespace Stand
abbrev cage (s: Stand)(v:Fabric u): CageQ:=⟨v.c s.l 0,v.c s.i 0,s.t,v.Rslots⟩
abbrev beacon (s: Stand)(v:Fabric u)(f:Producer)(p:ℕ): Ember:=v.diva f p s.a s.l s.i s.o false
abbrev H (s: Stand)(v:Fabric u):ℕ:=u.D.high (v.c s.a 0)
variable (s:Stand)

abbrev bank(s:Stand)(v:Fabric u)(f:Producer)(M:Mat)(k p:ℕ)(w:ℕ→ℕ→ Tape):Ember.Forest (s.beacon v f p):=
     ⟨⟨_,putK u.r u.v⟩,s.H v,s.k,fun x i=> f.scoreF M x i/(2:ℝ)^k,w⟩

structure Law (p k:ℕ)(M:Mat):Prop where
   reg:v.Mantle p
   plot: v.Good
   auth : u.D.Suite (v.c s.a 0)
   heard : u.D.Heard (v.c s.a 0)
   ready:s.i < s.a∧s.l < s.a ∧ 5 < s.i ∧ 5 < s.l ∧ s.a  ≤ 64
   mode : Orbit.colorQ s.o s.l
   M0 : f.Certified u (s.cage v) M v.S0 v.S1 s.o k
   pos:∀ x i,0  ≤ f.scoreF M x i

end Stand
end
end ExactDerandomization.SiteX.Line.Fabric

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable {v:Fabric u}{p:Producer}{κ:ℕ}

variable (v0:Tags)
def startsP {q w h:ℕ}(p:Rock q w h)(_:Word)(a:Plot):Bool:=
    let g:=uphold (unitK a.1)
    decide (operateR p.w (MV g) (Age.styx g))
lemma startsK {q w h:ℕ}(p:Rock q w h):Kn (startsP p):=by
    have hp:= ((Kn.unpack (α:=Crt)).comp unitK0).comp (Kn.first (β:=Site))
    exact GK.decideK (onRK p.w hp.right.right.left hp.right.left.left)
def quiet {q w h:ℕ}(p:Rock q w h)(A B:Cog):Cog:=
     .bif ⟨_,startsK p⟩ A B
abbrev capprog {q w h:ℕ} (r:Rock q w h)(v:Tags)(p:Pose):Cog:=quiet r (Label.fullB r v p) Label.placeholder

abbrev EmptyT :Dome.Tide:=fun _ _ _=>none

end
end ExactDerandomization.SiteX.Line.Fabric

end

section

namespace ExactDerandomization.SiteX.Line.Fabric
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer Label Ember.Forest
noncomputable section
open scoped Classical

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
namespace Stand
variable (s:Stand)
def score0 (p:Rock q w h)(k:Tags)(g:Pose):Cog:=
   let b:=roadX p k false s.i s.l s.o
   let v:= coneX p g
   let w:PowerTop:= ⟨_, Label.putK p k⟩
   renbody (liftarm (Ember.Forest.trackG v b (schedule p k) k.A w s.k))
abbrev tollD (u : Line (q:=q) (w:=w) (h:=h)) :=powder (u.v.A*(2*u.v.A+40)+6*(s.k+50))

abbrev TDef (k:ℕ) :Stand:=⟨13,11,9,4,3,k⟩
abbrev IDef (k:ℕ) :Stand:=⟨16,15,14,1,0,k⟩

end Stand
end
end ExactDerandomization.SiteX.Line.Fabric

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_IterationSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite iteration schedules and the decomposition of estimator increments.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Rain
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At SiteX SiteX.MintV
noncomputable section

/- Enumerate the increments by a pool in which each piece of a telescope,
variant of the walk, and multiplicand port have one reserved index. -/
abbrev Crack:= Bool×ℕ
abbrev CellQ:= Crack × (ℕ×ℕ)
abbrev Fog := (Bool×CellQ) × (Bool×ℕ)
abbrev Seed := (ℕ× ℕ×ℕ) × Fog
namespace Fog
abbrev first0 (q:Fog):Bool:=q.1.1
abbrev cell0 (q:Fog):= q.1.2
abbrev sig (q:Fog) := q.cell0.2.2
abbrev event (q:Fog):= q.2.2
abbrev k (q:Fog)(a:ℕ):= if q.cell0.1.1 then a+q.cell0.1.2 else a-q.cell0.1.2
abbrev ray (q:Fog)(a:ℕ):ℕ×ℕ:= (q.k a,q.cell0.2.1)
abbrev slackM (q:Fog)(M:ℕ):= M-q.sig-1
abbrev budget (q:Fog)(M:ℕ) := if q.2.1 then q.slackM M+1 else q.slackM M
abbrev tick (q:Fog)(v:Wares):=v.ell*q.sig

def habitat (q:Fog)(w:Wares)(a m i:ℕ)(forest:Finset Ray):Prop:=
   let p:=q.ray a
   let s:Est.Stair:=⟨m,0,⟨a,0,0⟩,w.ell⟩
   p∈forest ∧ q.slackM m ∈ s.layers p.1 i ∧ s.slack (q.slackM m)=q.sig ∧
   q.cell0.1=(if a ≤ p.1 then (true,p.1-a) else (false,a-p.1)) ∧
   q.event<Print.rad^(q.tick w)
def number0 (s: Stair)(b:Bool) (k:Ray) (m:ℕ)(a:Bool)(i:ℕ):Fog:=
   let v:=s.key.a
   (((b,(if v ≤ k.1 then (true,k.1-v) else (false,v-k.1)),k.2,s.slack m)),a,i)
end Fog
namespace Seed
abbrev fog:(Seed)→ Fog:=Prod.snd
abbrev x (v:Seed):ℕ:= v.1.2.1
abbrev y (v:Seed):ℕ:=v.1.2.2
def old (b:Bool)(i:ℕ):Seed:=((if b then 0 else 1,i,0),(false,(true,0),0,0),false,0)
def along (v:Fog)(i j:ℕ):Seed:= ((2,i,j),v)
end Seed

abbrev CarryE(p:Wares) :ℕ:= cexpo 2 p.p.K *4
def passport (v:Wares):ℕ:= 50+v.p.M^2+v.p.K+2*v.p.M+4*CarryE v+2*v.ell*lb Print.rad

namespace Pass
variable (v:Wares)
abbrev sized {α} [Wire α] (u:α)(k d:ℕ):= lb (enc u) ≤ k*d
abbrev reserve (v:Wares):=4^7 *passport v
end Pass
end
end ExactDerandomization.Rain

end

section

namespace ExactDerandomization.Rain
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At SiteX SiteX.MintV Fog Env
noncomputable section
open scoped Classical

variable {n:ℕ} [Fact n.Prime]
/- Iteration radii by slack chart. -/
namespace Census
variable (s:Stair)
abbrev h(i) := s.lam*s.slack i
def calendar (m:ℕ) := ((Finset.univ:Finset Bool)×ˢ (range (Print.rad^h s m)))
def tracks (p:Finset Ray)(i:ℕ) := p.biUnion (fun q=>{q}×ˢ ((s.layers q.1 i).biUnion
                                                               fun m=>{m}×ˢ calendar s m))
abbrev Arc:= Ray × ℕ × Bool×ℕ
def drops (b:Bool)(q:Arc):Fog:= number0 s b q.1 q.2.1 q.2.2.1 q.2.2.2

def wind (f:Est.Flame n)(d:Axis)(u:Pool n)(x y:ℕ)(r:Arc):ℝ:=
    let t:= Print.queue (h s r.2.1) r.2.2.2
    if Env.live d.u d.a (↑x:ZMod n) (↑y:ZMod n) (w:=0) (d:=0) le_rfl t.1 t.2 u then
          (if r.2.2.1 then 1 else -1)*Env.weight^(h s r.2.1)*
                 (f.lines r.1).seq (if r.2.2.1 then r.2.1+1 else r.2.1)
                        (go d.u d.a (w:=0) (d:=0) le_rfl t.1 t.2 u) x y
    else 0

end Census

end
end ExactDerandomization.Rain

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

def bootC (r:Rock q w h):ℕ:= 50+ Was.Kpre r +clim r.w.p+2*r.w.p.M

abbrev hi (_:MintV)(r:Rock q w h):ℕ:=bootC r+10
abbrev hu (p:MintV)(r:Rock q w h):ℕ:=10*(hi p r+p.vol)
abbrev hx (p:MintV)(r:Rock q w h):ℕ:= 10*(hu p r+p.vol)
structure Green (r:Rock q w h)(p:MintV) :Prop where
    money : ∃ t:r.w.Proof, t.T.size^4 ≤  massB p.coin 1∧ t.T.R ≤ massB p.sealR 1
    minutes: (massB p.low 1)⁻¹  ≤  delta / 1000
    power : 4+Pass.reserve r.w ≤ p.vol
    honest: 16+p.tokenH ≤ p.sealR

structure Turf (p:MintV) (r:Rock q w h) (v:Tags) :Prop where
    saving : Green r p
    cost0 : hx p r ≤ v.e
    coinbook : bootC r  ≤  v.bonus

namespace Green
variable {p:MintV} (h0:Green r p)
include h0
lemma rooms:50+CarryE r.w+r.w.p.K ≤  p.vol:=by
   have hh:=h0.power; unfold Pass.reserve passport at hh; omega
omit h0 in
lemma capacityE (p':Wares)(m i): capacity 2 p'.p.K (Age.L m) i=2^(CarryE p' * gap m i):=by
   unfold capacity CarryE; change 2^(_*gap m i *4)=2^_
   congr 1; ring
lemma trunks {d i q0:ℕ}(_:d<Age.L i)(hp:q0< capacity 2 r.w.p.K (Age.L i) d):
   lb q0 ≤ p.vol*gap i d:=by
    rw [capacityE] at hp
    have hk:= gap_pos i d
    have ht:0 < CarryE r.w:=by unfold CarryE cexpo fexpo; omega
    exact le_trans (modest hp (Nat.mul_pos ht hk)) (Nat.mul_le_mul_right _ (by have:=h0.rooms; omega))
end Green

end Bank
open Bank
namespace Stone
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)

@[simp] lemma W (a i:ℕ): u.D.W (v.c a i)= Age.weight v.m a i:=u.rolfe ..
@[simp] lemma D (a i:ℕ): u.D.D (v.c a i)= slackT v.m a i:=u.rolff ..
@[simp] lemma roleR(a i): (uphold (v.c a i)).1=a:=by simp [Fabric.c,rowL,clr,kit]

lemma pointing(a b i): pointer (v.c a i) b=v.c b i:=by
    unfold Fabric.c rowL clr pointer; rw [Wire.eq]
lemma alive {a b i o:ℕ}(hi:b=2∨b=4∨b=10∨b=11∨b=15)
    (he: b=11 ∧ a=9 ∧ o=3 ∨ (a+1=b ∧b≠11∧o=0))(j:ℕ):
    (coneX u.r u.s.pave).ispath0.f u.x (v.c b i)=true ∧
     (coneX u.r u.s.pave).spur.f u.x (v.c b i,j)=post (v.c a i) o j 0:=by
    change visitX u.x _ = true ∧ send u.x _ = _
    unfold visitX send; dsimp only; rw [roleR]
    refine ⟨decide_eq_true hi,?_⟩
    unfold assignT selop; rw [roleR]; simp_rw [Stone.pointing]; congr 1 <;> grind

structure Rector (v:Fabric u)(p:MintV):Prop where
    book:Bank.Turf p u.r u.v
    chart:u.Chart
    good:v.Good
namespace Rector
variable {v:Fabric u}{p:MintV}(h0:Rector v p)
include h0
lemma aft {a i j:ℕ}(hx:lb j ≤ p.vol*u.D.D (v.c a i)):u.smallQ (v.c a i) j:=by
   exact le_trans hx (Nat.mul_le_mul_right _ (le_trans (show p.vol ≤ Bank.hx p u.r by unfold Bank.hx;omega) h0.book.cost0))

variable (hc:v.activeR)
lemma midUnits (hc:v.activeR) (a i:ℕ)(hj:(1 ≤ a∧a ≤ 4∧i< Age.L v.m)∨i=0∧((9 ≤ a∧a ≤ 11)∨(a=13∧delta0 (bitR v.t)))):
        u.D.Suite (v.c a i):=by
   apply Fabric.Good.booked h0.chart h0.good ?_ ⟨rightR _,Or.inl ⟨by grind,(v.workR).1 hc⟩⟩
   unfold Age.Period Brole; rcases hj with h|h <;> grind
lemma provision {a b i o m:ℕ}(hi:b=2∨b=4∨b=10∨b=11∨b=15)
    (he: b=11 ∧ a=9 ∧ o=3 ∨ (a+1=b ∧b≠11∧o=0))
    (hs:u.D.Suite (v.c a i))(ht:u.D.Suite (v.c b i))
    (hh:∀ j:ℕ,j < m → lb j  ≤  p.vol*u.D.D (v.c b i)):
     (CageQ.mk (v.c a i) (v.c b i) o m).Front u:=by
   have ha: (1 ≤ a∧ a ≤ 17)∧(Age.Brole a↔Age.Brole b):=by unfold Age.Brole;omega
   have hx:u.D.D (v.c a i)=u.D.D (v.c b i):=by rw [D,D]; simp [slackT,ha.2]
   refine ⟨hs.stage,ht.stage,?_,?_,hx,fun i hi=> h0.aft (hh i hi),
                   (alive v (i:=i) hi he 0).1,fun j=>(alive v (i:=i) hi he j).2,?_⟩
   · have h:= h0.book.cost0; change _ ≤ u.eye.e at h; unfold Bank.hx hu Bank.hi at h; omega
   · rw [W,W,D]; apply Age.sooner _ (by omega) (by omega)
     rwa [D,D] at hx
   intro j hk
   apply spokenC u hs.stage (Age.cpos _) o j 0
   · change lb j ≤ u.eye.e *u.D.D (v.c a i)
     rw [hx]; exact hk
   rw [roleR]
   unfold taps omegaQ colorQ; omega
lemma frontP (hc:v.activeR) (i)(he:i < Age.L v.m): (v.β i).Front u := by
   apply h0.provision (by decide) (by decide) (h0.midUnits hc 3 i (Or.inl ⟨by decide,by decide,he⟩))
                                      (h0.midUnits hc 4 i (Or.inl ⟨by decide,by decide,he⟩))
   intro j hj; rw [D]; exact h0.book.saving.trunks he hj
end Rector
end Stone
end
end ExactDerandomization.Terrain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryCombinators
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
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

abbrev Sight:=Cub ℕ ℕ
abbrev Kiwi:=Cub ℕ History

namespace Pier
noncomputable section

variable (p:Dome)
variable {u q x y c z t:ℕ}
abbrev StampX (x:ℕ)(h:ℕ)(r:Dome)(u c:ℕ):= Fret.Punct (r.chord u 0 x).head c h

/-- A reserved opaque motion; synaptic grab may also return "no".
(motion called only at address clock=0; enclosing data operations
strip their shot clock while keeping bounded record). -/
structure Liaison (x:ℕ) (u:ℕ)(t i:ℕ) : Prop where
   pays: p.W (cell t)+p.D u ≤ p.W u
   xem:x∈p.P
   holds:p.dual t i
   ready:p.Streams t (p.curve t)

def onyx (f:Kiwi) (s:Scheme)(b:Bool)(x:Word)(a:Slip):ℕ:=
      s.before b x (f.f x (Scheme.token a.1).1)
lemma onyxK(f:Kiwi)(s:Scheme)(b):Kn (onyx f s b):=
      (s.beforeK b).comp (f.runs.comp (tokenK.left.comp Kn.first))
def walk (s:Scheme)(f:Kiwi)(b:Bool)(m:Bool):Cog :=
      .toss ⟨_,onyxK f s b⟩ (if m then ⟨_,Kn.next⟩ else ⟨_,Kn.first.right.tuple Kn.next.right⟩)

def escort (s:Scheme) (f:Kiwi) (q:Cog) : Cog:=
     .seq (walk s f true false) (.seq q (walk s f false false))
end
end Pier

/- local switch after a small tag. cost raised simultaneously. -/
namespace Iris
variable {p:Seats}{k m c:ℕ}{v:ℕ → Cog}{C:Cog}

abbrev matchQ (i:ℕ) : Flag:= ⟨_,Kn.next.left.eq (Kn.fix i)⟩
def through (p:ℕ → Cog):ℕ → Cog
    | 0=>.seq Cargo.knock (p 0)
    | i+1=>.bif (matchQ (i+1)) (.seq Cargo.knock (p (i+1))) (through p i)
def dial (u:Cog)(p:ℕ → Cog)(i:ℕ):Cog:=
    .seq (Cog.ren ⟨_,Cargo.stripK⟩ u) (through p i)

end Iris

end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier
noncomputable section
open scoped Classical

namespace Flash

/-- Probe a pure function of (info, cursor) before any descent. -/
def search (g:Cub (ℕ×ℕ) ℕ):Cog :=
    let h:= (g.runs.comp ((tokenK.left.comp Kn.first).tuple
                                 (((Kn.unpack (α:=Foot)).comp Kn.next.right)).left))
    Cog.edit ⟨_,h.tuple Kn.next.right⟩

variable (p:Dome) {u c q x:ℕ}
def plumb (m:ℕ):Cog:= etch (α:=ℕ) (fun _ _=>m) (Kn.fix m)
abbrev chose (g:Cog)(w:ℕ):Cog:=Cargo.choose g Cargo.knock (plumb w)
abbrev win(a n:ℕ):ℕ:= if a=0 then 0 else n

abbrev demand (g w:Cog):Cog:=Cargo.choose g Cargo.knock w
abbrev clan (f:Sight)(w:ℕ):Kiwi:=⟨_, f.runs.tuple (Kn.fix w)⟩

abbrev garnish (P:Cub ℕ (ℕ×ℕ×NoteM)): Sight:=
   let h:= Kn.wash.comp (P.runs.left.tuple (Kn.wash.comp P.runs.right))
   ⟨_,h⟩

end Flash

structure Gate where
    grab:Cog
    top:ℕ
    hue:Sight
    loyal:Cog
namespace Gate
variable (g:Gate)
open Flash
abbrev reach (k:ℕ):Kiwi:=clan g.hue (k-1)
def garden (s:Scheme):Cog:=
    let w(k):= if k=0 then Cargo.knock else
                       Pier.escort s (g.reach k) (chose g.loyal k)
    Iris.dial g.grab w g.top
def openE (s:Scheme)(f:ℕ → Cog) : Cog :=
    Iris.dial (g.garden s) f g.top

variable (p:Dome)
structure Crest (p:Dome) (u q c x i:ℕ):Prop where
    safe:(p.chord u x q).rite c g.grab i
    upper0:i ≤ g.top
    east:p.Suite u
    fine:x∈p.P
    tall:2 ≤ c
    nice:StampX q i p u c
end Gate
end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical

namespace Amber
/-- Enter a transparent Bernoulli coin (pure rational expression). -/
abbrev Tear:=Cub History Coin
abbrev here (g:Tear) :Cub CoinQuery Coin :=
    ⟨_,g.runs.comp (Kn.first.tuple (((Kn.unpack (α:=Foot)).comp Kn.next).left))⟩
abbrev moonF (g:Tear)(c:ℕ):Lyric:=.solo c (here g)
abbrev syrup (g:Coin):Tear:=⟨_,Kn.fix g⟩
abbrev first0 (g:Cub ℕ Coin):Tear:=⟨_,g.runs.comp Kn.first⟩
abbrev awry(p:Knob)(i:ℕ):Tear:= first0 ⟨_,scaleK p i⟩

variable {p:Dome} {a q x y T H n:ℕ} {c d m:ℕ} {k:Knob}

abbrev shade (f:Cog)(c:ℕ)(g:Tear):Lyric:= times (.use 0 f) (moonF g c)
abbrev petal(r:Sight)(c:ℕ)(g:Tear):Lyric:= shade (Bullet.snap r) c g
abbrev blossoms(f:Kiwi)(s:Scheme)(r:Sight)(c:ℕ)(g:Tear):Lyric := shade (Pier.escort s f (Bullet.snap r)) c g

/-- Ballot compilation including explicit reset to desired output exponent.
(Called only on successful gate, fallback zero separately). -/
abbrev roost (r:Knob)(f:Lyric)(v:ℕ) : Cog:= Lyric.choir r (reset f v)

abbrev snow (r:Knob)(v:ℕ) : Cog:= Lyric.choir r (son 0 v)
end Amber
end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Hie Analysis Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical
namespace Song

variable (a:Cub ℕ Bool) {P:Seats}
abbrev provided :Flag:= ⟨_,a.runs.comp (tokenK.left.comp Kn.first)⟩
def pleas (p q:Cog):Cog:= Cog.bif (provided a) p q

/-- Constant scalar polymer. fourth powers of rising -/
abbrev ein:= kohn 1
abbrev deuce:=kohn 2
abbrev divN (f:Lyric)(n:ℕ) : Lyric := times f (bi .flip (kohn n) zeroE)
def sQ (f:Lyric) : Lyric:= Reed.Lu.inf ein (Reed.Lu.sup zeroE f)
def quat (f:Lyric):Lyric:= let q:=times f f; times q q
def takeF(f:Lyric):Lyric:= quat (sQ (times deuce f))
def faded (f:Lyric):Lyric:= divN (psum (takeF f) (diff ein (takeF (diff ein f)))) 2

def boostR (f:Lyric): Lyric:= faded (diff (times (kohn 4) f) ein)
def gammaR (f:Lyric): Lyric:= diff ein (faded (divN (diff (times (kohn 10) f) (kohn 5)) 3))

end Song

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
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod Helix.Was
open Arena Fret.Seats Pier Arena.Flash
noncomputable section
open scoped Classical

abbrev Hull := (ℕ×ℕ×ℕ) × (History × Issue)
abbrev Helm := (ℕ×ℕ) × History × (ℕ×Arch)

abbrev Surf:=Hull×Helm
namespace Surf
abbrev mx (t:Surf):=t.1.1.1
abbrev days(t:Surf):=t.1.1.2
abbrev chartQ(t:Surf):=t.1.2.1
abbrev dye(t:Surf):=t.1.2.2
abbrev A (t:Surf):=t.2.1
abbrev U (t:Surf):=t.2.2.1
abbrev sunset (t:Surf):=t.2.2.2
abbrev windC (t:Surf)(y:ℕ) :ℕ:= t.sunset.2.1*y+t.sunset.2.2
abbrev priceC (t:Surf)(h:ℕ): Aide:= ((t.A.1,h-1),(decide (t.U.1≠0),t.U),t.sunset)
def green(t:Surf)(b:Bool)(n x:ℕ):Bool:=
    if b then Print.shoot n t.days.1 x t.dye.1 else Print.shoot n t.days.2 x t.dye.2.1
def heatC (t:Surf)(b:Bool)(n x:ℕ):Bool:=
    Print.touched b n t.days.1 t.days.2 x t.chartQ.1 t.chartQ.2 t.dye
def flareQ (t:Surf)(b:Bool)(n x:ℕ):Bool:= t.green b n x && t.heatC b n x
def frontC (t:Surf) (n x:ℕ):Bool := decide (x<t.mx) && t.flareQ true n x
def finalC (t:Surf)(n x:ℕ):Bool:= t.flareQ false n (t.windC x)

namespace Prep
variable {α}[Wire α]{n i:PT α ℕ}{s:PT α Surf}
lemma windK (hp:Kn s)(hr:Kn i):Kn (fun x a=> (s x a).windC (i x a)):=
    let p:= hp.right.right.right.right
    (p.left.times hr).add p.right
lemma headF (hn:Kn n)(hi:Kn i)(hs:Kn s) (b:Bool):Kn (fun x a=> (s x a).green b (n x a) (i x a)):=by
   have h:=hs.left.right.right; have hf:=hs.left.left.right
   cases b
   · exact Print.shootK hn hf.right hi h.right.left
   exact Print.shootK hn hf.left hi h.left
lemma chapter (hn:Kn n)(hi:Kn i)(hs:Kn s) (b:Bool):Kn (fun x a=> (s x a).flareQ b (n x a) (i x a)):=
    let h:=hs.left.left.right
    let q:=hs.left.right
    Print.both (headF hn hi hs b) (Print.touchedK b hn h.left h.right hi q.left.left q.left.right q.right)
lemma facet (hn:Kn n)(hi:Kn i)(hs:Kn s): Kn (fun x a=> (s x a).frontC (n x a) (i x a)):=
   Print.both (hi.lt hs.left.left.left) (chapter hn hi hs true)
lemma aideK (hs:Kn s) (hi:Kn i): Kn (fun x a=> (s x a).priceC (i x a)):=by
   have h:= hs.right.right.left; let k:= GK.decideK (GK.notG (GK.eqG h.left (Kn.fix 0)))
   exact (hs.right.left.left.tuple hi.pred).tuple ((k.tuple h).tuple hs.right.right.right)
end Prep
end Surf

abbrev PondQ:=Cub ℕ Surf
variable {q w h:ℕ}

namespace Hood
variable (r:Rock q w h)

abbrev codeE(x:Word)(t i j:ℕ):ℕ:= unitN r x (walkq (Scheme.inside t) j true i)
def spill (x:Word)(t i:ℕ):ℕ → ℕ
   | 0=>0
   | j+1=> if codeE r x t i j=0 then spill x t i j else j+1
variable {α}[Wire α]{i t:PT α ℕ}
lemma bloomK (he:Kn t)(hv:Kn i)(j):Kn (fun x a=>codeE r x (t x a) (i x a) j):=
    let k:= ((Kn.unpack (α:=History)).comp he).right
    (unitKN r).comp (((k.tuple (Kn.fix j)).tuple (Kn.fix _)).tuple hv)
lemma fledK (he:Kn t)(hv:Kn i)(j): Kn (fun x a=> spill r x (t x a) (i x a) j):=by
    induction j with
    | zero=> exact Kn.fix 0
    | succ j ih=> exact (bloomK r he hv j).cond_eq (Kn.fix 0) ih (Kn.fix _)

def saute (v:PondQ)(g:ℕ):Cog:=
   Arena.Flash.search ⟨_,fledK r (v.runs.comp Kn.first).right.left.left Kn.next g⟩

end Hood

namespace Keel
open Surf

variable (r:Rock q w h)
def early (p:PondQ):Cog:=Flash.search
     ⟨_,Kn.wash.comp (Surf.Prep.facet (r.nKn) Kn.next (p.runs.comp Kn.first))⟩
def foilT (p:PondQ):Sight:=⟨_,p.runs.right.left.left⟩
def quarry (p:PondQ):Sight:=⟨_,p.runs.right.left.right⟩
def cream(x:ℕ):ℕ:= if x=0 then 0 else x+1
lemma creamK{α}[Wire α]{f:PT α ℕ}(h:Kn f):Kn (fun x a=>cream (f x a)):=
      h.cond_eq (Kn.fix 0) (Kn.fix 0) h.succ
def renew (f:Sight):Cog:=.seq (Dome.Bullet.snap f)
                  (etch (α:=ℕ) (fun _ a=>cream a.2) (creamK Kn.next))
abbrev Tor(g:Sight) : Flag:=⟨_,(g.runs.comp (tokenK.left.comp Kn.first)).eq (Kn.fix 0)⟩
def broom(p:PondQ) (m:ℕ) : Cog :=
    .bif (Tor (quarry p)) (Hood.saute r p m) (renew (quarry p))
def frontQ(p:PondQ)(m:ℕ): Cog:= demand (early r p) (broom r p m)

end Keel

end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Mica
open Surf
variable (r:Rock q w h)
def cube (b:Bool) (q:Surf):NoteM :=
    let s:=enc q.dye
    (q.sunset.2,enc (if b then trail q.days.2 s else measureL q.days.1 q.days.2 q.chartQ.1 q.chartQ.2 s))
lemma cubeK {α}[Wire α]{p:PT α Surf}(h:Kn p)(b:Bool):Kn (fun x a=>cube b (p x a)):= by
    have he:=h.right.right.right.right
    have hp:=h.left.left.right
    have hv:=h.left.right
    have hm:=Kn.wash.comp hv.right
    cases b
    · exact he.tuple (Kn.wash.comp ((Kn.fix _).tuple (hp.tuple (hv.left.tuple hm))))
    exact he.tuple (Kn.wash.comp ((Kn.fix _).tuple (((Kn.fix _).tuple hp.right).tuple ((Kn.fix _).tuple hm))))
def giz (b:Bool)(q:PondQ):Cub ℕ (ℕ×ℕ×NoteM):=
    let h:=q.runs.right.right.left
    ⟨_,h.left.tuple (h.right.tuple (cubeK q.runs b))⟩
abbrev clue (q:PondQ)(b:Bool):Cog:= Bullet.snap (garnish (giz b q))
abbrev invite (q:PondQ):Cog:= demand (clue q true) (clue q false)
def leafC (g:PondQ):Cog:= by
    let h:=g.runs.comp (Kn.first (β:=ℕ))
    exact search ⟨_,Kn.wash.comp (Surf.Prep.chapter r.nKn (Surf.Prep.windK h Kn.next) h false)⟩
abbrev ole (g:PondQ):Sight:=⟨_,g.runs.right.right.left.left⟩
def moth (g:PondQ):Cog := Cog.bif (Keel.Tor (ole g)) (leafC r g) (invite g)
abbrev host (r:Rock q w h)(g:PondQ)(c:ℕ):Gate:= ⟨Keel.frontQ r g c,c,Keel.foilT g,moth r g⟩
section
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (g:PondQ)
variable (s:Surf)

structure LiftQ (u:Line (q:=q) (w:=w) (h:=h))(s:Surf)(a:ℕ)(y:ℕ):Prop where
     launch : y∈ u.D.P
     attr : s.windC y∈ u.D.P
     dual:u.D.dual s.sunset.1 0
     bond:u.D.W (cell s.sunset.1)+u.D.D a ≤ u.D.W a
     aims:u.D.curve s.sunset.1 0 true y=some (s.windC y)

abbrev Stars:= Option History
inductive Partner(u:Line (q:=q) (w:=w) (h:=h))(s:Surf)(a:ℕ)(x:ℕ):Stars → Prop
   | soil (h:s.U.1=0) (hg:LiftQ u s a x) : Partner u s a x (some (0,x))
   | leaf {f:Stars}(h:s.U.1≠0)
          (he:u.wick0.Veil u.torch s.U.1)
          (hq:∀ b,u.wick0.Ok (cube b s))
          (hp:u.D.W s.U.1+u.D.D a ≤ u.D.W a)
          (hd:u.D.D s.U.1  ≤ 2*u.D.D a)
          (ht:u.eye.Flora u.torch.p s.U.1 s.U.2 x f)
          (hl:∀ {i y},f=some (i,y)→LiftQ u s a y): Partner u s a x f
def census (s:Surf)(b:Bool)(n:ℕ)(e:Stars): Bool:=
    match e with
    | none=>false
    | some (_,y) => if b then s.green false n (s.windC y) else s.heatC false n (s.windC y)
def exitE (s:Surf)(n:ℕ)(e:Stars):Bool:= census s true n e && census s false n e
end
end Mica
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace BadgeX
def iris : Stars → ℕ
    | none=>0
    | some z=>z.1
def portM : Stars → ℕ
    | none=>0
    | some z=>z.1+1
def pointE:Stars → ℕ
    | none=>0
    | some z=>z.2
def collect (t:Surf)(n x:ℕ)(g:Stars)(m:ℕ → Stars):Stars:=
    if t.frontC n x then match g with
    | none=>none
    | some (k,i)=>match m i with
                  | none=>none
                  | some (_,j)=> if t.finalC n j then some (k+1,t.windC j) else none
    else none

variable {u: SiteX.Line (q:=q) (w:=w) (h:=h)}

structure Crew(u:Line (q:=q) (w:=w) (h:=h)) where
    cage :CageQ
    g:PondQ
    t:Surf
    info:ℕ
    c:ℕ
    bound:ℕ
    x:ℕ
    entrance:Stars
    exit0:ℕ → Stars
namespace Crew
variable (p:Crew u)
abbrev outR := collect p.t u.n p.x p.entrance p.exit0
abbrev src := p.cage.dataN
abbrev skill (x:ℕ):=u.D.chord p.src x p.info
abbrev stationP :=p.skill p.x
abbrev host0:= host u.r p.g p.bound
abbrev lampQ := p.t.frontC u.n p.x
structure Good (p:Crew u):Prop where
    pro:p.cage.Front u
    chart:u.Chart
    capcost : 4 ≤ p.c
    ix:p.x ∈ u.D.P
    fiat:p.g.f u.x p.info=p.t
    capw : ∀ i:ℕ,i ≤ p.bound→StampX p.info i u.D p.src p.c
    caps : ∀ i:ℕ,i ≤ p.bound→u.smallQ p.cage.visN i

abbrev hitP (p:Crew u)(k:ℕ):Prop:=Liaison u.D p.x p.cage.dataN p.t.A.1 k
structure Arrived(p:Crew u) :Prop where
    stable:p.Good
    next : p.lampQ=true →
          portM p.entrance ≤ p.bound ∧ p.stationP.rite p.c (Keel.broom u.r p.g p.bound) (portM p.entrance)
    tours :∀ k i,p.lampQ=true→p.entrance=some (k,i)→p.hitP k∧u.D.curve p.t.A.1 k true p.x=some i∧
                                            Partner u p.t p.src i (p.exit0 i)

end Crew
end BadgeX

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
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Era

variable {u:Line (q:=q) (w:=w) (h:=h)}
def budget (r:Rock q w h):ℕ:=bootC r+1
def tariff (r:Rock q w h):ℕ:=budget r+powder 100+Bullet.roomS+16

structure Spell (s:Surf) (u:Line (q:=q) (w:=w) (h:=h)) :Prop where
     a : s.days.1 ≤ roof u.r u.x
     b : s.days.2 ≤ roof u.r u.x
     c0 : s.chartQ.1 ≤ u.r.w.ell*Moon.M u.r u.x
     c1:s.chartQ.2 ≤ 2^(planets u.r u.x*u.v.e)
     d : enc s.dye  ≤ WaresCap u.r u.x
     t : s.sunset.2.1  ≤ u.n∧s.sunset.2.2 ≤ u.n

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

abbrev Rus:= (ℕ × Bool) × Coin × ℕ × History × ℕ
abbrev GridY:=ℕ×Surf×Rus
abbrev allQ : Cub ℕ GridY:=⟨_,Kn.unpack⟩
abbrev skyG:PondQ:=⟨_,allQ.runs.right.left⟩
abbrev rx:Cub ℕ Rus:=⟨_,allQ.runs.right.right⟩
def shelf(k:Knob):Knob:=
   let p(a:Cub ℕ ℕ):Cub ℕ ℕ:= ⟨_,a.runs.comp allQ.runs.left⟩
   ⟨p k.height,p k.bank,p k.store⟩
def tin : Tear := Amber.first0 ⟨_,rx.runs.right.left⟩
abbrev pin1 : Sight:= ⟨_,rx.runs.right.right.left⟩
abbrev packC:Sight:=⟨_,rx.runs.right.right.right.right⟩
def tone (old:Bool) (o:ℕ):Sight:=
     let H:=rx.runs.right.right.right.left
     if old then ⟨_,Kn.wash.comp (H.left.tuple (Kn.fix (hole o 0)))⟩ else
                 ⟨_,Kn.wash.comp (H.left.tuple (Kn.wash.comp ((Kn.fix o).tuple H.right)))⟩
def pitch (p:Crt)(i:ℕ):Crt:=
     let q:= Age.styx p
     let s:Scout:=(q.1,q.2.1,i,q.2.2.2)
     (p.1,p.2.1,s,Age.env p)
abbrev rate0(u:Crt)(b:ℕ):ℕ:= hole (enc (pitch u b)) (hole 1 0)
def prefixD (b:ℕ):Sight:=
     let p:= (Kn.unpack (α:=Crt)).comp packC.runs
     let q:=p.right.right.left
     let s:= q.left.tuple (q.right.left.tuple ((Kn.fix b).tuple q.right.right.right))
     let t:=p.left.tuple (p.right.left.tuple (s.tuple p.right.right.right))
     ⟨_,Kn.wash.comp ((Kn.wash.comp t).tuple (Kn.fix (α:=ℕ) (hole 1 0)))⟩

abbrev Health (p:MintV): Coin:=Coin.ofZ (2^p.coin)
abbrev range0 (p:MintV):= (2:ℝ)^p.coin
def powerF (p:MintV):Tear:= syrup (Health p)
def falls (p:Sight) :Cub ℕ Bool:=⟨_,p.runs.eq (Kn.fix 0)⟩

abbrev visitAt (p:ℕ):Kiwi:= Flash.clan (Keel.foilT skyG) (p-1)
def spreadC (f:Sight)(k:Knob)(c:Coin): Cog:=
    Song.pleas (falls f) (choir k (.solo 0 ⟨_,Kn.fix c⟩)) (Bullet.snap f)
def dose (k:Knob)(p:MintV): Lyric:= Amber.shade (spreadC pin1 k (Coin.inv (Health p))) p.coin (powerF p)
def puff (i n:ℕ)(k:Knob)(s:Scheme):Lyric:=
    let f:Sight:=prefixD n
    let e:Lyric:= .solo 0 ⟨_,Kn.fix (Coin.ofZ 1)⟩
    .use 0 (Pier.escort s (visitAt i) (Song.pleas (falls packC) (choir k e) (Bullet.snap f)))
def nook (i:ℕ)(k:Knob)(s:Scheme):ℕ → Lyric
   | 0=>zeroE
   | j+1=> Reed.Lu.sup (nook i k s j) (puff i j k s)
def gemini (i:ℕ)(k:Knob)(s:Scheme)(p:MintV)(T:ℕ):Lyric:=
    let h:= times (Amber.moonF tin p.prism) (dose k p)
    let v:= Amber.blossoms (visitAt i) s (Wear.tone false 1) p.coin (powerF p)
    times (times h v) (boostR (nook i k s T))

abbrev markR(r:Rock q w h)(i:ℕ): Tear:= by
    let k:= (skyG.runs.right.left.left).comp (Kn.first (β:=ℕ))
    have ht:= Was.edgeK r Kn.next (Hood.bloomK r k Kn.next (i-1)).pred
    exact ⟨_,Coin.ofK ht.ZofN⟩
abbrev moss (p:MintV) (i:ℕ)(r:Rock q w h) :Lyric :=
       times (Amber.moonF tin p.prism) (Amber.moonF (markR r i) 2)
abbrev past (k:Knob) (p:MintV) (f:Sight):Lyric:=
    Amber.petal f (2*p.sealR) (awry k (2*p.sealR))
def bia (b:Bool)(p:MintV)(k:Knob):Lyric:=
   let l:= past k p (Wear.tone false (if b then 1 else 2))
   if b then diff l (past k p (Wear.tone true 5)) else l

abbrev shapeC (k:ℕ): Cub ℕ Bool:=⟨_,rx.runs.left.left.eq (Kn.fix k)⟩
abbrev sourceB (b:Bool) : Cub ℕ Bool:= by
   let h:=rx.runs.left.right
   cases b
   · exact ⟨_,h.cond (Kn.fix false) (Kn.fix true)⟩
   exact ⟨_,h⟩

/-- mask kind2 and kind1 use lit-only pricing. -/
def coast (p:MintV)(c:Knob)(r:Rock q w h)(s:Scheme)(b:Bool)(i:ℕ):Cog:=
    let t:= p.inputH
    let v:= Song.pleas (shapeC 1) (roost c (moss p i r) t) (roost c (gemini i c s p r.w.p.T) t)
    let e:= snow c t
    if i=0 then e else Song.pleas (shapeC 0) (roost c (bia b p c) t)
                                  (Song.pleas (sourceB b) v e)
def hub (r:Rock q w h):Gate:= Mica.host r skyG (Era.budget r)
abbrev grainq (p:MintV)(k:Knob)(r:Rock q w h)(s:Scheme)(b:Bool):Cog:=
     (hub r).openE s (coast p k r s b)

namespace Paper
def same (x y : Lyric):Prop:= x.weight=y.weight∧ x.tail=y.tail ∧ ∀ c, Lyric.cost x c=Lyric.cost y c

abbrev noneT : Tags:=⟨0,0,0,0,0,0⟩
def money0 (p:MintV)(f:Lyric)(c:ℕ):ℕ:=
   let r:=reset f p.inputH
   Lyric.cost r c+ Lyric.tail r
def budgetD (p:MintV)(r:Rock q w h):ℕ:=
   let k:=knob r noneT
   let s:= schedule r noneT
   let c:=Era.tariff r
   let v(f):= money0 p f c
   c+v (bia true p k)+v (bia false p k)+v (gemini 1 k s p r.w.p.T)+v (moss p 1 r)
end Paper
end Wear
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
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber Wear Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Rime
structure Nest(u:Line (q:=q) (w:=w) (h:=h)) where
    snow0: Crew u
    diploma:Rus
    tune:MintV

namespace Nest
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (s:Nest u)
abbrev ray:=s.snow0
abbrev krod (u:Line (q:=q) (w:=w) (h:=h)):=shelf (knob u.r u.v)
abbrev a:=s.ray.src
abbrev v:=s.ray.info
abbrev t:=s.tune
abbrev H:=u.D.high s.a
abbrev T:=s.H+budgetD s.t u.r*u.D.D s.a
abbrev home:=s.ray.stationP
abbrev whereF(x:ℕ):=s.ray.skill x
abbrev beaming := Chor (krod u) (Era.tariff u.r) s.T s.home
abbrev optic := s.diploma.1
abbrev addr1:= s.diploma.2.2.1
abbrev addr2:= s.diploma.2.2.2.1
abbrev capV:=s.diploma.2.2.2.2
abbrev cut := s.diploma.2.1
def addr3(o:ℕ):ℕ:=hole s.addr2.1 (hole o s.addr2.2)
def catshot(i:ℕ):ℕ:= rate0 (dec s.capV) i
structure Good (s:Nest u):Prop where
    grip:s.ray.Arrived
    matches0:s.ray.g=skyG
    earning:s.ray.c=Era.tariff u.r
    scores:s.v=enc ((s.ray.src,s.ray.t,s.diploma):GridY)
    arch:s.ray.bound=Era.budget u.r
    large0:budgetD s.t u.r ≤ u.v.slope

/-- score service at another location.W-clock sufficient. power j normalizer. -/
def VoiceS(x y j:ℕ)(A:ℝ): Prop := ∃ b m,
    y=hole b m∧ u.D.W b+u.D.D s.a ≤ u.D.W s.a∧
                 u.D.Voice b x m (u.D.high b) j A

structure Etude (s:Nest u)(k i:ℕ):Prop where
    low:Liaison u.D s.ray.x s.a s.ray.t.A.1 k
    yoke:u.D.curve s.ray.t.A.1 k true s.ray.x=some i

namespace Good
variable {s:Nest u} (hp:s.Good)
include hp

def maxs (t:ℕ → ℝ):ℕ → ℝ
    | 0=>0
    | i+1=> max (maxs t i) (t i)
end Good
end Nest
end Rime
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria.Rime.Nest
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber Wear Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ}
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable {s:Nest u}
namespace Good
variable (hp:s.Good)
include hp

abbrev C0 (s:Nest u):=budgetD s.t u.r
abbrev title (s:Nest u):=iris s.ray.outR
abbrev capsum (s:Nest u)(v:ℝ):= |v| ≤ massB s.t.inputH (u.D.D s.a)
abbrev sailed(s:Nest u)(f:Cog)(X:ℝ):=
     s.home.band (C0 s) s.H s.t.inputH f X
abbrev holding(s:Nest u)(b:Bool)(X:ℝ):=
     sailed s (coast s.t (krod u) u.r u.D.s b (title s)) X
abbrev gross(s:Nest u)(b:Bool)(X:ℝ):=
    sailed s (grainq s.t (krod u) u.r u.D.s b) X

end Good
end
end ExactDerandomization.Cambria.Rime.Nest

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

def tally (x:Word)(i:ℕ):ℕ:=
    r.P.size x * min (r.n x) (r.w.p.M^i)
lemma tallyK {α}[Wire α]{i:PT α ℕ}(he:Kn i):Kn (fun x a=>tally r x (i x a)):=
   (show Kn (fun x (_:α)=>r.P.size x) from fun _ _=>r.P.eSize).times (Kn.cap r.nKn (Kn.fix _) he)

def dbox (n k:ℕ):Coin:=Coin.ofZ ((min n (2^k))^4:ℕ)
abbrev qua (n k:ℕ):Coin:=Coin.inv (dbox n k)
def qq (n k:ℕ): Coin:=Coin.mult (Coin.ofZ ((side n k)^4:ℕ)) (Coin.inv (Coin.ofZ (n^4:ℕ)))
def quo (n a k:ℕ):Coin:=
      Coin.mult (Coin.mult (qua n k) (dbox n a))
                 (Coin.mult (qq n a) (Coin.inv (qq n (max a k))))
def rawcoins(n k:ℕ):Coin:= Coin.mult (qua n k) (Coin.inv (qq n k))
def sbase(n k:ℕ):Coin:=Coin.mult (Coin.inv (Coin.ofZ 2)) (dbox n k)

def zet :Coin:=Coin.place 1 (4096*400*1000000*1000)

section
variable {α}[Wire α]{n a k:PT α ℕ}
lemma dboxK (h:Kn n)(he:Kn k):Kn (fun x p=>dbox (n x p) (k x p)):=
    Coin.ofK (((Kn.cap h (Kn.fix 2) he).power 4).ZofN)
lemma qqK (h:Kn n)(he:Kn k):Kn (fun x p=>qq (n x p) (k x p)):=
   Coin.multK (Coin.ofK (((Print.asideK h he).power 4).ZofN)) (Coin.invK (Coin.ofK ((h.power 4).ZofN)))
lemma largeK {α}[Wire α]{t s:PT α ℕ}(h:Kn t)(e:Kn s):Kn (fun x a=>max (t x a) (s x a)):=by
    simpa only [max_def] using h.cond_le e e h
lemma quoK(h:Kn n)(ht:Kn a)(he:Kn k):Kn (fun x p=>quo (n x p) (a x p) (k x p)):=by
   exact Coin.multK (Coin.multK (Coin.invK (dboxK h he)) (dboxK h ht)) (Coin.multK (qqK h ht)
                                                     (Coin.invK (qqK h (largeK ht he))))
lemma rawK (h:Kn n)(he:Kn k):Kn (fun x p=>rawcoins (n x p) (k x p)):=
   Coin.multK (Coin.invK (dboxK h he)) (Coin.invK (qqK h he))
end
end Aqua

namespace WindY
abbrev tx:ℕ:=Fintype.card Env.Atom
variable (r:Rock q w h)
def shower (x:Word) (j:ℕ):Coin:=
    let s:= 2^(planets r x*(r.w.ell * lb tx))
    Coin.inv (Coin.ofZ ((min s (tx^j)):ℕ))
lemma showerK {α}[Wire α]{g :PT α ℕ}(h:Kn g):Kn (fun x a=>shower r x (g x a)):=
     Coin.invK (Coin.ofK ((Kn.cap (upclock r _) (Kn.fix _) h).ZofN))
end WindY

/- environment remap for copy arcs -/
namespace Prism
def swap (n M i j:ℕ) (s:Issue):Issue:= (Print.stretch n M i s.1,Print.stretch n M j s.2.1,s.2.2)
lemma swapK {α}[Wire α]{n i j:PT α ℕ}{s:PT α Issue}(hn:Kn n)(hi:Kn i)(hj:Kn j)(hs:Kn s)(M):
   Kn (fun x a=> swap (n x a) M (i x a) (j x a) (s x a)):=
   (Print.stretchK hn (Kn.fix M) hi hs.left).tuple ((Print.stretchK hn (Kn.fix M) hj hs.right.left).tuple hs.right.right)
def leftE (s:Issue):Issue:=(s.1,s.2.2,s.2.1)
def rightE (s:Issue):Issue:=(s.2.2,s.2.1,s.1)
def crossE (s:Issue):Issue:=(s.2.1,s.1,s.2.2)

end Prism
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
noncomputable section
open scoped Classical

namespace Garden

variable (w:Wares)
abbrev fence(a:Crt):Scout:= Age.styx a
abbrev m(a:Crt):=Age.MV a
abbrev origin(a:Crt):= (fence a).2.1
abbrev stageQ(a:Crt):=(fence a).1.1
abbrev params(a:Crt):ID:= (fence a).1
abbrev greenY(a:Crt):=(fence a).1.2.2.1
abbrev matchZ(a:Crt):=(fence a).2.2.2
abbrev countO(a:Crt):= if origin a=1 then w.p.T else (fence a).2.2.1

def asker (a:Crt) := (range (greenY a+m a+1)).filter fun k=> (if origin a=0 then stageQ a-1 else stageQ a) ≤ k+pad w.p
def foreground (a:Crt)(b:Bool):Finset Ray:=
   if b then
     if origin a=0 then (if stageQ a=0 then ∅ else asker w a ×ˢ range (w.p.M*w.p.M))
     else (asker w a ×ˢ range (if countO w a=0 then 1 else 2) ∪
            if origin a=1 then {(stageQ a,2)} else ∅)
   else if matchZ a=true ∧ origin a≠4 then {(greenY a,0)} else ∅

def atmos (c:Crt)(q:Seed):Prop :=
    q=Seed.along q.2 q.x q.y ∧ q.x<w.p.K∧q.y<w.p.K ∧
         q.fog.habitat w (greenY c) (m c) (Age.g c) (foreground w c q.fog.first0)
def retired(c:Crt) (q:Seed):Prop:=
     q=Seed.old true q.x ∧ Age.g c ≠ 0 ∧ q.x < capacity 2 w.p.K (Age.L (m c)) (Age.g c-1)
def began(c:Crt) (q:Seed):Prop:=
     q=Seed.old false q.x ∧ Age.g c=0∧ origin c=0 ∧ stageQ c=0∧ q.x<2
def ace (c:Crt)(q:Seed):Prop:=atmos w c q ∨ retired w c q ∨ began c q

abbrev Lead:=Crt × Seed
abbrev Pan:=ℕ×ℕ
def clean (w:Wares)(p:Pan):Bool:=decide (enc (dec p.2:Seed)=p.2 ∧ ace w (dec p.1) (dec p.2))
namespace Plot
open Helix.GK
variable {α β}[Wire α][Wire β]{b:PT α Bool}{n k :PT α ℕ}
lemma wall {f h:PT α β}(hp:Kn f)(he:Kn h):GK (fun x a=> f x a=h x a):=by
    convert eqG (Kn.wash.comp hp) (Kn.wash.comp he) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; exact ⟨fun e=>congrArg enc e,fun v=>(Wire.eq _).symm.trans ((congrArg dec v).trans (Wire.eq _))⟩
lemma matt {f g:PT α Prop}(h:Kn b)(he:GK f)(hg:GK g):GK (fun x a=> if b x a then f x a else g x a):=by
    let h1:=GK.forth h
    convert orG (h1.andG he) (h1.notG.andG hg) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; split <;> simp_all
lemma countEat (h:Kn n)(he:Kn k)(j:ℕ):GK (fun x a=> n x a<j^ (k x a)):=by
   convert GK.ltG h (Kn.cap h.succ (Kn.fix j) he) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; omega
variable {a:PT α Crt}{r:PT α Ray}{f:PT α Fog}{s:PT α Seed}
lemma askG (h:Kn a)(g:Kn k):GK (fun x p=> k x p ∈ asker w (a x p)):=by
   have p:=h.right.right.left
   have hp:=p.left.left
   let hx:=p.left.right.right.left.add h.right.left.left
   convert (ltG g hx.succ).andG (leG (p.right.left.cond_eq (Kn.fix 0) hp.pred hp)
                                                   (g.add (Kn.fix (pad w.p)))) using 1
   all_goals try with_reducible_and_instances rfl
   ext x q; simp only [asker,mem_filter,mem_range]
lemma fgG (h:Kn a)(hp:Kn r)(hg:Kn b):
    GK (fun x u=>r x u∈ foreground w (a x u) (b x u)) :=by
    have he:=h.right.right.left
    let i:=he.left.left
    let t:=he.right.left
    let N:= t.cond_eq (Kn.fix 1) (Kn.fix w.p.T) he.right.right.left
    let k(e:ℕ):=GK.eqG t (Kn.fix e)
    let so:= (forth he.right.right.right).andG ((k 4).notG)
    let z:= wall hp (he.left.right.right.left.tuple (Kn.fix 0))
    let v:= asker w
    let q:= askG w h hp.left
    let u:= (GK.notG (eqG i (Kn.fix 0))).andG (q.andG (ltG hp.right (Kn.fix (w.p.M*w.p.M))))
    let Q:=q.andG (ltG hp.right (N.cond_eq (Kn.fix 0) (Kn.fix 1) (Kn.fix 2)))
    let Z:= Q.orG ((k 1).andG (wall hp (i.tuple (Kn.fix 2))))
    convert matt hg (ifG u Z t (Kn.fix 0)) (so.andG z) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; unfold foreground; split <;> grind

lemma fogK (h:Kn a)(e:Kn f):Kn (fun x u=> (f x u).ray (greenY (a x u))):=
     let p:=h.right.right.left.left.right.right.left
     let q:=e.left.right
     (q.left.left.cond (p.add q.left.right) (p.sub q.left.right)).tuple q.right.left

lemma reachK {m g a k:PT α ℕ}(h:Kn m)(e:Kn g)(hp:Kn a)(he:Kn k):
  Kn (fun x v=> Stair.reach ⟨m x v,0,⟨a x v,0,0⟩,w.ell⟩ (k x v) (g x v)) :=
    h.sub (Aqua.largeK (Age.gapK h e) (((hp.sub he).add (he.sub hp)).succ))
lemma yokeK {m g a k:PT α ℕ}(h:Kn m)(e:Kn g)(hp:Kn a)(he:Kn k):
  Kn (fun x v=> Stair.yoke ⟨m x v,0,⟨a x v,0,0⟩,w.ell⟩ (k x v) (g x v)):=by
    convert e.cond_eq (Kn.fix 0) (Kn.fix 0) (reachK w h e.pred hp he) using 1
    all_goals try with_reducible_and_instances rfl
    ext x v; cases g x v <;> simp only [ite_true, if_true,Nat.succ_ne_zero,ite_false, if_false] <;> rfl
lemma habG (h:Kn a)(e:Kn f):GK (fun x p=> (f x p).habitat w (greenY (a x p)) (m (a x p)) (Age.g (a x p))
                                             (foreground w (a x p) (f x p).first0)):=by
   have q:= fogK h e
   let t:= e.left.right
   let s:= h.right.left
   let A:= h.right.right.left.left.right.right.left
   let I:= (s.left.sub t.right.right).pred
   let u:=(leG (yokeK w s.left s.right A q.left) I).andG
                        (ltG I (reachK w s.left s.right A q.left))
   let v:=eqG (s.left.sub I.succ) t.right.right
   let V:= wall t.left (A.cond_le q.left ((Kn.fix true).tuple (q.left.sub A))
                                              ((Kn.fix false).tuple (A.sub q.left)))
   let w':= countEat e.right.right ((Kn.fix w.ell).times t.right.right) Print.rad
   convert (fgG w h q e.left.left).andG (u.andG (v.andG (V.andG w'))) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; unfold Fog.habitat Stair.layers; simp only [mem_Ico]; rfl
lemma atmosK(h:Kn a)(e:Kn s):GK (fun x p=>atmos w (a x p) (s x p)):=
    let q:= e.left.right
    (wall e (((Kn.fix (2:ℕ)).tuple q).tuple e.right)).andG
       ((ltG q.left (Kn.fix _)).andG ((ltG q.right (Kn.fix _)).andG (habG w h e.right)))
lemma oldKn {q:PT α ℕ}(h:Kn q)(b:Bool):Kn (fun x p=>Seed.old b (q x p)):=
    ((Kn.fix _).tuple (h.tuple (Kn.fix _))).tuple (Kn.fix _)
lemma retireK(h:Kn a)(e:Kn s):GK (fun x p=>retired w (a x p) (s x p)):=
    let q:= e.left.right.left
    let p:= h.right.left
    let m:= (((Kn.fix (cexpo 2 w.p.K)).times (Age.gapK p.left p.right.pred)).times (Kn.fix 4))
    (wall e (oldKn q true)).andG ((notG (eqG p.right (Kn.fix 0))).andG (countEat q m 2))
lemma beganK(h:Kn a)(e:Kn s):GK (fun x p=>began (a x p) (s x p)):=
   let q:=e.left.right.left
   let p:=h.right.right.left
   (wall e (oldKn q false)).andG ((eqG h.right.left.right (Kn.fix 0)).andG
                      ((eqG p.right.left (Kn.fix 0)).andG ((eqG p.left.left (Kn.fix 0)).andG
                                                    (ltG q (Kn.fix 2)))))
lemma cleanK (h:Kn a)(e:Kn s): GK (fun x p=> ace w (a x p) (s x p)):=
   (atmosK w h e).orG ((retireK w h e).orG (beganK h e))
lemma basin : Kn (fun (_:Word)(p:Pan)=> Garden.clean w p) :=
   let h:= (Kn.unpack (α:=Seed)).comp (Kn.next (α:=ℕ))
   decideK ((eqG (Kn.wash.comp h) Kn.next).andG (cleanK w (Kn.unpack.comp Kn.first) h))
end Plot
end Garden
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
open Cambria Cambria.Wear Garden
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Blade
abbrev Embellish:= Surf× Rus
def bald : Embellish:= default

namespace HullT
variable (r:Rock q w h)

abbrev determine(k:Crt)(b:Bool):ℕ:=if b then greenY k else (params k).2.2.2
def tides (x:Word)(k:Crt)(b:Bool)(p:Rill.History) : Cambria.Hull:=
     ((Aqua.tally r x (stageQ k),(params k).2.1,determine k b),p,dec (Age.env k))
lemma tideK {α}[Wire α]{a:PT α Crt}{v:PT α Bool}{p:PT α Rill.History}
    (h:Kn a)(e:Kn v)(ht:Kn p):Kn (fun x w=>tides r x (a x w) (v x w) (p x w)):=
   let s:=h.right.right.left.left
   let p:=s.right.right
   ((Aqua.tallyK r s.left).tuple (s.right.left.tuple (e.cond p.left p.right))).tuple
                                            (ht.tuple (Kn.unpack.comp h.right.right.right))
end HullT

namespace Crest
abbrev portN (a i:ℕ):Rill.History:=(Was.atom i,a)
abbrev postN:= (Was.atom 0,((1,0):Arch))
def pastC (c:Crt)(i:ℕ):ℕ:= enc (stint c i (Age.g c-1))
def bronze (c:Crt)(h:Hull)(i:ℕ): Embellish:=
     ((h,portN 0 0,(pastC c 4,i),postN),(0,false),Coin.ofZ 0,0,(pastC c 3,i),0)
def newelf(n k:ℕ)(h:Hull)(i:ℕ):Embellish:=
     ((h,portN 0 (i+1),(0,0),postN),(1,true),Aqua.sbase n k,0,(0,0),0)

abbrev launch(k r:ℕ)(s:Scout)(q:Issue):ℕ:= enc (kit k (r,0) s (enc q))
abbrev op (t f x:ℕ):ℕ:= hole t (hole f x)
def ordinary(h:Hull)(b:Bool)(r j:ℕ)(q:Scout)(p:Issue)(c:Coin): Embellish:=
    ((h,portN 0 0,(launch 15 r q p,j),postN),(2,b),c,0,(launch 14 r q p,j),0)
def company(h:Hull)(r _ i j:ℕ)(q Q:Scout)(p:Issue)(c:Coin):Embellish:=
    let x:= Prism.leftE p
    let y:= Prism.rightE p
    let u:= launch 14 r q x
    ((h,(hole (launch 12 r q x) i,op u 0 i),(launch 15 r Q y,j),postN),(2,true),
                                                         c,op u 1 i,(launch 14 r Q y,j),0)
def twins(h: Hull)(r s:ℕ)(q:Scout)(i j M l n:ℕ)(p:Issue)(c:Coin):Embellish:=
    let x:= Prism.swap n M i j p
    ((h,portN 0 (3+(i+M)),(launch 15 r q x,s),(Was.atom (3+j),M,j)),
             (2,true),c,0,(launch 14 r q x,s),if i=0 then 0 else launch 17 r (bitV (detector l 0)) x)

section
variable {α}[Wire α]{a:PT α Crt}{H:PT α Hull}{j n r i l k :PT α ℕ}{p q:PT α Scout}{s:PT α Issue}{c:PT α Coin}
lemma pastK (h:Kn a)(i):Kn (fun x b=>pastC (a x b) i):=
   Kn.wash.comp ((Kn.fix _).tuple ((h.right.left.left.tuple h.right.left.right.pred).tuple h.right.right))
lemma bronzeK (h:Kn a)(he:Kn H)(hk:Kn i):Kn (fun x b=>bronze (a x b) (H x b) (i x b)):=
   (he.tuple ((Kn.fix _).tuple (((pastK h 4).tuple hk).tuple (Kn.fix _)))).tuple
           ((Kn.fix _).tuple ((Kn.fix _).tuple ((Kn.fix _).tuple (((pastK h 3).tuple hk).tuple (Kn.fix _)) )))
lemma opK (h:Kn n)(f:ℕ)(e:Kn i):Kn (fun x b=>op (n x b) f (i x b)):=
   Kn.wash.comp (h.tuple (Kn.wash.comp ((Kn.fix f).tuple e)))
lemma portK (h:Kn i): Kn (fun x b=>portN 0 (i x b)):=
    (Kn.wash.comp ((Kn.fix 0).tuple h)).tuple (Kn.fix 0)
lemma neoK (h:Kn n)(e:Kn k)(hu:Kn H)(hf:Kn i):Kn (fun x b=>newelf (n x b) (k x b) (H x b) (i x b)):=
   (hu.tuple ((portK hf.succ).tuple (Kn.fix _))).tuple ((Kn.fix _).tuple ((Coin.multK (Kn.fix _)
                                     (Aqua.dboxK h e)).tuple (Kn.fix _)))
lemma orbitK (n:ℕ)(h:Kn r)(e:Kn p)(hf:Kn s):Kn (fun x b=>launch n (r x b) (p x b) (s x b)):=
     Kn.wash.comp ((Kn.fix n).tuple ((h.tuple (Kn.fix 0)).tuple (e.tuple (Kn.wash.comp hf))))
lemma ordinaryK (h:Kn r)(e:Kn p)(hf:Kn s)(hg:Kn j)(hs:Kn H)(hx:Kn c)(b:Bool):
   Kn (fun x a=>ordinary (H x a) b (r x a) (j x a) (p x a) (s x a) (c x a)):=
    (hs.tuple ((Kn.fix _).tuple (((orbitK 15 h e hf).tuple hg).tuple (Kn.fix _)))).tuple
                 ((Kn.fix _).tuple (hx.tuple ((Kn.fix _).tuple (((orbitK 14 h e hf).tuple hg).tuple (Kn.fix _)))))
lemma companyK (h:Kn r)(e:Kn p)(hw:Kn q)(hf:Kn s)(hg:Kn j)(ht:Kn i)(hs:Kn H)(hx:Kn c)(_:Kn k):
   Kn (fun x a=>company (H x a) (r x a) (k x a) (i x a) (j x a) (p x a) (q x a) (s x a) (c x a)):=
    let L:=hf.left.tuple (hf.right.right.tuple hf.right.left)
    let R:= hf.right.right.tuple (hf.right.left.tuple hf.left)
    let t:= orbitK 14 h e L
    let u:= orbitK 14 h hw R
    (hs.tuple (((Kn.wash.comp ((orbitK 12 h e L).tuple ht)).tuple (opK t 0 ht)).tuple
                    (((orbitK 15 h hw R).tuple hg).tuple (Kn.fix _)))).tuple
            ((Kn.fix _).tuple (hx.tuple ((opK t 1 ht).tuple ((u.tuple hg).tuple (Kn.fix _)))))
lemma twinK(h:Kn H)(he:Kn r)(hw:Kn k)(hx:Kn p)(hf:Kn i)(ht:Kn j)(M:ℕ)(hu:Kn l)
       (hm:Kn n)(hD:Kn s)(hc:Kn c):
   Kn (fun x a=>twins (H x a) (r x a) (k x a) (p x a) (i x a) (j x a) M (l x a) (n x a) (s x a) (c x a)):=by
   have hg:=Prism.swapK hm hf ht hD M
   have hi:=portK ((Kn.fix 3).add (hf.add (Kn.fix M)))
   have hy:=orbitK 15 he hx hg; have hW:=orbitK 14 he hx hg
   have hq:= (Kn.wash.comp ((Kn.fix (0:ℕ)).tuple ((Kn.fix 3).add ht))).tuple ((Kn.fix M).tuple ht)
   have hC:Kn (fun x a=> bitV (detector (l x a) 0)):= (hu.tuple (hu.tuple (Kn.fix _))).tuple  (Kn.fix ((6,0,false):ChoiceX))
   exact (h.tuple (hi.tuple ((hy.tuple hw).tuple hq))).tuple
            ((Kn.fix _).tuple (hc.tuple ((Kn.fix _).tuple ((hW.tuple hw).tuple
                                   (hf.cond_eq (Kn.fix 0) (Kn.fix 0) (orbitK 17 he hC hg))))))
end
end Crest

namespace RowD
open Crest
variable (w:Wares)

def foreC (p:Crt): Scout:=
    let q:=fence p
    (q.1,q.2.1,q.2.2.1,false)
def school(p:Crt)(k:ℕ)(b:Bool):Scout:= ((stageQ p,(if b then stageQ p else (params p).2.1),k,max (greenY p) k),0,0,true)
def hinge (p:Crt)(u:ℕ):Scout:=
    let k:=stageQ p
    ((k,(params p).2.1,k,u),if origin p=2∨origin p=4 then 2 else 3,(countO w p)-1,true)
def coral (p:Crt)(k j:ℕ):Scout:=((stageQ p-1,(params p).2.1,k,max (greenY p) k),1,j,true)

variable {q w0 h:ℕ}(r:Rock q w0 h)
def dock(x:Word)(c:Crt)(s:Fog):Hull:= HullT.tides r x c s.first0 (s.tick r.w,s.event)
abbrev skies(x:Word)(c:Crt)(s:Fog):Issue:=
    Print.stepout (r.n x) (params c).2.1 (HullT.determine c s.first0) (s.tick r.w) s.event (dec (Age.env c))
def startF(x:Word)(_:Crt)(s:Fog):Coin:=
    let t:=WindY.shower r x (s.tick r.w)
    if s.2.1 then t else Coin.neg t
def scaleB (x:Word)(c:Crt)(s:Fog):Coin:= Coin.mult (startF r x c s)
                         (Aqua.quo (r.n x) (greenY c) ((s.ray (greenY c)).1))

def pickA(x:Word)(c:Crt)(s:Seed):Embellish:=
    let f:=s.fog
    let u:= dock r x c f
    let k:=f.ray (greenY c)
    let p:=f.budget (m c)
    let y:= skies r x c f
    let h:= scaleB r x c f
    if f.first0 then
      if origin c=0 then
         let M:=r.w.p.M
         if s.x=0 then twins u p s.y (coral c k.1 (k.2%M)) (k.2/M) (k.2%M) M (stageQ c-1) (r.n x) y h else bald
      else if k.2=0 then
         if s.x=0 then ordinary u true p s.y (school c k.1 false) y h else bald
      else if k.2=1 then
         Crest.company u p k.1 s.x s.y (hinge r.w c (stageQ c)) (school c k.1 true)
                                      y (Coin.mult h (Aqua.rawcoins (r.n x) (stageQ c)))
      else if s.x=0 then
              ordinary u true p s.y (hinge r.w c (max (greenY c) (stageQ c))) y (Coin.neg h)
           else bald
    else if s.x=0 then ordinary u false p s.y (foreC c) y (Coin.mult (startF r x c f) Aqua.zet) else bald

section
variable {α}[Wire α]{b:PT α Crt}{f:PT α Fog}{p:PT α Seed}{j i n:PT α ℕ}
lemma chartK(h:Kn b)(e:Kn f):(Kn (fun x a=>dock r x (b x a) (f x a))) :=
    HullT.tideK r h e.left.left ((((Kn.fix r.w.ell).times e.left.right.right.right)).tuple e.right.right)
lemma skiesK(h:Kn b)(e:Kn f):Kn (fun x a=>skies r x (b x a) (f x a)) :=
   let k:=h.right.right.left.left.right
   Print.stepK r.nKn k.left (e.left.left.cond k.right.left k.right.right)
       ((Kn.fix _).times e.left.right.right.right) e.right.right (Kn.unpack.comp h.right.right.right)
lemma startK(_:Kn b)(e:Kn f):Kn (fun x a=> startF r x (b x a) (f x a)) :=
   let k:=WindY.showerK r ((Kn.fix _).times e.left.right.right.right)
   e.right.left.cond k (Coin.negK k)
lemma scaleBK (h:Kn b)(e:Kn f):Kn (fun x a=> scaleB r x (b x a) (f x a)) :=
   Coin.multK (startK r h e) (Aqua.quoK r.nKn h.right.right.left.left.right.right.left
                                                           (Garden.Plot.fogK h e).left)
lemma cal (h:Kn b):Kn (fun x a=> foreC (b x a)):=
   let e:= h.right.right.left
   e.left.tuple (e.right.left.tuple (e.right.right.left.tuple (Kn.fix false)))
lemma skol (h:Kn b)(hp:Kn i)(g:Bool):Kn (fun x a=>school (b x a) (i x a) g):=by
   have he:=h.right.right.left.left
   have hf:=hp.tuple (Aqua.largeK he.right.right.left hp)
   cases g
   · exact (he.left.tuple (he.right.left.tuple hf)).tuple (Kn.fix _)
   exact (he.left.tuple (he.left.tuple hf)).tuple (Kn.fix _)
lemma canK (h:Kn b)(hp:Kn i): Kn (fun x a=> hinge w (b x a) (i x a)):=by
   have he:=h.right.right.left
   have hg:= he.left.left
   have hf:= he.right.left
   have hz:= (hf.cond_eq (Kn.fix 1) (Kn.fix w.p.T) he.right.right.left).pred
   have hk:Kn (fun x a=> (hinge w (b x a) (i x a)).2.1):=by
       convert hf.cond_eq (Kn.fix 2) (Kn.fix (α:=α) (2:ℕ))
                              (hf.cond_eq (Kn.fix 4) (Kn.fix (2:ℕ)) (Kn.fix (3:ℕ))) using 1
       all_goals try with_reducible_and_instances rfl
       ext x a; unfold hinge; grind
   exact (hg.tuple (he.left.right.left.tuple (hg.tuple hp))).tuple (hk.tuple (hz.tuple (Kn.fix true)))
lemma coalK (h:Kn b)(he:Kn i)(hp:Kn j): Kn (fun x a=> coral (b x a) (i x a) (j x a)) :=
   let u:=h.right.right.left.left
   (u.left.pred.tuple (u.right.left.tuple (he.tuple (Aqua.largeK u.right.right.left he)))).tuple
                              ((Kn.fix 1).tuple (hp.tuple (Kn.fix _)))
lemma pollen (h:Kn b)(e:Kn p):Kn (fun x a=> pickA r x (b x a) (p x a)):= by
   have hf:= e.right
   have hp:=h.right.right.left.left
   have ht:=hp.left; have hz:=hf.left.left
   have hh:=e.left.right
   have hJ:=chartK r h hf
   have hv:= h.right.left.left.sub hf.left.right.right.right
   have hW:=hf.right.left.cond hv.pred.succ hv.pred
   have he:= Garden.Plot.fogK h hf
   have hs:= skiesK r h hf
   have hN:= scaleBK r h hf
   let n:=r.nKn (α:=α)
   let M:= Kn.fix (α:=α) r.w.p.M
   let z(f:PT α Embellish)(hp:Kn f):= hh.left.cond_eq (Kn.fix 0) hp (Kn.fix bald)
   exact hz.cond
       (h.right.right.left.right.left.cond_eq (Kn.fix 0)
            (z _ (Crest.twinK hJ hW hh.right (coalK h he.left (he.right.mod M))
                             (he.right.div M) (he.right.mod M) r.w.p.M ht.pred n hs hN))
            (he.right.cond_eq (Kn.fix 0)
               (z _ (Crest.ordinaryK hW (skol h he.left false) hs hh.right hJ hN true))
            (he.right.cond_eq (Kn.fix 1) (Crest.companyK hW (canK r.w h ht) (skol h he.left true) hs
               hh.right hh.left hJ (Coin.multK hN (Aqua.rawK n ht)) he.left)
               (z _ (Crest.ordinaryK hW (canK r.w h (Aqua.largeK hp.right.right.left ht)) hs hh.right hJ (Coin.negK hN) true)))))
       (z _ (Crest.ordinaryK hW (cal h) hs hh.right hJ (Coin.multK (startK r h hf) (Kn.fix _)) false))
end

end RowD
end Blade
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
open Cambria Cambria.Wear Garden Blade Cambria.BadgeX Terrain
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Lily
variable (r:Rock q w h)
abbrev defaultH (x:Word)(c:Crt):Hull:= HullT.tides r x c true (0,0)
def recruit (x:Word)(s: Garden.Lead):Embellish:=
   let w:= s.1
   let p:=s.2
   let h:=defaultH r x w
   if p.1.1=0 then Crest.bronze w h p.x
   else if p.1.1=1 then Crest.newelf (r.n x) (greenY w) h p.x
   else RowD.pickA r x w p

def arms (x:Word)(p:Pan):Embellish:=
   if Garden.clean r.w p then recruit r x (dec p.1,dec p.2) else bald
def wraps (x:Word)(p:Pan):GridY:=(p.1,arms r x p)
def pose0 (x:Word)(a:Mold.Croft):Aide:=
    (arms r x (pointer a.1 1,a.2.1)).1.priceC a.2.2
lemma armsK:Kn (arms r) := by
   have h:= Kn.first (α:=ℕ) (β:=ℕ); have e:= Kn.next (α:=ℕ) (β:=ℕ)
   have hs:=(Kn.unpack (α:=Crt)).comp h
   have he:=(Kn.unpack (α:=Seed)).comp e
   have hf:=HullT.tideK r hs (Kn.fix true) (Kn.fix ((0,0):Rill.History))
   have hp:=he.left.left; have hz:=he.left.right.left
   exact (Garden.Plot.basin _).cond
             (hp.cond_eq (Kn.fix 0) (Crest.bronzeK hs hf hz)
                         (hp.cond_eq (Kn.fix 1) (Crest.neoK r.nKn hs.right.right.left.left.right.right.left hf hz)
                               (RowD.pollen r hs he))) (Kn.fix _)
attribute [local irreducible] arms RowD.pickA
def poseX:Pose:= by
   have he:= (Kn.first (α:=ℕ) (β:=Rill.History))
   let k:= Kn.wash.comp ((Kn.fix (1:ℕ)).tuple (((Kn.unpack (α:=Crt)).comp he).right))
   have h:= armsK r
   exact ⟨_,Surf.Prep.aideK (h.comp (k.tuple Kn.next.left)).left Kn.next.right⟩

def bay (x:Word)(a:ℕ):ℕ:=
   let p:= Reed.V x a
   enc (wraps r x (p.1,p.2.1))
lemma bayK:Kn (bay r):=
   Kn.wash.comp ((Kn.first.tuple (armsK r)).comp (Reed.VK.left.tuple Reed.VK.right.left))
abbrev liftq (r:Rock q w h) := Fret.Seats.transformed (Cub.mk (bay r) (bayK r))
def foreP (v: Tags)(p:MintV)(base:Cog) : ℕ → Cog
  | 1=> liftq r (grainq p (Wear.shelf (knob r v)) r (schedule r v) true)
  | 2=> liftq r (grainq p (Wear.shelf (knob r v)) r (schedule r v) false)
  | 5=>base
  | _=> liftq r ((hub r).garden (schedule r v))

abbrev prog (v:Tags)(p:MintV)(base:Cog) := Studio.arrange (foreP r v p base) 5
attribute [local irreducible] bay Lily.poseX
attribute [local irreducible] Lily.recruit Arena.Gate.garden Wear.coast

namespace Service
open Cambria.Rime Rime.Nest Rime.Nest.Good
open Fret.Seats
variable {u:Line (q:=q) (w:=w) (h:=h)} {p:MintV}
structure Fits (s:Nest u) (v:Fabric u) (i j:ℕ) :Prop where
    good:s.Good
    cageX:s.ray.cage=(v.α s.t i)
    book : wraps u.r u.x (s.ray.src,j)=(s.a,s.ray.t,s.diploma)
    yarn : u.s.pave=poseX u.r
namespace Fits
set_option maxHeartbeats 200000
variable {s:Nest u}{v:Fabric u}{i j}(h0:Fits s v i j)
include h0

abbrev prS (s:Nest u)(j:ℕ):Seats:=Studio.stk u s.a s.ray.x j
end Fits
end Service
end Lily
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
open Cambria Cambria.Wear Garden Blade Terrain Terrain.Bank BadgeX
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Fen
variable (w:Wares)

variable (v:Fabric u)
abbrev owner(a:Fabric u)(i:ℕ):Crt:=kit 1 (a.m,i) (bitR a.t) (enc (Print.issued a.dye))
abbrev year(a:Fabric u): Est.Stair:=a.t.stair u.plotM a.m
abbrev ashes (a:Fabric u)(b:Bool):Est.Flame u.n:=
                      if b then a.t.start u.plotM a.roll a.m else a.t.companion u.plotM a.roll
abbrev gridR (a:Fabric u)(b:Bool): Axis:=
    if b then a.t.plan u.plotM else (a.t.plan u.plotM).narrowed a.t.t

open Census
abbrev area(v:Fabric u)(b:Bool)(i:ℕ):Finset Arc:= tracks (year v) (ashes v b).rays i
def chenille (b:Bool)(z:Arc×ℕ×ℕ):Seed:= Seed.along (drops (year v) b z.1) z.2.1 z.2.2
def fanD (i:ℕ)(b:Bool):Finset (Arc×ℕ×ℕ):= area v b i ×ˢ ((range v.Rslots)×ˢ(range v.Rslots))

end Fen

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

/-- Arithmetic library with distinguished variable leaves -/
inductive Folk where
    | var (i:ℕ)
    | pin (a:ℕ)
    | play (p:Doop)(a b:Folk)
namespace Folk

def bind (f:ℕ → Lyric) :Folk → Lyric
    | var i => f i
    | pin a=>kohn a
    | play p a b=>bi p (bind f a) (bind f b)
def meanF (f:Folk)(a:ℕ→ℝ):ℝ:=match f with
    | var i=> a i
    | pin x=> x
    | play p b c=>p.val (b.meanF a) (c.meanF a)

abbrev sum := play .plus
abbrev diff := play .minus
abbrev times := play .prod
abbrev join := play .greater
abbrev meet := play .lesser
abbrev flop (p:Folk) := play .flip p (pin 1)
abbrev price (x:ℕ) := flop (pin x)
@[simp] lemma val0 (a v):meanF (pin a) v=a:=rfl
@[simp] lemma val1 (a b v):meanF (sum a b) v=a.meanF v+b.meanF v:=rfl
@[simp] lemma val2 (a b v):meanF (Folk.diff a b) v=a.meanF v-b.meanF v:=rfl
@[simp] lemma val3 (a b v):meanF (Folk.times a b) v =a.meanF v*b.meanF v:=rfl
@[simp] lemma val4 (a b v):meanF (join a b) v =max (a.meanF v) (b.meanF v):=rfl
@[simp] lemma val5 (a b v):meanF (meet a b) v =min (a.meanF v) (b.meanF v):=rfl
@[simp] lemma outV (a v):meanF (var a) v=v a:=rfl
abbrev lo(a b x :Folk):=meet b (join a x)
abbrev tick (p:Folk):= lo (pin 0) (pin 1) p
abbrev power4(p:Folk): Folk:=let i:=Folk.times p p; Folk.times i i
def heaven(p:Folk):Folk:=power4 (tick (Folk.times (pin 2) p))
def sweetF(p:Folk):Folk:=
    Folk.times (price 2) (sum (heaven p) (Folk.diff (pin 1) (heaven (Folk.diff (pin 1) p))))
@[simp] lemma lowF(a b x v):meanF (lo a b x) v=clip (meanF a v) (meanF b v) (meanF x v):=rfl

abbrev powerZ :=4096*400*1000000*1000
abbrev az:=4096
abbrev az2:=4096*400
def climate (t:ℕ)(p:Folk):Folk :=
   sweetF (Folk.diff (Folk.times (pin t) p) (pin 1))
def vacation(p:Folk):Folk:=
    let M:=powerZ
    let r:= price M
    let v:= Folk.times (pin M) (lo (price (M*2)) r p)
    Folk.times (pin 2) (flop (Folk.times (pin 2) v))
def gourd(n:ℕ)(p x:Folk) :Folk:=Folk.times p (Folk.diff (pin 1) (climate (n*1000) x))

abbrev fever(P:Const):Folk:=pin (P.T+32)
def localq (P:Const)(x:Folk): Folk:=
    let k:=lo (pin 0) (fever P) x
    let h:=Folk.diff k (price az)
    sum (Folk.times (price az) (power4 (tick (Folk.times (pin az) h))))
             (join (pin 0) (Folk.diff h (price az)))

def sliceF (M i:ℕ)(p:Folk) :Folk:=
   let f:=climate 128 p
   sum (if i=0 then Folk.diff (pin 1) f else pin 0) (Folk.times f (price M))
def binC(P:Const)(zero0:Bool)(j:Option ℕ)(w x:Folk):Folk:=
    let a:=lo (price 2) (fever P) x
    let h:=if zero0 then pin 1 else Folk.diff (pin 1) (climate 2 (Folk.times (price 16) a))
    let z:= Folk.times (climate 2 a) h
    let s:=match j with |none=>pin 1|some i=>sliceF P.M i (Folk.times w a)
    Folk.times (Folk.times a z) s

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
structure Nick where
      king:Kind
      main:Bool
      ground:Bool
      deriving DecidableEq
namespace Nick
variable (p:Nick)
abbrev green(q:Quest):Nick:=⟨q.tag,q.main,decide (q.a=0)⟩
open Folk
def mainC (p:Nick) := (p.main && p.king.paired)
def toastC(p:Nick) : ℕ:=match p.king with
    | .chip | .slot _=>2
    | .echo ..=>Folk.az
    | .score ..=>Folk.az2

def league(P:Const)(x:Folk) : Folk:=
    if p.main then
       match p.king with
       | .chip=> Folk.binC P p.ground none (var 3) x
       | .slot i =>Folk.binC P p.ground (some i) (var 3) x
       | .echo ..=>Folk.localq P x
       | .score ..=>climate Folk.az2 x
    else Folk.sweetF (Folk.diff (Folk.times (pin (4*p.toastC)) x) (pin 2))
def humor : Folk:=
    let n:= p.toastC
    Folk.gourd n (pin 1) (var 1)
def factorR(P:Const):Folk:=
    Folk.times (Folk.times (p.league P (var 0)) p.humor)
           (if p.mainC then Folk.vacation (var 2) else pin 1)
def witness(p:Nick) : Folk:=
    Folk.times (sweetF (Folk.diff (Folk.times (pin (12*p.toastC)) (var 0)) (pin 3)))
               (Folk.diff (pin 1) (Folk.climate (200*p.toastC) (var 1)))
def temple(P:Const) (b:Bool):Folk:= if b then p.witness else p.factorR P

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
abbrev Profile:= (ℕ× ℕ)× Bool×Bool
def copyN(n:Nick):Profile:=(shaped n.king,n.main,n.ground)
def decodeP(n:Profile):Nick:=⟨aspect n.1,n.2.1,n.2.2⟩

abbrev ruler (w:Wares):ℕ:=5+w.p.T+w.p.M
def bankS(w:Wares):Finset Profile:=
    (((range (ruler w)) ×ˢ (range (ruler w)))×ˢ (univ ×ˢ univ))
def checkN(c:Crt):Profile:=
   let s:=Age.styx c
   ((s.2.1,s.2.2.1),s.2.2.2,decide (s.1.2.2.1=0))
lemma checkedK {α}[Wire α]{f:PT α Crt} (h:Kn f):Kn (fun x a=>checkN (f x a)) :=
   let h:= h.right.right.left
   (h.right.left.tuple h.right.right.left).tuple (h.right.right.right.tuple
                                                   (h.left.right.right.left.eq (Kn.fix _)))
def book0(_:Word)(p:ℕ): Profile:= checkN (uphold (unitK p))
lemma earnK(p:Profile): Kn (fun x a=>decide (book0 x a=p)):=by
    have h:= checkedK ((Kn.unpack (α:=Crt)).comp unitK0)
    let h':=Kn.wash.comp h
    apply GK.decideK
    convert GK.eqG h' (Kn.fix (enc p)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; exact ⟨fun h=>congrArg enc h,fun v=>(Wire.eq _).symm.trans ((congrArg dec v).trans (Wire.eq _))⟩
abbrev later (q:Profile):Flag:=⟨_,(earnK q).comp Kn.first⟩

end Scroll

namespace Fort
open Scroll
variable (r:Rock q w h)(p:MintV)

def sages(x:Word)(a:ℕ):Crt:=uphold (V x a).1
lemma sageK: Kn sages:=Kn.unpack.comp VK.left
def adj(x:Word)(a:ℕ):Coin :=
   let z:=(Age.styx (sages x a)).1
   Coin.mult (Aqua.qua (r.n x) z.2.2.1) (Aqua.dbox (r.n x) z.1)
lemma adjK:Kn (adj r):= by
    have hp:= sageK.right.right.left.left
    exact Coin.multK (Coin.invK (Aqua.dboxK r.nKn hp.right.right.left)) (Aqua.dboxK r.nKn hp.left)
abbrev ratioE(r:Rock q w h):ℕ:=4*Net.pad r.w.p
def localF(r:Rock q w h): Lyric:= .solo (ratioE r) ⟨_,(adjK r).comp Kn.first⟩
abbrev root0(p:MintV)(b:Bool) := if b then 0 else p.coin
def verse (m:Nick) (b:Bool)(a c y:Lyric):Lyric:=
    let f :ℕ→ Lyric
      | 0=>a
      | 1=>c
      | 2=>y
      | _=>localF r
    reset (Folk.bind f (Nick.temple m r.w.p b)) (root0 p b)
abbrev theta (f:Nick): Coin:=Coin.place 1 f.toastC

def starsK (o:ℕ)(b:Bool):Sight:= by
    have h:= sageK
    have hp:= h.right.left.left
    have ht:= ((Kn.fix (3:ℕ)).tuple ((((hp.tuple hp.bl.pred)).tuple h.right.right)))
    let H:= Kn.wash.comp ht
    exact if b then ⟨_, Kn.wash.comp (H.tuple (Kn.fix (hole o 0)))⟩ else
      ⟨_,Kn.wash.comp (H.tuple (Kn.wash.comp ((Kn.fix o).tuple leftQ.runs)))⟩
abbrev voiceK(o:ℕ)(b:Bool):Cog:=Bullet.snap (starsK o b)

abbrev lengthF(r:Rock q w h):ℕ:=capacity 2 r.w.p.K 1 0
abbrev creditR (p:MintV):=p.low+5
def legion (v: Tags)(a:Nick):Cage:=
   ⟨lengthF r,r.w.p.K,p.sealR,creditR p,knob r v,voiceK 5 true,voiceK 0 false,fun b=>voiceK
        (if b then 1 else 2) false,⟨_,Kn.fix (theta a)⟩, verse r p a,root0 p⟩

def divisionB(v:Tags)(b:Nick)(n:ℕ):Cog :=
   let p:= legion r p v b
   if n=1 then p.fruit false else if n=3 then p.belt true else if n=4 then p.fruit true else p.belt false
def inner (v: Tags)(s:Nick):Cog:= Studio.arrange (divisionB r p v s) 4
def entire (v:Tags):List Profile → Cog
    | []=>Fret.Cargo.knock
    | a::t=> Cog.bif (later a) (inner r p v (decodeP a)) (entire v t)
abbrev baseTc (v:Tags):Cog:=entire r p v (bankS r.w).toList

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
abbrev priceR:=4+ Bank.hu p r+Cambria.Era.tariff r

def weightD (w:Cage)(c:ℕ):ℕ:= w.skyG + w.totalG c + c
open Cambria.Wear in
abbrev none0:=Paper.noneT

def topO (q:Profile):ℕ:= weightD (legion r p none0 (decodeP q)) (priceR p r)
def budget4:=priceR p r + ∑ i∈Scroll.bankS r.w, topO p r i
end Fort

namespace Grape
open Line Line.Fabric
open Fort
structure Dew (u:Line (q:=q) (w:=w) (h:=h)) where
     p:MintV
     a:Fabric u
namespace Dew
open Line Line.Fabric Fret.Seats
variable (e:Dew u)
abbrev g:= Age.L e.a.m-1
abbrev f := e.a.c 9 0
abbrev bench (x:ℕ):Seats:=u.D.chord e.f x e.f
abbrev t:=e.a.t
abbrev stage0 := Nick.green e.t
abbrev court:=legion u.r e.p u.v e.stage0
abbrev cost := priceR e.p u.r
abbrev high := u.D.high e.f
abbrev T:=e.high+budget4 e.p u.r
abbrev own:= e.a.β e.g
abbrev fig(x i j:ℕ):= film (e.bench x) i j

structure Ready :Prop where
    manager: Terrain.Stone.Rector e.a e.p
    lit:e.a.activeR
    burn : budget4 e.p u.r ≤ u.v.slope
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
structure LensF(x:ℕ) (v:e.a.Hinge e.p e.g x):Prop where
     ready0:e.Ready
     inP:x∈u.D.P
     under0:e.a.HFine e.p e.g x v
     cert0 : ∀ j,lb (v.depot.tag j) ≤ Bank.hu e.p u.r
abbrev θ :ℝ:= e.t.tag.theta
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
structure Dose (x:ℕ) where
     f:e.a.Hinge e.p e.g x
     stageT:Cage.Ballot f.depot
namespace Dose
variable {e:Dew u}
variable {x:ℕ}
variable (v:Dose e x)
abbrev p:=v.f.depot
abbrev codeS (b:Bool)(i:ℕ):= valN e.court v.p v.stageT b i
abbrev plex (b:Bool)(i):= v.p.pos (Style.child e.court v.p v.stageT b i)
structure Lens : Prop where
     hp:e.LensF x v.f
     part:Harvest e.court (e.bench x) v.p e.θ e.a.trio e.cost e.T v.stageT
     assigned :Studio.Parcel u e.f (baseTc u.r e.p u.v)
abbrev chargeE (b:Bool)(i:ℕ):= if v.codeS b i=0 then 0 else e.a.aimE b x (v.plex b i)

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
abbrev panelF (v:Dose e x):=ColorF.mapG v.p v.stageT.wt
end Dose.Lens

namespace Supply
open Dose
abbrev stageX :=∀ x:ℕ,x ∈ u.D.P → Dose e x
variable {e:Dew u}
def catalogue (f:stageX (e:=e))(b:Bool):Producer:=
   ⟨fun x i=> if h:x∈u.D.P then (f x h).codeS b i else 0,
    fun x i=> if h:x∈u.D.P then (f x h).plex b i else 0⟩
end Supply
end
end ExactDerandomization.Aurora.Grape.Dew

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchyEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Correctness and space bounds of recursive hierarchy evaluation.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Good
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
structure Moon (u:Line (q:=q) (w:=w) (h:=h))where
    p:MintV
    v:Fabric u
    i:ℕ
    base:Cog
namespace Moon
variable (e:Moon u)
abbrev cageX:=e.v.α e.p e.i
abbrev a:=e.cageX.dataN
abbrev d:= gap e.v.m e.i
abbrev c :Crt :=owner e.v e.i
abbrev sE:= year e.v
structure Lo :Prop where
   majors:Stone.Rector e.v e.p
   s1:e.v.activeR
   s2:e.i< Age.L e.v.m
   term:Lily.poseX u.r=u.s.pave
   money:Wear.Paper.budgetD e.p u.r ≤ u.v.slope
   hot:Studio.Parcel u e.a (Lily.prog u.r u.v e.p e.base)
   pays: ∀ b,u.D.active b →  u.D.W b+u.D.D e.a  ≤ u.D.W e.a  →  u.wick0.Veil u.torch b
def stash (E:Embellish)(x:ℕ)(beginP:Stars) (endP:ℕ  →  Stars): Nest u:=by
    let s:= E.1; let t:= E.2; let q:=enc ((e.a,E.1,E.2):GridY)
    exact ⟨⟨e.cageX, Wear.skyG,s,q,Era.tariff u.r,Era.budget u.r,x,beginP,endP⟩,t,e.p⟩

end Moon

structure Coinage where
    verge : Stars
    dye:Pt
namespace Coinage
abbrev i(a:Coinage):ℕ:= iris a.verge
abbrev p(a:Coinage):ℕ:=pointE a.verge
abbrev fired (a:Coinage):Prop:=a.i≠0
def pigment (a:Coinage)(x:ℕ):Pt:= if a.fired∧ a.p=x then a.dye else 0
def dies : Coinage:=⟨none,0⟩
end Coinage
namespace Moon
variable (e:Moon u)(x j:ℕ) (g:Coinage)
structure Spend:Prop where
    below :g.i ≤ Era.budget u.r
    into :g.fired → x∈e.v.S0∧g.p∈e.v.S1
    zero0 : g.i=0 → g.verge=none∧g.dye=0
    sizes: u.smallQ e.a j →  u.smallQ e.cageX.visN g.i
    key :u.smallQ e.a j →  u.D.swears (post e.a 0 j 0) x g.i
    faith:u.smallQ e.a j →  u.eye.Flora u.torch.p e.cageX.visN j x (if g.i=0 then none else some (g.i,g.p))
    stats:u.smallQ e.a j → ∀ b,u.D.Voice e.a x (hole (if b then 1 else 2) j) (u.D.high e.a)
                                      (e.p.inputH*u.D.D e.a) (Reed.sideq g.dye b)
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Moon
variable (e:Moon u)
abbrev tideC(b:Bool)(q:Rill.History):Hull:=HullT.tides u.r u.x e.c b q
abbrev ny(b:Bool):ℕ:=if b then e.v.t.a else e.v.t.t
abbrev zone (b:Bool):Domain:= if b then e.v.S1 else e.v.S2
abbrev played (b:Bool)(x:ℕ)(p:Rill.History)(c:Bool):Bool:=
   Print.touched c u.n e.v.t.u (e.ny b) x p.1 p.2 (Print.issued e.v.dye)
def walking (x y:ℕ)(b:Bool)(p:Rill.History):Bool:=
  Env.live e.v.t.u (e.ny b) (↑x) (↑y) (w:=0) (d:=0) le_rfl
                              (Print.queue p.1 p.2).1 (Print.queue p.1 p.2).2 e.v.dye

end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

structure Weather (e:Chron.Moon u)where
    b:Bool
    r:Census.Arc
namespace Weather
variable {e:Chron.Moon u}
variable (c:Weather e)
abbrev φ:= Census.drops e.sE c.b c.r
abbrev raysQ:= c.r.1
abbrev scroll : Rill.History:=(c.φ.tick u.w0,c.φ.event)
abbrev spark0 := c.φ.budget (m e.c)
abbrev job0 := ashes e.v c.b
abbrev d0 := gridR e.v c.b
abbrev hullC:= e.tideC c.b c.scroll
abbrev lane0 (i j:ℕ):=Seed.along c.φ i j
abbrev windP (x y:ℕ):= Census.wind e.sE c.job0 c.d0 e.v.dye x y c.r
abbrev α:= RowD.startF u.r u.x e.c c.φ
abbrev β:= RowD.scaleB u.r u.x e.c c.φ
def arcQ : Pool u.n:=
   Env.go c.d0.u c.d0.a (d:=0) (w:=0) le_rfl (Print.queue c.scroll.1 c.scroll.2).1
                                  (Print.queue c.scroll.1 c.scroll.2).2 e.v.dye
def forced:= e.Lo∧ c.r ∈ area e.v c.b e.i
abbrev vol:= Census.h e.sE c.r.2.1

end Weather

end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}

structure Ship(e:Chron.Moon u)where
    s:Fabric u
    f:Producer
namespace Ship
variable (p:Ship e)
abbrev cage:=p.s.leaveE
abbrev src:=p.cage.dataN
abbrev aimP:=p.s.finalE
abbrev scholar(x j:ℕ):ℝ:= p.f.scoreF p.aimP x j
structure Armed (p:Ship e) :Prop where
    good:p.s.Good
    sturdy:p.s.Efine e.p p.f
    dawn : p.s.m+e.d ≤ e.v.m
end Ship

/-- One fixed incoming port/s station op, varying endpoint ray index j of second. First score
and MAX-prefix values supplied whenever first starts. Not depending on j. -/
structure Pale (e:Chron.Moon u)where
   k:Weather e
   x:ℕ
   p:ℕ
   A:Rill.History
   b: Stars
   F:Ship e
   o :ℕ× Arch
   α:Coin
   U:ℕ
   V:ℕ
   alphaQ:Vec
   betaQ:ℕ → Vec
namespace Pale
variable (v:Pale e)

def surf (j:ℕ):Surf:=(v.k.hullC,v.A,(v.F.cage.visN,j),v.o)
abbrev warm:ℝ:= v.α.v
abbrev astro (x:ℕ): ℝ:= boost (Nest.Good.maxs (fun i=> v.betaQ i x) u.w0.p.T)
def prodQ (j x:ℕ):ℝ:=v.warm * v.alphaQ x * v.F.scholar x j * v.astro x
abbrev crop(x:ℕ):=v.o.2.1*x+v.o.2.2
abbrev front := (v.surf 0).frontC u.n v.x
abbrev ash(j:ℕ):Embellish:=
    (v.surf j,(2,v.k.b),v.α,v.U,(v.F.src,j),v.V)
def rest(j:ℕ): Nest u:=e.stash (v.ash j) v.x v.b (fun m=> v.F.f.coversF m j)
abbrev medal(j:ℕ):ℕ:=title (v.rest j)
abbrev harvest0(j:ℕ):Pt:=spread (v.k.b) (prodQ v j (pointE v.b))
where spread(b:Bool)(i:ℝ):Pt:=if b then (i,0) else (0,i)
def grade0(j:ℕ):Coinage:=
     ⟨(v.rest j).ray.outR,if v.medal j=0 then 0 else v.harvest0 j⟩

structure Span (v:Pale e):Prop where
     helm:v.k.forced
     source :v.x∈u.D.P
     pre : v.p < u.w0.p.K
     fin : v.F.Armed
     lex :∀ j,Rain.Seed.y (v.k.lane0 v.p j)=j
     step :∀ j < e.v.Rslots,Lily.arms u.r u.x (e.a,enc (v.k.lane0 v.p j))=v.ash j
     dims: v.o.2.1 ≤ u.n∧v.o.2.2 ≤ u.n
     win : v.o.2.2 < v.o.2.1
     esc :∀ a j,v.F.f.awake a j→LiftQ u (v.surf j) e.a (v.F.f.locate a j)∧
                                                    v.crop (v.F.f.locate a j)∈ (u.plotM.stage e.v.t.i).S
structure Kin (v:Pale e) :Prop where
     geography : Span v
     flew :∀ j<e.v.Rslots,(v.rest j).Good
     paid : |v.warm| ≤ massB 12 e.d
     fees:∀ k m,v.front=true→v.b=some (k,m)→
         |v.alphaQ m| ≤ Wear.range0 e.p ∧
         ∀ j<e.v.Rslots,let s:=v.rest j;
                         (v.U≠0→s.VoiceS v.x v.U e.p.coin (v.alphaQ m))∧
                         (v.U=0 → v.alphaQ m=1)∧
                         (∀ i<u.w0.p.T,v.V≠0→s.VoiceS m (s.catshot i) 0 (v.betaQ i m))∧
                         (v.V=0→∀ i<u.w0.p.T,v.betaQ i m=1)

end Pale
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather.Pale
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
abbrev boltQ (i:Bool)(x:ℝ):Pt:=harvest0.spread i x
variable (v:Pale e)
abbrev screenP (y:ℕ): Prop:=v.x∈ e.v.S0 ∧ y∈ e.zone v.k.b ∧ e.walking v.x y v.k.b v.k.scroll=true
abbrev peel (y:ℕ):ℕ:= y/v.o.2.1
abbrev goodY (y:ℕ):=y%v.o.2.1=v.o.2.2

def till(x y:ℕ):ℝ:= v.warm*v.alphaQ x*v.F.aimP x (v.peel y)*v.astro x
def seekR(y:ℕ): Pt:=if v.screenP y ∧ v.goodY y then
                    (match v.b with | none=>0 | some (_,x)=> boltQ v.k.b (v.till x y)) else 0

end
end ExactDerandomization.Chron.Moon.Weather.Pale

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:Chron.Moon u)
/-- recursive premises needed for one order data/pulses. -/
structure Crude : Prop where
     lane:e.Lo
     milk : ∀ a:Fabric u,a.Good→a.m+e.d ≤ e.v.m→∃ f:Producer,a.Efine e.p f
     span :∀ t:Peek,∀ m w,m ≤ u.limitM→ t.ready u.plotM m→m+e.d ≤ e.v.m→
         let q:=u.vecL t m 17 0 w
         ∀ x∈u.D.P,u.D.Voice q x (hole 1 0) (u.D.high q) 0 ((forecast u.plotM m).outV t w x)

variable {e:Chron.Moon u}
def prize(v:Weather e)(x y:ℕ):Pt:=
   if x∈e.v.S0∧y∈ e.zone v.b then boltQ v.b (v.windP x y) else 0
structure Carnival (v:Weather e) (x:ℕ) (f:ℕ → ℕ → Coinage):Prop where
    earns:∀ i < e.v.Rslots,∀ j< e.v.Rslots,e.Spend x (enc (v.lane0 i j)) (f i j)
    stamp:∀ i < e.v.Rslots,∀ j<e.v.Rslots, ht (f i j).dye ≤ massB e.p.prism e.d
    fund:∀ y, ∑ i∈range e.v.Rslots,∑ j∈range e.v.Rslots,(f i j).pigment y=prize v x y

abbrev creditD(v:Pale e):ℕ → ℕ → Coinage := fun i j=> if i=0 then v.grade0 j else Coinage.dies

end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Single

structure Aim (c:Weather e) (f:Ship e) (a:Coin):Prop where
    chart:c.forced
    been : f.Armed
    season : f.s.m=c.spark0
    per : (u.plotM.stage f.s.t.i).S=(u.plotM.stage e.v.t.i).S
    fare : |a.v| ≤ massB 12 e.d
    via : ∀ i<e.v.Rslots,∀ j<e.v.Rslots,Lily.arms u.r u.x (e.a,enc (c.lane0 i j))=
                       if i=0 then Crest.ordinary c.hullC c.b c.spark0 j (bitR f.s.t) (Print.issued f.s.dye) a else bald
    ship :∀ x y,c.α.v*(c.job0.lines c.raysQ).seq c.spark0 c.arcQ x y=a.v*f.aimP x y

def nave (c:Weather e)(f:Ship e)(a:Coin)(x:ℕ):Pale e:=
    ⟨c,x,0,(Was.atom 0,0),some (0,x),f,Crest.postN,a,0,0,fun _=>1,fun _ _=>1⟩

end Single
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

variable {e:Chron.Moon u}
namespace Pore

structure MillX (c:Weather e) (b:Quest.Batch):Prop where
     health:c.forced
     way:c.b=true
     M:Befit u.plotM e.v.t b
end Pore
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Pairing
abbrev ahead (p:Ship e)(i:ℕ):= (hole (p.s.c 12 0) i, Crest.op p.src 0 i)
def servants (c:Weather e) (p q:Ship e)(g:Coin)(x i:ℕ):Pale e:=
    ⟨c,x,i,ahead p i,p.f.coversF x i,q,Crest.postN,g,Crest.op p.src 1 i,0,
                                                  fun _=> p.scholar x i, fun _ _=>1⟩

structure Union4 (c:Weather e)(p q:Ship e) (a:Coin):Prop where
    loft:c.forced
    fitp:p.Armed
    fitq:q.Armed
    front:p.s.govern=true
    land:(u.plotM.stage q.s.t.i).S=(u.plotM.stage e.v.t.i).S
    coin0: |a.v| ≤ massB 12 e.d
    cue :∀ x i,i<e.v.Rslots→∀ j<e.v.Rslots,Lily.arms u.r u.x (e.a,enc (c.lane0 i j))=
                                                         (servants c p q a x i).ash j
    focus :∀ x y, c.α.v*(c.job0.lines c.raysQ).seq c.spark0 c.arcQ x y=
           a.v*∑ j∈p.s.S1,p.aimP x j*q.aimP j y

end Pairing
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Royal
abbrev M (u:Line (q:=q) (w:=w) (h:=h)):=u.w0.p.M
def stain(_:Chron.Moon u)(i x:ℕ):Stars:=
     if x%M u=i then some (0,x/M u) else none
abbrev wreath (f:Ship e) (l j:ℕ):ℕ:= u.vecL (detector l j) f.s.m 17 0 f.s.dye
def lace(e:Chron.Moon u)(f:Ship e)(l i j x:ℕ):ℝ:=
   if i=0 then 1 else (e.v.roll f.s.m).outV (detector l j) f.s.dye x
def pick(e:Chron.Moon u)(f:Ship e)(l i x:ℕ):ℝ:= Net.carrier u.plotM e.v.roll f.s.m l i f.s.dye x
def ratchet (c: Weather e)(f:Ship e)(l i j:ℕ)(x:ℕ):Pale e:=
   ⟨c,x,0,Crest.portN 0 (Was.downX u.r i),stain e i x,f,(Was.atom (3+j),M u,j),
                 c.β,0,if i=0 then 0 else wreath f l 0,fun _=>1,fun j x=> lace e f l i j x⟩

structure Corona (c:Weather e)(f:Ship e)(l i j :ℕ):Prop where
      start:c.forced
      pp : Crude e
      posI:i<M u
      posJ:j<M u
      fuel:f.Armed
      momento : c.spark0=f.s.m
      hop : l+1=e.v.t.i∧ l=f.s.t.i
      fair : |c.β.v|  ≤ massB 12 e.d
      front:∀ x,∀ r<e.v.Rslots,∀ s<e.v.Rslots,
                Lily.arms u.r u.x (e.a,enc (c.lane0 r s)) = if r=0 then (ratchet c f l i j x).ash s else bald
      shape:∀ x y, c.α.v*(c.job0.lines c.raysQ).seq c.spark0 c.arcQ x y=
                   (if x%M u=i∧ y%M u=j then c.β.v*f.aimP (x/M u) (y/M u)*pick e f l i (x/M u) else 0)

end Royal
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

variable (e:ExactDerandomization.Chron.Moon u)

abbrev rear0 (j:ℕ):Seed:= Seed.old true j
abbrev firstG (j:ℕ) :=Seed.old false j
namespace Recent
variable {e:ExactDerandomization.Chron.Moon u}
open Surf Fabric Stem

structure Ink (e:ExactDerandomization.Chron.Moon u)(l x:ℕ):Type where
     t: e.v.Hinge e.p l x
namespace Ink
variable {l x:ℕ}(q:Ink e l x)
abbrev u0 := q.t.depot
abbrev frame0(j):= q.u0.tag j
abbrev pos(j):= q.u0.pos j
def pulse(j:ℕ):Stars:= if q.u0.live j then some (q.frame0 j, q.pos j) else none
abbrev word (e:ExactDerandomization.Chron.Moon u)(j:ℕ):Embellish:= Crest.bronze e.c (e.tideC true (0,0)) j
abbrev s (q:Ink e l x)(j:ℕ):Nest u:=e.stash (word e j) x (some (0,x)) (fun _=> q.pulse j)
structure Prints(q:Ink e l x):Prop where
    east:e.Lo
    step:e.i=l+1
    target:x∈ u.D.P
    insight:e.v.HFine e.p l x q.t

end Ink
end Recent
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Was
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)
namespace Local
def ready(e:ExactDerandomization.Chron.Moon u):Prop:=e.i=0∧e.v.t.tag=.chip ∧ e.v.t.i=0
abbrev seed (i:ℕ):= Crest.newelf u.n e.v.t.a (e.tideC true (0,0)) i

def interim (x i:ℕ): Stars:= by
   let h(z:Rill.History):Prop:=Flight u.r u.x (i+1) z.1 x z.2
   exact if v:∃ z,h z then some (Classical.choose v) else none
abbrev ucanon (x i:ℕ):Nest u:= e.stash (seed e i) x (interim (u:=u) x i) (fun p=>some (0,p))

abbrev trueW(x y:ℕ):ℝ:=(Aqua.sbase u.n e.v.t.a).v*(u.r.P.edge u.x x y:ℝ)
def sell (x y:ℕ):Coinage:=
     let s:= (ucanon e x y).ray.outR
     ⟨s, if iris s=0 then 0 else (trueW e x (pointE s),0)⟩

end Local
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon
variable (e:ExactDerandomization.Chron.Moon u)

def basepart (x y:ℕ):Pt:=
    if Local.ready e∧ x∈e.v.S0 ∧ y∈e.v.S1 then ((ashes e.v true).base x y,0) else 0
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Fabric Stem
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)

namespace Recent.Ink
variable {e:ExactDerandomization.Chron.Moon u} {l x:ℕ} (q:Ink e l x)
def diffq (j:ℕ):Pt:= q.u0.qpoint j-line q.u0.y.base
def turns (j:ℕ):Coinage:=
       ⟨(q.s j).ray.outR,q.diffq j⟩
end Recent.Ink
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon

structure Fields where
    T:Finset Seed
    f: Seed → Coinage
namespace Fields
variable (l:Fields)
def rain(y:ℕ):Pt:= ∑ i∈l.T,(l.f i).pigment y
def meet (p:Fields):Fields:=⟨l.T∪p.T,fun x=> if x∈l.T then l.f x else p.f x⟩
def empty:Fields:=⟨∅,fun _=>Coinage.dies⟩

variable (e:Chron.Moon u)(x:ℕ)
def fine : Prop:=∀ i∈l.T,ht (l.f i).dye ≤ massB e.p.prism e.d
structure Good (l:Fields)(P:Seed → Prop)(e:Chron.Moon u)(x:ℕ): Prop where
    mem(i):i∈l.T ↔ P i
    sound:∀ i∈l.T,e.Spend x (enc i) (l.f i)

variable {α:Type}

def meadow (S:Finset α)(f:α → Seed)(g:α → Coinage):Fields:=
    ⟨S.image f,fun i=>if h:∃ j∈S,f j=i then g (Classical.choose h) else Coinage.dies⟩
end Fields

variable (e:Chron.Moon u)
abbrev signE (b:Bool)(p:Seed):Prop:=atmos u.w0 e.c p ∧ p.fog.first0=b
structure Spirit(x:ℕ)(l:Fields)(b:Bool) : Prop where
    gear:l.Good (e.signE b) e x
    fees:l.fine e
    tell :∀ y,l.rain y=∑ j∈area e.v b e.i,prize (⟨b,j⟩: Weather e) x y

structure Rise (x:ℕ)(l:Fields):Prop where
    gear :l.Good (began e.c) e x
    fee : l.fine e
    life:∀ y,l.rain y=e.basepart x y

structure Frolic (l:Fields)(x:ℕ):Prop where
    gear:l.Good (fun i=>atmos u.w0 e.c i ∨ began e.c i) e x
    fees:l.fine e
    bloom:∀ y,l.rain y=(e.v.marathon x).inc e.i y

end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Amber Song Reed.Lu Fret.Seats Fret.Lyric
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace Bevel
abbrev proofL:Cub ℕ Crt:= ⟨_, (Kn.unpack (α:=Crt)).comp Reed.VK.left⟩
def Thurs:Cub ℕ Bool:=
    ⟨_,proofL.runs.right.left.right.eq (Kn.fix (0:ℕ))⟩
def supplyC:Cub ℕ ℕ:=by
    let h:= (Spring.Blade.Crest.pastK proofL.runs 3)
    exact ⟨_,Kn.wash.comp (h.tuple (Kn.fix (hole 5 0)))⟩
abbrev June (p:MintV)(k:Knob):Lyric:=past k p supplyC
def sky (p:MintV)(k:Knob) :Cog:=
     Song.pleas Thurs (snow k p.inputH) (roost k (June p k) p.inputH)
abbrev headK(r:Rock q w h)(v:Tags):= Reed.campk (knob r v)
abbrev rentG (p:MintV)(r:Rock q w h)(v:Tags):Cog:= sky p (headK r v)
open Wear.Paper
def median(p:MintV)(r:Rock q w h):ℕ:=
   Era.tariff r+money0 p (June p (knob r noneT)) (Era.tariff r)
end Bevel

variable {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon
variable (e:Chron.Moon u)
open Bevel
abbrev homeE (x:ℕ):Fret.Seats:=Studio.stk u e.a x 0
abbrev serve (x:ℕ)(b:ℝ):Prop:= u.D.Voice e.a x (hole 5 0) (u.D.high e.a) (e.p.inputH*u.D.D e.a) b
structure Back (x:ℕ)(l:Fields)(c: e.v.HistoryC e.p x e.i): Prop where
    gear:l.Good (retired u.w0 e.c) e x
    acomp:c.Compared e.v
    bounds: serve e x (HistoryC.actual e.v c e.i).base
    vita:∀ y∈e.v.S1,l.rain y=(HistoryC.actual e.v c e.i).ts y-line (HistoryC.actual e.v c e.i).base

structure Spire :Prop where
   lo:e.Lo
   core: e.base=rentG e.p u.r u.v
   fuel: median e.p u.r  ≤  u.v.slope
namespace Spire
variable {e:Chron.Moon u}(h0A:e.Spire)
include h0A
abbrev C (e:Chron.Moon u):= median e.p u.r
abbrev k0(_:Chron.Moon u):=headK u.r u.v
abbrev tB(e:Chron.Moon u):=u.D.high e.a+C e*u.D.D e.a
open Recent
end Spire
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)

namespace Moonlit
open Fields

def limit (F:Fields):Finset ℕ:= F.T.image enc

def spread (F:Fields)(i:ℕ):Coinage:= if i∈limit F then F.f (dec i) else Coinage.dies

end Moonlit

end
end ExactDerandomization.Chron.Moon

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DiagonalEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Diagonal estimator evaluation, inherited queries, and resource bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line
open Rain
noncomputable section
open scoped Classical

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
/-- Prism for diagonal, endpoint channel frozen nevertheless read. -/
structure OrbitV (u:Line (q:=q) (w:=w) (h:=h)) where
   m:ℕ
   p:Peek
   dye:Pool u.n
namespace OrbitV
variable (p:OrbitV u)
abbrev tire := p.p.stair u.plotM p.m
abbrev r := rolls u.plotM p.m
abbrev s := Peek.weave u.plotM p.p p.r
abbrev d := p.p.plan u.plotM
abbrev ds := p.d.narrowed 0
abbrev S:=src p.d.S p.d.u p.dye
abbrev channel(q i:ℕ):ℕ:= u.vecL p.p p.m q i p.dye
def works:Prop:= Net.onQ u.plotM.gap p.m (p.p.key u.plotM)=true
def estate:Prop:=p.m ≤ u.limitM ∧ p.p.ready u.plotM p.m
abbrev fwd0:= (forecast u.plotM p.m).outV p.p p.dye
abbrev raw0(x i:ℕ):ℝ:=if x∈p.S then p.s.prefixR p.tire p.ds i p.dye x x else 0
abbrev chipV(x i:ℕ):ℝ :=if x∈p.S then p.s.portion p.tire p.ds i p.dye x x else 0

abbrev actual(p:OrbitV u)(k:MintV)(x:ℕ):ℕ→ℝ
   | 0=>0
   | i+1=> sat (k.shellQ p.m (i+1)) (actual p k x i+p.chipV x i)
abbrev VoteM(p:OrbitV u)(k:MintV)(x i:ℕ):Prop:=
    ∀ j < i,|p.chipV x j| ≤ massB k.tokenH (gap p.m j)

structure Counsel (v:OrbitV u)(k:MintV): Prop where
   hp:u.Chart
   he:v.estate
   till:Turf k u.r u.v

structure Earn (e:OrbitV u)(k:MintV)(i x:ℕ):Prop where
   plan : VoteM e k x (i+1)
   untilX:
    let a:=e.channel 5 i
    u.D.Voice a x (hole 1 0) (u.D.high a) (k.sealR*u.D.D a) (e.actual k x (i+1))
def FEnd (p:OrbitV u) :Prop:=
   ∀ x∈u.D.P,let a:=p.channel 17 0;
              u.D.Voice a x (hole 1 0) (u.D.high a) 0 (p.fwd0 x)
end OrbitV
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line
open Rain Spring
noncomputable section
open scoped Classical

namespace PlanV
variable (w:Wares)
open Rain Garden

abbrev x(C:Crt) := stageQ C
abbrev sensor(C:Crt) := Garden.origin C=6
abbrev j(C:Crt) := (fence C).2.2.1
def trees (a:Crt) : Finset Ray:=
    if sensor a then {(x a,0)}
    else if x a=0 then ∅ else ({x a}:Finset ℕ)×ˢ range (2*w.p.M)
def lead (a:Crt)(s:Seed):Prop:=
    ¬sensor a∧ Age.g a=0 ∧ stageQ a=0∧s= Seed.old false 0

def beats(a:Crt)(s:Seed):Prop:=
   let z:=s.fog
   s= Seed.along z s.x 0 ∧ s.x<w.p.K ∧ z.first0=true∧
           z.habitat w (x a) (m a) (Age.g a) (trees w a)
def validV (v:Crt)(s:Seed):= lead v s ∨ beats w v s

section
variable {α}[Wire α]{b:PT α Crt}{s:PT α Seed}
open GK
lemma treeC {r:PT α Ray}(h:Kn b)(e:Kn r):GK (fun x a=> r x a ∈ trees w (b x a)):= by
   have hs:=h.right.right.left
   have ht:= hs.left.left
   let p:= (eqG e.left ht).andG (ltG e.right (Kn.fix (2*w.p.M)))
   convert ifG (Garden.Plot.wall e (ht.tuple (Kn.fix 0))) ((eqG ht (Kn.fix 0)).notG.andG p)
                            hs.right.left (Kn.fix 6) using 1
   all_goals try with_reducible_and_instances rfl
   ext x a; unfold trees sensor; split
   · simp
   split <;> simp_all ; grind
lemma playG(h:Kn b)(hf:Kn s):
   GK (fun x p=> beats w (b x p) (s x p)):=by

    have hp:=h.right.right.left.left.left; let e:=hf.right
    let a:=hf.left.right.left;let g:=e.left.right
    let p:=(g.left.left.cond (hp.add g.left.right) (hp.sub g.left.right))
    let k:= h.right.left; let S:= k.left
    let I:=(S.sub g.right.right).pred
    let u:=(leG (Garden.Plot.yokeK w S k.right hp p) I).andG (ltG I (Garden.Plot.reachK w S k.right hp p))
    let v:=eqG (S.sub I.succ) g.right.right
    let V:= Garden.Plot.wall g.left (hp.cond_le p ((Kn.fix true).tuple (p.sub hp))
                                              ((Kn.fix false).tuple (hp.sub p)))
    let w':= Garden.Plot.countEat e.right.right ((Kn.fix w.ell).times g.right.right) Print.rad
    let H:=(treeC w h (p.tuple g.right.left)).andG (u.andG (v.andG (V.andG w')))
    convert (Garden.Plot.wall hf (((Kn.fix (2:ℕ)).tuple (a.tuple (Kn.fix 0))).tuple e)).andG
                            ((ltG a (Kn.fix w.p.K)).andG ((forth e.left.left).andG H)) using 1
    all_goals try with_reducible_and_instances rfl
    ext x a; unfold beats Fog.habitat Stair.layers; simp only [mem_Ico]; rfl
lemma formVK (h:Kn b)(he:Kn s):GK (fun x a=> validV w (b x a) (s x a)):=
    let hp:=h.right.right.left
    (((eqG hp.right.left (Kn.fix 6)).notG).andG ((eqG h.right.left.right (Kn.fix 0)).andG
                   ((eqG hp.left.left (Kn.fix 0)).andG (Garden.Plot.wall he (Kn.fix (Seed.old false 0)))))).orG
                   (playG w h he)
end
end PlanV

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace OrbitV
variable (p:OrbitV u)
abbrev c(j:ℕ):Crt:=Foil.kit 5 (p.m,j) (bitV p.p) (enc (Print.issued p.dye))
abbrev areaV(g:ℕ):Finset Census.Arc:=Census.tracks p.tire p.s.rays g
abbrev grounds (r:Census.Arc)(i:ℕ):Seed:= Seed.along (Census.drops p.tire true r) i 0

end OrbitV
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
noncomputable section
open scoped Classical

namespace Sun
variable (p:MintV)(f:Knob)
def appear (f:Knob)(p:MintV):Branch:=
   ⟨rootsD (⟨_,Kn.power p.vol f.bank.runs⟩),
        ⟨_,stairK true⟩,⟨_,Kn.fix 0⟩,p.vol+1⟩
def trigger: Cub ℕ Bool :=
   let h:= (Kn.unpack (α:=Crt)).comp VK.left
   ⟨_,h.right.left.right.eq (Kn.fix (0:ℕ))⟩

def crystal :Sight:=
    let h:= (Kn.unpack (α:=Crt)).comp VK.left
    ⟨_,Kn.wash.comp ((Blade.Crest.pastK h 5).tuple (Kn.fix (hole 1 0)))⟩
abbrev prior (p:MintV):ℕ:=2*p.sealR
def velvet(f:Knob)(p:MintV):Cog:=
    Song.pleas trigger (snow (campk f) (prior p)) (Bullet.snap crystal)
abbrev sail(p:MintV)(g:Cog):Lyric:= .use p.prism g

def chest(f:Knob)(p:MintV)(g:Cog):Lyric:=
    let h:= Lu.psum (.use (prior p) (velvet f p)) (.heap true (appear f p) (sail p g))
    Lu.clippy (.solo p.sealR ⟨_,(scaleK (campk f) p.sealR).comp Kn.first⟩) h
def pasty(g:Cog): Cog:=
       roost (campk f) (chest f p g) p.sealR
abbrev scheduleR (p:MintV)(f:Knob)(g:Cog):Cog:=Studio.arrange (fun _=> pasty p f g) 1
abbrev script (f:Knob)(p:MintV)(g:Cog) := reset (chest f p g) p.sealR

variable {q w h:ℕ}
def priceC(r:Rock q w h)(p:MintV)(c:ℕ):ℕ:=
   let f:= Mold.knob r Cambria.Wear.Paper.noneT
   let x:= script f p Cargo.knock
   c+x.cost c+x.tail
end Sun
namespace Basket
open Sun

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
structure Sack(u:Line (q:=q) (w:=w) (h:=h))where
    v:OrbitV u
    k:MintV
    i:ℕ
    c:ℕ
    g:Cog
namespace Sack
variable (s:Sack u)
abbrev a := s.v.channel 5 s.i
abbrev d:=gap s.v.m s.i
abbrev Pn:=s.k.rangeN s.d
abbrev h0:=u.D.high s.a
abbrev wallet := Sun.priceC u.r s.k s.c
abbrev τ:=s.h0+s.wallet*s.d
abbrev home(x i:ℕ):= Studio.stk u s.a x i
abbrev I(u: Line (q:=q) (w:=w) (h:=h)):=Mold.knob u.r u.v
structure Ground (s:Sack u):Prop where
     hc:s.v.Counsel s.k
     ha:s.v.works
     hk:s.i<Age.L s.v.m
     pay : s.wallet ≤u.v.slope
     pawl: powder 100  ≤  s.c ∧ 4 ≤ s.c ∧ Bullet.roomS ≤ s.c
     cargo:Studio.Parcel u s.a (scheduleR s.k (I u) s.g)
def priorE (s:Sack u)(x:ℕ): Prop:=
     ∀ i,s.i=i+1 → s.v.Earn s.k i x

structure harvest (s:Sack u)(x:ℕ)(f:ℕ → ℝ): Prop where
    matchesV: ∑ i∈range s.Pn,f i = s.v.chipV x s.i
    limb : ∀ i < s.Pn, Seats.band (s.home x i) s.c s.τ s.k.prism s.g (f i)
end Sack
end Basket
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear
noncomputable section
open scoped Classical

variable {q w h:ℕ}
namespace Fort
abbrev MeterQ := (Cambria.Hull × (ℕ×ℕ)) × Coin× ℕ ×ℕ × History

abbrev Manta:=ℕ×MeterQ
namespace MeterQ
abbrev h0 (p:MeterQ):Hull:=p.1.1
abbrev headQ(p:MeterQ):ℕ:=p.1.2.1
abbrev i(p:MeterQ):ℕ:=p.1.2.2
abbrev value(p:MeterQ):Coin:=p.2.1
abbrev ago(p:MeterQ):ℕ:=p.2.2.1
abbrev hereP(p:MeterQ):ℕ:=p.2.2.2.1
abbrev pt(p:MeterQ):History:=p.2.2.2.2
end MeterQ
variable (r:Rock q w h)
abbrev tea:Cub ℕ MeterQ:=⟨_, (Kn.unpack (α:=Manta)).right⟩
abbrev whoseK0:Sight:=⟨_, (Kn.unpack (α:=Manta)).left⟩
def osky (I:Knob):Knob:=
    let f(k:Cub ℕ ℕ):Cub ℕ ℕ:=⟨_,k.runs.comp whoseK0.runs⟩
    ⟨f I.height,f I.bank,f I.store⟩
def surf(c:MeterQ):Surf:=(c.h0,(default,default),default,(0,1,0))
def light (n M x:ℕ)(p:MeterQ):Bool:=
    decide (0<p.headQ ∧ (p.headQ<3∨ x%M=p.i)) && (surf p).frontC n x && (surf p).finalC n x
lemma lightK :Kn (fun x (a:History)=>light (r.n x) r.w.p.M a.2 (tea.f x a.1)) :=by
   have hM:= tea.runs.comp (Kn.first (β:=ℕ)); let e:= hM.left.right
   have hp: Kn (fun x (v:History)=> surf (tea.f x v.1)):= hM.left.left.tuple (Kn.fix _)
   have he:Kn (fun x (v:History)=>(surf (tea.f x v.1)).flareQ false (r.n x) ((surf (tea.f x v.1)).windC v.2)):=
       Surf.Prep.chapter r.nKn (Surf.Prep.windK hp Kn.next) hp false
   exact Print.both (Print.both (GK.decideK ((GK.ltG (Kn.fix _) e.left).andG ((GK.ltG e.left (Kn.fix _)).orG
                        (GK.eqG (Kn.next.mod (Kn.fix _)) e.right)))) (Surf.Prep.facet r.nKn Kn.next hp)) he
def nearC:Cog:= Flash.search ⟨_,Kn.wash.comp (lightK r)⟩

abbrev atQ(o:Cub ℕ ℕ)(b:ℕ):Sight:=⟨_,Kn.wash.comp (o.runs.tuple (Kn.fix (hole b 0)))⟩
abbrev hereId:Sight:=⟨_,tea.runs.right.right.right.left⟩
abbrev presentQ:Cog:=Bullet.snap (atQ hereId 1)
abbrev upQ: Sight:=⟨_,tea.runs.right.right.left⟩
abbrev elder:Kiwi:=⟨_,tea.runs.right.right.right.right⟩
abbrev stampF(k:ℕ):Sight:=⟨_,Kn.wash.comp (elder.runs.left.tuple
                                     (Kn.wash.comp ((Kn.fix k).tuple elder.runs.right)))⟩
abbrev leave(k:ℕ) : Cog := Bullet.snap (stampF k)
def secondC (k:ℕ):Kiwi:=by
   let p:=(Kn.unpack (α:=Crt)).comp elder.runs.left
   let F:=Kn.wash.comp ((Kn.fix 12).tuple p.right)
   exact Flash.clan ⟨_,Kn.wash.comp (F.tuple elder.runs.right)⟩ k
def premier(r:Rock q w h):Kiwi:=by
   let p:=tea.runs.left.right.right
   let s:=p.add (Kn.fix r.w.p.M)
   let t:=Kn.wash.comp ((Kn.fix 0).tuple ((Kn.fix 3).add s))
   exact Flash.clan ⟨_,t⟩ 0
def chip(p:MintV): Lyric:= .solo p.prism (⟨_,(tea.runs.right.left).comp Kn.first⟩)
abbrev priorF(k:ℕ):Sight:=by
    let p:= ((Kn.unpack (α:=Crt)).comp upQ.runs)
    let q:=p.right.right.left
    let s:=q.left.tuple (q.right.left.tuple ((Kn.fix k).tuple q.right.right.right))
    let w:=p.left.tuple (p.right.left.tuple (s.tuple p.right.right.right))
    exact atQ ⟨_,Kn.wash.comp w⟩ 1

def boost0 (I:Knob)(i:ℕ):Lyric:=
    let p:= choir I (.solo 0 (⟨_,Kn.fix (Coin.ofZ 1)⟩))
    .use 0 (Song.pleas (Wear.falls upQ) p (Bullet.snap (priorF i)))
def bootsY (I:Knob):ℕ → Lyric
    | 0=> Lu.zeroE
    | nX+1=> Lu.sup (bootsY I nX) (boost0 I nX)

variable (p:MintV)(v: Tags)
abbrev P :Knob:=osky (Mold.knob r v)
def genus : Lyric:= times (chip p) (Amber.shade presentQ p.coin (Wear.powerF p))
abbrev starC (n:ℕ): Cub ℕ Bool:=⟨_,tea.runs.left.right.left.eq (Kn.fix n)⟩
def actorP :Lyric:= boostR (bootsY (P r v) r.w.p.T)
def fresh : Lyric:= times (times (chip p) (actorP r v)) (.use 0 presentQ)
def mixC(k:ℕ):Lyric:=
   let t:Lyric:=.use 0 (Pier.escort (Helix.Orbit.schedule r v) (secondC k) presentQ)
   times (times (Lu.times (chip p) (actorP r v)) (Amber.shade (leave 1) p.coin (Wear.powerF p))) t
def syncC:Cog:=
   let u:=p.prism; let f(k:ℕ):Cog:= if k=0 then snow (P r v) u else roost (P r v) (mixC r p v k) u
   Iris.dial (leave 0) f (clim r.w.p)
def drill :Cog:=
    let f:= pleas (starC 3) (roost (P r v) (fresh r p v) p.prism) (syncC r p v)
    Pier.escort (schedule r v) (premier r) f

def base :Lyric:=by
    let g:Cub History Coin:=⟨fun x a=>Coin.ofZ (if r.P.fin x a.2 then 1 else 0),?_⟩
    · exact Amber.moonF g 0
    let p:PT History ℕ:=fun x a=> if r.P.fin x a.2 then 1 else 0
    have hf:Kn p:=by
        intro g hg
        exact Counter.Pick.ite (r.P.eReward ((Kn.next (α:=ℕ) (β:=ℕ)) hg)) (Counter.E.const _) (Counter.E.const _)
    convert Coin.ofK hf.ZofN using 1 <;> first | (with_reducible_and_instances rfl) | (funext x a; unfold p; split <;>rfl)
def radiate : Cog :=
    let k:=P r v; let g:=snow k p.prism
    let m:=pleas (starC 1) (roost k (base r) p.prism)
                                 (pleas (starC 2) (roost k (genus p) p.prism) (drill r p v))
    Cargo.choose (nearC r) g m
end Fort
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical

variable {q w h:ℕ}
namespace PrintV
open PlanV

def topHull (r:Rock q w h)(s:Word)(p:Crt)(l:History):Cambria.Hull:=
     ((Aqua.tally r s (stageX p),p0 p,0),l,dec (Age.env p))
 where stageX p:=PlanV.x p
       p0 p:=(Garden.params p).2.1

section
variable {α}[Wire α]{c:PT α Crt}{p:PT α History}
lemma topK(r:Rock q w h)(hf:Kn c)(he:Kn p): Kn (fun x a=> topHull r x (c x a) (p x a)):=
     let t:=hf.right.right.left.left
     ((Aqua.tallyK r t.left).tuple (t.right.left.tuple (Kn.fix 0))).tuple (he.tuple (Kn.unpack.comp hf.right.right.right))
end
abbrev sh(u k:ℕ):Scout:=bitV (prizep u k)
abbrev vshot(u k:ℕ):Scout:=bitV (detector u k)
abbrev dshot(u k:ℕ):Scout:=bitR (Peek.score u k)
abbrev eshot(w:Wares)(u k:ℕ):Scout:=bitR (Quest.mk u k u u (.echo false (w.p.T-1)) true)

def detectors (p:Hull)(i k t:ℕ)(s:Issue)(c:Coin):MeterQ:=
   ((p,(2,0)),c,0,Blade.Crest.launch 16 t (dshot i k) (Prism.crossE s),0,0)
def roy (h:Hull)(n M:ℕ)(w:Wares)(i k l z t:ℕ)(b:Bool)(p:Issue)(c:Coin): MeterQ:=
    let s:= Prism.swap n M i 0 p
    let H:=if i=0 then 0 else Blade.Crest.launch 17 t (vshot l 0) s
    if b then
       ((h,(3,i)),c,H,Blade.Crest.launch 17 t (sh l k) s,0,0)
    else
       ((h,(4,i)),Coin.mult c (Aqua.rawcoins n l),H,Blade.Crest.launch 17 t (sh l l) (Prism.rightE s),
                     Blade.Crest.launch 14 t (eshot w l k) (Prism.leftE s),z)
abbrev dawn(h:Hull): MeterQ:= ((h,(1,0)),Coin.ofZ 0,0,0,0,0)
abbrev black : MeterQ:=default

variable (r:Rock q w h)
def model (x:Word)(a:Crt)(p:Seed):MeterQ:=
   let b:=r.w; let q:=Garden.origin a; let k:=PlanV.x a
   let u:=(Garden.params a).2.1
   if p.1.1=1 then dawn (topHull r x a (0,0)) else
    let t:=p.fog
    let z := (t.ray k).2
    let i:=t.budget (Garden.m a)
    let h:= (t.tick b,t.event)
    let c:=RowD.startF r x a t
    let s:= Print.stepout (r.n x) u 0 h.1 h.2 (dec (Age.env a))
    let v:= topHull r x a h
    if q=6 then if p.x=0 then detectors v k (PlanV.j a) i s c else black
    else
     let M:=b.p.M
     if z < M then if p.x=0 then roy v (r.n x) M b z u (k-1) p.x i true s c else black
     else roy v (r.n x) M b (z-M) u (k-1) p.x i false s c

section
variable {α}[Wire α]{i j v n a b:PT α ℕ}{s:PT α Issue}{h0:PT α Cambria.Hull}{u:PT α Coin}
lemma shK(p:Kn i)(h:Kn j):Kn (fun x a=> sh (i x a) (j x a)) :=
    (p.tuple (h.tuple (Kn.fix _))).tuple (Kn.fix ((5,0,false):ChoiceX))
lemma vhK(p:Kn i)(j):Kn (fun x a=> vshot (i x a) j) :=
    (p.tuple (p.tuple (Kn.fix _))).tuple (Kn.fix ((6,j,false):ChoiceX))
lemma dhK(p:Kn i)(h:Kn j):Kn (fun x a=> dshot (i x a) (j x a)) :=
    (p.tuple (p.tuple (p.tuple p))).tuple ((Kn.fix 4).tuple (h.tuple (Kn.fix _)))
lemma ehK(p:Kn i)(h:Kn j)(w):Kn (fun x a=> eshot w (i x a) (j x a)) :=
    (p.tuple (h.tuple (p.tuple p))).tuple (Kn.fix ((3,w.p.T-1,true):ChoiceX))
lemma dewK (ht:Kn h0)(p:Kn i)(h:Kn j)(ha:Kn v)(hv:Kn s)(hc:Kn u):
     Kn (fun x a=> detectors (h0 x a) (i x a) (j x a) (v x a) (s x a) (u x a)) :=
    let w:= hv.right.left.tuple (hv.left.tuple hv.right.right)
    let H:=Blade.Crest.orbitK 16 ha (dhK p h) w
    (ht.tuple (Kn.fix _)).tuple (hc.tuple ((Kn.fix _).tuple (H.tuple (Kn.fix _))))
lemma royp (ht:Kn h0)(M:ℕ)(w:Wares)(hn:Kn n)(p:Kn i)(h:Kn j)(hf:Kn a)(he:Kn b)(ha:Kn v)(d:Bool)(hv:Kn s)(hc:Kn u):
    Kn (fun x y=> roy (h0 x y) (n x y) M w (i x y) (j x y) (a x y) (b x y) (v x y) d (s x y) (u x y)):=by
   have hp:=Prism.swapK hn p (Kn.fix 0) hv M
   have hS:=p.cond_eq (Kn.fix 0) (Kn.fix 0) (Blade.Crest.orbitK 17 ha (vhK hf 0) hp)
   have hl:=hp.left.tuple (hp.right.right.tuple hp.right.left); have hr:=hp.right.right.tuple (hp.right.left.tuple hp.left)
   cases d
   · exact (ht.tuple ((Kn.fix 4).tuple p)).tuple
                 ((Coin.multK hc (Aqua.rawK hn hf)).tuple (hS.tuple
                    ((Blade.Crest.orbitK 17 ha (shK hf hf) hr).tuple
                            ((Blade.Crest.orbitK 14 ha (ehK hf h w) hl).tuple he))))
   exact (ht.tuple ((Kn.fix _).tuple p)).tuple
                         (hc.tuple (hS.tuple ((Blade.Crest.orbitK 17 ha (shK hf h) hp).tuple (Kn.fix _))))
variable {q:PT α Crt}{p:PT α Seed}
lemma modelK(hf:Kn q)(he:Kn p):Kn (fun x a=>model r x (q x a) (p x a)):=by
   have hp:= hf.right.right; have hT:=hp.left.left; have hg:=hT.left
   have hh:= he.right; have h:= he.left
   have ha:= ((Kn.fix r.w.ell).times hh.left.right.right.right).tuple hh.right.right
   have ht:=hf.right.left.left
   let k:= (ht.sub hh.left.right.right.right).pred
   have hb:= hh.right.left.cond k.succ k
   let v:= topK r hf ha
   let E:= hp.left.right
   let i:= h.right.left
   have hu:=r.nKn (α:=α)
   let p:=hT.right.left
   have hL:= Print.stepK hu p (Kn.fix 0) ha.left ha.right (Kn.unpack.comp hp.right)
   have hC:=RowD.startK r hf hh
   let z:= hh.left.right.right.left
   let w:=Kn.fix (α:=α) r.w.p.M
   exact h.left.cond_eq (Kn.fix _) (((topK r hf (Kn.fix _)).tuple (Kn.fix _)).tuple (Kn.fix _))
     (E.left.cond_eq (Kn.fix _) (i.cond_eq (Kn.fix 0)
               (dewK v hg E.right.left hb hL hC) (Kn.fix black))
         (z.cond_lt w (i.cond_eq (Kn.fix _) (royp v _ r.w hu z p hg.pred i hb true hL hC)
                                                  (Kn.fix black))
                         (royp v _ _ hu (z.sub w) p hg.pred i hb false hL hC)))
end
def garment (x:Word) (p:ℕ):ℕ:=
    let h:= Reed.V x p
    let a:=h.1
    let j:=h.2.1
    let c:Crt:=dec a
    let s:Seed:=dec j
    enc ((a,(if enc s=j ∧ validV r.w c s then model r x c s else black)):Manta)
lemma garmentK : Kn (garment r):=by
    have hp:=VK.right.left; have hv:=VK.left
    have ht:=(Kn.unpack (α:=Seed)).comp hp
    have he:=(Kn.unpack (α:=Crt)).comp hv
    have hh:= GK.decideK ((GK.eqG (Kn.wash.comp ht) hp).andG (formVK r.w he ht))
    let t:= Kn.wash.comp (hv.tuple (hh.cond (modelK r he ht) (Kn.fix black)))
    convert t using 1 <;> first | (with_reducible_and_instances rfl) | (funext x a; simp [garment])

def shell (p:MintV)(v:Tags):Cog:= Fret.Seats.transformed ⟨_,garmentK r⟩ (Fort.radiate r p v)
end PrintV
end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Gamut
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats _root_.OAI.ExactDerandomization.Sub
open Line.Fabric Producer
open Rain Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Pond
variable (p:MintV)(v:Fabric u)

abbrev serveR (n:ℕ): Stand:= Stand.TDef n
abbrev serveE (n:ℕ): Stand:= Stand.IDef n
abbrev reapT(w:Wares):Stand:=serveR (clim w.p)
abbrev reapE(w:Wares):Stand:=serveE w.p.J
abbrev rankR(v:Fabric u)(x:ℕ):ℝ:=rank v.S0 (fun a=> v.aimE true a x) (clim u.w0.p)
abbrev rankE(v:Fabric u)(x:ℕ):ℝ:=rank v.S0 (fun a=> v.finalE a x) u.w0.p.J
def TracedR :=
   let a:=v.c 13 0
   ∀ x∈u.D.P,u.D.Voice a x (hole 1 0) (u.D.high a) 0 (rankR v x)
def TracedE :=
   let a:=v.c 16 0
   ∀ x∈u.D.P,u.D.Voice a x (hole 1 0) (u.D.high a) p.coin (rankE v x)
structure Books (p:MintV)(v:Fabric u)(k:ℕ) : Prop where
   iris: Stone.Rector v p
   bod : v.Mantle k
   urn : (reapT u.w0).tollD u ≤ u.v.slope
   ern : (reapE u.w0).tollD u ≤ u.v.slope
   readT:u.s.scripted 13=(reapT u.w0).score0 u.r u.v u.s.pave
   readE:u.s.scripted 16=(reapE u.w0).score0 u.r u.v u.s.pave
end Pond

end
end ExactDerandomization.Gamut

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace GoodF
open Paper

abbrev hour (_:MintV)(r:Rock q w h):ℕ:= Era.tariff r+4
abbrev treasury (p:MintV)(r:Rock q w h):ℕ:=
   let c:=hour p r
   let L(l:Lyric):=l.tail+(reset l p.prism).cost c+(reset l p.prism).tail
   c+L (base r)+L (genus p)+L (fresh r p noneT)+ L (mixC r p noneT 0)

end GoodF

namespace Sleigh
open Basket Basket.Sack Sun

section
variable {u:Line (q:=q) (w:=w) (h:=h)}
structure Wax (u:Line (q:=q) (w:=w) (h:=h)) where
   s:Basket.Sack u
   x:ℕ
   i:ℕ
   p:MeterQ
namespace Wax
variable (p:Wax u)
abbrev quote0:= enc ((p.s.a,p.p):Manta)
abbrev s0 (x):=u.D.chord p.s.a x p.quote0
abbrev f:=p.s0 p.x
abbrev g:=p.s.k
abbrev plant := GoodF.hour p.g u.r
abbrev due := p.s.c
abbrev k0(u:Line (q:=q) (w:=w) (h:=h)):=P u.r u.v
abbrev H:=p.s.τ
abbrev T:=p.H + p.due*p.s.d

structure Good (p:Wax u):Prop where
    char:p.s.Ground
    ready:p.x∈u.D.P
    read :p.s.g=PrintV.shell u.r p.s.k u.v
    oath:p.due=GoodF.treasury p.g u.r
    cost0:p.s.wallet + p.s.c ≤ u.v.slope
    makes:PrintV.garment u.r u.x (p.s.home p.x p.i).info=p.quote0
namespace Good
variable {p:Wax u}(he:p.Good)
include he
abbrev lampY(p:Wax u):Bool:=light u.n u.w0.p.M p.x p.p
attribute [local irreducible] PrintV.model PrintV.garment Fort.radiate
abbrev void0(p:Wax u):Cog:= snow (k0 u) p.g.prism

end Good
end Wax
end
end Sleigh

end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel.Sleigh.Wax
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Good

abbrev Approved(p:Wax u)(k:Lyric):Prop:=
   ∃ i,k=base u.r ∨ k=genus p.g ∨ k=fresh u.r p.g u.v∨ k=mixC u.r p.g u.v i
abbrev postX (p:Wax u)(x y j:ℕ)(A:ℝ):Prop :=
      ∃ b m,y=hole b m ∧ u.D.W b +u.D.D p.s.a ≤ u.D.W p.s.a∧
            u.D.Voice b x m (u.D.high b) j A
abbrev moneyX(_:Wax u)(x:ℕ):Coin:=Coin.ofZ (if u.r.P.fin u.x x then 1 else 0)

abbrev tunesF(p:Wax u)(x:ℕ):Lyric → ℝ → Prop:= Chor (k0 u) p.plant p.T (p.s0 x)
abbrev amountP(p:Wax u):ℝ:= massB p.g.prism p.s.d
abbrev pullP (p:Wax u) : ℝ:=p.p.value.v
abbrev middleP(p:Wax u):Cog:=
       pleas (starC 1) (roost (k0 u) (base u.r) p.g.prism)
                                (pleas (starC 2) (roost (k0 u) (genus p.g) p.g.prism) (drill u.r p.g u.v))

end
end ExactDerandomization.Vessel.Sleigh.Wax

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack
namespace Ferry
open Sleigh Gamut

variable (s:Sack u)
abbrev core0:=s.v.c s.i
abbrev valid0(j:Seed):Prop:=PlanV.validV u.w0 (core0 s) j
abbrev blanket(j:Seed):=PrintV.model u.r u.x (core0 s) j
abbrev flareP(x:ℕ)(p:Seed):Wax u:=⟨s,x,enc p,blanket s p⟩
abbrev phantom(x j:ℕ):Wax u:=⟨s,x,j,PrintV.black⟩
abbrev AE:= (u.plotM.stage s.v.p.i).S
abbrev W0(C:History) := PrintV.topHull u.r u.x (core0 s) C
abbrev heats (x:ℕ)(c:History)(b:Bool):Bool:=Print.touched b u.n s.v.p.u 0 x c.1 c.2 (Print.issued s.v.dye)
abbrev Wlive (x:ℕ)(p:History):Bool:=Env.live s.v.p.u 0 (↑x) (↑x) (w:=0) (d:=0) le_rfl
                             (Print.queue p.1 p.2).1 (Print.queue p.1 p.2).2 s.v.dye
structure TorchE:Prop where
     may :s.Ground
     oath:s.c=GoodF.treasury s.k u.r
     aid:s.wallet+s.c ≤  u.v.slope
     read:s.g=PrintV.shell u.r s.k u.v

structure Wells :Prop where
     he : TorchE s
     eraR :∀ v:OrbitV u,v.estate → v.m+s.d ≤ s.v.m → v.FEnd
     thenP :∀ v:Fabric u,v.Good→ v.m+s.d ≤ s.v.m → (∃f,v.Efine s.k f)
     shoreP :∀ v:Fabric u,v.Good→ v.m+s.d ≤ s.v.m → v.t.main=true →
                                   (∃ k,v.t.tag=.score k) → Gamut.Pond.TracedE s.k v

structure ArcQ (s:Sack u) where
     r:Census.Arc
namespace ArcQ
variable {s:Sack u}
variable (p:ArcQ s)
abbrev φ:=Census.drops s.v.tire true p.r
abbrev bx:= (p.φ.tick u.w0,p.φ.event)
abbrev cur(i:ℕ):Seed:= Seed.along p.φ i 0
abbrev forward:ℕ:= p.φ.budget s.v.m
abbrev α:=RowD.startF u.r u.x (core0 s) p.φ
def routeP : Pool u.n:=Env.go s.v.ds.u s.v.ds.a (d:=0) (w:=0) le_rfl
                                  (Print.queue p.bx.1 p.bx.2).1 (Print.queue p.bx.1 p.bx.2).2 s.v.dye
abbrev bill0:= Census.h s.v.tire p.r.2.1
abbrev intended(x:ℕ):ℝ:= if x∈s.v.S then Census.wind s.v.tire s.v.s s.v.ds s.v.dye x x p.r else 0
abbrev okQ(x:ℕ):Prop:= x∈s.v.S∧Wlive s x p.bx=true
abbrev hullK:= W0 s p.bx

structure Hand (p:ArcQ s):Prop where
     pools: Wells s
     aligned : p.r∈s.v.areaV s.i
end ArcQ
end Ferry

end
end ExactDerandomization.Vessel

end

section

namespace ExactDerandomization.Vessel.Ferry.ArcQ
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut
variable {s:Sack u}

abbrev K(_:Sack u):ℕ:=u.w0.p.K
abbrev M(_:Sack u):ℕ:=u.w0.p.M
abbrev palette(p:ArcQ s)(x i:ℕ):Wax u:=flareP s x (p.cur i)
abbrev amber(_:ArcQ s):Peek:=s.v.p
abbrev pores(p:ArcQ s)(k:ℕ):Fabric u:=⟨Peek.score p.amber.i k,p.forward,crossP p.routeP⟩
abbrev horn(p:ArcQ s)(k:ℕ):MeterQ:=
     PrintV.detectors p.hullK s.v.p.i k p.forward (Print.issued p.routeP) p.α

structure VisitF(p:ArcQ s)(x:ℕ)(f:ℕ → ℝ):Prop where
     union0:∑ i∈range (K s),f i=p.intended x
     has0: ∀ i<K s,let a:=p.palette x i; (a.s.home a.x a.i).band a.due a.H a.g.prism a.s.g (f i)
abbrev prickF(p:ArcQ s)(x:ℕ)(i:ℕ):ℝ:=if i=0 then p.intended x else 0
end
end ExactDerandomization.Vessel.Ferry.ArcQ

end

section

namespace ExactDerandomization.Vessel.Sleigh.Wax
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats Arena.Pier
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Good

abbrev midOld(p:Wax u)(x:ℕ):ℕ:= (Fort.priorF x).f u.x p.quote0
abbrev trace0(p:Wax u)(x _:ℕ)(b:Cog)(z:ℕ):Prop:=
    ∃ q m:ℕ,u.D.W q+u.D.D p.s.a ≤ u.D.W p.s.a∧
       u.D.swears (bell q m 0) x z ∧ ∃ f:Sight, b=Bullet.snap f∧ f.f u.x p.quote0=hole q m
abbrev prismV(_:Wax u)(r:ℕ→ℝ) := boost (Rime.Nest.Good.maxs r u.w0.p.T)
def carrierV(p:Wax u)(x:ℕ)(z:ℕ→ℝ)(k:ℕ):Prop:=
     (∀ i<k,p.p.ago≠0→p.postX x (midOld p i) 0 (z i))∧
                       (p.p.ago=0→∀ i<k,z i=1)
abbrev recordP (p:Wax u) (x:ℕ)(z:ℝ):=p.postX x (hole p.p.hereP (hole 1 0)) 0 z
abbrev scoreP (p:Wax u)(o:ℕ):ℕ:=hole p.p.pt.1 (hole o p.p.pt.2)
abbrev spriteV(p:Wax u)(k:ℕ): Cog :=
         if k=0 then void0 p else roost (k0 u) (mixC u.r p.g u.v k) p.g.prism
structure EscortV (p:Wax u)(x y:ℕ)(f:Kiwi):Prop where
    path : let A:=f.f u.x p.quote0
           Liaison u.D x p.s.a A.1 A.2 ∧ u.D.curve A.1 A.2 true x=some y
structure PayV (p:Wax u)(x k:ℕ) :Prop where
    receipt :trace0 p x k (leave 0) k
    major :k ≤ clim u.w0.p

namespace Good
variable {p:Wax u} (he:p.Good)
include he
abbrev shunt(p:Wax u):Cog:=
   Song.pleas (starC 3) (roost (k0 u) (fresh u.r p.g u.v) p.g.prism) (Fort.syncC u.r p.g u.v)

end Good

end
end ExactDerandomization.Vessel.Sleigh.Wax

end

section

namespace ExactDerandomization.Vessel.Ferry
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut ArcQ
variable {s:Sack u}

structure Slant (s:Sack u) where
    v:ArcQ s
    l:ℕ
    i:ℕ
    b:Bool
namespace Slant
variable (p:Slant s)
abbrev k(_:Slant s):= s.v.p.u
abbrev xB(_:Slant s)(x:ℕ):=x/M s
abbrev xR(_:Slant s)(x:ℕ):=x%M s
abbrev blade0 : Pool u.n:=pane (M s) p.i 0 p.v.routeP
abbrev born(c:Peek)(a:Pool u.n):OrbitV u:= ⟨p.v.forward,c,a⟩
abbrev g0:=p.v.amber
abbrev impala(i:ℕ):OrbitV u:=p.born (detector p.l i) p.blade0
abbrev startO:OrbitV u:=if p.b then p.born (prizep p.l p.k) p.blade0 else p.born (prizep p.l p.l) (rightP p.blade0)
abbrev temple := Peek.bay u.plotM p.l p.k
abbrev stopE : Fabric u:= ⟨p.temple,p.v.forward,leftP p.blade0⟩
abbrev Hport(j:ℕ): MeterQ:=PrintV.roy p.v.hullK u.n (M s) u.w0 p.i p.k p.l j p.v.forward p.b (Print.issued p.v.routeP) p.v.α
abbrev f0:= if p.i=0 then 0 else (p.impala 0).channel 17 0
abbrev hitC(x:ℕ):Prop:=p.xR x=p.i ∧ p.v.okQ x
abbrev onC(j:ℕ):Prop:=p.b=false ∨ j=0
abbrev dyeV :=if p.b then p.v.α else Coin.mult p.v.α (Aqua.rawcoins u.n p.l)
abbrev ptr:= if p.b then 3 else 4
abbrev pad0(p:Slant s)(x j:ℕ):Wax u:=p.v.palette x j
structure Ride(p:Slant s):Prop where
    he :p.v.Hand
    hh:p.g0.ask=none
    hl:p.g0.i=p.l+1
    hi:p.i<M s
    rateP:p.v.r.1.2=(if p.b then p.i else p.i+M s)

end Slant
end
end ExactDerandomization.Vessel.Ferry

end

section

namespace ExactDerandomization.Vessel.Ferry.Slant
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut ArcQ Arena.Pier
variable {s:Sack u}

abbrev hop(p:Slant s):ℕ:=3+(p.i+M s)
abbrev boot0(p:Slant s) : ℕ:=Was.atom p.hop
def archive(p:Slant s)(x:ℕ)(i:ℕ):ℝ:= if p.i=0 then 1 else (p.impala i).fwd0 x
abbrev Y(p:Slant s)(x:ℕ):ℝ:= Net.carrier u.plotM s.v.r p.v.forward p.l p.i p.blade0 x
abbrev Z(p:Slant s)(x:ℕ):ℝ:=p.startO.fwd0 x

structure Ward (p:Slant s)(x i:ℕ):Prop where
     he:p.Ride
     hx:x∈u.D.P
     ha:i<K s
     hV:p.onC i
end
end ExactDerandomization.Vessel.Ferry.Slant

end

section

namespace ExactDerandomization.Vessel.Ferry.Slant
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut ArcQ Arena.Pier
variable {s:Sack u}

abbrev flow1(p:Slant s)(x:ℕ):ℝ:= p.dyeV.v*p.Y x*p.Z x
abbrev hueP(p:Slant s)(v:Producer)(x i:ℕ):ℝ:=v.scoreF p.stopE.finalE x i
abbrev flowQ(p:Slant s)(f:Producer)(x i:ℕ):ℝ:= p.dyeV.v*p.Y x*p.hueP f x i*p.Z (f.locate x i)
end
end ExactDerandomization.Vessel.Ferry.Slant

end

section

namespace ExactDerandomization.Vessel.Ferry.Slant
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut ArcQ
variable {s:Sack u}

abbrev SceneF(p:Slant s): Flame u.n:=p.g0.roy u.plotM s.v.r p.l
abbrev headA(p:Slant s):Est.Line u.n:= Peek.primeQ u.plotM p.g0 s.v.r p.l p.i
abbrev headB(p:Slant s): Est.Line u.n:= Peek.syncQ u.plotM p.g0 s.v.r p.l p.i
abbrev beacon(p:Slant s)(x:ℕ):ℝ :=
    p.Y (p.xB x)*p.dyeV.v*∑ z∈p.stopE.S1,p.stopE.finalE (p.xB x) z*p.Z z
abbrev sense1(p:Slant s)(x:ℕ) := if p.hitC x then p.flow1 (p.xB x) else 0
abbrev senseB(p:Slant s)(f:Producer)(x i:ℕ) := if p.hitC x then p.flowQ f (p.xB x) i else 0
end
end ExactDerandomization.Vessel.Ferry.Slant

end

section

namespace ExactDerandomization.Vessel.Ferry
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut Slant ArcQ
variable (s:Sack u)

namespace Perch
open PlanV Census
abbrev ZeroS(_:Sack u):Seed:=Seed.old false 0
abbrev zero0(s:Sack u):Prop := s.i=0∧s.v.p.i=0∧s.v.p.ask=none
abbrev bandF(s:Sack u)(x i:ℕ)(A:ℝ):Prop:=(s.home x i).band s.c s.τ s.k.prism s.g A
abbrev bandS(s:Sack u)(x:ℕ)(p:Seed)(A:ℝ):Prop:=bandF s x (enc p) A
abbrev zcost(s:Sack u)(x:ℕ):ℝ:=if x∈s.v.S∧ s.i=0 then s.v.s.base x x else 0
abbrev areaS(s:Sack u):Finset Arc:=s.v.areaV s.i
abbrev stars(s:Sack u):Finset (Arc×ℕ):=areaS s ×ˢ range (K s)
def brief(p:Arc×ℕ):Seed:=(ArcQ.mk p.1 :ArcQ s).cur p.2
abbrev jar : Finset Seed := (stars s).image (brief s)
abbrev jug : Finset Seed := if zero0 s then {ZeroS s} else ∅
end Perch
end
end ExactDerandomization.Vessel.Ferry

end

section

namespace ExactDerandomization.Vessel.Ferry
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Cambria Wear Blade Fort
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Basket Basket.Sack Sleigh Gamut Slant ArcQ Rain.Census
variable (s:Sack u)
open Perch
abbrev galaxy: Finset Seed:= jar s∪jug s
abbrev orbitZ:= (galaxy s).image enc
abbrev flowC (r:Arc)(x:ℕ):ℝ:=(⟨r⟩:ArcQ s).intended x

end
end ExactDerandomization.Vessel.Ferry

end

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring Sun
noncomputable section
open scoped Classical

variable {q w h:ℕ}
namespace Ma
abbrev essence :Cub ℕ Crt:=⟨_,(Kn.unpack (α:=Crt)).comp VK.left⟩
def brain : Sight:=
    let a:=essence.runs; let m:=a.right.left.left
    let k:= (Kn.fix 5).tuple ((m.tuple m.bl.pred).tuple a.right.right)
    ⟨_,Kn.wash.comp ((Kn.wash.comp k).tuple (Kn.fix (hole 1 0)))⟩
def mature(w:Wares):Cub ℕ Bool:=
   let p:=essence.runs
   ⟨_,GK.decideK (onVK w p.right.right.left p.right.left.left)⟩
def sourceP (k:MintV):Lyric:= Song.sQ (.use k.sealR (Bullet.snap brain))
def shine (k:MintV)(r:Rock q w h)(v:Tags):Cog:=
   let p:=campk (Mold.knob r v)
   Song.pleas (mature r.w) (roost p (sourceP k) 0) (snow p 0)
abbrev promptV(k:MintV)(r:Rock q w h)(v:Tags):Cog:=Studio.arrange (fun _=>shine k r v) 1
abbrev coal:=powder 100+Bullet.roomS+4
def render(k:MintV):ℕ:=let x:=reset (sourceP k) 0; coal+x.tail+x.cost coal
end Ma
namespace OrbitV
variable {u:Line (q:=q) (w:=w) (h:=h)}
abbrev topE (v:OrbitV u):=v.channel 17 0
open Ma

namespace Counsel
variable {p:OrbitV u}{k:MintV} (he:p.Counsel k)
include he

abbrev Hx (p:OrbitV u) := u.D.high p.topE
abbrev Hpay(p:OrbitV u)(k:MintV):= Hx p+render k
abbrev Home(p:OrbitV u)(x:ℕ):=Studio.stk u p.topE x 0
abbrev visc (u:Line (q:=q) (w:=w) (h:=h)):=campk (knob u.r u.v)

end Counsel
end OrbitV
end
end ExactDerandomization.Vessel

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

def whichSide (b:Bool) (x:Word)(a:ℕ):ℕ:= if b then (V x a).2.1 else (V x a).2.2
lemma whoK(b):Kn (whichSide b):=by cases b;exact VK.right.right;exact VK.right.left
def pre (k o:ℕ) (f:Cub ℕ ℕ)(x:Word)(a:ℕ):ℕ:=
   hole (pointer (V x a).1 k) (hole o (f.f x a))
abbrev pK(k:ℕ):Kn (fun x a=>pointer (V x a).1 k):=
    Kn.wash.comp ((Kn.fix k).tuple ((Kn.unpack (α:=Crt)).comp VK.left).right)
def seek (k o:ℕ)(f:Cub ℕ ℕ): Sight:=
     ⟨_,Kn.wash.comp ((pK k).tuple (Kn.wash.comp ((Kn.fix o).tuple f.runs)))⟩
abbrev tag(k o:ℕ)(b:Bool):Cog:=Dome.Bullet.snap (seek k o ⟨_,whoK b⟩)

def rocket (_:Rock q w h)(k : Mode)(b:Bool):Sight:=
   let v:NoteM:= Helix.Torch.waxy (Helix.Torch.charm k b)
   ⟨_,Kn.wash.comp ((pK 2).tuple (Kn.wash.comp ((whoK (pivot k)).tuple (Kn.fix v))))⟩
def globe (r:Rock q w h) :Glass.Eye:= ⟨⟨_,r.nKn⟩,fun k b=>Bullet.snap (rocket r k b)⟩
def queryEq (r:Rock q w h) :Cog:=
    let a:= globe r
    let u:= Flash.plumb 1
    let b:= tag 1 0
    let f:=Flash.demand (b false) (a.nexts 4 u Cargo.knock)
    Flash.demand (b true) f

def rimN (k:Knob)(u:ℕ):Sight:=⟨_,Kn.power u k.bank.runs⟩
def spilt (p:Knob)(i:ℕ):Cub CoinQuery Coin:=
    ⟨_,Coin.invK ((scaleK (campk p) i).comp Kn.first)⟩

variable (p:MintV) (r:Rock q w h) (v: Tags)
def stadium: Board:=
   let k:= Mold.knob r v
   { n:=rimN k p.vol
     I:=k, kth:=fun b=> if b then ⟨_,Kn.fix r.w.p.K⟩ else rimN k (Rain.CarryE r.w)
     reserveC:=Brick.solo (campk k) (spilt k (fexpo 2)) p.inputH
     equal0:=queryEq r
     pigment:= tag 1 0 true
     baseC:=Bullet.snap (seek 1 5 ⟨_,Kn.fix 0⟩)
     pot:=fun b=>tag 1 (if b then 1 else 2) false
     inp:=p.inputH,lid:=p.sealR
     lips:= fexpo 2,cup:=p.vol+1 }
def bodyP (i:ℕ):Cog:=
    let s:=stadium p r v
    if i=0 then s.shift else if i=1 ∨ i=2 then s.rateMood (i==1) else s.primary
abbrev progP := Studio.arrange (bodyP p r v) 5
abbrev coverC :ℕ:=p.vol+Cambria.Era.tariff r+4

abbrev baseC :Board:= stadium p r ⟨0,0,0,0,0,0⟩
def festival (w:Board)(c:ℕ):ℕ:=c+w.prompt+w.totalC c
def budget0 :ℕ:=
    let w:=baseC p r; let c:=coverC p r; festival w c
end Sky

namespace SliceD
open Line Line.Fabric Sky
structure Fire (u:Line (q:=q) (w:=w) (h:=h)) where
    p:MintV
    v:Fabric u
    i:ℕ
    x:ℕ
namespace Fire
variable (v:Fire u)
abbrev inc := v.v.α v.p v.i
abbrev bud:= v.v.β v.i
abbrev frame := stadium v.p u.r u.v
abbrev cost := coverC v.p u.r
abbrev a:= v.bud.dataN
abbrev pond:= Studio.dockA u v.a v.x
abbrev d := v.pond.d
abbrev μ := gap v.v.m v.i
abbrev h0 := u.D.high v.a
abbrev H := v.h0 + budget0 v.p u.r * v.d
abbrev pan(i j):=film v.pond i j
structure Lamp0(v:Fire u) : Prop where
    he:Terrain.Stone.Rector v.v v.p
    hz :v.i < Age.L v.v.m
    ha:v.v.activeR
    hx:v.x∈u.D.P
    veil:u.wick0.Veil u.torch v.inc.visN
    heat: budget0 v.p u.r ≤ u.v.slope

namespace Lamp0
variable {v:Fire u} (h0:v.Lamp0)
include h0

lemma primal : v.bud.Front u := h0.he.frontP h0.ha v.i h0.hz
lemma aimD : u.D.Suite v.a := h0.he.chart.rent h0.primal.pos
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
structure Bindq (q:v.v.Yolk v.p v.i v.x):Prop where
   lamp:v.Lamp0
   money:v.v.YFine v.p v.i v.x q
   tagB:∀ i,q.raw.tag i  ≤ Cambria.Era.budget u.r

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

namespace Bindq
variable {f:v.v.Yolk v.p v.i v.x}(hf:Bindq f)
include hf
lemma amp :v.pond.stable v.frame.I ∧ Live v.pond.head v.frame.I v.H:=by
    let r:= v.frame; let a:=v.a
    have h:=hf.lamp
    have he:= h.aimD
    have hp: v.H ≤ u.D.H:=Studio.stayedC he le_rfl h.heat
    exact ⟨Mold.knows u.r u.v u.x u.prog a v.x (of_decide_eq_true he.stage) h.hx he.shape.price,Studio.vital _ hp⟩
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
abbrev Basket:= Broom v.frame v.pond v.cost f.raw
variable (b: Basket f)
def trackQ: HistoryC v.v v.p v.x (v.i+1):= ⟨fun i=>if v.i=i then decide (b.hot≠0) else f.hist.kap i⟩
def readP : Stem.Depot := ⟨v.v.S1,b.product,v.bud.m,b.answer,b.spot⟩
def cookP :v.v.Hinge v.p v.i v.x:=⟨trackQ f b,readP f b⟩
structure Receives (b:Basket f) :Prop where
    knows : Bindq f
    cap : Reed.Board.Page v.frame v.pond v.cost v.H f.raw b
    fixed:Studio.Parcel u v.a (progP v.p u.r u.v)
namespace Receives
variable {f:v.v.Yolk v.p v.i v.x}{b:Basket f}(he:Receives f b)
include he

abbrev coinC(v:Fire u):= budget0 v.p u.r
end Receives

end Bakin
end
end ExactDerandomization.Tiber.SliceD.Fire

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_TerminalEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Evaluation of terminal estimator requests and their approximation guarantees.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Gyre
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Term
variable (r:Rock q w h)
abbrev header:Cub ℕ Crt:=⟨_,(Kn.unpack (α:=Crt)).comp VK.left⟩
abbrev spirit:Cub ℕ Scout:=⟨_,header.runs.right.right.left⟩
def ahead(i:ℕ):Sight:= ⟨_,Tiber.Sky.pK i⟩
def ebit : Cub ℕ Bool:=
    let p:= spirit.runs.right.left
    ⟨_, GK.decideK (GK.orG (GK.eqG p (Kn.fix 2)) (GK.eqG p (Kn.fix 3)))⟩
def avail (r:Rock q w h):Cub ℕ Bool :=
    let p:= header.runs
    ⟨_, GK.decideK (Foil.onRK r.w p.right.right.left p.right.left.left)⟩
def fire (r:Rock q w h) :Cub ℕ Bool:=⟨_,leftQ.runs.lt (Kn.fix r.w.p.K)⟩
abbrev te(k:ℕ):Kiwi :=
    Flash.clan (⟨_, Kn.wash.comp ((ahead 12).runs.tuple leftQ.runs)⟩) k

def rally (p:Scheme) :ℕ → Cog
   | 0=> Cargo.knock
   | k_tube+1=>.seq (Pier.walk p (te (k_tube+1)) true true)
              (.bif Cargo.flag0 (rally p k_tube)
                              (.seq (Pier.walk p (te (k_tube+1)) false false) (Flash.plumb (k_tube+1))))

def ent (r:Rock q w h)(v:Tags) :Cog :=
   let p:=Song.pleas ebit
                 (Song.pleas (fire r) (rally (schedule r v) (clim r.w.p)) Cargo.knock)
                 (Flash.chose (tag 9 0 true) 1)
   Song.pleas (avail r) p Cargo.knock

end Term
namespace OrbitR
open Term
structure Prism(u:Line (q:=q) (w:=w) (h:=h))where
     s:Fabric u
     p:MintV
namespace Prism
variable (e:Prism u)
abbrev v :=e.s
abbrev origin := e.v.leaveE
abbrev src :=e.origin.dataN
abbrev target(x):=Studio.dockA u e.src x
abbrev screen (x j):=Studio.stk u e.src x j
abbrev fare(r:Rock q w h)(v:Tags) :=Cambria.Era.tariff r+v.e+50
structure Ready (e:Prism u) :Prop where
     season : Stone.Rector e.v e.p
     spend : fare u.r u.v ≤ u.v.slope

def lifted (e:Prism u)(f:Producer) (tb:ℕ→ℕ→ℕ) :Producer :=
   { tag:= fun x i=> if e.v.govern then tb x i else if f.awake x i then 1 else 0
     locate:= f.locate }
structure Enabled (e:Prism u)(f:Bool→Producer)(tb:ℕ→ℕ→ℕ) :Prop where
   ready:e.Ready
   onR : e.v.activeR
   report : e.v.Tgood e.p f
   allocate : e.v.govern = true → e.v.Profession (f false) tb

end Prism
end OrbitR
end
end ExactDerandomization.Gyre

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool→Producer}{tb:ℕ→ℕ→ℕ}
abbrev rankF (u:Line (q:=q) (w:=w) (h:=h)):= fare u.r u.v
namespace Enabled
variable (he:Enabled e f tb)
include he
abbrev frame(e:Prism u):=e.v.terminal false
end Enabled
end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.Term
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky
noncomputable section
open scoped Classical
variable {q w h:ℕ}

abbrev need :Cub ℕ Bool:=
   let h:=spirit.runs
   ⟨_, (h.right.left.eq (Kn.fix 4)).cond (Kn.fix false) h.right.right.right⟩
def noteQ: Cub ℕ (ℕ×ℕ×NoteM):=
    let h:=header.runs.right.right
    let k:= h.left.left.right.right.right
    let g:=Kn.wash.comp ((Kn.fix ((4,false):ℕ×Bool)).tuple (((Kn.fix 0).tuple k).tuple ((Kn.fix ((0,0):ℕ×ℕ)).tuple h.right)))
    ⟨_, (ahead 10).runs.tuple (leftQ.runs.tuple ((Kn.fix ((1,0):Arch)).tuple g))⟩
abbrev sees:Cog:= Bullet.snap (Flash.garnish noteQ)

variable (r:Rock q w h)
def portals (x:Word)(a:ℕ):ℕ:=
   let q:= Term.spirit.f x a
   if q.2.2.2 then (if q.2.1=2 then q.2.2.1+1 else r.w.p.T) else 0
lemma portalsK: Kn (portals r):=
    let h:=spirit.runs.right
    h.right.right.cond (h.left.cond_eq (Kn.fix 2) h.right.left.succ (Kn.fix r.w.p.T)) (Kn.fix 0)
def candle(j:ℕ): Cub ℕ Bool:= ⟨_,(Kn.fix j).lt (portalsK r)⟩
def changeP (i j:ℕ): Scout:=bitV (detector i j)
lemma changeK {α}[Wire α]{p:PT α ℕ}(h:Kn p)(j): Kn (fun x a => changeP (p x a) j) :=
    (h.tuple (h.tuple (Kn.fix _))).tuple (Kn.fix ((6,j,false):ChoiceX))
def atlas (j:ℕ)(x:Word)(a:ℕ):ℕ:=by
    let v:= Term.header.f x a
    let z:Issue:=dec (Age.env v)
    exact hole (enc (kit 17 (MV v-1,0) (changeP (Age.styx v).1.1 j)
                                       (enc ((z.2.1,z.1,z.2.2):Issue)))) (hole 1 0)
lemma atlasK(j):Kn (atlas j) :=
    let h:= Term.header.runs; let p:= (Kn.unpack (α:=Issue)).comp h.right.right.right
    let w:=Kn.wash.comp (p.right.left.tuple (p.left.tuple p.right.right))
    let g:= (Kn.fix 17).tuple ((h.right.left.left.pred.tuple (Kn.fix 0)).tuple
                          ((changeK h.right.right.left.left.left j).tuple w))
    Kn.wash.comp ((Kn.wash.comp g).tuple (Kn.fix _))

variable (v:Tags)(p:MintV)
abbrev b0:=campk (knob r v)
abbrev bright(k j:ℕ): Lyric:=
    let f:= Pier.escort (schedule r v) (te k) (Bullet.snap ⟨_,atlasK j⟩)
    Lyric.use 0 (pleas (candle r j) f (snow (b0 r v) 0))
def tuneE(k:ℕ) : ℕ → Lyric
   | 0=>zeroE
   | i+1=> Lu.sup (tuneE k i) (bright r v k i)

abbrev originC := tag 9 1 true
def summit(k:ℕ): Cog :=
      Pier.escort (schedule r v) (te k)
        (Bullet.snap (seek 13 1 ⟨_,Kn.fix 0⟩))
def double(k:ℕ):Lyric:=
    let h:=Lu.diff Song.ein (Song.boostR (.use 0 (summit r v k)))
    times (Lu.times (.use p.coin originC) h) (Song.gammaR (tuneE r v k r.w.p.T))

def melody(k:ℕ):Cog:=
    let K:=b0 r v
    let g:=snow K p.coin
    let f:= Song.pleas Term.ebit (roost K (double r v p k) p.coin) originC
    if k=0 then g else
       Song.pleas need (Cargo.choose sees g f) f
def costamp:Cog:=
    let g:= clim r.w.p+1
    Arena.Iris.dial (Term.ent r v) (melody r v p) g
def endC(i:ℕ):Cog:= if i=0 then Term.ent r v else costamp r v p
abbrev fullD:= Studio.arrange (endC r v p) 1
namespace Budget0
open Cambria.Wear
abbrev H (r:Rock q w h)(v:Tags)(p:MintV)(k:ℕ): Lyric:= reset (double r v p k) p.coin
abbrev wallet (r:Rock q w h)(u:Tags):ℕ:= OrbitR.Prism.fare r u
def cost (r:Rock q w h)(u:Tags)(p:MintV):ℕ:=
    let c:=wallet r u
    let v:=H r noneT p 0
    c+v.cost c + v.tail

end Budget0
end
end ExactDerandomization.Gyre.Term

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}
abbrev Hx (e:Prism u):=u.D.high e.src
abbrev Tc (e:Prism u):= e.Hx + Budget0.cost u.r u.v e.p

abbrev across (e:Prism u):=crossP e.s.dye
abbrev heightR(e:Prism u) := if e.s.t.main then e.s.t.steps u.plotM else 0
abbrev vale (e:Prism u):=e.s.m-1
abbrev euro(e:Prism u)(j:ℕ):Peek:=detector e.s.t.i j
abbrev stationE(e:Prism u)(j:ℕ):ℕ:=u.vecL (e.euro j) e.vale 17 0 e.across
abbrev paintE (e:Prism u)(j y:ℕ):ℝ:= if j<e.heightR then (e.s.roll e.vale).outV (e.euro j) e.across y else 0
abbrev outV (r:Fabric u)(x:ℕ):ℝ:=rank r.S0 (fun i=>r.aimE true i x) (clim u.w0.p)
structure Court (e:Prism u)(f:Bool → Producer)(tb:ℕ→ℕ→ℕ):Prop where
    step0:e.Enabled f tb
    stake: Budget0.cost u.r u.v e.p ≤ u.v.slope
    may : u.wick0.Veil u.torch (e.s.c 10 0)
    rank0: e.s.govern=true → ∀ x∈u.D.P,
        let p:=e.v.c 13 0
        u.D.Voice p x (hole 1 0) (u.D.high p) 0 (outV e.v x)
    tower0:e.s.govern=true→∀ j<e.heightR,
       ∀ y∈u.D.P, u.D.Voice (e.stationE j) y (hole 1 0) (u.D.high (e.stationE j)) 0 (e.paintE j y)

namespace Court
variable (h0:Court e f tb)
include h0

abbrev lampC(e:Prism u)(y:ℕ):Bool:=Print.shoot u.n e.s.t.t y (Print.badge e.s.dye.2.1)

end Court
end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism.Court
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}
variable (hp:Court e f tb)
include hp

abbrev okY(e:Prism u)(y:ℕ):Bool:= if e.v.t.two then lampC e y else true

abbrev bill(e:Prism u):= Budget0.cost u.r u.v e.p

end
end ExactDerandomization.Gyre.OrbitR.Prism.Court

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism.Court
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}
variable (hp:Court e f tb)
include hp
def sumR (v:ℕ→ℝ):ℕ→ℝ
    | 0=>0
    | k_stack+1=>max (sumR v k_stack) (v k_stack)

abbrev showR (e:Prism u)(y:ℕ) :ℝ:= e.v.grid.incG e.v.grains y* e.v.t.tower u.plotM e.v.roll e.v.m e.across y

attribute [local irreducible] tuneE
end
end ExactDerandomization.Gyre.OrbitR.Prism.Court

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}{f:Bool → Producer}{tb:ℕ→ℕ→ℕ}

structure Ace (e:Prism u):Prop where
   he:e.Ready
   hC : Court.bill e ≤ u.v.slope
   hd: Studio.Parcel u e.src (fullD u.r u.v e.p)

namespace Court
variable (hp:Court e f tb)
include hp
abbrev tribe(e:Prism u)(f:Bool→Producer)(tb):=e.lifted (f false) tb

end Court

end
end ExactDerandomization.Gyre.OrbitR.Prism

end

section

namespace ExactDerandomization.Gyre.OrbitR.Prism
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX
open Line Line.Fabric Fret.Seats
open Cambria.Wear.Paper
open Glass Glass.Rod Tiber.Sky Term Producer
open Helix.Torch
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Prism u}

namespace Ace
variable (hb:e.Ace)(hc:¬e.v.activeR)
include hb hc
def flat:Producer:=⟨fun _ _=>0,fun _ _=>0⟩

end Ace
end
end ExactDerandomization.Gyre.OrbitR.Prism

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
namespace Codex
variable (p:MintV)(r:Rock q w h)(v:Tags)
def atlas : Pose:= Lily.poseX r
abbrev mdi:= BevelP p r v where
   BevelP:= Chron.Bevel.rentG
abbrev boxI0:=Lily.prog r v p (mdi p r v)
abbrev boxI1:=Tiber.Sky.progP p r v
abbrev boxT:= Aurora.Fort.baseTc r p v
abbrev boxE:= Gyre.Term.fullD r v p
abbrev capT:=Line.Fabric.capprog r v (atlas r)
abbrev rankT1:=Line.Fabric.Stand.score0 (Pond.reapT r.w) r v (atlas r)
abbrev rankE1:=Line.Fabric.Stand.score0 (Pond.reapE r.w) r v (atlas r)
abbrev VI := Sun.scheduleR p (knob r v) (PrintV.shell r p v)
abbrev VF := Ma.promptV p r v

def produce (k:ℕ):Cog :=
   match k with
   | 1=>boxI0 p r v
   | 3=>boxI1 p r v
   | 9=>boxT p r v
   | 12=>capT r v
   | 13=>rankT1 r v
   | 14=>boxE p r v
   | 16=>rankE1 r v
   | 5=>VI p r v
   | 17=>VF p r v
   | _=> Cargo.knock
abbrev pages :Stash:=⟨atlas r,produce p r v⟩

abbrev hcap := v.A*(2*v.A+40)
abbrev compass (s:Fabric.Stand)(v:Tags):ℕ:=powder (v.A*(2*v.A+40)+6*(s.k+50))
abbrev coins3:= GoodF.treasury p r
abbrev debit3:= Sun.priceC r p (coins3 p r)

structure Paying (p:MintV)(r:Rock q w h)(v:Tags) :Prop where
    h1:Cambria.Wear.Paper.budgetD p r ≤ v.slope
    h2:Chron.Bevel.median p r≤v.slope
    h3:Tiber.Sky.budget0 p r≤v.slope
    h4:Aurora.Fort.budget4 p r≤v.slope
    h5:hcap v ≤ v.slope
    h6:compass (Pond.reapT r.w) v≤v.slope
    h7:compass (Pond.reapE r.w) v≤ v.slope
    h8:Gyre.Term.Budget0.cost r v p ≤ v.slope
    h9:debit3 p r+ coins3 p r ≤ v.slope
    he:Ma.render p≤ v.slope
def sump(p:MintV)(r:Rock q w h)(v:Tags):ℕ:=
    Cambria.Wear.Paper.budgetD p r+ Chron.Bevel.median p r+Tiber.Sky.budget0 p r+
    Aurora.Fort.budget4 p r+ hcap v + compass (Pond.reapT r.w) v+compass (Pond.reapE r.w) v+
    Gyre.Term.Budget0.cost r v p+ (debit3 p r+coins3 p r)+Ma.render p

structure Fortune (r:Rock q w h)(p:MintV)(v:Tags)(κ:ℕ):Prop where
    funds:Paying p r v
    t0:Turf p r v
    coast0:max 6 (10*v.e) ≤ v.slope
    earth0:100 ≤ κ∧ lb capD ≤ κ∧100*v.e ≤ κ
    boom:1000*κ^2 ≤ v.A
    city:v.A ≤ v.slope
    cargo:r.w.p.K ≤ κ

end Codex

variable {u:Line (q:=q) (w:=w) (h:=h)}

structure TrustQ(u:Line (q:=q) (w:=w) (h:=h)) (p:MintV)(κ:ℕ):Prop where
    plan:Codex.Fortune u.r p u.v κ
    page:u.s=Codex.pages p u.r u.v
    chart:u.Chart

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
abbrev Birth (i:ℕ) :Prop :=∀ x∈u.D.P,∃ a:v.Yolk p i x,v.YFine p i x a∧
                                                    ∀ j,a.raw.tag j ≤ Cambria.Era.budget u.r
abbrev Mark (i:ℕ):Prop:=∀ x∈u.D.P,∃ a:v.Hinge p i x,v.HFine p i x a∧
                                  ∀ j,lb (a.depot.tag j) ≤ Bank.hu p u.r * gap v.m i
abbrev CeilingR (p:MintV)(v:Fabric u):Prop:=
           ∃ f:Bool → Producer, ∃ tb, v.Tgood p f ∧ v.Profession (f false) tb
/-- Specific contract per version, Good row assumed.Pulse.EI at any m scoreboard.
If inactive potential, no TC or T services. End serves zeros. -/
structure Covenant (u:Line (q:=q) (w:=w) (h:=h))(p:MintV)(a:ℕ):Prop where
    θ:∀ v:Fabric u,v.Good→v.activeR→∀ i<Age.L v.m,v.c 1 i=a→ Birth p v i
    φ:∀ v:Fabric u,v.Good→v.activeR→∀ i<Age.L v.m,v.c 3 i=a→ Mark p v i
    T0:∀ v:Fabric u,v.Good→v.activeR→v.c 9 0=a→∃ f,v.Tgood p f
    ψ:∀ v:Fabric u,v.Good→v.activeR→v.govern=true → v.c 12 0=a→ CeilingR p v
    ω:∀ v:Fabric u,v.Good→v.activeR→v.govern=true →v.c 13 0=a→ Pond.TracedR v
    R0:∀ v:Fabric u,v.Good→v.c 14 0=a→∃ f,v.Efine p f
    IN:∀ v:Fabric u,v.Good→ v.t.main=true→ (∃ k,v.t.tag=.score k) →v.c 16 0=a→Pond.TracedE p v
    ζ:∀ v:OrbitV u,v.estate→v.works→∀ i<Age.L v.m,v.channel 5 i=a→∀ x∈u.D.P,v.Earn p i x
    ε:∀ v:OrbitV u,v.estate→v.channel 17 0=a→v.FEnd

structure FullV (u:Line (q:=q) (w:=w) (h:=h))(p:MintV)(i:ℕ):Prop where
    old:Covenant u p i
    wick:u.wick0.Veil u.torch i
    ear:u.D.Ears0 i
def Promised (u:Line (q:=q) (w:=w) (h:=h))(p:MintV)(i:ℕ):Prop:=
   ∀ j,u.D.active j→u.D.W j<u.D.W i→FullV u p j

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
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(hr:TrustQ u p k)
include hr

open Gyre Gyre.OrbitR
abbrev pr(t:MintV)(v:Fabric u): Prism u:=⟨v,t⟩
open Gyre.OrbitR.Prism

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
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(ht:TrustQ u p k)
include ht
open Ferry Basket
abbrev bread(p:MintV)(v:OrbitV u)(i:ℕ):Basket.Sack u:= ⟨v,p,i,Codex.coins3 p u.r, PrintV.shell u.r p u.v⟩

end TrustQ
end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Night Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}
open Elect
namespace Scope
variable (p:MintV) (r:Rock q w h) (v:Tags)
abbrev selfS := Codex.pages p r v
abbrev Dscope(x:Word):Line (q:=q) (w:=w) (h:=h):=⟨r,v,selfS p r v,x⟩
abbrev prog0 :Cog:=Mold.woven r v (selfS p r v)
def cosmos(x:Word)(i:ℕ):ℕ:=
     enc (Foil.kit 17 (r.w.top (r.B x),0) (bitV (prizep (r.B x) (r.B x))) i)
abbrev request (x:Word)(i t:ℕ):ℕ:=post (cosmos r x i) 1 0 t
abbrev U (x:Word):ℕ:= Night.fRock r v x+ (2:ℕ)^charge v.slope (planets r x) (Moon.T r v x)
abbrev shield(x:Word):ℕ:= Dome.glove Dome.clearG (r.camp x)
def study(t:ℕ)(x:Word)(i:ℕ) : Grid.Job:=((U r v x,request r x i t),(0,shield r x))
def chop0(f:PT Grid.Job Site)(x:Word)(i t:ℕ):ℤ:=dec (f x (study r v t x i)).1
def dustF(f:PT Grid.Job Site)(j:ℕ)(x:Word)(i:ℕ):ℤ :=
   ∑ t∈range j,(chop0 r v f x i t)*(2:ℤ)^(6-t)
abbrev solve(f:PT Grid.Job Site)(x:Word)(i:ℕ):ℕ:= (dustF r v f 7 x i).toNat

structure Sane (r:Rock q w h)(p:MintV)(v:Tags)(k:ℕ) : Prop where
    funds:Codex.Fortune r p v k
    stake:6 ≤ v.extra
    proofM :∀ x, (Dscope p r v x).Chart

abbrev Page(p:MintV)(r:Rock q w h)(v:Tags)(x:Word)(s:Pool (r.n x)):OrbitV (Dscope p r v x):=
   ⟨r.w.top (r.B x),prizep (r.B x) (r.B x),s⟩
namespace Sane
variable {r:Rock q w h} {p:MintV}{v:Tags}{k:ℕ} (he:Sane r p v k)
include he
abbrev stalkC (r:Rock q w h)(x:Word)(s:Pool (r.n x)):ℕ:= cosmos r x (r.printid x s)

def Agent(f:PT Grid.Job Site)(r:Rock q w h)(p:MintV)(v:Tags):Prop:=
   ∀ {x U F q a b}, let c:=prog0 p r v;
                    (2:ℕ)^(Fare.meter F q)  ≤  U → Fare.limit F ≤ U → Boots x F c q c a b →
                                                    f x ((U,q),a)=b
end Sane

end Scope
end
end ExactDerandomization.Umbra

end

end OAI
end


