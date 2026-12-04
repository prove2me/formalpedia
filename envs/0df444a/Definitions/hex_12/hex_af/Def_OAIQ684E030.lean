-- Prove2me | Definitions.hex_12.hex_af.Def_OAIQ684E030
-- name    : OAIQ684E030
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:23:38.626595+00:00
-- url     : https://prove2.me/theorems/12af30c7-edc0-5b50-9cf0-8ef16112d50f
-- title:
--   Definitions bundle OAIQ684E030 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 197 declarations of OpenAI's Lean: 65 definitions, 3 inductive types or structures and 129 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor.physicalInput`, `OAI.Computability.MultitapeWeakETH.CallProgram.Model`, `OAI.Computability.MultitapeWeakETH.CallProgram.Stores`, `OAI.Computability.MultitapeWeakETH.CallProgram.advance`, `OAI.Computability.MultitapeWeakETH.CallProgram.encode`, `OAI.Computability.MultitapeWeakETH.CallProgram.enter`, `OAI.Computability.MultitapeWeakETH.CallProgram.feed`, `OAI.Computability.MultitapeWeakETH.CallProgram.feedBytes`, `OAI.Computability.MultitapeWeakETH.CallProgram.load`, `OAI.Computability.MultitapeWeakETH.CallProgram.modelStep`, `OAI.Computability.MultitapeWeakETH.CallProgram.pass`, `OAI.Computability.MultitapeWeakETH.CallProgram.phaseStep`, `OAI.Computability.MultitapeWeakETH.CallProgram.publicZero`, `OAI.Computability.MultitapeWeakETH.CallProgram.result`, `OAI.Computability.MultitapeWeakETH.CallProgram.storeEvents`, `OAI.Computability.MultitapeWeakETH.CallProgram.tick`, `OAI.Computability.MultitapeWeakETH.MotifFields.Port`, `OAI.Computability.MultitapeWeakETH.MotifFields.anchorPort`, `OAI.Computability.MultitapeWeakETH.MotifFields.bufferInput`, `OAI.Computability.MultitapeWeakETH.MotifFields.columnTags`, `OAI.Computability.MultitapeWeakETH.MotifFields.edge`, `OAI.Computability.MultitapeWeakETH.MotifFields.emit`, `OAI.Computability.MultitapeWeakETH.MotifFields.endpoint`, `OAI.Computability.MultitapeWeakETH.MotifFields.entry`, `OAI.Computability.MultitapeWeakETH.MotifFields.fixedInput`, `OAI.Computability.MultitapeWeakETH.MotifFields.full`, `OAI.Computability.MultitapeWeakETH.MotifFields.labels`, `OAI.Computability.MultitapeWeakETH.MotifFields.mapInput`, `OAI.Computability.MultitapeWeakETH.MotifFields.name`, `OAI.Computability.MultitapeWeakETH.MotifFields.selectedName`, `OAI.Computability.MultitapeWeakETH.MotifFields.selectors`, `OAI.Computability.MultitapeWeakETH.MotifFields.supply`, `OAI.Computability.MultitapeWeakETH.MotifFields.supplyBank`, `OAI.Computability.MultitapeWeakETH.MotifFields.supplyInput`, `OAI.Computability.MultitapeWeakETH.MotifFields.synchronized`, `OAI.Computability.MultitapeWeakETH.NamedPackets.placedBank`, `OAI.Computability.MultitapeWeakETH.NativeGrid.entryMemory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.memory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.schedulerMemory`, `OAI.Computability.MultitapeWeakETH.NativeGrid.writes` and 28 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_CallCapacity`, `MultitapeWeakETH_CallExecution`, `MultitapeWeakETH_CallProgram`, `MultitapeWeakETH_ChainExecution`, `MultitapeWeakETH_ExternalMemoryProgram`, `MultitapeWeakETH_HiddenLookup`, `MultitapeWeakETH_InitialBoundary`, `MultitapeWeakETH_MotifArguments`, `MultitapeWeakETH_MotifBuffers`, `MultitapeWeakETH_MotifFixed`, `MultitapeWeakETH_MotifGrid`, `MultitapeWeakETH_MotifPorts`, `MultitapeWeakETH_MotifProgram`, `MultitapeWeakETH_MotifSupply`, `MultitapeWeakETH_NamedPackets`, `MultitapeWeakETH_PlacedMemory`, `MultitapeWeakETH_SwitchColumn`, `MultitapeWeakETH_SwitchFactor`, `MultitapeWeakETH_WordExpression`, `VPVNP_CompressorBlockInitialPackets`, `VPVNP_CompressorBranchSegments`, `VPVNP_CompressorDefaultSelection`, `VPVNP_CompressorDemandFootprint`, `VPVNP_CompressorExecutionTrace`, `VPVNP_CompressorFlowFootprint`, `VPVNP_CompressorInitialScriptPackets`, `VPVNP_CompressorOnlineBranchCut`, `VPVNP_CompressorOnlineFootprint`, `VPVNP_CompressorOnlineOrdinalForward`, `VPVNP_CompressorOnlineOrdinalInversion`, `VPVNP_CompressorOnlinePeel`, `VPVNP_CompressorOnlineRowInverse`, `VPVNP_CompressorOnlineWorkerSegment`, `VPVNP_CompressorPayloadFootprint`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordsController`, `VPVNP_CompressorRecordsDirectory`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsOrdinalFootprint`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsWorkspace`, `VPVNP_CompressorScriptSnapshot`, `VPVNP_CompressorSourceBankFrame`, `VPVNP_CompressorSourceTransport`, `VPVNP_CompressorTermWorkerFootprint`, `VPVNP_CompressorWorkspaceBranchCut`, `VPVNP_CompressorWorkspaceCore`, `VPVNP_LiveDeterministicPaths`, `VPVNP_LiveOneShot`, `VPVNP_PairSimulationSelectorRow`, `VPVNP_PairSimulationTerminalLink`, `VPVNP_PairSimulationWorkerCut`, `VPVNP_PairSimulationWorkspaceWorkerCut`, `VPVNP_PairTerminalPrefixWorker`, `VPVNP_PrimedCounterRenameRun`, `VPVNP_PrimedInputRAMExecution`, `VPVNP_PrimedInputRAMOpcodePaths`.
--
--   **Imports.** It imports the published bundle `Def_SubexponentialSAT`; the bundles `OAIQ684E005` and `OAIQ684E006` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E031`; the proofs of `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.capacity_eq` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_ec.hex_0f.Def_OAIQ684E005
import Definitions.hex_4d.hex_a3.Def_OAIQ684E006

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word code for the greedy descriptor choices

A vertex's record contains a fixed number of forbidden expressions. Each
expression is the xor of the words named by its row of pointers. A color
test uses one pointer to the neighbor's current assignment. The tag tests
in Appendix C use the arc displacement, up to two increments, and the
neighbor's current offset. Zero terms can be supplied by a shared zero cell.
The instruction table is fixed once the degree and row arity are fixed.

Starting from candidate zero, each pass increments the candidate exactly
when it occurs among the forbidden expressions. The length of that list
bounds the number of passes needed, including when entries are repeated.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem trace_after {k r : ℕ} {pub : Fin k → Word w} {s : Word w}
    {ops : List (Op r k)} {rs out : Regs w r} {m final : Memory w} {es : List (Event w)}
    (h : trace pub s ops rs m = some (es, out, final)) : after m es = final := by
  induction ops generalizing rs m es with
  | nil => simp [trace] at h; rw [h.1, h.2.2]; rfl
  | cons op ops ih =>
    cases he : op.effect pub s rs m with
    | none => simp [trace, he] at h
    | some t =>
      obtain ⟨e, rs', m'⟩ := t
      cases ht : trace pub s ops rs' m' with
      | none => simp [trace, he, ht] at h
      | some u =>
        obtain ⟨fs, rs'', m''⟩ := u
        simp [trace, he, ht] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        change after (update m e) fs = m''
        rw [effect_memory he]
        exact ih ht

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Emitting greedy operand rows from the level's slot tables

Outgoing and incoming mate arrays are indexed by `vertex * degree + port`.
Each cell contains the packed vertex and port at the opposite incidence.
Displacements use the outgoing slot index. Labels use the vertex index.
The row initializer reads exactly one mate, obtains the neighbor by division,
and writes the one or four operand addresses used by the greedy visitor.

Registers 0–7 carry the vertex index, destination cursor, degree, outgoing
and incoming table bases, displacement base, assignment base and zero cell.
The finite public table holds the local slot numbers and is common to all
vertices and all compression levels of the same degree.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Greedy

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.SlotGraph

variable {V : Type*} {N w d : ℕ}

/-- Sequential writes preserve the complete external memory outside the row. -/
theorem writeRow_outside (m : Memory w) (dest : Word w) (xs : List (Word w)) (addr : ℕ)
    (fit : dest.val + xs.length ≤ 2 ^ w)
    (outside : addr < dest.val ∨ dest.val + xs.length ≤ addr) :
    writeRow m dest xs addr = m addr := by
  induction xs generalizing m dest with
  | nil => rfl
  | cons v vs ih =>
    have hn : addr ≠ dest.val := by simp only [List.length_cons] at outside; omega
    cases vs with
    | nil => simp [writeRow, writeMemory, hn]
    | cons u us =>
      have hd : (dest + 1).val = dest.val + 1 :=
        next_val dest (by simp only [List.length_cons] at fit; omega)
      rw [writeRow, ih _ (dest + 1) (by simp only [hd, List.length_cons] at *; omega)
        (by simp only [hd, List.length_cons] at *; omega)]
      simp [writeMemory, hn]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsController
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native controller for the compressor's directory of stages

Each directory row contains a worker tag, initial and exclusive final cursors,
and a padded bank of public operands. The controller snapshots the row before
writing the active frame. Its five public words are the frame base, directory
base, ordinal cell, row-count cell, and dispatch-tag cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Controller

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem read_after (src : Word w) (m m' : Memory w) (i n : ℕ) :
    after m' (readEvents src m i n) = m' := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih (i+1)

/-- The memory after copying the selected row's exclusive stop and padded operands into the
active worker frame. -/
def frameMemory (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) : Memory w :=
  after m (writeEvents (pub 0) (field (rowBase g pub m + 2) m) 0 (g+1))

theorem after_row (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) :
    after m (rowReport g pub m).events =
      writeMemory (writeMemory (frameMemory g pub m) (pub 2) (m (pub 2).val+1))
        (pub 4) (m (rowBase g pub m).val) := by
  simp only [rowReport, after_append, read_after]
  rfl

theorem writes_outside (dst : Word w) (v : ℕ → Word w) (m : Memory w) (a i n : ℕ)
    (h : ∀ t, i ≤ t → t < i+n → a ≠ (dst+(t : Word w)).val) :
    after m (writeEvents dst v i n) a = m a := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    change after (writeMemory m (dst+(i : Word w)) (v i)) (writeEvents dst v (i+1) n) a = m a
    rw [ih _ (i+1) (fun t h₁ h₂ ↦ h t (by omega) (by omega))]
    simp [writeMemory, h i le_rfl (by omega)]

/-- A worker-data word, a future directory word, or the row count is preserved when
it lies outside the frame and the two mutable control cells. -/
theorem after_row_outside (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) (a : ℕ)
    (ho : a ≠ (pub 2).val) (ht : a ≠ (pub 4).val)
    (hf : ∀ i : Fin (g+1), a ≠ (pub 0 + (i.val : Word w)).val) :
    after m (rowReport g pub m).events a = m a := by
  rw [after_row]
  simp only [writeMemory, ht, ho, ↓reduceIte, frameMemory]
  exact writes_outside _ _ _ _ _ _ fun t _ h ↦ hf ⟨t, by omega⟩

/-- A directory fitting in the physical address space uses the ordinary row-major index. -/
theorem rowBase_val (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w)
    (fit : (pub 1).val + (m (pub 2).val).val * (g+3) < 2^w) :
    (rowBase g pub m).val = (pub 1).val + (m (pub 2).val).val * (g+3) := by
  simp only [rowBase, Fin.val_add, Fin.val_mul, Fin.val_natCast, Nat.mul_mod_mod,
    Nat.add_mod_mod, Nat.mod_eq_of_lt fit]

end CompressorRecords.Controller

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of a level-major descriptor directory

Every row supplies a worker tag, a starting cursor, an exclusive stop, and
a fixed-pitch parameter bank. The dispatcher executes the controller, then
the chosen worker for all its data calls, and then returns to the controller.
The row theorem composes an actual verified source run with any remaining
directory. Its cost is linear in the source calls plus probes and the row
count, with constants fixed by the catalog.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Directory

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d w : ℕ} (C : Catalog d) (ports : Ports w)

theorem rowBase_val (m : Memory w)
    (fit : ports.directory.val + (m ports.ordinal.val).val * (arity C + 3) < 2 ^ w) :
    (rowBase C ports m).val = ports.directory.val + (m ports.ordinal.val).val*(arity C+3) := by
  exact Controller.rowBase_val (arity C) ports.data m fit

end CompressorRecords.Schedule.Directory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsWorkspace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The pair workspace as the compressor scheduler's native parameter bank

Public word two of the eleven-word pair ABI points to the workspace.
Its first six words supply the scheduler's parameters. The following three
words hold its tag, ordinal and row count. The active frame occupies the
next maximum-arity-plus-one words. One reserved word separates the frame
from the directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Workspace

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

variable (C : Schedule.Catalog d)

/-- Reuse of the header on later calls only requires that the six pointer cells
retain their values. The internal tag and ordinal may change on every row. -/
theorem Installed.preserve {g : ℕ} {base : Word w} {m m' : Memory w} (h : Installed g base m)
    (keep : ∀ i : Fin 6, m' (base+(i.val : Word w)).val = m (base+(i.val : Word w)).val) :
    Installed g base m' := (funext keep : (Frame.data base m' : Fin 6 → Word w) = Frame.data base m).trans h

end CompressorRecords.Workspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveOneShot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closing a single-call stage of the live program

The descriptor initializer ends by returning a word. At its stage boundary
this is a normal accepting exit that lets the linker select the next stage.
The instruction trace, bit consumption, memory probes, and required fuel
agree with the original call.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveOneShot

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

theorem step_eq (T : Template p r k) (pub : Fin k → Word w) (c : Config w p r) :
    ((oneShot T).instantiate w pub).program.step c =
      closeAction ((T.instantiate w pub).program.step c) := by
  simp only [oneShot, Template.instantiate, Machine.program]
  cases T.code c.pc <;> rfl

/-- Executing the closed table changes every successful return to acceptance. -/
theorem execute_oneShot (T : Template p r k) (pub : Fin k → Word w) (fuel : ℕ)
    (c : Config w p r) (m : Memory w) (bs : List Bool) :
    execute ((oneShot T).instantiate w pub).program fuel c m bs =
      (execute (T.instantiate w pub).program fuel c m bs).map (fun t => ⟨t.events, none⟩) := by
  induction fuel generalizing c m bs with
  | zero => rfl
  | succ fuel ih =>
    simp only [execute, step_eq]
    cases (T.instantiate w pub).program.step c with
    | finish v => cases bs <;> rfl
    | reject => rfl
    | branch f => cases bs <;> simp [closeAction, ih, Option.map_map, Function.comp_def, Report.prepend]
    | localStep next | read a next | write a v next =>
      simp [closeAction, ih, Option.map_map, Function.comp_def, Report.prepend]

end LiveOneShot

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a compressor worker row from a live level header

A recipe is a finite straight-line word program. It may read a public word,
the current level pointer carried in persistent state, or external memory
through any computed address. Its assignments finish before it writes the
destination row, so its values describe the input memory even when a row
overlaps cells used to compute it. Two additional registers hold the output
cursor and the constant one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RowRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

theorem lines_trace (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (ls : List (Assign r k)) (rs : Regs w r) (aux : Fin 2 → Word w) :
    let out := evaluate pub s m ls rs
    trace pub s (ls.map Assign.code) (Fin.append rs aux) m = some (out.1,Fin.append out.2 aux,m) := by
  induction ls generalizing rs with
  | nil => rfl
  | cons a ls ih => simp [trace, assign_effect, ih, evaluate]

theorem store_trace (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (rs : Regs w r) (aux : Fin 2 → Word w) (h : aux 1 = 1) (fields : List (Fin r)) :
    let words := fields.map rs
    ∃ last : Fin 2 → Word w, last 1 = 1 ∧
      trace pub s (fields.flatMap storeCode) (Fin.append rs aux) m =
        some (storeLog (aux 0) words,Fin.append rs last,Greedy.writeRow m (aux 0) words) := by
  induction fields generalizing m aux with
  | nil => exact ⟨aux,h,rfl⟩
  | cons i rest ih =>
    let aux' := Function.update aux 0 (aux 0+1)
    have h' : aux' 1 = 1 := by simpa (config := {decide := true}) [aux']
    obtain ⟨last,hl,ht⟩ := ih (writeMemory m (aux 0) (rs i)) aux' h'
    refine ⟨last,hl,?_⟩
    simp [storeCode, trace, Op.effect, ptr, low, one, update_right, BinaryOp.eval, h, ← show
      Function.update aux 0 (aux 0+1) = aux' by rfl, ht, storeLog, Greedy.writeRow, aux']

theorem row_trace (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :
    ∃ out, trace pub s R.code (fun _ ↦ 0) m = some ((R.report pub s m).events,out,
      Greedy.writeRow m (R.address pub s m) (R.words pub s m)) ∧ out (ptr r) = s+1 := by
  let rs := R.values pub s m
  let aux : Fin 2 → Word w := Function.update (Function.update (fun _ ↦ 0) 0 (rs R.dest)) 1 1
  have h : aux 1 = 1 := by simp [aux]
  obtain ⟨last,hl,ht⟩ := store_trace pub s m rs aux h R.fields
  unfold Recipe.code
  rw [zeros, trace_append, lines_trace]
  dsimp only [Option.bind_some]
  change ∃ _, ((trace pub s _ (Fin.append rs _) m).map _) = _ ∧ _
  simp only [List.cons_append, List.nil_append, trace, Op.effect, ptr, low, one, Fin.append_left,
    update_right, bind, Option.bind_some]
  have lit : Fin.ofNat (2^w) (1 : Word 2).val = (1 : Word w) := by apply Fin.ext; rfl
  rw [lit, trace_append, ht]
  simp [trace, Op.effect, BinaryOp.eval, Fin.append_right, update_right, hl,
    Recipe.report, Recipe.address, Recipe.words, rs, aux, List.append_assoc]

theorem eval_cost (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (ls : List (Assign r k)) (rs : Regs w r) :
    (evaluate pub s m ls rs).1.length = ls.length ∧
      countProbes (evaluate pub s m ls rs).1 = (ls.map fun a ↦ a.rhs.reads).sum := by
  induction ls generalizing rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a ls ih =>
    obtain ⟨hl,hp⟩ := ih (Function.update rs a.dst (a.rhs.value pub s m rs))
    cases a with
    | mk dst rhs =>
      cases rhs <;> simp [evaluate, RHS.event, RHS.reads, hl, hp, countProbes]

/-- Exact native execution, including the rejection of every nonempty branch stream. -/
theorem execute_row (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (bits : List Bool) (cap : ℕ) (budget : R.code.length < cap) :
    let M := R.table.instantiate w pub
    execute M.program cap (M.program.start s) m bits =
      if bits = [] then some (R.report pub s m) else none := by
  obtain ⟨f,rfl⟩ : ∃ f, cap = (f+1) + R.code.length := ⟨cap-(1+R.code.length),by omega⟩
  let M := (template R.code (ptr r)).instantiate w pub
  let bad : Fin (R.code.length+2) := ⟨R.code.length+1,by omega⟩
  let stop : Fin (R.code.length+2) := ⟨R.code.length,by omega⟩
  have hb : M.code bad = .reject := by
    simp [M, bad, template, Template.instantiate, Instr.resize, show ¬R.code.length+1 < R.code.length by omega]
  have hs : M.code stop = .returnState (ptr r) := by simp [M, stop, template, Template.instantiate, Instr.resize]
  have step := (template_contains R.code (ptr r) pub).execute hb s (fun _ ↦ 0) (fun _ ↦ 0) m bits (f+1)
  obtain ⟨out,ht,hv⟩ := row_trace R pub s m
  change execute M.program _ ⟨⟨0,by omega⟩,s,fun _ ↦ 0,fun _ ↦ 0⟩ m bits = _
  rw [step, run_eq_trace]
  change (trace pub s R.code (fun _ ↦ 0) m).bind _ = _
  rw [ht]
  change (execute M.program (f+1) ⟨stop,s,out,fun _ ↦ 0⟩ _ bits).map _ = _
  by_cases h : bits = [] <;> simp [execute, Machine.program, hs, Instr.run, h, hv, Recipe.report]

/-- Single-row planners transfer to a statically linked launch stage on acceptance. -/
theorem execute_accept (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (bits : List Bool) (cap : ℕ) (budget : R.code.length < cap) :
    let M := R.acceptTable.instantiate w pub
    execute M.program cap (M.program.start s) m bits =
      if bits = [] then some ⟨(R.report pub s m).events,none⟩ else none := by
  dsimp only [Recipe.acceptTable]
  rw [LiveOneShot.execute_oneShot]
  change (execute (R.table.instantiate w pub).program cap ((R.table.instantiate w pub).program.start s)
    m bits).map _ = _
  rw [execute_row R pub s m bits cap budget]
  split <;> rfl

theorem report_cost (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :
    (R.report pub s m).events.length = R.lines.length + 2*(g+3)+4 ∧
      (R.report pub s m).probes = R.reads+(g+3) ∧ choiceBits (R.report pub s m).events = [] := by
  have he := execute_row R pub s m [] (R.code.length+1) (by omega)
  have hchoice := (execute_spec (show execute _ _ _ _ [] = some (R.report pub s m) from he)).2.2
  obtain ⟨hl,hp⟩ := eval_cost pub s m R.lines (fun _ ↦ 0)
  obtain ⟨wl,wp⟩ := store_cost (R.address pub s m) (R.words pub s m)
  have wh : (R.words pub s m).length = g+3 := by simp [Recipe.words, fields_length]
  refine ⟨?_,?_,hchoice⟩
  · simp only [Recipe.report, List.length_append, wl, wh, hl, List.length_cons, List.length_nil]
    omega
  · simp [Recipe.report, Report.probes, Greedy.probes_append, countProbes, wp, wh, hp, Recipe.reads]

theorem after_row (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w) :
    after m (R.report pub s m).events = Greedy.writeRow m (R.address pub s m) (R.words pub s m) := by
  obtain ⟨out,ht,_⟩ := row_trace R pub s m
  exact Greedy.trace_after ht

theorem row_outside (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (fit : (R.address pub s m).val + (g+3) ≤ 2^w) (a : ℕ)
    (free : a < (R.address pub s m).val ∨ (R.address pub s m).val + (g+3) ≤ a) :
    after m (R.report pub s m).events a = m a := by
  rw [after_row]
  exact Greedy.writeRow_outside _ _ _ _
    (by simpa [Recipe.words, fields_length] using fit) (by simpa [Recipe.words, fields_length] using free)

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

theorem eval_rowBase (g : ℕ) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    (Expr.rowBase g).eval pub s m = Controller.rowBase g pub m := rfl

theorem eval_out (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) (i : Fin (g+4)) :
    P.recipe.values pub s m (P.out i) = (P.formulas i).eval pub s m := by
  change run pub s m ((List.finRange _).flatMap P.emit) _ _ = _
  rw [emit_list]
  simp

theorem recipe_address (P : Phase g) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    P.recipe.address pub s m = Controller.rowBase g pub m := by
  change P.recipe.values pub s m (P.out 0) = _
  rw [eval_out]
  simp [Phase.formulas, eval_rowBase]

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- A fixed recipe runs on the returned header pointer and transfers to the
row launcher. -/
theorem recipe_call (ports : Ports w) (j : Fin q₀) (state : Word w) (m : Memory w)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (recipeIndex d j)) (fits : D₀ ≤ 2^w)
    {cap : ℕ} (hcap : (plan.recipes j).2.code.length+1+2*D₀+5 ≤ cap) :
    execute (program plan ports) cap ((program plan ports).start state) m [] =
      some (linked ports (recipeIndex d j) (recipeSource plan ports j state m)) := by
  apply call plan ports _ state m [] htag fits hcap
  simp only [slots,recipeIndex,Fin.addCases_right,Fin.cons_succ]
  exact RowRecipe.execute_accept (plan.recipes j).2 ports.data state m [] _ (Nat.lt_succ_self _)

theorem transferred (ports : Ports w) (index dest : Fin D₀) (m : Memory w) (rep : Report w)
    (hs : rep.result = none) (hd : handoff d q₀ index = some dest) :
    let out := linked ports index rep
    out.result = some 0 ∧ after m out.events = writeMemory (after m rep.events) ports.tag
      (LiveStageLink.tagWord w dest) ∧ out.probes = rep.probes+2 ∧ choiceBits out.events = choiceBits rep.events := by
  refine ⟨?_,?_,?_,LiveStageLink.linkedReport_choiceBits ..⟩
  · simp [linked, LiveStageLink.linkedReport, LiveStageLink.prependLog, LiveStageLink.exitReport, hs, hd]
  · rw [linked, LiveStageLink.linkedReport_after,hs,hd]
  · rw [linked, LiveStageLink.linkedReport_probes,hs,hd]; simp

theorem recipe_effect (ports : Ports w) (j : Fin q₀) (s : Word w) (m : Memory w) :
    let R := (plan.recipes j).2
    let out := recipeReport plan ports j s m
    out.result = some 0 ∧ after m out.events =
      writeMemory (Greedy.writeRow m (R.address ports.data s m) (R.words ports.data s m)) ports.tag 0 ∧
      out.probes = R.reads+(arity C+3)+2 ∧ choiceBits out.events = [] := by
  obtain ⟨hs,he,hp,hb⟩ := transferred ports (recipeIndex d j) (launchIndex d q₀) m
    (recipeSource plan ports j s m) rfl (by simp [handoff,recipeIndex])
  obtain ⟨_,hc,hk⟩ := RowRecipe.report_cost (plan.recipes j).2 ports.data s m
  exact ⟨hs, he.trans (congrArg (fun mem ↦ writeMemory mem ports.tag 0) (RowRecipe.after_row ..)),
    hp.trans (congrArg (·+2) hc), hb.trans hk⟩

theorem stop_effect (ports : Ports w) (i : Fin d) (m : Memory w) :
    let out := stopReport C q₀ ports i m
    out.result = some 0 ∧ after m out.events = writeMemory m ports.tag (LiveStageLink.tagWord w (calendarIndex d q₀)) ∧
      out.probes = (C i).params+3 ∧ choiceBits out.events = [] := by
  have cost := Frame.frame_cost ports.activeFrame m 0 ((C i).params+1) (LiveHeaderBounded.closedReport w)
  obtain ⟨hr,hm,hp,hb⟩ := transferred ports (workerIndex q₀ i) (calendarIndex d q₀) m
    (closedSource (C i) ports m) rfl (by simp [workerIndex,handoff])
  exact ⟨hr,hm.trans (congrArg (fun mem ↦ writeMemory mem ports.tag _) cost.2.2.2.1),
    hp.trans (by rw [closedSource,cost.2.1]; rfl), hb.trans cost.2.2.1⟩

/-- Run all the source calls of a data worker, acknowledge its stop, and
continue at the calendar tag. Each read of the bounded frame uses the
memory left by the preceding source call. -/
theorem worker_segment (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w)
    (bound st : Word w) (m : Memory w) (bits : List (List Bool)) (rs : List (Report w))
    (f cap : ℕ) (hf : 0 < f) (fits : D₀ ≤ 2^w)
    (hcap : f+3+4*((C i).params+1)+2*D₀+5 ≤ cap)
    (hr : runSegment ((C i).table.instantiate w pub).program f (some st) m bits = some rs)
    (hv : ValidTrace C i ports pub bound st m rs) (tail : List (List Bool)) :
    let D := program plan ports
    let finalMem := after m (eventLog rs)
    runSegment D cap (some st) m (bits ++ [] :: tail) =
      (runSegment D cap (some 0) (writeMemory finalMem ports.tag (LiveStageLink.tagWord w (calendarIndex d q₀))) tail).map
        (fun more ↦ workerRows C q₀ ports i m rs ++ stopReport C q₀ ports i finalMem :: more) := by
  dsimp only
  induction bits generalizing st m rs with
  | nil =>
    obtain rfl : rs = [] := (Option.some.inj hr).symm
    obtain ⟨⟨htag,hbound,_⟩,hle⟩ := hv
    have hc := worker_stop plan ports i st m htag fits (hbound ▸ hle) (cap := cap) (by omega)
    have he := stop_effect (C := C) (initial := initial) (phases := phases) ports i m
    change runSegment _ _ _ _ ([] :: tail) = _
    rw [runSegment,hc]
    change (runSegment _ _ (stopReport C q₀ ports i m).result (after m (stopReport C q₀ ports i m).events) tail).map _ = _
    rw [he.1,he.2.1]; rfl
  | cons bs rest ih =>
    rw [runSegment] at hr
    let S := ((C i).table.instantiate w pub).program
    cases hs : execute S f (S.start st) m bs with
    | none => rw [hs] at hr; contradiction
    | some rep =>
      rw [hs] at hr
      obtain ⟨reps,hr',rfl⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨⟨htag,hbound,hpub⟩,hlt,next,hn,hv'⟩ := hv
      have hsource : let P := ((C i).table.instantiate w (parameters ports.activeFrame m)).program
          execute P f (P.start st) m bs = some rep := by rw [hpub]; exact hs
      have hc := worker_active plan ports i st m bs htag fits (hbound ▸ hlt) hcap rep hsource
      have he := active_effect (initial := initial) (phases := phases) ports i m rep hn (C := C)
      rw [List.cons_append,runSegment,hc]
      change (runSegment _ _ (activeReport C q₀ ports i m rep).result
        (after m (activeReport C q₀ ports i m rep).events) _).map _ = _
      rw [he.1,he.2.1,ih next (after m rep.events) reps (hn ▸ hr') hv']
      simp only [workerRows, List.cons_append, Option.map_map, Function.comp_def, eventLog,
        List.flatMap_cons, after, List.foldl_append]
      rfl

/-- Execute the calendar, its selected recipe, and the launcher, then enter
the data worker selected by the computed row. The launcher reads the
actual output memory of the selected recipe. -/
theorem prepare_segment (ports : Ports w) (state : Word w) (m : Memory w) (j : Fin q₀)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val)
    (hj : (calendar plan).phase (m ports.ordinal.val).val = j.val)
    (activeRow : rowInput plan ports m j ports.ordinal.val < rowInput plan ports m j ports.rows.val)
    {cap : ℕ} (calCap : 30+2*q₀+2*D₀+5 ≤ cap)
    (recipeCap : (plan.recipes j).2.code.length+1+2*D₀+5 ≤ cap)
    (launchCap : 20+6*(arity C+1)+2*D₀+5 ≤ cap) (tail : List (List Bool)) :
    let input := rowInput plan ports m j
    let D := program plan ports
    runSegment D cap (some state) m ([] :: [] :: [] :: tail) =
      (runSegment D cap (some (Directory.start C ports input)) (Directory.prepared C ports input) tail).map
        (preparation plan ports m j ++ ·) := by
  let pre := calendarMemory (d := d) ports m j
  let s := LevelCalendar.header (calendar plan) ports.data m
  let input := rowInput plan ports m j
  have cal := calendar_call plan ports state m j htag fits active hj calCap
  have recp := recipe_call plan ports j s pre (by simp [pre,calendarMemory,writeMemory]) fits recipeCap
  have launch := launch_call plan ports 0 input (by simp [input,rowInput,writeMemory]) fits activeRow launchCap
  have hc := calendar_effect plan ports m j
  have hr := recipe_effect plan ports j s pre
  have hl := launch_effect (C := C) (initial := initial) (phases := phases) ports input
  change runSegment _ _ _ _ (_ :: _ :: _ :: tail) = _
  rw [runSegment,cal]
  change (runSegment _ _ (calendarReport plan ports m j).result (after m (calendarReport plan ports m j).events) _).map _ = _
  rw [hc.1,hc.2.1]
  change (runSegment _ _ (some s) pre ([] :: [] :: tail)).map _ = _
  rw [runSegment,recp]
  change ((runSegment _ _ (recipeReport plan ports j s pre).result (after pre (recipeReport plan ports j s pre).events) _).map _).map _ = _
  rw [hr.1,hr.2.1]
  change ((runSegment _ _ (some 0) input ([] :: tail)).map _).map _ = _
  rw [runSegment,launch]
  change (((runSegment _ _ (launchReport C q₀ ports input).result (after input (launchReport C q₀ ports input).events) tail).map _).map _).map _ = _
  rw [hl.1,hl.2.1]
  simp only [Option.map_map,preparation,List.cons_append,List.nil_append,Function.comp_def]
  rfl

/-- A complete phase begins and ends at the calendar. The original source
call sequence consumes exactly its own branch choices. The recipe and row
launcher operate on the memory computed by the preceding phase. -/
theorem row_segment (ports : Ports w) (state : Word w) (m : Memory w) (j : Fin q₀)
    (row : Directory.Row d w) (input : row.input = rowInput plan ports m j)
    (v : row.Valid C ports)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val) (hj : (calendar plan).phase (m ports.ordinal.val).val = j.val)
    {cap : ℕ} (calCap : 30+2*q₀+2*D₀+5 ≤ cap)
    (recipeCap : (plan.recipes j).2.code.length+1+2*D₀+5 ≤ cap)
    (launchCap : 20+6*(arity C+1)+2*D₀+5 ≤ cap)
    (dataCap : row.fuel+3+4*((C row.worker).params+1)+2*D₀+5 ≤ cap)
    (tail : List (List Bool)) :
    let D := program plan ports
    runSegment D cap (some state) m (rowChoices row ++ tail) =
      (runSegment D cap (some 0) (post C q₀ ports row) tail).map (rowLog plan ports m j row ++ ·) := by
  have prep := prepare_segment plan ports state m j htag fits active hj (input ▸ v.active) calCap recipeCap launchCap
    (row.choices ++ [] :: tail)
  rw [← input] at prep
  have hw := worker_segment plan ports row.worker (Directory.words C ports row.worker row.input)
    (Directory.bound C ports row.input) (Directory.start C ports row.input) (row.dataMemory C ports)
    row.choices row.reports row.fuel cap v.positiveFuel fits dataCap v.sourceRun v.frame tail
  change runSegment _ _ _ _ (rowChoices row ++ tail) = _
  simp only [rowChoices, List.cons_append, List.nil_append, List.append_assoc]
  rw [prep]
  change (runSegment _ _ _ (row.dataMemory C ports) _).map _ = _
  rw [hw]
  simp only [rowLog,post,Directory.Row.endMemory,Option.map_map,Function.comp_def,List.append_assoc,
    List.cons_append,List.nil_append]

theorem workerRows_after (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w)
    (bound st : Word w) (m : Memory w) (rs : List (Report w))
    (h : ValidTrace C i ports pub bound st m rs) :
    after m (eventLog (workerRows C q₀ ports i m rs)) = after m (eventLog rs) := by
  induction rs generalizing m st with
  | nil => rfl
  | cons rep rs ih =>
    obtain ⟨_,_,s,hn,hv⟩ := h
    have he := (active_effect (initial := initial) (phases := phases) ports i m rep hn (C := C)).2.1
    simp only [workerRows,eventLog,List.flatMap_cons,after,List.foldl_append]
    change after (after m (activeReport C q₀ ports i m rep).events) _ = after (after m rep.events) _
    rw [he]
    exact ih s _ hv

/-- Actual linked reports have the same memory and next state as the
continuation supplied to the phase composition theorem. -/
theorem row_effect (ports : Ports w) (m : Memory w) (j : Fin q₀) (row : Directory.Row d w)
    (input : row.input = rowInput plan ports m j) (v : row.Valid C ports) (state : Word w) :
    after m (eventLog (rowLog plan ports m j row)) = post C q₀ ports row ∧
    endState (some state) (rowLog plan ports m j row) = some 0 := by
  let pre := calendarMemory (d := d) ports m j
  let s := LevelCalendar.header (calendar plan) ports.data m
  have hc : after m (calendarReport plan ports m j).events = pre := (calendar_effect plan ports m j).2.1
  have hr : after pre (recipeReport plan ports j s pre).events = row.input :=
    (recipe_effect plan ports j s pre).2.1.trans input.symm
  have hl := (launch_effect (C := C) (initial := initial) (phases := phases) ports row.input).2.1
  have hw := workerRows_after (initial := initial) (phases := phases) ports row.worker _ _ _ _ _ v.frame
  have hs := stop_effect (C := C) (initial := initial) (phases := phases) ports row.worker (row.endMemory C ports)
  constructor
  · simp only [rowLog,preparation,eventLog,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,after,List.foldl_append]
    change after (after (after (after (after m (calendarReport plan ports m j).events)
      (recipeReport plan ports j s pre).events) (launchReport C q₀ ports (rowInput plan ports m j)).events)
      (eventLog (workerRows C q₀ ports row.worker (row.dataMemory C ports) row.reports)))
      (stopReport C q₀ ports row.worker (row.endMemory C ports)).events = _
    rw [hc,hr,← input,hl]
    change after (after (row.dataMemory C ports) (eventLog (workerRows C q₀ ports row.worker _ row.reports))) _ = _
    rw [hw]
    exact hs.2.1
  · rw [rowLog,endState_append]; exact hs.1

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting native source runs across scheduler writes

The online calendar changes its control cells between calls. If the
original reports read only data cells, the same worker produces exactly
the same reports in any memory agreeing on those cells. Every prefix of
the run preserves the data agreement. A separate write condition preserves
the scheduler's control cells throughout the source scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM
variable {w : ℕ}

theorem Writes.tail {data : ℕ → Prop} {e : Event w} {es : List (Event w)} (h : Writes data (e::es)) :
    Writes data es := fun a v hv ↦ h a v (List.mem_cons_of_mem e hv)

/-- No call in the native segment changes a cell outside the permitted writes. -/
theorem after_outside {data : ℕ → Prop} (m : Memory w) {es : List (Event w)}
    (writes : Writes data es) {i : ℕ} (hi : ¬ data i) : after m es i = m i := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih =>
    change after (update m e) es i = m i
    rw [ih _ writes.tail]
    cases e with
    | tick | choice | read => rfl
    | write a v =>
      have hne : i ≠ a.val := fun h ↦ hi (h ▸ writes a v List.mem_cons_self)
      exact ite_eq_right hne

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlowFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Event support of the private compressor computations

An accepting flow with an empty choice tape fixes its entire event list.
A flow containing only register operations and control transfers accesses
no external cells, including when its finite execution takes loop branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlowFootprint

open BurstRAM PrimedInputRAM PrimedStackRAM SourceTransport

variable {w r k : ℕ}

theorem bounds_of_noProbes {es : List (Event w)} (readable writable : ℕ → Prop) (h : countProbes es = 0) :
    Reads readable es ∧ Writes writable es := by
  induction es with
  | nil => exact ⟨fun _ _ hn => (List.not_mem_nil hn).elim,fun _ _ hn => (List.not_mem_nil hn).elim⟩
  | cons e es ih =>
    cases e with
    | read | write => simp [countProbes] at h
    | tick | choice =>
      obtain ⟨rd,wr⟩ := ih h
      exact ⟨fun a v hn => rd a v (List.mem_cons.mp hn |>.resolve_left (by simp)),
        fun a v hn => wr a v (List.mem_cons.mp hn |>.resolve_left (by simp))⟩

end CompressorRecords.FlowFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOrdinalFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of complete ordinal scans

Read and write bounds verified on individual source calls are preserved
when the calls run consecutively. The resulting bounds allow the online
dispatcher to replay a pass after changing its own control words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OrdinalRun

open BurstRAM SourceTransport

variable {w : ℕ} {Q : Type*}

/-- A native scan reads and writes only the union of its rows' data cells. -/
theorem footprint (P : BurstRAM.Program w Q) (fuel : ℕ) (cursor : ℕ → Word w)
    (N : ℕ) (I : ℕ → Memory w → Prop) (readable writable : ℕ → Prop)
    (advance : ∀ j < N, ∀ m, I j m → ∀ bits rep, execute P fuel (P.start (cursor j)) m bits = some rep →
      rep.result = some (cursor (j+1)) ∧ I (j+1) (after m rep.events) ∧
        Reads readable rep.events ∧ Writes writable rep.events)
    (j : ℕ) (bs : List (List Bool)) (m : Memory w) (rs : List (Report w))
    (size : j+bs.length ≤ N) (inv : I j m) (run : runSegment P fuel (some (cursor j)) m bs = some rs) :
    Reads readable (eventLog rs) ∧ Writes writable (eventLog rs) := by
  induction bs generalizing j m rs with
  | nil =>
    change some [] = some rs at run
    cases Option.some.inj run
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ _ h => (List.not_mem_nil h).elim⟩
  | cons b bs ih =>
    cases h : execute P fuel (P.start (cursor j)) m b with
    | none => simp [runSegment,h] at run
    | some rep =>
      have hj : j<N := by rw [List.length_cons] at size; omega
      obtain ⟨inc,next,rd,wr⟩ := advance j hj m inv b rep h
      simp only [runSegment,h,inc,Option.map_eq_some_iff] at run
      obtain ⟨tail,rt,rfl⟩ := run
      obtain ⟨tr,tw⟩ := ih (j+1) _ tail (by rw [List.length_cons] at size; omega) next rt
      refine ⟨fun a v he => ?_,fun a v he => ?_⟩
      · exact (List.mem_append.mp he).elim (rd a v) (tr a v)
      · exact (List.mem_append.mp he).elim (wr a v) (tw a v)

end CompressorRecords.OrdinalRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterRenameRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing embedded parser and assembly programs

Relocating operands preserves the complete event sequence and external memory
of every successful structured execution. This allows the uniform assembly
and traversal codes to share one private register file.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM PrimedStackRAM PrimedInputRAM

variable {w r k R K : ℕ}

/-- Conversely, every successful enclosing execution restricts to a genuine
execution of the original program. Both directions include the exact event log. -/
theorem restrictExec (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (data : Fin K → Word w)
    {state : Word w} (a : Flow r k) {rs m es out m'}
    (he : Flow.Exec data state (renameFlow reg pub a) rs m es out m') :
    Flow.Exec (data ∘ pub) state a (rs ∘ reg) m es (out ∘ reg) m' ∧
      ∀ j, j ∉ Set.range reg → out j = rs j := by
  generalize hcmd : renameFlow reg pub a = cmd at he
  induction he generalizing a with
  | @line op rs m e out m' h =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.line.injEq] at hcmd
    subst op
    constructor
    · apply Flow.Exec.line
      rw [← effect_rename reg pub _ data state rs m, h]
      rfl
    · exact line_outside reg pub _ data state rs m h
  | seq _ _ ih₁ ih₂ =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.seq.injEq] at hcmd
    obtain ⟨ha, hb⟩ := hcmd
    obtain ⟨h₁, o₁⟩ := ih₁ _ ha
    obtain ⟨h₂, o₂⟩ := ih₂ _ hb
    exact ⟨.seq h₁ h₂, fun j hj => (o₂ j hj).trans (o₁ j hj)⟩
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.ifEq.injEq, Flow.ifLt.injEq] at hcmd
    obtain ⟨rfl, rfl, ha, hb⟩ := hcmd
    first
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.ifEqYes ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.ifEqNo ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.ifLtYes ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.ifLtNo ht h, ho⟩
  | branchYes _ ih | branchNo _ ih =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.branch.injEq] at hcmd
    obtain ⟨ha, hb⟩ := hcmd
    first
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.branchYes h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.branchNo h, ho⟩
  | whileDone ht =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.whileLt.injEq] at hcmd
    obtain ⟨rfl, rfl, _⟩ := hcmd
    exact ⟨.whileDone ht, fun _ _ => rfl⟩
  | whileStep ht _ _ ih₁ ih₂ =>
    cases a <;> simp only [renameFlow, reduceCtorEq, Flow.whileLt.injEq] at hcmd
    obtain ⟨rfl, rfl, rfl⟩ := hcmd
    obtain ⟨h₁, o₁⟩ := ih₁ _ rfl
    obtain ⟨h₂, o₂⟩ := ih₂ (.whileLt _ _ _) rfl
    exact ⟨.whileStep ht h₁ h₂, fun j hj => (o₂ j hj).trans (o₁ j hj)⟩

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveDeterministicPaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing a completed deterministic segment from a native group path

A canonical verified run can be a proper initial part of the group, ending
with a returned word. Exact-use choice strings force every accepting group
path to have precisely those initial bursts, including their full reports.
The remainder retains the original cap applied to the concatenated reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveProgram
open BurstRAM

variable {w : ℕ} {C : Type*} {P : BurstRAM.Program w C} {fuel : ℕ}

/-- All accepting paths from a given optional call state. -/
abbrev PathsFrom (P : BurstRAM.Program w C) (fuel : ℕ) (st : Option (Word w)) (m : Memory w)
    (cap : List (Report w) → Prop) :=
  {bs : List (List Bool) // ∃ logs, runSegment P fuel st m bs = some logs ∧
    endState st logs = none ∧ cap logs}

/-- Every native accepting run beginning at the given state contains the
entire verified deterministic prefix in both its choice stream and its log. -/
theorem split_empty_segment {n : ℕ} {st : Option (Word w)} {m : Memory w} {prefixLogs logs : List (Report w)}
    {bs : List (List Bool)} (prefixRun : runSegment P fuel st m (List.replicate n []) = some prefixLogs)
    (run : runSegment P fuel st m bs = some logs) (halt : endState st logs = none) :
    ∃ rest tailLogs, bs = List.replicate n [] ++ rest ∧ logs = prefixLogs ++ tailLogs ∧
      runSegment P fuel (endState st prefixLogs) (after m (eventLog prefixLogs)) rest = some tailLogs := by
  induction n generalizing st m bs prefixLogs logs with
  | zero =>
    simp [runSegment] at prefixRun; subst prefixLogs
    exact ⟨bs,logs,rfl,rfl,run⟩
  | succ n ih =>
    simp only [List.replicate_succ] at prefixRun ⊢
    cases st with
    | none => contradiction
    | some st =>
      cases bs with
      | nil => simp [runSegment] at run; subst logs; contradiction
      | cons b bs =>
        rw [runSegment] at prefixRun run
        cases hp : BurstRAM.execute P fuel (P.start st) m [] with
        | none => simp [hp] at prefixRun
        | some r =>
          cases hb : BurstRAM.execute P fuel (P.start st) m b with
          | none => simp [hb] at run
          | some s =>
            obtain ⟨rfl,rfl⟩ := execute_empty_forces hp hb
            simp only [hp,Option.map_eq_some_iff] at prefixRun run
            obtain ⟨pr,hpr,rfl⟩ := prefixRun
            obtain ⟨rs,hrs,rfl⟩ := run
            obtain ⟨rest,tail,hb',hrs',hr⟩ := ih hpr hrs halt
            refine ⟨rest,tail,by simp [hb'],by simp [hrs'],?_⟩
            simpa only [endState,eventLog,List.flatMap_cons,after,List.foldl_append] using hr

end LiveProgram

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlinePeel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering online calendar boundaries from arbitrary native branch tapes

An accepting run must perform the calendar lookup, the selected row recipe
and the launch before it can execute data calls. At the end of the schedule
there is exactly one empty terminal call. These facts apply to arbitrary
supplied choice streams, including streams with extra or missing bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- The three preparation reports leave the physical memory and persistent
word specified by the dynamically selected directory row. -/
theorem preparation_effect (state : Word w) (m : Memory w) (j : Fin q₀) :
    endState (some state) (preparation plan ports m j) = some (Directory.start C ports (rowInput plan ports m j)) ∧
    after m (eventLog (preparation plan ports m j)) = Directory.prepared C ports (rowInput plan ports m j) := by
  let pre := calendarMemory (d := d) ports m j
  let s := LevelCalendar.header (calendar plan) ports.data m
  have h₁ := (calendar_effect plan ports m j).2.1
  have h₂ := (recipe_effect plan ports j s pre).2.1
  have h₃ := launch_effect (C := C) (initial := initial) (phases := phases) ports (rowInput plan ports m j)
  constructor
  · exact h₃.1
  · simp only [preparation, eventLog, List.flatMap_cons, List.flatMap_nil, List.append_nil, after, List.foldl_append]
    change after (after (after m (calendarReport plan ports m j).events) (recipeReport plan ports j s pre).events)
      (launchReport C q₀ ports (rowInput plan ports m j)).events = _
    rw [show after m (calendarReport plan ports m j).events = pre from h₁,
      show after pre (recipeReport plan ports j s pre).events = rowInput plan ports m j from h₂]
    exact h₃.2.1

/-- The entire deterministic prefix is forced even for a malformed candidate
stream. The suffix starts at the physical worker and is itself accepting. -/
theorem recover_preparation {state : Word w} {m : Memory w} {j : Fin q₀} {cap : ℕ}
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val) (hj : (calendar plan).phase (m ports.ordinal.val).val = j.val)
    (activeRow : rowInput plan ports m j ports.ordinal.val < rowInput plan ports m j ports.rows.val)
    (calCap : 30+2*q₀+2*D₀+5 ≤ cap) (recipeCap : (plan.recipes j).2.code.length+1+2*D₀+5 ≤ cap)
    (launchCap : 20+6*(arity C+1)+2*D₀+5 ≤ cap)
    {bits : List (List Bool)} {logs : List (Report w)}
    (run : runSegment (program plan ports) cap (some state) m bits = some logs) (halt : endState (some state) logs = none) :
    let row := rowInput plan ports m j
    ∃ tail reps, bits = [] :: [] :: [] :: tail ∧ logs = preparation plan ports m j ++ reps ∧
      runSegment (program plan ports) cap (some (Directory.start C ports row)) (Directory.prepared C ports row) tail = some reps ∧
      endState (some (Directory.start C ports row)) reps = none := by
  intro row
  have hp : runSegment (program plan ports) cap (some state) m (List.replicate 3 []) = some (preparation plan ports m j) := by
    change runSegment _ _ _ _ ([] :: [] :: [] :: []) = _
    rw [prepare_segment plan ports state m j htag fits active hj activeRow calCap recipeCap launchCap []]
    simp [runSegment]
  obtain ⟨tail,reps,hbits,rfl,hrest⟩ := LiveProgram.split_empty_segment hp run halt
  obtain ⟨hs,hm⟩ := preparation_effect plan ports state m j
  rw [hs,hm] at hrest
  rw [endState_append,hs] at halt
  exact ⟨tail,reps,hbits,rfl,hrest,halt⟩

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineWorkerSegment
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the source pass from an arbitrary accepting online run

Each active worker call contributes its original choice tape and complete
source report. After its closing guard, the remaining native calls run from
the calendar with precisely the memory produced by the recovered pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases)
local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- Recover one whole pass and the actual suffix, including the empty closing
call. A zero-length pass still consumes exactly that closing call. -/
theorem recover_worker_segment (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w)
    (bound : Word w) (cap f : ℕ) (inv : Word w → Memory w → Prop)
    (step : WorkerStep ports i pub bound cap f inv) (fits : D₀ ≤ 2^w)
    (st : Word w) (m : Memory w) (bits : List (List Bool)) (out : List (Report w))
    (ready : Ready C i ports pub bound m) (hInv : inv st m)
    (run : runSegment (program plan ports) cap (some st) m bits = some out) (halted : endState (some st) out = none) :
    let P := ((C i).table.instantiate w pub).program
    ∃ before tail raw more,
      let finalMem := after m (eventLog raw)
      bits = before ++ []::tail ∧ out = workerRows C q₀ ports i m raw ++ stopReport C q₀ ports i finalMem :: more ∧
        runSegment P f (some st) m before = some raw ∧ ValidTrace C i ports pub bound st m raw ∧
        runSegment (program plan ports) cap (some 0)
          (writeMemory finalMem ports.tag (LiveStageLink.tagWord w (calendarIndex d q₀))) tail = some more ∧
        endState (some 0) more = none := by
  intro P
  induction bits generalizing st m out with
  | nil =>
    change some [] = some out at run
    obtain rfl := Option.some.inj run
    contradiction
  | cons b bs ih =>
    cases first : execute (program plan ports) cap ((program plan ports).start st) m b with
    | none => simp [runSegment,first] at run
    | some actual =>
      simp only [runSegment,first,Option.map_eq_some_iff] at run
      obtain ⟨remaining,suffix,rfl⟩ := run
      change endState actual.result remaining = none at halted
      by_cases active : st < bound
      · have guard : st < stopWord ports.activeFrame m := ready.2.1.symm ▸ active
        obtain ⟨_,rep,source,linkedEq⟩ :=
          (worker_active_iff plan ports i st m b ready.1 fits guard cap actual).mp first
        rw [ready.2.2] at source
        obtain ⟨small,next,returned,valid',inv'⟩ := step st m b rep ready hInv active source
        have source' := execute_at_cap source small
        have eq : actual = activeReport C q₀ ports i m rep := linkedEq
        obtain ⟨res,mem,_⟩ := active_effect (initial := initial) (phases := phases) (C := C) ports i m rep returned
        rw [eq,res,mem] at suffix
        rw [eq,res] at halted
        obtain ⟨before,tail,raw,more,hb,hr,rs,vt,rest,stop⟩ :=
          ih next (after m rep.events) remaining valid' inv' suffix halted
        have finalEq : after m (eventLog (rep::raw)) = after (after m rep.events) (eventLog raw) := by
          simp only [eventLog,List.flatMap_cons,after,List.foldl_append]
        refine ⟨b::before,tail,rep::raw,more,congrArg (List.cons b) hb,?_,?_,?_,?_,stop⟩
        · simp only [workerRows,List.cons_append,finalEq,eq,hr]
        · change execute P f (P.start st) m b = some rep at source'
          simp only [runSegment,source',returned,rs,Option.map_some]
        · exact ⟨ready,active,next,returned,vt⟩
        · exact finalEq.symm ▸ rest
      · have closed : stopWord ports.activeFrame m ≤ st := ready.2.1.symm ▸ Nat.le_of_not_gt active
        obtain ⟨_,rfl,eq⟩ := (worker_stop_iff plan ports i st m b ready.1 fits closed cap actual).mp first
        obtain ⟨res,mem,_⟩ := stop_effect (initial := initial) (phases := phases) (C := C) ports i m
        rw [eq,res,mem] at suffix
        rw [eq,res] at halted
        exact ⟨[],bs,[],remaining,rfl,congrArg (· :: remaining) eq,rfl,⟨ready,Nat.le_of_not_gt active⟩,suffix,halted⟩

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineRowInverse
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a physical descriptor row on an accepting run

The calendar, recipe, launcher, data worker and closing call are inverted on
the same choice stream. Only the worker uses private choice bits. Its local
invariant supplies the valid frame, live cursor, and private clock for every
successful call, including calls reached by arbitrary submitted tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- Separate the complete first row and accepting remainder. The witness is
built from the supplied stream's actual reports, and its data execution is
validated at the row-specific private clock. -/
theorem recover_row {m : Memory w} {state : Word w} {cap : ℕ} (entry : RowStart plan ports cap m)
    (htag : m ports.tag.val = LiveStageLink.tagWord w (calendarIndex d q₀)) (fits : D₀ ≤ 2^w)
    (active : m ports.ordinal.val < m ports.rows.val)
    (calCap : 30+2*q₀+2*D₀+5 ≤ cap) (launchCap : 20+6*(arity C+1)+2*D₀+5 ≤ cap)
    {bits : List (List Bool)} {logs : List (Report w)}
    (run : runSegment (program plan ports) cap (some state) m bits = some logs) (halt : endState (some state) logs = none) :
    ∃ (s : Step d q₀ w), ∃ tail more, s.Valid plan ports cap m ∧ s.phase = entry.phase ∧
      s.row.worker = entry.worker ∧ s.row.fuel = entry.fuel ∧
      bits = rowChoices s.row ++ tail ∧ logs = rowLog plan ports m s.phase s.row ++ more ∧
      runSegment (program plan ports) cap (some 0) (post C q₀ ports s.row) tail = some more ∧
      endState (some 0) more = none := by
  let x := rowInput plan ports m entry.phase
  obtain ⟨rest,reps,hbits,hlogs,run',halt'⟩ := recover_preparation plan ports htag fits active entry.calendarPhase
    entry.liveRow calCap entry.recipeCap launchCap run halt
  obtain ⟨data,tail,raw,more,hdata,hrep,source,valid,hr,hh⟩ :=
    recover_worker_segment plan ports entry.worker (Directory.words C ports entry.worker x) (Directory.bound C ports x)
      cap entry.fuel entry.invariant entry.dataStep fits _ _ rest reps entry.ready entry.initialInv run' halt'
  let s : Step d q₀ w := ⟨entry.phase, ⟨x, entry.worker, entry.fuel, data, raw⟩⟩
  have hv : s.Valid plan ports cap m := ⟨entry.calendarPhase,active,rfl,
    ⟨by simp [s, x, rowInput, writeMemory],entry.liveRow,entry.positiveFuel,source,valid⟩,entry.recipeCap,entry.dataCap⟩
  refine ⟨s,tail,more,hv,rfl,rfl,rfl,?_,?_,hr,hh⟩
  · rw [hbits,hdata]; simp [s,rowChoices,List.append_assoc]
  · rw [hlogs,hrep]; simp [s,x,rowLog,Directory.Row.endMemory,Directory.Row.dataMemory,List.append_assoc]

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBranchSegments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring a native compression pass at its term-selection row

Every surrounding descriptor scan has a verified run on empty choice tapes.
An accepting stream must follow those scans exactly. The selector row is
inverted on the actual intervening memory, and its source-worker inverse
recovers the selected term. Concatenation preserves the remaining native
calls, their reports and the memory used by the next compression level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BranchSegments
open BurstRAM

variable {w : ℕ} {Q : Type*} {P : BurstRAM.Program w Q} {cap : ℕ}
variable {st : Option (Word w)} {m : Memory w}

namespace Segment

variable (s : Segment P cap st m)

/-- Once the choice prefix is known, the reports and continuation memory
are uniquely determined by native execution. -/
theorem remainder {tail : List (List Bool)} {logs : List (Report w)}
    (run : runSegment P cap st m (s.bits ++ tail) = some logs) (halt : endState st logs = none) :
    ∃ more, logs = s.logs ++ more ∧ runSegment P cap s.state s.memory tail = some more ∧
      endState s.state more = none := by
  rw [PrimedSchedule.runSegment_append,s.run] at run
  change (runSegment P cap s.state s.memory tail).map _ = some logs at run
  obtain ⟨more,hr,rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨more,rfl,hr,(endState_append st s.logs more).symm.trans halt⟩

end Segment

namespace Cut

variable {I : Type*} (c : Cut P cap st m I)

/-- Restore the precise logs and native execution of the suffix. -/
theorem split {bs rs} (run : runSegment P cap st m bs = some rs) (halt : endState st rs = none) :
    ∃ i tail more, bs = (c.part i).bits ++ tail ∧ rs = (c.part i).logs ++ more ∧
      runSegment P cap (c.part i).state (c.part i).memory tail = some more ∧
      endState (c.part i).state more = none := by
  obtain ⟨i,tail,rfl⟩ := c.cover bs rs run halt
  obtain ⟨more,hl,hr,hh⟩ := (c.part i).remainder run halt
  exact ⟨i,tail,more,rfl,hl,hr,hh⟩

/-- The next branch tree is chosen in the actual memory left by this one. -/
def bind {J : I → Type*} (k : ∀ i, Cut P cap (c.part i).state (c.part i).memory (J i)) :
    Cut P cap st m (Sigma J) where
  part z := (c.part z.1).append ((k z.1).part z.2)
  separate := by
    rintro ⟨i,x⟩ ⟨j,y⟩ a b h
    change ((c.part i).bits ++ ((k i).part x).bits) ++ a = ((c.part j).bits ++ ((k j).part y).bits) ++ b at h
    simp only [List.append_assoc] at h
    cases c.separate i j _ _ h
    cases (k i).separate x y _ _ (List.append_cancel_left h)
    rfl
  cover := by
    intro bs rs run halt
    obtain ⟨i,tail,more,hb,_,hr,hh⟩ := c.split run halt
    obtain ⟨j,rest,hj⟩ := (k i).cover tail more hr hh
    exact ⟨⟨i,j⟩,rest,by simp only [hb,hj,Segment.append,List.append_assoc]⟩

/-- A run on empty choices is forced call by call, even if a later term
selection has no valid branches. -/
def deterministic (s : Segment P cap st m) (n : ℕ) (hb : s.bits = List.replicate n []) :
    Cut P cap st m Unit where
  part _ := s
  separate _ _ _ _ _ := Subsingleton.elim _ _
  cover bs rs run halt := by
    obtain ⟨rest,_,e,_,_⟩ := LiveProgram.split_empty_segment (hb ▸ s.run) run halt
    exact ⟨(),rest,hb.symm ▸ e⟩

end Cut
end CompressorRecords.BranchSegments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts of the fixed online descriptor table

The data bursts of a term row occur between three empty entering control
calls and one empty returning call. Every valid source tape selects a term,
and all terms use the same number of motifs. These facts distinguish the
terms even in the presence of arbitrary later native calls. The ordinary
descriptor rows are executed from the memory produced by each preceding row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q" => initial + phases
local notation "prog" => program plan ports
local notation "tag" => LiveStageLink.tagWord w (calendarIndex d q)

variable {cap : ℕ} {m : Memory w} {state : Word w}

/-- The actual online portion for a single valid source row. -/
def oneRow (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (s : Step d q w) (h : s.Valid plan ports cap m) : Segment prog cap (some state) m where
  bits := rowChoices s.row
  logs := rowLog plan ports m s.phase s.row
  run := by
    have run := row_segment plan ports state m s.phase s.row h.input h.source htag bounds.tags h.active h.phase
      bounds.calendar h.recipeCap bounds.launch h.dataCap []
    simpa only [List.append_nil,runSegment,Option.map_some] using run

variable {I : Type*}

/-- Invert a term row, using its actual one-call worker invariant and the
source selector's completeness on valid recovered rows. -/
def selectorCut (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (entry : RowStart plan ports cap m) (active : m ports.ordinal.val < m ports.rows.val)
    (rows : I → Step d q w) (valid : ∀ i, (rows i).Valid plan ports cap m)
    (decode : ∀ s : Step d q w, s.Valid plan ports cap m → s.phase = entry.phase →
      s.row.worker = entry.worker → s.row.fuel = entry.fuel →
      ∃ i, s.row.choices = (rows i).row.choices)
    (count : ℕ) (lengths : ∀ i, (rows i).row.choices.length = count)
    (unique : Function.Injective fun i => (rows i).row.choices) :
    Cut prog cap (some state) m I where
  part i := oneRow plan ports bounds htag (rows i) (valid i)
  separate i j a b h := by
    change rowChoices (rows i).row ++ a = rowChoices (rows j).row ++ b at h
    simp only [rowChoices,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
    have e := congrArg (List.take count) h
    have hi := lengths i
    have hj := lengths j
    apply unique
    rw [← hi,List.take_left,hi,← hj,List.take_left] at e
    exact e
  cover bs rs run halt := by
    obtain ⟨s,tail,more,h,hp,hw,hf,hb,_,_,_⟩ :=
      recover_row plan ports entry htag bounds.tags active bounds.calendar bounds.launch run halt
    obtain ⟨i,selected⟩ := decode s h hp hw hf
    exact ⟨i,tail,by simpa only [oneRow,rowChoices,selected] using hb⟩

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory agreement across online descriptor calls

The calendar, row recipe, launcher and closing worker call access the same
memory as the native source scans. Their writes end before the first level
header. In particular, a script can replay a source scan on the prepared
memory and carry its output into the next phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineFootprint

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g₀" => arity (Script.catalog A)
local notation "P₀" => Workspace.ports (arity (Script.catalog A)) base
local notation "H" => levelStart L 0

variable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : levelStart L 0 < 2^w)

include hg hb fit in
theorem port_bounds :
    (P₀).directory.val = directoryBase L ∧ (P₀).ordinal.val = L.base+7 ∧ (P₀).tag.val = L.base+6 ∧
      ∀ i : Fin (g₀+1), ((P₀).activeFrame+(i.val : Word w)).val < H := by
  have dir : directoryBase L = L.base+(11+g₀) := by
    rw [hg]
    simp only [directoryBase, plannerTag, frameBase]
    omega
  have before : directoryBase L ≤ H := (first_level L).symm ▸ Nat.le_add_right ..
  have atOffset (j : ℕ) (h : L.base+j ≤ directoryBase L) :
      (base+(j : Word w)).val = L.base+j := by
    have hj := (h.trans before).trans_lt fit
    rw [Fin.val_add,hb,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < 2^w),Nat.mod_eq_of_lt hj]
  refine ⟨(atOffset (11+g₀) dir.symm.le).trans dir.symm,
    atOffset 7 (by omega),atOffset 6 (by omega),?_⟩
  intro i
  have hi := i.isLt
  have ha : L.base+(9+i.val) < directoryBase L := by omega
  change (base+9+(i.val : Word w)).val < H
  have he : base+9+(i.val : Word w) = base+((9+i.val : ℕ) : Word w) := by
    simp only [Nat.cast_add,Nat.cast_ofNat,add_assoc]
  rw [he,atOffset _ ha.le]
  exact ha.trans_le before

include hg hb fit in
/-- The current row's exclusive end is at most the first level address,
including the final allocated row. -/
theorem row_bound (m : Memory w) (active : (m (P₀).ordinal.val).val < directoryRows L) :
    (Controller.rowBase g₀ (P₀).data m).val + (g₀+3) ≤ H := by
  have dir := (port_bounds A L base hg hb fit).1
  have end_le : (P₀).directory.val + (m (P₀).ordinal.val).val*(g₀+3) + (g₀+3) ≤ H := by
    rw [dir,first_level,← hg, Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ active) _
  have hval := Directory.rowBase_val A.catalog P₀ m (by omega)
  change (Directory.rowBase A.catalog P₀ m).val + (g₀+3) ≤ H
  rw [hval]
  exact end_le

end CompressorRecords.OnlineFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptSnapshot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The operands loaded by each actual compressor-script visit

The calendar and recipe compute an address and all public worker operands in
the current memory. The launcher copies these operands to the active frame,
increments the ordinal and preserves the row count. All addresses are derived
from the declared workspace layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Script

open BurstRAM DescriptorSpace Schedule
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)

theorem field_addresses (g : ℕ) (base : Word w) (fit : base.val + (11+g) < 2^w) :
    let p := Workspace.ports g base
    p.tag.val = base.val+6 ∧ p.ordinal.val = base.val+7 ∧ p.rows.val = base.val+8 ∧
      p.directory.val = base.val+(11+g) ∧
      ∀ i : Fin (g+1), (p.activeFrame+(i.val : Word w)).val = base.val+(9+i.val) := by
  intro p
  have addAt (j : ℕ) (hj : j ≤ 11+g) : (base+(j : Word w)).val = base.val+j := by
    rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : j < 2^w),Nat.mod_eq_of_lt (by omega)]
  refine ⟨addAt 6 (by omega),addAt 7 (by omega),addAt 8 (by omega),addAt _ le_rfl,fun i => ?_⟩
  change (base+9+(i.val : Word w)).val = _
  rw [show base+9+(i.val : Word w) = base+((9+i.val : ℕ) : Word w) by simp [Nat.cast_add,add_assoc]]
  exact addAt _ (by have := i.isLt; omega)

end CompressorRecords.BlockPlanner.Script

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceBankFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical pointer bank across all calls of a descriptor row

The calendar tag, ordinal, active frame, recipe row and data workspace lie
above the six external pointer cells. Each original data call is charged its
own writes. Each scheduler call has its concrete memory effect. Consequently
the framing reads on every intervening call see the same pointers, and words
preceding the workspace, including the virtual header span, survive the row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceBankFrame
open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Schedule.Online (workerRows_after)

variable {w : ℕ}

namespace Stable

theorem append {lo : ℕ} {m : Memory w} {rs ts : List (Report w)} (h : Stable lo m rs)
    (ht : Stable lo (after m (eventLog rs)) ts) : Stable lo m (rs++ts) := by
  induction rs generalizing m with
  | nil => exact ht
  | cons r rs ih =>
    exact ⟨h.1,ih h.2 (by simpa only [eventLog,List.flatMap_cons,after,List.foldl_append] using ht)⟩

theorem take_eq {lo : ℕ} {m : Memory w} {rs : List (Report w)} (h : Stable lo m rs)
    (n x : ℕ) (hx : x < lo) : after m (eventLog (rs.take n)) x = m x := by
  induction rs generalizing n m with
  | nil => simp only [List.take_nil]; rfl
  | cons r rs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.take_succ_cons,eventLog,List.flatMap_cons,after,List.foldl_append]
      exact (ih h.2 n).trans (h.1 x hx)

theorem installed {g : ℕ} {base : Word w} {m : Memory w} {rs : List (Report w)}
    (stable : Stable (base.val+6) m rs) (bank : Workspace.Installed g base m) (n : ℕ) :
    Workspace.Installed g base (after m (eventLog (rs.take n))) := by
  apply bank.preserve
  intro i
  apply stable.take_eq
  rw [Fin.val_add,Fin.val_natCast]
  exact (Nat.mod_le ..).trans_lt (Nat.add_lt_add_left ((Nat.mod_le ..).trans_lt i.isLt) _)

theorem banks {g : ℕ} {base : Word w} {m : Memory w} {rs : List (Report w)}
    (stable : Stable (base.val+6) m rs) (bank : Workspace.Installed g base m) : OnlineWorkspace.Banks g base m rs := by
  induction rs generalizing m with
  | nil => trivial
  | cons r rs ih =>
    exact ⟨bank,ih stable.2 (by simpa [eventLog] using stable.installed bank 1)⟩

end Stable

variable (A : Script) (L : Layout) (base : Word w)
local notation "g" => arity A.catalog
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "lo" => base.val+6

theorem worker_stable (i : Fin A.size) (pub : Fin (A.catalog i).params → Word w)
    (bound st : Word w) (m : Memory w) (rs : List (Report w)) (fits : lo ≤ H)
    (valid : ValidTrace A.catalog i pt pub bound st m rs) (writes : Writes (H ≤ ·) (eventLog rs)) :
    Stable lo m (Online.workerRows A.catalog A.size pt i m rs) := by
  induction rs generalizing st m with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨_,_,next,ret,tail⟩ := valid
    have he := (Online.active_effect (C := A.catalog) (initial := A.initial.length) (phases := A.block.length)
      pt i m r ret).2.1
    change (∀ x < lo, after m (Online.activeReport A.catalog A.size pt i m r).events x = m x) ∧ _
    rw [he]
    refine ⟨fun x hx => after_outside m (fun a v h => writes a v (List.mem_append_left _ h)) (not_le_of_gt (hx.trans_le fits)),?_⟩
    exact ih next _ tail (fun a v h => writes a v (List.mem_append_right _ h))

/-- The three deterministic control calls retain all six physical pointers,
including in a selector row with no admitted terms. -/
theorem preparation_stable (hg : g = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (m : Memory w) (j : Fin A.size) (room : (m (pt).ordinal.val).val < directoryRows L) :
    Stable lo m (Online.preparation A.plan pt m j) := by
  have top : H = L.base+(11+g)+directoryRows L*(g+3) := by
    rw [hg]
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero]
    omega
  have fitDir : base.val+(11+g) < 2^w := by omega
  obtain ⟨tagAddr,ordAddr,_,dirAddr,frameAddr⟩ := field_addresses g base fitDir
  let pre := Online.calendarMemory (d := A.size) pt m j
  let state := LevelCalendar.header (Online.calendar A.plan) (pt).data m
  let R := (A.phase j).recipe
  have preOrd : pre (pt).ordinal.val = m (pt).ordinal.val := ite_eq_right (by omega)
  have offset : (pt).directory.val+(pre (pt).ordinal.val).val*(g+3) < H := by
    rw [preOrd,top,dirAddr,hb]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right room (by omega)) _
  have rowVal := Directory.rowBase_val A.catalog pt pre (offset.trans fit)
  have bound := OnlineFootprint.row_bound A L base hg hb fit pre (preOrd ▸ room)
  have lower (x : ℕ) (hx : x < lo) : x < (Controller.rowBase g (pt).data pre).val := by
    change x < (Directory.rowBase A.catalog pt pre).val
    rw [rowVal,dirAddr]
    omega
  have hc := (Online.calendar_effect A.plan pt m j).2.1
  have hr := (Online.recipe_effect A.plan pt j state pre).2.1
  have hl := (Online.launch_effect (C := A.catalog) (initial := A.initial.length) (phases := A.block.length) pt (Online.rowInput A.plan pt m j)).2.1
  change Stable lo m [Online.calendarReport A.plan pt m j, Online.recipeReport A.plan pt j state pre,
    Online.launchReport A.catalog A.size pt (Online.rowInput A.plan pt m j)]
  rw [Stable,hc]
  refine ⟨fun x hx => ite_eq_right (by omega),?_⟩
  change Stable lo pre (Online.recipeReport A.plan pt j state pre :: _)
  rw [Stable,hr]
  constructor
  · intro x hx
    have preserved := RowRecipe.row_outside R (pt).data state pre
      (by rw [PhaseRecipe.recipe_address]; exact bound.trans fit.le) x
      (.inl (by rw [PhaseRecipe.recipe_address]; exact lower x hx))
    rw [RowRecipe.after_row] at preserved
    exact (ite_eq_right (by omega : x ≠ (pt).tag.val)).trans preserved
  · change Stable lo (Online.rowInput A.plan pt m j) (Online.launchReport A.catalog A.size pt _ :: _)
    rw [Stable,hl]
    constructor
    · intro x hx
      exact Controller.after_row_outside g (pt).data (Online.rowInput A.plan pt m j) x (by change x ≠ (pt).ordinal.val; omega)
        (by change x ≠ (pt).tag.val; omega)
        (fun i => by change x ≠ ((pt).activeFrame+(i.val : Word w)).val; rw [frameAddr]; omega)
    · trivial

/-- Preparation, data and closing calls all preserve the low cells. The only
source footprint premise concerns the genuine data worker's own writes. -/
theorem row_stable (hg : g = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (m : Memory w) (j : Fin A.size) (row : Directory.Row A.size w)
    (room : (m (pt).ordinal.val).val < directoryRows L)
    (input : row.input = Online.rowInput A.plan pt m j) (valid : row.Valid A.catalog pt)
    (writes : Writes (H ≤ ·) (eventLog row.reports)) :
    Stable lo m (Online.rowLog A.plan pt m j row) := by
  have ready := preparation_stable A L base hg hb fit m j room
  have hp := (Online.preparation_effect A.plan pt 0 m j).2
  have top : H = L.base+(11+g)+directoryRows L*(g+3) := by
    rw [hg]
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero]
    omega
  have lowTag := (field_addresses g base (by omega)).1
  have hworker := worker_stable A L base row.worker _ _ _ _ _ (by omega) valid.frame writes
  have workerEnd := workerRows_after (initial := A.initial.length) (phases := A.block.length) pt row.worker _ _ _ _ _ valid.frame
  have last := (Online.stop_effect (C := A.catalog) (initial := A.initial.length) (phases := A.block.length)
    pt row.worker (row.endMemory A.catalog pt)).2.1
  rw [Online.rowLog,List.append_assoc]
  apply ready.append
  rw [hp,← input]
  apply hworker.append
  rw [workerEnd]
  change Stable lo (row.endMemory A.catalog pt) [Online.stopReport A.catalog A.size pt row.worker _]
  rw [Stable,last]
  exact ⟨fun x hx => ite_eq_right (by omega),trivial⟩

end CompressorRecords.SourceBankFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockInitialPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four chronological source visits at level zero

The scalar publisher, array-head publisher, cursor scan and role store run
in order. The source trace certifies each visit's stop test and memory
footprint, and leaves the initial cursor incidence and persistent metadata
available even when the block count is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockInitialPackets

open BurstRAM BlockPlanner DescriptorSpace CursorNetwork BlockHeaderRun
open scoped Fin.CommRing

variable {w : ℕ}

/-- A fixed native clock bound for every source call in this prefix. -/
def clock (L : Layout) (a : ℕ) :=
  (Scalars.initialRow (.terminal a)).recipe.code.length + (DescriptorHeads.publisher L.shape).recipe.code.length +
    CursorRAM.visit.length + 8

end CompressorRecords.BlockInitialPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionTrace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete descriptor paths indexed by the mathematical compression tree

An internal node has the native cut for its single compression pass. Its
children begin in the memory and control state returned for the selected term.
At a leaf the last deterministic native segment halts. Recursion gives an
exact bijection with complete accepting streams of the one fixed table,
retaining its actual reports, final memory and optional resource predicate.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BranchSegments
open BurstRAM Compression

variable {w cap : ℕ} {Q : Type*} {P : BurstRAM.Program w Q}
variable {st : Option (Word w)} {m : Memory w}
variable {R : Type*} [CommSemiring R] {a g b n : ℕ} {X : State a g}

/-- One local pass on the native machine and recursive executions on its
actual outputs. The only terminal case is a forced native halting segment. -/
inductive ExecutionTrace (P : BurstRAM.Program w Q) (cap : ℕ) :
    {a g b n : ℕ} → {X : State a g} → StateExecution R b n X → Option (Word w) → Memory w → Type _ where
  | done {b n : ℕ} {X : State b n} {st m} (s : Segment P cap st m) (calls : ℕ)
      (quiet : s.bits = List.replicate calls []) (halt : s.state = none) : ExecutionTrace P cap (.done X) st m
  | more {a g a' g' b n : ℕ} {X : State a g} {p : StatePass R X a' g'}
      {tail : ∀ i, StateExecution R b n (p.next i)} {st m}
      (pass : Cut P cap st m p.step.Choice)
      (next : ∀ i, ExecutionTrace P cap (tail i) (pass.part i).state (pass.part i).memory) :
      ExecutionTrace P cap (.more p tail) st m

namespace ExecutionTrace

variable {E : StateExecution R b n X}

/-- The native prefix is the concatenation of the chosen passes and the
terminating segment on that very branch. -/
def cut {a g b n : ℕ} {X : State a g} {E : StateExecution R b n X} {st m} (t : ExecutionTrace P cap E st m) : Cut P cap st m E.Choices :=
  match t with
  | .done s calls quiet _ => Cut.deterministic s calls quiet
  | .more pass next => pass.bind fun i => cut (next i)

theorem stopped (t : ExecutionTrace P cap E st m) (z : E.Choices) : (t.cut.part z).state = none := by
  induction t with
  | done s calls quiet halt => exact halt
  | more pass next ih => exact ((pass.part z.1).append_state ((next z.1).cut.part z.2)).trans (ih z.1 z.2)

theorem stopped_empty {bits rs} (run : runSegment P cap none m bits = some rs) : bits = [] ∧ rs = [] := by
  cases bits with
  | nil => exact ⟨rfl,(Option.some.inj run).symm⟩
  | cons b bs => contradiction

/-- Complete accepted paths with a report predicate are exactly the terms
whose actual descriptor execution meets that predicate. -/
noncomputable def acceptedEquiv (t : ExecutionTrace P cap E st m) (allow : List (Report w) → Prop) :
    {z : E.Choices // allow (t.cut.part z).logs} ≃ LiveProgram.PathsFrom P cap st m allow := by
  classical
  let emit (z : {z : E.Choices // allow (t.cut.part z).logs}) : LiveProgram.PathsFrom P cap st m allow :=
    ⟨(t.cut.part z.val).bits,_,(t.cut.part z.val).run,t.stopped z.val,z.property⟩
  apply Equiv.ofBijective emit
  constructor
  · intro a b h
    apply Subtype.ext
    apply t.cut.separate a.val b.val [] []
    simpa only [List.append_nil] using congrArg Subtype.val h
  · rintro ⟨bs,rs,run,halt,good⟩
    obtain ⟨i,rest,more,hb,hl,hr,_⟩ := t.cut.split run halt
    rw [t.stopped i] at hr
    obtain ⟨rfl,rfl⟩ := stopped_empty hr
    rw [List.append_nil] at hl hb
    exact ⟨⟨i,hl ▸ good⟩,Subtype.ext hb.symm⟩

@[simp] theorem acceptedEquiv_bits (t : ExecutionTrace P cap E st m) (allow : List (Report w) → Prop)
    (z : {z : E.Choices // allow (t.cut.part z).logs}) :
    ((t.acceptedEquiv allow) z).val = (t.cut.part z.val).bits := rfl

/-- Every mathematical branch meets the allotted resource predicate. -/
noncomputable def allEquiv (t : ExecutionTrace P cap E st m) (allow : List (Report w) → Prop)
    (allowed : ∀ z, allow (t.cut.part z).logs) : E.Choices ≃ LiveProgram.PathsFrom P cap st m allow :=
  (Equiv.subtypeUnivEquiv allowed).symm.trans (t.acceptedEquiv allow)

@[simp] theorem allEquiv_bits (t : ExecutionTrace P cap E st m) (allow : List (Report w) → Prop)
    (allowed : ∀ z, allow (t.cut.part z).logs) (z : E.Choices) :
    (t.allEquiv allow allowed z).val = (t.cut.part z).bits := rfl

end ExecutionTrace
end CompressorRecords.BranchSegments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts through the six-word online workspace frame

The framing prologue reads the installed pointer bank at each call. The
inverse below uses the actual choice stream up to the worker's closing
guard. Each successful active call preserves the pointer bank before the
next prologue reads it. The remaining calls can use arbitrary choice bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineWorkspace

open BurstRAM Schedule BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Online.Config C initial phases)
variable (pub : Fin 11 → Word w)
local notation "pt" => ports (C := C) pub
local notation "q" => initial+phases
local notation "inner" => Online.program plan pt
local notation "outer" => program plan pub
local notation "installed" => Workspace.Installed (arity C) (pub 2)

variable {cap : ℕ} {st : Option (Word w)} {m : Memory w}

variable {state : Word w} {I : Type*}

/-- Invert the three forced descriptor calls and the physical term worker on
an arbitrary accepting tape, up to the return to the level calendar. -/
def selectorCut (bounds : Online.Run.ControlBounds plan cap (w := w))
    (htag : m (pt).tag.val = LiveStageLink.tagWord w (Online.calendarIndex d q))
    (entry : Online.Run.RowStart plan pt cap m) (active : m (pt).ordinal.val < m (pt).rows.val)
    (prepBanks : Banks (arity C) (pub 2) m (Online.preparation plan pt m entry.phase))
    (preparedBank : installed (Directory.prepared C pt (Online.rowInput plan pt m entry.phase)))
    (workerBank : let x := Online.rowInput plan pt m entry.phase
      WorkerBanks pub entry.worker (Directory.words C pt entry.worker x) (Directory.bound C pt x) cap entry.invariant)
    (rows : I → Online.Run.Step d q w) (valid : ∀ i, (rows i).Valid plan pt cap m)
    (rowBanks : ∀ i, Banks (arity C) (pub 2) m (Online.rowLog plan pt m (rows i).phase (rows i).row))
    (decode : ∀ s : Online.Run.Step d q w, s.Valid plan pt cap m → s.phase = entry.phase →
      s.row.worker = entry.worker → s.row.fuel = entry.fuel → ∃ i, s.row.choices = (rows i).row.choices)
    (count : ℕ) (lengths : ∀ i, (rows i).row.choices.length = count)
    (unique : Function.Injective fun i => (rows i).row.choices) :
    Cut outer (cap+24) (some state) m I where
  part i := framedSegment plan pub (Online.Run.oneRow plan pt bounds htag (rows i) (valid i)) (rowBanks i)
  separate := (Online.Run.selectorCut plan pt bounds htag entry active rows valid decode count lengths unique
    (state := state)).separate
  cover bits logs run halt := by
    let x := Online.rowInput plan pt m entry.phase
    have prep : runSegment inner cap (some state) m (List.replicate 3 []) = some (Online.preparation plan pt m entry.phase) := by
      change runSegment _ _ _ _ ([] :: [] :: [] :: []) = _
      rw [Online.prepare_segment plan pt state m entry.phase htag bounds.tags active entry.calendarPhase entry.liveRow
        bounds.calendar entry.recipeCap bounds.launch []]
      simp [runSegment]
    have hp := run_framed plan pub cap (some state) m _ _ prep prepBanks
    obtain ⟨tail,reps,hbits,rfl,suffix⟩ := LiveProgram.split_empty_segment hp run halt
    obtain ⟨st,mem⟩ := Online.preparation_effect plan pt state m entry.phase
    obtain ⟨st',mem',_⟩ := framed_effect (pub 2) m (Online.preparation plan pt m entry.phase) (some state)
    rw [st',mem',st,mem] at suffix
    rw [endState_append,st',st] at halt
    have hw := workerPrefixCases plan pub entry.worker _ _ cap entry.fuel entry.invariant entry.dataStep workerBank
      0 (fun _ _ _ _ _ _ _ _ hx => (Nat.not_lt_zero _ hx).elim) bounds.tags _ _ entry.ready entry.initialInv
      preparedBank tail reps suffix
    obtain ⟨db,rest,raw,hb,hr,hv⟩ := hw.resolve_left (fun h => by simpa [halt] using h.2)
    let s : Online.Run.Step d q w := ⟨entry.phase, ⟨x, entry.worker, entry.fuel, db, raw⟩⟩
    have valid' : s.Valid plan pt cap m := ⟨entry.calendarPhase,active,rfl,
      ⟨by simp [s,x,Online.rowInput,writeMemory],entry.liveRow,entry.positiveFuel,hr,hv⟩,entry.recipeCap,entry.dataCap⟩
    obtain ⟨i, selected⟩ := decode s valid' rfl rfl rfl
    change db = (rows i).row.choices at selected
    exact ⟨i,rest,by simpa [Online.rowChoices,framedSegment,Online.Run.oneRow,hb,selected] using hbits⟩

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceCore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source reports of actual framed descriptor intervals

The six pointer reads are charged once per source call. The core clock can
be smaller than the clock of the framed table. Along concatenation the second
interval sees exactly the memory and cursor returned by the first. This
retains the actual core runs for charging work across repeated block visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineWorkspace
open BurstRAM BlockPlanner Schedule BranchSegments

variable {w clock cap : ℕ} {A : Script} {pub : Fin 11 → Word w}
local notation "outer" => program A.plan pub

theorem framed_append (base : Word w) (m : Memory w) (rs ts : List (Report w)) :
    framed base m (rs++ts) = framed base m rs ++ framed base (after m (eventLog rs)) ts := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append,framed,ih,eventLog,List.flatMap_cons,after,List.foldl_append]

/-- A selected physical interval retains the inner machine's true reports
and native execution on its own private clock. -/
structure Core (A : Script) (pub : Fin 11 → Word w) {st : Option (Word w)} {m : Memory w} (s : Segment (program A.plan pub) clock st m) (cap : ℕ) where
  /-- Reports produced by the inner online program on the segment's branch tapes and private
  clock. -/
  logs : List (Report w)
  run : runSegment (Online.program A.plan (ports (C := A.catalog) pub)) cap st m s.bits = some logs
  frame : s.logs = framed (pub 2) m logs

namespace Core

variable {st : Option (Word w)} {m : Memory w} {s : Segment (program A.plan pub) clock st m} (source : Core A pub s cap)

theorem state : endState st source.logs = s.state := by
  rw [Segment.state,source.frame,(framed_effect (pub 2) m source.logs st).1]

theorem memory : after m (eventLog source.logs) = s.memory := by
  rw [Segment.memory,source.frame,(framed_effect (pub 2) m source.logs st).2.1]

/-- Join consecutive core runs by passing the first segment's returned state and memory to the
second. -/
def append {t : Segment outer clock s.state s.memory} (next : Core A pub t cap) : Core A pub (s.append t) cap where
  logs := source.logs ++ next.logs
  run := by
    change runSegment _ _ _ _ (s.bits++t.bits) = _
    rw [PrimedSchedule.runSegment_append,source.run,Option.bind_some,source.state,source.memory,next.run]
    rfl
  frame := by
    change s.logs++t.logs = _
    rw [framed_append,source.memory,← next.frame,← source.frame]

@[simp] theorem cost_append {t : Segment outer clock s.state s.memory} (next : Core A pub t cap) :
    RAMBuckets.cost Report.probes (source.append next).logs =
      RAMBuckets.cost Report.probes source.logs + RAMBuckets.cost Report.probes next.logs :=
  RAMBuckets.cost_append ..

end Core

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete native execution of the cursor-controlled input program

Every accepting native path performs the entire public schedule followed by one
halt call. Its only private branch bits are those at the scheduled choice positions.
Conversely, every such assignment determines all reads, writes and reports uniquely.
The prefix theorem allows replacing the terminal call with the grammar parser.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {M w : ℕ}

/-- The native accepting paths consist of the scheduled owner choices, with empty
private streams for the remaining calls and the terminal halt. -/
theorem run_accepted_iff (ops : Fin M → Item w) (bitWord : Bool → Word w) (fit : M < 2^w)
    (m : Memory w) (bs : List (List Bool)) :
    (∃ rs, runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m bs = some rs ∧
      endState (some 0) rs = none) ↔
    ∃ f : Fin M → Bool, bs = (List.finRange M).map (fun i ↦ (ops i).bits (f i)) ++ [[]] := by
  constructor
  · rintro ⟨rs, hr, hend⟩
    exact generated_of_run ops bitWord fit _ 0 (Nat.zero_le _) (aligned_all M) m bs rs hr hend
  · rintro ⟨f, rfl⟩
    exact ⟨_, run_generated ops bitWord fit f m, by rw [endState_append]; rfl⟩

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedInputRAMOpcodePaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native path correspondence for the physical primed input passes

Each data call reads three supplied cut lengths before performing its scheduled item.
The physical machine may take extra private steps. Across the entire input stage its
branch choices, returned cursors and final memory agree with the schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open BurstRAM

variable {w M : ℕ} {C : Type*}

namespace PhysicalSchedule

variable {P : Program w C} {fuel : ℕ} {ops : Fin M → Item w} {bitWord : Bool → Word w}
  {fit : M < 2^w} {Pre : Memory w → Prop}
variable (R : PhysicalSchedule P fuel ops bitWord fit Pre)

include R

/-- A complete physical run for every bit assignment, with its exact final memory
and exact calls-plus-probes cost, including the terminal call. -/
theorem generated (m : Memory w) (hm : Pre m) (g : Fin M → Bool) :
    ∃ ps, runSegment P fuel (some 0) m
        ((List.finRange M).map (fun i ↦ (ops i).bits (g i)) ++ [[]]) = some ps ∧
      endState (some 0) ps = none ∧
      after m (eventLog ps) = scheduledMemory ops bitWord g (List.finRange M) m ∧
      RAMBuckets.cost Report.probes ps = scheduledCost ops + 3*M ∧
      ∀ p ∈ ps, 1 + p.probes ≤ 6 := by
  let bits := (List.finRange M).map (fun i ↦ (ops i).bits (g i)) ++ [[]]
  have hs := R.run_matched 0 (Nat.zero_le _) m hm bits
  change Option.Rel _ (runSegment P fuel (some 0) m bits)
    (runSegment (scheduledProgram ops bitWord fit) 3 (some 0) m bits) at hs
  rw [run_generated ops bitWord fit g m] at hs
  cases hP : runSegment P fuel (some 0) m bits with
  | none => simp [hP] at hs
  | some ps =>
    rw [hP, Option.rel_some_some] at hs
    refine ⟨ps, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hs.endState_eq, endState_append]
      rfl
    · rw [hs.after_eq]
      simp only [eventLog, List.flatMap_append, List.flatMap_cons, haltReport, List.flatMap_nil,
        List.append_nil]
      exact after_scheduledReports ..
    · rw [hs.cost_eq, generated_cost, List.filter_append]
      simp [haltReport, returning_count]
    · apply hs.per_call
      exact (scheduledReports_withinCaps ops bitWord fit g m (S := scheduledCost ops)
        (H := 3) (by decide) (by omega)).2

/-- Identity on the supplied per-call branch streams. Both the total budget and
the individual-call budget refer to the actual reports returned by each program. -/
def pathEquiv (m : Memory w) (hm : Pre m) {S H : ℕ} (hH : 6 ≤ H)
    (hTotal : scheduledCost ops + 3*M ≤ S*H) :
    ActualPaths P fuel 0 m (withinCaps S H) ≃
      ActualPaths (scheduledProgram ops bitWord fit) 3 0 m (withinCaps S H) := by
  apply Equiv.subtypeEquivRight
  intro bits
  constructor
  · rintro ⟨ps, hp, he, _⟩
    obtain ⟨g, rfl⟩ := (run_accepted_iff ops bitWord fit m bits).mp
      ((R.accepts_iff m hm bits).mp ⟨ps, hp, he⟩)
    exact ⟨_, run_generated ops bitWord fit g m, by rw [endState_append]; rfl,
      scheduledReports_withinCaps ops bitWord fit g m (by omega) (by omega)⟩
  · rintro ⟨qs, hq, he, _⟩
    obtain ⟨g, rfl⟩ := (run_accepted_iff ops bitWord fit m bits).mp ⟨qs, hq, he⟩
    obtain ⟨ps, hp, hend, _, hcost, hcall⟩ := R.generated m hm g
    exact ⟨ps, hp, hend, hcost.trans_le hTotal, fun p hmem ↦ (hcall p hmem).trans hH⟩

@[simp] theorem pathEquiv_val (m : Memory w) (hm : Pre m) {S H : ℕ} (hH : 6 ≤ H)
    (hTotal : scheduledCost ops + 3*M ≤ S*H) (p : ActualPaths P fuel 0 m (withinCaps S H)) :
    (R.pathEquiv m hm hH hTotal p).val = p.val := rfl

end PhysicalSchedule
end PrimedInputRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The scheduler's entry memory for a packed formula graph -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM
open PairSimulation.LocalHistory PairSimulation.TraversalRoles PairSimulation.TraversalRows
open CNFNetwork.InitialIncidence
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
local notation "A" => BlockProgram.script B
local notation "degree" => S.degreeExponent 0
local notation "X" => CNFNetwork.inputState degree

def schedulerMemory {w : ℕ} (arity total pitch : ℕ) (tag : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : Memory w := fun x =>
  if x < 6 then Workspace.bank arity 0 (Fin.ofNat 6 x)
  else if x=6 then tag else if x=7 then 4 else if x=8 then total else if x=10+arity then pitch else 0

def entryMemory (g r n blocks w : ℕ) : Memory w :=
  let L := BlockProgram.layout B 0 ((X g r).positions) blocks
  levelMemory L degree g r n (schedulerMemory (Schedule.arity (A).catalog) (directoryRows L) (levelWords L)
    (LiveStageLink.tagWord w (Schedule.Online.calendarIndex (A).size (A).size)))

attribute [local irreducible] BlockProgram.script BlockProgram.layout

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalMemoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Latest-write lookup over the initialized descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask (eq_poly)
noncomputable section

theorem value_native {w : ℕ} (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : Bits.value (wordBits a) = a.val := by
  have e (bs : Bits.Word) : Bits.value bs = TapeWord.value bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [Bits.value,TapeWord.value,ih]
  exact (e _).trans (TapeWord.value_wordBits a)

def writes {w : ℕ} (xs : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) : WriteBytes :=
  xs.map fun p => (wordBits p.1,wordBits p.2)

/-- Newest-first external stores override the initial word queried on a miss. -/
def memory {w : ℕ} (base : Memory w) : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w) → Memory w
  | [] => base
  | (a,v)::xs => writeMemory (memory base xs) a v

attribute [local irreducible] entryMemory scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # External accesses, choice consumption and halts of a native descriptor call -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
noncomputable section

variable {p r k w : ℕ}

attribute [local fun_prop] put_poly empty_poly tail_poly

def enter (T : Template p r k) (read : Read) (pc : Fin p) (q : Tally × State p) : State p :=
  let d := _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.dispatch T (⟨pc⟩,q.2.1.2)
  act (k:=k) read d.1.val ((q.1,d.2),q.2.2.1)

def phaseStep (T : Template p r k) (read : Read) : Phase p → Tally × State p → State p
  | .running pc => enter T read pc
  | _ => Prod.snd

def tick (T : Template p r k) (read : Read) (q : Tally × State p) : State p :=
  phaseStep T read q.2.1.1.val q

inductive Model (w p r : ℕ)
  | running (c : LogConfig w p r) (bits : Bits.Word) (log : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  | finished (next : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (log : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  | failed

def encode (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) : Model w p r → State p
  | .running c bs log => live c.pc (pack (ISA.configBank pub c)) bs (_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log)
  | .finished (some v) log => finish true (_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) (wordBits v)
  | .finished none log => finish false (_root_.OAI.Computability.MultitapeWeakETH.NativeGrid.writes log) []
  | .failed => fail

def advance (base : Memory w) (bits : Bits.Word) (log : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) :
    CallAction w (LogConfig w p r) → Model w p r
  | .localStep c => .running c bits log
  | .branch f => match bits with
    | [] => .failed
    | b::bs => .running (f b) bs log
  | .read a f => .running (f (memory base log a.val)) bits log
  | .write a v c => .running c bits ((a,v)::log)
  | .finish next => if bits=[] then .finished next log else .failed
  | .reject => .failed

def modelStep (T : Template p r k) (pub : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (base : Memory w) : Model w p r → Model w p r
  | .running c bs log => advance base bs log ((T.instantiate w pub).logProgram.step c)
  | x => x

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Equality of bounded physical calls and the native RAM interpreter -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (advance)
noncomputable section

variable {p r k w : ℕ}

abbrev Stores (w : ℕ) := List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w)

/-- Replay requires only the terminal write log. Reads and ticks have no
effect on the external memory. -/
def storeEvents (log : Stores w) (events : List (Event w)) : Stores w :=
  events.foldl (fun ls e => match e with | .write a v => (a,v)::ls | _ => ls) log

def result : Model w p r → Option (Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w) × Stores w)
  | .finished v log => some (v,log)
  | _ => none

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CallCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform bounds on every reachable bit representation in native replay -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM StackInterpreter NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (advance)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ}

def load : Model w p r → ℕ
  | .running c bits log => c.writes.length + bits.length + log.length
  | .finished _ log => log.length
  | .failed => 0

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ChainExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Successive descriptor calls on one external write log -/

namespace OAI.Computability.MultitapeWeakETH.CallProgram

open IntegerMultiplication Code VPVNP RAMTape BurstRAM PrivateRAM NativeGrid StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (live)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (finish)
open _root_.OAI.Computability.MultitapeWeakETH.CallProgram (fail)
noncomputable section

variable {w p r k : ℕ} (T : Template p r k)

def publicZero (k w : ℕ) : Fin k → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := fun _ => 0

def feed (bits : Bits.Word) : Model w p r → Model w p r
  | .finished (some v) log => .running ((T.instantiate w (publicZero k w)).logProgram.start v) bits log
  | _ => .failed

/-- The only legal source for a further call is a returned persistent word.
The old private bank is discarded, while all external writes are retained. -/
def feedBytes (q : Bits.Word × State p) : State p :=
  let s := q.2
  match s.1.1.val with
  | .returned => live T.entry (start T s.2.2).2 q.1 s.2.1.2
  | _ => fail

def pass (base : Memory w) (fuel : ℕ) (x : Model w p r) (bits : Bits.Word) : Model w p r :=
  (modelStep T (publicZero k w) base)^[fuel] (feed T bits x)

end
end OAI.Computability.MultitapeWeakETH.CallProgram
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorInitialScriptPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Catalog indices and checked packets for the actual initial script -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.InitialScriptPackets

open BurstRAM BlockPlanner DescriptorSpace BlockInitialPackets

variable {w : ℕ}

/-- One finite bound covers all planner code and all four source workers. -/
def budget (A : Script) (L : Layout) (a : ℕ) :=
  ∑ i : Fin A.size, max ((A.plan.recipes i).2.code.length+1+2*Schedule.Online.N A.size A.size+5)
    (clock L a+3+4*((A.catalog i).params+1)+2*Schedule.Online.N A.size A.size+5)

end CompressorRecords.InitialScriptPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDemandFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses read by the motif preparation calls

Every successful execution of the demand-energy scan, the repetition program
and the first-cover search probes only the input demand cells. The proof
tracks the energy scan's advancing cursor and the grid's public offsets and
also applies when comparison arithmetic wraps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.DemandPreparation (rowEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DemandPreparation (read_exec)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (rowsFrom)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (coordinates)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (keep)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (clear)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (coefficient_slot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GridRAM (slot)

variable {w d t k : ℕ} {D : Type*}

/-- All external reads target the input rectangle and no external writes occur. -/
abbrev Footprint (base : Word w) (d : ℕ) (es : List (Event w)) :=
  Reads (demandCell base d) es ∧ Writes (fun _ => False) es

theorem Footprint.interval {base : Word w} {es : List (Event w)} (h : Footprint base d es)
    (fit : base.val+d ≤ 2^w) :
    Reads (fun n => base.val ≤ n ∧ n < base.val+d) es ∧ Writes (fun _ => False) es := by
  refine ⟨fun a v hv => ?_,h.2⟩
  obtain ⟨i,hi⟩ := h.1 a v hv
  rw [hi,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod,Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left i.isLt _⟩

theorem append {base : Word w} {es fs : List (Event w)} (h : Footprint base d es)
    (h' : Footprint base d fs) : Footprint base d (es++fs) :=
  ⟨fun a v hv => (List.mem_append.mp hv).elim (h.1 a v) (h'.1 a v),
   fun a v hv => (List.mem_append.mp hv).elim (h.2 a v) (h'.2 a v)⟩

theorem tick {base : Word w} {es : List (Event w)} (h : Footprint base d es) :
    Footprint base d (.tick :: es) := by
  constructor <;> intro a v hv <;> simp only [List.mem_cons,reduceCtorEq,false_or] at hv
  · exact h.1 _ _ hv
  · exact h.2 _ _ hv

theorem read {base a : Word w} {es : List (Event w)} (h : Footprint base d es)
    (ha : demandCell base d a.val) (x : Word w) : Footprint base d (.read a x :: es) := by
  constructor <;> intro addr v hv <;> rcases List.mem_cons.mp hv with hv | hv
  · cases hv; exact ha
  · exact h.1 _ _ hv
  · contradiction
  · exact h.2 _ _ hv

theorem of_zero {base : Word w} {es : List (Event w)} (hz : countProbes es = 0) : Footprint base d es :=
  FlowFootprint.bounds_of_noProbes _ _ hz

theorem scan_exists (pub : Fin (d+1) → Word w) (base : Word w) (m : Memory w)
    (ids : List (Fin d)) (off : ℕ) (fit : off+ids.length ≤ d) (rs : Regs w 8)
    (cursor : rs 2 = base + (off : Word w)) (one : rs 6 = 1) :
    ∃ es out, Flow.Exec pub base (DemandPreparation.scan ids) rs m es out m ∧
      choiceBits es = [] ∧ Footprint base d es := by
  induction ids generalizing off rs with
  | nil => exact ⟨[.tick],_,.line rfl,rfl,of_zero rfl⟩
  | cons i ids ih =>
    obtain ⟨mid,hr,_,inc,o⟩ := read_exec pub base m rs one i
    have ha : demandCell base d (rs 2).val := ⟨⟨off,by simp only [List.length_cons] at fit; omega⟩,by rw [cursor]⟩
    have cur : mid 2 = base + ((off+1 : ℕ) : Word w) := by rw [inc,cursor,Nat.cast_add,Nat.cast_one,add_assoc]
    obtain ⟨es,out,hs,bits,fp⟩ := ih (off+1) (by simp only [List.length_cons] at fit; omega) mid cur o
    refine ⟨_++es,out,.seq hr hs,?_,append (read (of_zero (by rfl)) ha _) fp⟩
    simpa [rowEvents,choiceBits] using bits

theorem energyPrefix (pub : Fin (d+1) → Word w) (base : Word w) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec pub base (DemandPreparation.energyPrefix d) rs m es out m') : Footprint base d es := by
  let a := Function.update rs 2 base
  let b := Function.update a 0 0
  let c := Function.update b 6 (1 : Word w)
  have h₁ : Flow.Exec pub base (.line (.stateWord 2)) rs m [.tick] a m := .line rfl
  have h₂ : Flow.Exec pub base (.line (.constant 0 0)) a m [.tick] b m := .line rfl
  have h₃ : Flow.Exec pub base (.line (.constant 6 1)) b m [.tick] c m := .line rfl
  obtain ⟨fs,last,hr,hb,fp⟩ := scan_exists pub base m (List.finRange d) 0 (by simp)
    c (by simp (config := {decide := true}) [c,b,a,Function.update]) (Function.update_self ..)
  have generated : Flow.Exec pub base (DemandPreparation.energyPrefix d) rs m
      (.tick :: .tick :: .tick :: fs) last m := .seq h₁ (.seq h₂ (.seq h₃ hr))
  rw [← FlowFootprint.events_eq generated hb run]
  exact tick (tick (tick fp))

theorem private_exec {base : Word w} {r : ℕ} {pub : Fin k → Word w} {a : Flow r k}
    {rs m es out m'} (h : Flow.Exec pub base a rs m es out m') (pure : FlowFootprint.privateOnly a = true) :
    Footprint base d es := of_zero (FlowFootprint.noProbes pure h)

theorem repetition (pub : Fin (d+1) → Word w) (base : Word w) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec pub base (DemandPreparation.repetitionCall d) rs m es out m') : Footprint base d es := by
  cases run with
  | seq he hr => exact append (energyPrefix pub base he) (private_exec hr rfl)

theorem compare (order : Fin d ≃ D) [Fintype D] (p : D → ℚ) (rows : Fin t → D → ℚ)
    (base : Word w) (j : Fin t) (i : Fin d) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec (GridRAM.coefficients order p rows) base (GridRAM.compareCoordinate order rows j i)
      rs m es out m') : Footprint base d es := by
  unfold GridRAM.compareCoordinate at run
  cases run with | seq h0 rest =>
  cases h0 with | line h0 =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at h0
  obtain ⟨rfl,rfl,rfl⟩ := h0
  cases rest with | seq h1 rest =>
  cases h1 with | line h1 =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at h1
  obtain ⟨rfl,rfl,rfl⟩ := h1
  cases rest with | seq h2 rest =>
  cases h2 with | line h2 =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at h2
  obtain ⟨rfl,rfl,rfl⟩ := h2
  cases rest with | seq h3 rest =>
  cases h3 with | line h3 =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at h3
  obtain ⟨rfl,rfl,rfl⟩ := h3
  apply tick ∘ tick ∘ tick
  apply read (private_exec rest ?_)
  · refine ⟨i,?_⟩
    simp (config := {decide := true}) [Function.update,coefficient_slot,BinaryOp.eval]
  · by_cases h : 0 ≤ rows j (order i) <;> simp only [h,↓reduceIte] <;> rfl

theorem coords (order : Fin d ≃ D) [Fintype D] (p : D → ℚ) (rows : Fin t → D → ℚ)
    (base : Word w) (j : Fin t) (ids : List (Fin d)) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec (GridRAM.coefficients order p rows) base (coordinates order rows j ids)
      rs m es out m') : Footprint base d es := by
  induction ids generalizing rs m es with
  | nil => exact private_exec run rfl
  | cons i ids ih =>
    cases run with
    | seq hr hs => exact append (compare order p rows base j i hr) (ih hs)

theorem table (order : Fin d ≃ D) [Fintype D] (p : D → ℚ) (rows : Fin t → D → ℚ)
    (base : Word w) (ids : List (Fin t)) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec (GridRAM.coefficients order p rows) base (rowsFrom order rows ids)
      rs m es out m') : Footprint base d es := by
  induction ids generalizing rs m es with
  | nil => exact private_exec run rfl
  | cons j js ih =>
    cases run with | seq init rest =>
    cases rest with | seq row choice =>
    apply append (private_exec init rfl) (append (coords order p rows base j _ row) ?_)
    cases choice with
    | ifEqYes _ h => exact tick (private_exec h rfl)
    | ifEqNo _ h =>
      cases h with | seq inc next => exact tick (append (private_exec inc rfl) (ih next))

theorem grid (order : Fin d ≃ D) [Fintype D] (p : D → ℚ) (rows : Fin t → D → ℚ)
    (base : Word w) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec (GridRAM.coefficients order p rows) base (GridRAM.grid order rows) rs m es out m') :
    Footprint base d es := by
  cases run with | seq h rest =>
  cases rest with | seq h' scan =>
  exact append (private_exec h rfl) (append (private_exec h' rfl) (table order p rows base _ scan))

theorem gridCode (order : Fin d ≃ D) [Fintype D] (p : D → ℚ) (rows : Fin t → D → ℚ)
    (pub : Fin (d+1) → Word w) (base : Word w) {rs out : Regs w 8} {m m' es}
    (run : Flow.Exec (Fin.append pub (GridRAM.coefficients order p rows)) base
      (DemandGridRAM.code order rows) rs m es out m') : Footprint base d es := by
  cases run with | seq energy test =>
  let data := Fin.append pub (GridRAM.coefficients order p rows)
  have left := (PrimedCounter.restrictExec (Function.Embedding.refl (Fin 8)) (Fin.castAdd (t*d*3))
    data (DemandPreparation.energyPrefix d) energy).1
  have right := (PrimedCounter.restrictExec (Function.Embedding.refl (Fin 8)) (Fin.natAdd (d+1))
    data (GridRAM.grid order rows) test).1
  have hl : data ∘ Fin.castAdd (t*d*3) = pub := funext fun _ => Fin.append_left ..
  have hr : data ∘ Fin.natAdd (d+1) = GridRAM.coefficients order p rows := funext fun _ => Fin.append_right ..
  exact append (energyPrefix pub base (hl ▸ left)) (grid order p rows base (hr ▸ right))

end CompressorRecords.DemandFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses of the admitted motif payload call

The only external read obtains the repetition count from the preceding header
word. All writes fall in the reserved supply-coordinate array. These address
bounds apply to every admitted execution and every initial register bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadFootprint

open BurstRAM PrimedInputRAM PrimedStackRAM MotifChoiceRAM SourceTransport
open FlowFootprint
open _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite (storeEvents)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite (load_exec)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite (loadEvents)

variable {r k w n : ℕ}

theorem scale_private (dst src : Fin r) (bits : List Bool) :
    privateOnly (scaleDigits (k := k) dst src bits) = true := by
  induction bits with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [scaleDigits,privateOnly,privateOp,ih]

theorem prepare_private (n factor den : ℕ) : privateOnly (prepareBounds n factor den) = true := by
  simp [prepareBounds,privateOnly,scaleFixed,scale_private,privateOp]

theorem choose_private (n : ℕ) : privateOnly (choosePayload n) = true := by
  have zero (is : List (Fin n)) : privateOnly (unitSlots is) = true := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [unitSlots,privateOnly,privateOp,ih]
  have scan (is : List (Fin n)) : privateOnly (MotifChoiceRAM.scan is) = true := by
    induction is with
    | nil => rfl
    | cons i is ih => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩
  exact Bool.and_eq_true_iff.mpr ⟨zero _,scan _⟩

theorem append {readable writable : ℕ → Prop} {es fs : List (Event w)}
    (first : Reads readable es ∧ Writes writable es) (rest : Reads readable fs ∧ Writes writable fs) :
    Reads readable (es++fs) ∧ Writes writable (es++fs) :=
  ⟨fun a v h => (List.mem_append.mp h).elim (first.1 a v) (rest.1 a v),
   fun a v h => (List.mem_append.mp h).elim (first.2 a v) (rest.2 a v)⟩

theorem store_bounds (base : ℕ) (vs : List (Word w)) (fit : base+vs.length ≤ 2^w) :
    Reads (fun _ => False) (storeEvents base vs) ∧
      Writes (fun i => base ≤ i ∧ i < base+vs.length) (storeEvents base vs) := by
  induction vs generalizing base with
  | nil => simp [storeEvents,Reads,Writes]
  | cons x xs ih =>
    simp only [List.length_cons] at fit
    obtain ⟨rd,wr⟩ := ih (base+1) (by omega)
    constructor <;> intro a v hv
    · apply rd a v
      simpa [storeEvents] using hv
    · simp only [storeEvents,List.mem_cons,Event.write.injEq,reduceCtorEq,false_or] at hv
      rcases hv with ⟨rfl,rfl⟩ | hv
      · simp [Fin.val_natCast,Nat.mod_eq_of_lt (show base < 2^w by omega)]
      · have h := wr a v hv
        simp only [List.length_cons]; omega

theorem write_bounds (base : Word w) (v : Fin n → Word w) (fit : base.val+n ≤ 2^w) :
    Reads (fun i => i = (base-1).val) (PayloadWrite.writeEvents base v) ∧
    Writes (fun i => base.val ≤ i ∧ i < base.val+n) (PayloadWrite.writeEvents base v) := by
  obtain ⟨rd,wr⟩ := store_bounds base.val (List.ofFn v) (by simpa using fit)
  constructor <;> intro a x hv <;> simp only [PayloadWrite.writeEvents,List.mem_cons,reduceCtorEq,false_or] at hv
  · exact (rd a x hv).elim
  · simpa using wr a x hv

theorem storedCall (pub : Fin n → Word w) (base : Word w) {factor denominator : ℕ}
    {rs out : Regs w (6+n)} {m m' es} (fit : base.val+n ≤ 2^w)
    (run : Flow.Exec pub base (PayloadWrite.storedCall n factor denominator) rs m es out m') :
    Reads (fun i => i = (base-1).val) es ∧ Writes (fun i => base.val ≤ i ∧ i < base.val+n) es := by
  cases run with | seq start store =>
  cases start with | seq load prep =>
  cases store with | seq choice write =>
  obtain ⟨_,hl,_⟩ := load_exec pub base rs m
  have eqLoad := events_eq hl (by rfl) load
  obtain ⟨_,hs⟩ := PayloadWrite.writePayload_exec pub base _ _ _ (fun _ => rfl) fit
  have eqWrite := events_eq hs (PayloadWrite.writeEvents_spec _ _ m fit).2.2.1 write
  apply append (append ?_ (bounds_of_noProbes _ _ (noProbes (prepare_private ..) prep)))
    (append (bounds_of_noProbes _ _ (noProbes (choose_private _) choice)) ?_)
  · rw [← eqLoad]
    constructor <;> intro a v hv <;> simp [loadEvents] at hv
    exact congrArg Fin.val hv.1
  · rw [← eqWrite]
    exact write_bounds base _ fit

end CompressorRecords.PayloadFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a native term-worker pass

The two demand scans use the current input row. The payload reader probes the
repetition count just stored in the second descriptor header. All stores land
in the current descriptor. These event-level bounds let the same choices run
after a change to the scheduler's control memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker.Footprint

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter SourceTransport
open MotifGrid MotifBlocks MotifConversion MotifSelector TermRecordScan
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (addr_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (grid_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (rep_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payload_words)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (prelude_exec)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (fixedPrefix)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (head_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (head_rep)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payload_head)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (outRange)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridWords)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payloadCode)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (payloadWords)

variable {w d n g r k : ℕ}

abbrev Bounds (rd wr : ℕ → Prop) (es : List (Event w)) := Reads rd es ∧ Writes wr es

theorem append {rd wr : ℕ → Prop} {es fs : List (Event w)} (h : Bounds rd wr es)
    (h' : Bounds rd wr fs) : Bounds rd wr (es ++ fs) :=
  ⟨fun a v hv => (List.mem_append.mp hv).elim (h.1 a v) (h'.1 a v),
   fun a v hv => (List.mem_append.mp hv).elim (h.2 a v) (h'.2 a v)⟩

theorem store {rd wr : ℕ → Prop} {a v : BurstRAM.Word w} (ha : wr a.val) :
    Bounds rd wr [.write a v] := by
  constructor <;> intro x y hx <;> simp only [List.mem_singleton,reduceCtorEq,Event.write.injEq] at hx
  obtain ⟨rfl,rfl⟩ := hx
  exact ha

theorem header {G : Flow 8 g} {R : Flow 8 r} (n : ℕ) (addr : Fin 4 → BurstRAM.Word w)
    (x : Fin g → BurstRAM.Word w) (y : Fin r → BurstRAM.Word w) (z : Fin k → BurstRAM.Word w)
    (j : BurstRAM.Word w) {m es out last} {rd wr : ℕ → Prop}
    (grid : ∀ {rs mem gs reg post}, Flow.Exec x (source addr j) G rs mem gs reg post → Bounds rd wr gs)
    (reps : ∀ {rs mem fs reg post}, Flow.Exec y (source addr j) R rs mem fs reg post → Bounds rd wr fs)
    (first : wr (base addr j).val) (second : wr (base addr j+1).val)
    (run : Flow.Exec (words addr x y z) j (headerCode n G R k) (fun _ => 0) m es out last) :
    Bounds rd wr es ∧ out (headReg n 4) = base addr j+2 ∧ out (headReg n 5) = j+1 := by
  cases run with | seq pre rest =>
  cases rest with | seq search rest =>
  cases rest with | seq save rest =>
  cases rest with | seq repeatRow saveCount =>
  let pub := words addr x y z
  obtain ⟨h,hpre,hs,hd,h1,h2,hn⟩ := prelude_exec addr j m
  have hp := (PrimedCounter.restrictExec (headReg n) addrPort pub prelude_ pre).1
  rw [show pub ∘ addrPort = addr from addr_words ..] at hp
  obtain ⟨e,bank,_⟩ := fixedPrefix hpre (by simp [choiceBits,List.replicate_succ]) hp
  have H i := congrFun bank i
  simp only [Function.comp_apply] at H
  have ga (i : Fin 7) : headReg n i ∉ Set.range (gridReg n) := outRange fun _ => head_left
  have ra (i : Fin 7) : headReg n i ∉ Set.range (repReg n) := outRange fun _ => head_rep
  obtain ⟨hg,ag⟩ := Rebased.restrictExec (gridReg n) gridPort (headReg n 1) (ga 1) pub G search
  have gH i := (ag _ (ga i)).trans (H i)
  rw [show pub ∘ gridPort = x from grid_words ..,(H 1).trans hs] at hg
  cases save with | line he =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  obtain ⟨hr,ar⟩ := Rebased.restrictExec (repReg n) repPort (headReg n 1) (ra 1) pub R repeatRow
  have rH i := (ar _ (ra i)).trans (gH i)
  rw [show pub ∘ repPort = y from rep_words ..,(gH 1).trans hs] at hr
  cases saveCount with | line he =>
  simp only [Op.effect,Option.some.injEq,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  refine ⟨append ?_ (append (grid hg) (append (store ?_) (append (reps hr) (store ?_)))),
    (rH 4).trans h2,(rH 5).trans hn⟩
  · rw [e]
    exact FlowFootprint.bounds_of_noProbes _ _ (by rfl)
  · rwa [(gH 2).trans hd]
  · rwa [(rH 3).trans h1]

variable {K : Type*}
  [_root_.Field K]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock K a b P (realWidths p) (realWidths q) H H')
variable (order : Fin d ≃ D) (supply : Fin n ≃ S)

theorem flow (addr : Fin 4 → BurstRAM.Word w) (j : BurstRAM.Word w) {mem es out last}
    (hsrc : (source addr j).val+d ≤ 2^w) (hdst : (base addr j).val+2+n < 2^w)
    (run : Flow.Exec (motifData B order supply w addr) j
      (code (gridCode B order) (DemandPreparation.repetitionCall d) (payloadCode B n))
      (fun _ => 0) mem es out last) :
    out (headReg n 5) = j+1 ∧
    Bounds (fun i => ((source addr j).val ≤ i ∧ i < (source addr j).val+d) ∨ i = (base addr j).val+1)
      (fun i => (base addr j).val ≤ i ∧ i < (base addr j).val+2+n) es := by
  let src := source addr j
  let dst := base addr j
  let rd := fun i => (src.val ≤ i ∧ i < src.val+d) ∨ i = dst.val+1
  let wr := fun i => dst.val ≤ i ∧ i < dst.val+2+n
  have dfit : dst.val+2+n < 2^w := hdst
  have addOne : (dst+1).val = dst.val+1 := by
    have one : 1 < 2^w := by omega
    rw [Fin.val_add,show (1 : BurstRAM.Word w).val = 1 from Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt (by omega)]
  have addTwo : (dst+2).val = dst.val+2 := by
    have two : 2 < 2^w := by omega
    rw [Fin.val_add,show (2 : BurstRAM.Word w).val = 2 from Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt (by omega)]
  have narrow {fs : List (Event w)} (h : DemandFootprint.Footprint src d fs) : Bounds rd wr fs := by
    obtain ⟨r,w⟩ := h.interval hsrc
    exact ⟨fun a v hv => Or.inl (r a v hv),fun a v hv => (w a v hv).elim⟩
  cases run with | seq head payload =>
  obtain ⟨hh,arg,next⟩ := header n addr (gridWords B order w) (DemandPreparation.publicWords order p B.scale w)
    (payloadWords B supply w) j (rd := rd) (wr := wr)
    (fun hg => narrow (DemandFootprint.gridCode order p (DemandGridRAM.fixedRows B) _ src hg))
    (fun hr => narrow (DemandFootprint.repetition _ src hr))
    (show wr dst.val by dsimp [wr]; omega) (show wr (dst+1).val by dsimp [wr]; rw [addOne]; omega) head
  have away (i : Fin 7) : headReg n i ∉ Set.range (payloadReg n) := outRange fun _ => payload_head
  let pub := words addr (gridWords B order w) (DemandPreparation.publicWords order p B.scale w)
    (payloadWords B supply w)
  obtain ⟨hp,unmoved⟩ := Rebased.restrictExec (payloadReg n) payloadPort (headReg n 4) (away 4) pub
    (payloadCode B n) payload
  rw [show pub ∘ payloadPort = payloadWords B supply w from payload_words ..,arg] at hp
  obtain ⟨read,write⟩ := PayloadFootprint.storedCall _ (dst+2) (by rw [addTwo]; exact dfit.le) hp
  refine ⟨(unmoved _ (away 5)).trans next,append hh ⟨?_,?_⟩⟩
  · intro a v hv
    exact Or.inr ((read a v hv).trans ((congrArg Fin.val (show dst+2-1 = dst+1 by ring)).trans addOne))
  · intro a v hv
    obtain ⟨lo,hi⟩ := write a v hv
    rw [addTwo] at lo hi
    exact ⟨by omega,hi⟩

/-- At any successful call, even with an arbitrary tape and fuel, the worker
advances one ordinal. It reads its own demand row and repetition header and
writes exclusively in the term row. -/
theorem call (addr : Fin 4 → BurstRAM.Word w) (j : BurstRAM.Word w) (mem : Memory w)
    (cap : ℕ) (bits : List Bool) (rep : Report w) (hsrc : (source addr j).val+d ≤ 2^w)
    (hdst : (base addr j).val+2+n < 2^w)
    (run : execute (program B order supply addr) cap ((program B order supply addr).start j) mem bits = some rep) :
    rep.result = some (j+1) ∧
      Reads (fun i => ((source addr j).val ≤ i ∧ i < (source addr j).val+d) ∨ i = (base addr j).val+1) rep.events ∧
      Writes (fun i => (base addr j).val ≤ i ∧ i < (base addr j).val+2+n) rep.events := by
  obtain ⟨_,_,he,result,_,_⟩ := (Flow.template_execute_iff
    (code (gridCode B order) (DemandPreparation.repetitionCall d) (payloadCode B n)) (some (headReg n 5))
    (motifData B order supply w addr) j (fun _ => 0) (fun _ => 0) mem cap bits rep).mp run
  obtain ⟨inc,fp⟩ := flow B order supply addr j hsrc hdst he
  exact ⟨result.trans (congrArg some inc),fp⟩

variable {m : ℕ}

/-- The footprints of any contiguous segment are contained in the union of
its rows. The predicates can be widened to fit the scheduler's memory layout. -/
theorem segment (L : Layout m d n w) (addr : Fin 4 → BurstRAM.Word w) (ha : Addresses L addr)
    (rd wr : ℕ → Prop)
    (demand : ∀ i x, (L.source i).val ≤ x → x < (L.source i).val+d → rd x)
    (header : ∀ i, rd ((L.base i).val+1))
    (term : ∀ i x, (L.base i).val ≤ x → x < (L.base i).val+2+n → wr x)
    (start cap : ℕ) (mem : Memory w) (bs : List (List Bool)) (rs : List (Report w))
    (size : start+bs.length ≤ m)
    (run : runSegment (program B order supply addr) cap (some (start : BurstRAM.Word w)) mem bs = some rs) :
    Reads rd (eventLog rs) ∧ Writes wr (eventLog rs) := by
  apply OrdinalRun.footprint (program B order supply addr) cap (fun j => (j : BurstRAM.Word w)) m
    (fun _ _ => True) rd wr _ start bs mem rs size trivial run
  intro j hj mem _ bits rep he
  let i : Fin m := ⟨j,hj⟩
  obtain ⟨hs,ht⟩ := ha i
  have fitS := hs.symm ▸ L.sourceFits i
  have fitT := ht.symm ▸ L.termFits i
  obtain ⟨inc,reads,writes⟩ := call B order supply addr (i.val : BurstRAM.Word w) mem cap bits rep fitS fitT he
  rw [hs,ht] at reads
  rw [ht] at writes
  refine ⟨by simpa [i,Nat.cast_add] using inc,trivial,fun a v hv => ?_,fun a v hv => ?_⟩
  · rcases reads a v hv with ⟨lo,hi⟩ | eq
    · exact demand i _ lo hi
    · exact eq ▸ header i
  · obtain ⟨lo,hi⟩ := writes a v hv
    exact term i _ lo hi

end CompressorRecords.TermWorker.Footprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDefaultSelection
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A common pre-selection state for the physical compressor

Each motif admits the zero supply vector. This gives a selected level whose
header can be constructed before the first guessed bit, at every input
state and in either kind of compressor pass.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms
open scoped Classical

variable {k R : Type*} [Field k] [CommRing R] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → R} {hf : B.IsSolution f}
variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

/-- The outer term with all supply payload widths zero is admitted independently
of the current demand vector. -/
noncomputable def defaultSelection (o : PassOrigin B f hf p) : p.step.Choice :=
  (termRows o).rows.symm fun j =>
    ⟨fun _ => 0, by
      apply (MotifConversion.mem_outerIndices_iff (grid o).block (grid o).qPos _ _).mpr
      simp [MotifAdmission.admit,MotifAdmission.energy]⟩

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineOrdinalForward
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The directory frame of a complete ordinal worker stream

Use the same single-call ready and memory invariants as the reverse row
decomposition. The private source fuel is extended to the outer cap
before applying that invariant. The ordinal and number of remaining
bursts determine which dispatcher guard applies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM

variable {d w : ℕ} {C : Catalog d} {i : Fin d} {ports : Ports w}
  {pub : Fin (C i).params → Word w} {stop : Word w} {fuel cap N : ℕ}
  {inv : Word w → Memory w → Prop}

local notation "P" => source_p0 C i pub

theorem ordinalFrame (step : WorkerStep ports i pub stop cap fuel inv) (hfuel : fuel ≤ cap)
    (cursor : ℕ → Word w) (active : ∀ j<N, cursor j < stop) (closed : stop ≤ cursor N)
    (progress : ∀ j<N, ∀ (mem : Memory w) (b : List Bool) (r : Report w),
      execute P fuel ((P).start (cursor j)) mem b = some r → r.result = some (cursor (j+1)))
    (j : ℕ) (bits : List (List Bool)) (m : Memory w) (rs : List (Report w))
    (hlen : j+bits.length=N) (ready : Ready C i ports pub stop m) (hi : inv (cursor j) m)
    (run : runSegment P fuel (some (cursor j)) m bits = some rs) :
    ValidTrace C i ports pub stop (cursor j) m rs := by
  induction bits generalizing j m rs with
  | nil =>
    change some [] = some rs at run
    cases Option.some.inj run
    have he : j=N := by simpa only [List.length_nil,Nat.add_zero] using hlen
    exact ⟨ready,he ▸ closed⟩
  | cons b bs ih =>
    have hj : j<N := by rw [List.length_cons] at hlen; omega
    cases h : execute P fuel ((P).start (cursor j)) m b with
    | none => simp [runSegment,h] at run
    | some r =>
      have inc := progress j hj m b r h
      have extended := execute_extend h (cap-fuel)
      rw [Nat.add_sub_of_le hfuel] at extended
      obtain ⟨_,k,ret,ready',hi'⟩ := step (cursor j) m b r ready hi (active j hj) extended
      obtain rfl : k = cursor (j+1) := Option.some.inj (ret.symm.trans inc)
      simp only [runSegment,h,inc,Option.map_eq_some_iff] at run
      obtain ⟨rest,tail,rfl⟩ := run
      exact ⟨ready,active j hj,_,inc,ih (j+1) _ rest (by rw [List.length_cons] at hlen; omega) ready' hi' tail⟩

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineOrdinalInversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering exactly the scheduled number of data-worker calls

The ordinal invariant determines when the guarded pass can close. Every
accepting online execution therefore runs the required number of source calls,
including when that number is zero. Its final data memory satisfies the last
ordinal invariant and preserves the descriptor control cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM OrdinalRun

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases)

theorem exact_length {Q : Type*} (P : BurstRAM.Program w Q) (f : ℕ) (ports : Ports w) (i : Fin d)
    (pub : Fin (C i).params → Word w) (bound : Word w) (cursor : ℕ → Word w) (N : ℕ) (I : ℕ → Memory w → Prop)
    (active : ∀ j < N, cursor j < bound) (closed : bound ≤ cursor N)
    (advance : ∀ j < N, ∀ mem, I j mem → ∀ bits rep, execute P f (P.start (cursor j)) mem bits = some rep →
      rep.result = some (cursor (j+1)) ∧ I (j+1) (after mem rep.events))
    (j : ℕ) (hj : j ≤ N) (m : Memory w) (hinv : I j m) (bits : List (List Bool)) (rs : List (Report w))
    (run : runSegment P f (some (cursor j)) m bits = some rs) (valid : ValidTrace C i ports pub bound (cursor j) m rs) :
    j+bits.length = N := by
  induction bits generalizing j m rs with
  | nil =>
    change some [] = some rs at run
    cases Option.some.inj run
    obtain ⟨_,stopped⟩ := valid
    have : ¬ j<N := fun h => (Nat.not_lt.mpr stopped) (active j h)
    simp; omega
  | cons b bs ih =>
    cases hs : execute P f (P.start (cursor j)) m b with
    | none => simp [runSegment,hs] at run
    | some rep =>
      simp only [runSegment,hs,Option.map_eq_some_iff] at run
      obtain ⟨tail,rest,rfl⟩ := run
      obtain ⟨_,live,next,returned,hv⟩ := valid
      have hlt : j<N := lt_of_le_of_ne hj (by rintro rfl; exact (not_lt_of_ge closed) live)
      obtain ⟨eq,hnext⟩ := advance j hlt m hinv b rep hs
      rw [eq] at returned rest
      cases Option.some.inj returned
      have h := ih (j+1) hlt (after m rep.events) hnext tail rest hv
      simp only [List.length_cons]; omega

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inverting the term selector of a valid physical online row

Each successful burst advances the term worker by one ordinal, including
bursts recovered from an arbitrary accepting path. The directory guard
therefore forces the exact motif count. The admitted term and its entire
list of burst choices are then recovered from the actual source execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.Schedule.Online (exact_length)

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {pass : StatePass A X b n} {o : PassOrigin B f hf pass}

variable {d initial phases : ℕ} {C : Catalog d} {plan : Config C initial phases} {ports : Ports w}

/-- The program and control type installed for a directory row, obtained by instantiating its
catalog worker with the public words read from that row's input. -/
def sourceTable (C : Catalog d) (ports : Ports w) (r : Directory.Row d w) : ProgramTable w :=
  ⟨_, ((C r.worker).table.instantiate w (Directory.words C ports r.worker r.input)).program⟩

/-- An arbitrary valid selector row, with the term table installed on its
input addresses. The recipe's start, exclusive bound, and actual data
memory are the only inputs besides the machine and fuel identities. -/
theorem WorkerInput.validRow_unique (I : WorkerInput o w) (r : Directory.Row d w)
    (valid : r.Valid C ports) (installed : sourceTable C ports r = I.table)
    (fuel : r.fuel = I.fuel) (start : Directory.start C ports r.input = 0)
    (bound : (Directory.bound C ports r.input).val = o.motifCount)
    (memory : r.dataMemory C ports = I.memory) :
    r.choices.length = o.motifCount ∧ ∃! i : pass.step.Choice, r.choices = List.ofFn (workerTapes o w i) := by
  let G := grid o
  let P := TermWorker.program G.block G.demandOrder.entries G.supplyOrder.entries I.addr
  let stop := Directory.bound C ports r.input
  let pub := Directory.words C ports r.worker r.input
  let cursor (j : ℕ) : Word w := j
  have fit : o.motifCount < 2^w := bound ▸ stop.isLt
  have run := valid.sourceRun
  rw [fuel,start,memory] at run
  have swap := congrArg (fun table : ProgramTable w =>
    runSegment table.2 I.fuel (some 0) I.memory r.choices) installed
  have native : runSegment P I.fuel (some (cursor 0)) I.memory r.choices = some r.reports := swap ▸ run
  have frame := valid.frame
  rw [start,memory] at frame
  have active (j : ℕ) (hj : j < o.motifCount) : cursor j < stop := by
    change j % (2^w) < stop.val
    rw [Nat.mod_eq_of_lt (hj.trans fit),bound]
    exact hj
  have closed : stop ≤ cursor o.motifCount := by
    change stop.val ≤ o.motifCount % (2^w)
    rw [Nat.mod_eq_of_lt fit,bound]
  have progress (j : ℕ) (hj : j < o.motifCount) (mem : Memory w) (_ : True) (bits : List Bool)
      (rep : Report w) (ok : execute P I.fuel (P.start (cursor j)) mem bits = some rep) :
      rep.result = some (cursor (j+1)) ∧ True := by
    let i : Fin o.motifCount := ⟨j,hj⟩
    obtain ⟨hs,ht⟩ := I.addresses i
    have fitS : (TermWorker.source I.addr (cursor j)).val+G.d ≤ 2^w := hs.symm ▸ I.layout.sourceFits i
    have fitT : (TermWorker.base I.addr (cursor j)).val+2+G.e < 2^w := ht.symm ▸ I.layout.termFits i
    have h := (TermWorker.Footprint.call G.block G.demandOrder.entries G.supplyOrder.entries I.addr
      (cursor j) mem I.fuel bits rep fitS fitT ok).1
    exact ⟨by simpa only [cursor,Nat.cast_add,Nat.cast_one] using h,trivial⟩
  have len := exact_length P I.fuel ports r.worker pub stop cursor o.motifCount (fun _ _ => True)
    active closed progress 0 (Nat.zero_le _) I.memory trivial r.choices r.reports native frame
  have hlen : r.choices.length = o.motifCount := by simpa only [Nat.zero_add] using len
  obtain ⟨t,ht⟩ := of_length r.choices hlen
  have htRun : (I.run t).isSome := Option.isSome_iff_exists.mpr ⟨r.reports,by
    change runSegment P I.fuel (some 0) I.memory (List.ofFn t) = some r.reports
    rw [ht]; exact native⟩
  let value := I.termEquiv.symm ⟨t,htRun⟩
  have hvalue : List.ofFn (I.termEquiv value).val = r.choices :=
    (congrArg (fun v : I.Accepted => List.ofFn v.val) (I.termEquiv.apply_symm_apply ⟨t,htRun⟩)).trans ht
  refine ⟨hlen,value,hvalue.symm,fun j hj => ?_⟩
  apply I.termEquiv.injective
  exact Subtype.ext (List.ofFn_inj.mp (hj.symm.trans hvalue.symm))

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkerCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The native term-worker cut at a physical calendar boundary

Build every branch's source row from its encoded tapes and the actual
reports returned by the term worker. The same boundary certificate
recovers arbitrary accepting streams. The successor memory contains the
records written by the recovered term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}
  {d initial phases cap : ℕ} {C : Catalog d} {plan : Config C initial phases} {ports : Ports w} {m : Memory w}

theorem WorkerInput.selectedStep_valid (I : WorkerInput o w) (entry : Run.RowStart plan ports cap m)
    (live : m ports.ordinal.val < m ports.rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start C ports (rowInput plan ports m entry.phase) = 0)
    (stop : (Directory.bound C ports (rowInput plan ports m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared C ports (rowInput plan ports m entry.phase) = I.memory) (i : p.step.Choice) :
    (I.selectedStep entry i).Valid plan ports cap m := by
  let G := grid o
  let x := rowInput plan ports m entry.phase
  let st := Directory.start C ports x
  let bound := Directory.bound C ports x
  let pub := Directory.words C ports entry.worker x
  let bank := Directory.prepared C ports x
  let cursor (j : ℕ) : Word w := j
  let tapes := List.ofFn (workerTapes o w i)
  let logs := (I.selected_run i).choose
  have hrun := (I.selected_run i).choose_spec.1
  have run : runSegment (RowStartTable entry).2 entry.fuel (some st) bank tapes = some logs := by
    have h := congrArg (fun T : ProgramTable w => runSegment T.2 I.fuel (some 0) I.memory tapes) installed
    change st = 0 at start
    change bank = I.memory at memory
    rw [fuel,start,memory]
    exact h.trans hrun
  refine ⟨entry.calendarPhase,live,rfl,⟨by simp [selectedStep,rowInput,writeMemory],
    entry.liveRow,entry.positiveFuel,run,?_⟩,entry.recipeCap,entry.dataCap⟩
  have hfit : o.motifCount < 2^w := stop ▸ bound.isLt
  have ha (j : ℕ) (hj : j<o.motifCount) : cursor j < bound := by
    change j%(2^w)<bound.val
    rw [Nat.mod_eq_of_lt (hj.trans hfit),stop]
    exact hj
  have hc : bound ≤ cursor o.motifCount := by
    change bound.val ≤ o.motifCount%(2^w)
    rw [Nat.mod_eq_of_lt hfit,stop]
  have advance (j : ℕ) (hj : j<o.motifCount) (mem : Memory w) (b : List Bool) (rep : Report w)
      (h : execute (RowStartTable entry).2 entry.fuel ((RowStartTable entry).2.start (cursor j)) mem b = some rep) :
      rep.result = some (cursor (j+1)) := by
    have hsame := congrArg (fun T : ProgramTable w => execute T.2 entry.fuel (T.2.start (cursor j)) mem b) installed
    have native := hsame.symm.trans h
    let a : Fin o.motifCount := ⟨j,hj⟩
    obtain ⟨hs,ht⟩ := I.addresses a
    have hsrc := hs.symm ▸ I.layout.sourceFits a
    have hdst := ht.symm ▸ I.layout.termFits a
    have inc := (TermWorker.Footprint.call G.block G.demandOrder.entries G.supplyOrder.entries I.addr
      (cursor j) mem entry.fuel b rep hsrc hdst native).1
    simpa only [cursor,Nat.cast_add,Nat.cast_one] using inc
  have enough : entry.fuel ≤ cap := by have h := entry.dataCap; omega
  change ValidTrace C entry.worker ports pub bound st bank logs
  have inv := entry.initialInv
  change entry.invariant st bank at inv
  change st = 0 at start
  rw [start] at run inv ⊢
  exact ordinalFrame entry.dataStep enough cursor ha hc advance 0 tapes bank logs
    (by simp [tapes]) entry.ready inv run

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceWorkerCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a semantic term from the physical workspace-framed selector -/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online
open DescriptorSpace BlockPlanner SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w cap : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

variable (I : WorkerInput o w) (script : Script) (L : DescriptorSpace.Layout) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity script.catalog) (pub 2)
local notation "H" => levelStart L 0

/-- The actual term-table call, including an arbitrary choice tape, writes
only above the six framing pointers. -/
theorem workerLow {m : Memory w} (entry : Run.RowStart script.plan pt cap m)
    (installed : RowStartTable entry = I.table)
    (stop : (Directory.bound script.catalog pt (rowInput script.plan pt m entry.phase)).val = o.motifCount)
    (apart : ∀ i, (pub 2).val+6 ≤ (I.layout.base i).val) :
    let x := rowInput script.plan pt m entry.phase
    let P := (RowStartTable entry).2
    ∀ cursor mem bs rep, cursor < Directory.bound script.catalog pt x →
      execute P cap (P.start cursor) mem bs = some rep →
      ∀ a < (pub 2).val+6, after mem rep.events a = mem a := by
  intro x P cursor mem bs rep live run
  have hi : cursor.val < o.motifCount := (Fin.lt_def.mp live).trans_eq stop
  let i : Fin o.motifCount := ⟨cursor.val,hi⟩
  have eqn : (i.val : Word w) = cursor := Fin.ofNat_val_eq_self _
  have same := congrArg (fun T : ProgramTable w => execute T.2 cap (T.2.start cursor) mem bs) installed
  have native := same.symm.trans run
  rw [← eqn] at native
  let G := grid o
  obtain ⟨hs,ht⟩ := I.addresses i
  have writes := (TermWorker.Footprint.call G.block G.demandOrder.entries G.supplyOrder.entries I.addr
    (i.val : Word w) mem cap bs rep (hs.symm ▸ I.layout.sourceFits i) (ht.symm ▸ I.layout.termFits i) native).2.2
  rw [ht] at writes
  intro a ha
  exact after_outside mem writes (fun hw => (not_lt_of_ge ((apart i).trans hw.1)) ha)

theorem workerBanks {m : Memory w} (entry : Run.RowStart script.plan pt cap m)
    (installed : RowStartTable entry = I.table)
    (stop : (Directory.bound script.catalog pt (rowInput script.plan pt m entry.phase)).val = o.motifCount)
    (apart : ∀ i, (pub 2).val+6 ≤ (I.layout.base i).val) :
    let x := rowInput script.plan pt m entry.phase
    OnlineWorkspace.WorkerBanks pub entry.worker (Directory.words script.catalog pt entry.worker x)
      (Directory.bound script.catalog pt x) cap entry.invariant := by
  intro x cursor mem bs rep _ live bank run
  apply bank.preserve
  intro s
  apply workerLow I script pub entry installed stop apart cursor mem bs rep live run
  exact (Nat.mod_le _ _).trans_lt (Nat.add_lt_add_left ((Nat.mod_le _ _).trans_lt s.isLt) _)

theorem selected_writes (term : p.step.Choice) (placement : ∀ i, H ≤ (I.layout.base i).val) :
    Writes (H ≤ ·) (eventLog (I.selected_run term).choose) := by
  let G := grid o
  exact (TermWorker.Footprint.segment G.block G.demandOrder.entries G.supplyOrder.entries I.layout I.addr
    I.addresses (fun _ => True) (H ≤ ·) (fun _ _ _ _ => trivial) (fun _ => trivial)
    (fun i _ lo _ => (placement i).trans lo) 0 I.fuel I.memory (List.ofFn (workerTapes o w term))
    (I.selected_run term).choose (by simp) (I.selected_run term).choose_spec.1).2

/-- Every accepting run through the Fin-11 selector reaches exactly one
mathematical term. The selected prefix retains every framing report and the
computed continuation memory. -/
noncomputable def WorkerInput.workspaceSelectorCut {m : Memory w} (entry : Run.RowStart script.plan pt cap m)
    (controls : Run.ControlBounds script.plan cap (w := w)) (state : Word w)
    (tag : m (pt).tag.val = LiveStageLink.tagWord w (calendarIndex script.size script.size))
    (live : m (pt).ordinal.val < m (pt).rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start script.catalog pt (rowInput script.plan pt m entry.phase) = 0)
    (stop : (Directory.bound script.catalog pt (rowInput script.plan pt m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared script.catalog pt (rowInput script.plan pt m entry.phase) = I.memory)
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base) (fit : H < 2^w)
    (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (room : (m (pt).ordinal.val).val < directoryRows L) (placement : ∀ i, H ≤ (I.layout.base i).val) :
    BranchSegments.Cut (OnlineWorkspace.program script.plan pub) (cap+24) (some state) m p.step.Choice := by
  have stable := SourceBankFrame.preparation_stable script L (pub 2) hg hb fit m entry.phase room
  have prepared := stable.installed bank (preparation script.plan pt m entry.phase).length
  rw [List.take_length,(preparation_effect script.plan pt state m entry.phase).2] at prepared
  have low : (pub 2).val+6 ≤ H := by
    simp only [hb,levelStart,levelsBase,Nat.zero_mul,Nat.add_zero,directoryBase,plannerTag,frameBase]
    omega
  have valid := I.selectedStep_valid entry live installed fuel start stop memory
  apply OnlineWorkspace.selectorCut script.plan pub controls tag entry live (stable.banks bank) prepared
    (workerBanks I script pub entry installed stop (fun i => low.trans (placement i))) (I.selectedStep entry)
    valid ?_ ?_ o.motifCount ?_ ?_
  · intro term
    exact (SourceBankFrame.row_stable script L (pub 2) hg hb fit m _ _ room (valid term).input (valid term).source
      (selected_writes I L term placement)).banks bank
  · intro s hs hp hw hfuel
    have x := hs.input.trans (congrArg (rowInput script.plan pt m) hp)
    have same : sourceTable script.catalog pt s.row = I.table := by
      let installedAt (j : Fin script.size) : ProgramTable w :=
        ⟨_,((script.catalog j).table.instantiate w
          (Directory.words script.catalog pt j (rowInput script.plan pt m entry.phase))).program⟩
      have eqn := (congrArg installedAt hw).trans installed
      simpa only [sourceTable,x] using eqn
    obtain ⟨_,term,he,_⟩ := I.validRow_unique s.row hs.source same (hfuel.trans fuel)
      (x ▸ start) (x ▸ stop) (by simpa only [Directory.Row.dataMemory,x] using memory)
    exact ⟨term,he⟩
  · exact fun _ => List.length_ofFn
  · intro i j h
    exact I.termEquiv.injective (Subtype.ext (List.ofFn_inj.mp h))

section Endpoints

variable {m : Memory w} (entry : Run.RowStart script.plan (OnlineWorkspace.ports (C := script.catalog) pub) cap m)
    (controls : Run.ControlBounds script.plan cap (w := w)) (state : Word w)
    (tag : m (OnlineWorkspace.ports (C := script.catalog) pub).tag.val = LiveStageLink.tagWord w (calendarIndex script.size script.size))
    (live : m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val < m (OnlineWorkspace.ports (C := script.catalog) pub).rows.val) (installed : RowStartTable entry = I.table)
    (fuel : entry.fuel = I.fuel) (start : Directory.start script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = 0)
    (stop : (Directory.bound script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase)).val = o.motifCount)
    (memory : Directory.prepared script.catalog (OnlineWorkspace.ports (C := script.catalog) pub) (rowInput script.plan (OnlineWorkspace.ports (C := script.catalog) pub) m entry.phase) = I.memory)
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (room : (m (OnlineWorkspace.ports (C := script.catalog) pub).ordinal.val).val < directoryRows L) (placement : ∀ i, levelStart L 0 ≤ (I.layout.base i).val)
local notation "cut" => I.workspaceSelectorCut script L pub entry controls state tag live installed fuel
  start stop memory hg hb fit bank room placement
local notation "row" => I.selectedStep entry

@[simp] theorem WorkerInput.workspaceSelectorCut_bits (i : p.step.Choice) :
    ((cut).part i).bits = rowChoices ((row) i).row := rfl

@[simp] theorem WorkerInput.workspaceSelectorCut_state (i : p.step.Choice) :
    ((cut).part i).state = some 0 :=
  ((OnlineWorkspace.framed_effect (pub 2) m (rowLog script.plan pt m entry.phase ((row) i).row) (some state)).1).trans
    (row_effect script.plan pt m entry.phase ((row) i).row rfl
      (I.selectedStep_valid entry live installed fuel start stop memory i).source state).2

@[simp] theorem WorkerInput.workspaceSelectorCut_memory (i : p.step.Choice) :
    ((cut).part i).memory = post script.catalog script.size pt ((row) i).row :=
  ((OnlineWorkspace.framed_effect (pub 2) m (rowLog script.plan pt m entry.phase ((row) i).row) (some state)).2.1).trans
    (row_effect script.plan pt m entry.phase ((row) i).row rfl
      (I.selectedStep_valid entry live installed fuel start stop memory i).source state).1

end Endpoints
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationTerminalLink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The fixed eleven-operand terminal controller for compressed pairs

The entry word zero starts the descriptor bootstrap unconditionally. Every
continuation returns the marker one and writes its worker ordinal and full
persistent word into the terminal header. Thus an ordinary zero returned by
a worker is a valid local cursor. An accepting worker advances to the next
worker with local state zero, except at the final vertex stage, where it
accepts the whole terminal program.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalLink

open BurstRAM PrivateRAM LiveProgram
open scoped Fin.CommRing

variable {r w : ℕ}

/-- Address of the first of the 32 terminal-header words in the pair workspace. -/
def header (pub : Fin 11 → Word w) : Word w :=
  let radix := BinaryOp.shiftLeft.eval 1 (pub 7)
  pub 2 + radix*radix-32

end PairSimulation.TerminalLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTerminalPrefixWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Live terminal-prefix instruction table

The terminal header is recovered from the workspace and size exponent in the
eleven public operands. Every active call takes its width and prefix table
heads from that header, advances one arc, and returns the successor ordinal.
The closing call publishes the role-table displacement and accepts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TerminalPrefix.Worker

open BurstRAM BurstRAM.PrivateRAM CompressorRecords
open scoped Fin.CommRing

variable {w : ℕ}

/-- Terminal header at the high end of the pair workspace. -/
abbrev header (pub : Fin 11 → Word w) : Word w := TerminalLink.header pub

def read (m : Memory w) (addr : Word w) := Event.read addr (m addr.val)

def pre (pub : Fin 11 → Word w) (m : Memory w) : List (Event w) :=
  List.replicate 11 .tick ++ [read m (header pub + 8), .tick]

/-- Report for arc ordinal i. It writes the current total into that arc's prefix cell, adds the
arc width, and returns the next ordinal. -/
def activeReport (pub : Fin 11 → Word w) (i : Word w) (m : Memory w) : Report w :=
  let h := header pub
  let width := m (h + 9).val + i
  let dst := m (h + 11).val + i
  let total := m (h + 12).val
  ⟨pre pub m ++ [.tick, .tick, read m (h + 9), .tick, read m width, .tick, .tick,
    read m (h + 11), .tick, .tick, .tick, read m (h + 12), .write dst total, .tick,
    .write (h + 12) (total + m width.val), .tick], some (i + 1)⟩

/-- Final prefix report that adds the accumulated terminal width to the DFS row count, stores
the role-table displacement, and accepts. -/
def closeReport (pub : Fin 11 → Word w) (_i : Word w) (m : Memory w) : Report w :=
  let h := header pub
  ⟨pre pub m ++ [.tick, .tick, read m (h + 5), .tick, .tick, read m (h + 12),
    .tick, .tick, .tick, .write (h + 14) (m (h + 5).val + m (h + 12).val)], none⟩

@[simp] theorem active_result (pub : Fin 11 → Word w) (i : Word w) (m : Memory w) :
    (activeReport pub i m).result = some (i + 1) := rfl

@[simp] theorem close_result (pub : Fin 11 → Word w) (i : Word w) (m : Memory w) :
    (closeReport pub i m).result = none := rfl

end PairSimulation.TerminalPrefix.Worker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WordExpression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting descriptor address expressions directly on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.WordExpression

open IntegerMultiplication Code Carry Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
open StackInterpreter CompressorRecords PhaseRecipe
noncomputable section

/-- Simulate any of the ten fixed-width arithmetic and bitwise opcodes, including
the native conventions for zero division and shifts beyond the word width. -/
theorem binary_program (op : BinaryOp) :
    ∃ operate : Operands → Bits.Word, Poly operate ∧ ∀ {w : ℕ} (a b : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),
      operate (wordBits a,wordBits b) = wordBits (op.eval a b) := by
  let K := TapeWord.wordKernel op
  let bank (q : Operands) := pack (TapeWord.operandStacks K.lhs K.rhs q.1 q.2)
  have bp : Poly bank := by
    apply pack_poly
    intro i
    by_cases h : i=K.lhs
    · simpa only [TapeWord.operandStacks,h,ite_true, if_true] using (Easy.fst (X:=Bits.Word) (Y:=Bits.Word)).poly
    · by_cases h' : i=K.rhs
      · simpa only [TapeWord.operandStacks,ite_eq_right h,ite_eq_left h'] using (Easy.snd (X:=Bits.Word) (Y:=Bits.Word)).poly
      · simpa only [TapeWord.operandStacks,ite_eq_right h,ite_eq_right h'] using (Code.Poly.const (X:=Operands) ([] : Bits.Word))
  let start (q : Operands) : Snapshot K.Q := (⟨K.entry⟩,bank q)
  have sp : Poly start := (Code.Poly.const (Label.mk K.entry)).pair bp
  let result (q : Operands) := _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.run K.code (tally (ticks q),start q)
  have rp : Poly result := (ticks_poly.pair sp).compose (run_poly K.code)
  refine ⟨fun q => get K.out (result q).2,rp.sndCompose.compose (get_easy K.out).poly,?_⟩
  intro w a b
  obtain ⟨j,exit,t,hj,exec,halt,out,_⟩ := K.run a b
  have ok := run_at_halt exec halt (ticks (wordBits a,wordBits b)) (by simpa only [ticks,length_wordBits] using hj)
  change get K.out (_root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.run K.code _).2 = _
  rw [ok,get_pack,out]

end
end OAI.Computability.MultitapeWeakETH.WordExpression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HiddenLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Addressing both ends of an absorbed wire in the parsed bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords ShrinkHistoryRows NetworkKernel PairSimulation ShrinkHiddenSlots NativeGrid
open NearSquareRoot.InterchangeAffineMask
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (hits)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (firstOr)
open scoped Classical Fin.CommRing
noncomputable section

/-- An ID hit returns the specified payload whenever all entries with that ID agree. -/
theorem fetch_at {E : Type} {w : ℕ} (num : E → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (field : E → Bits.Word) (es : List E) (e : E)
    (member : e ∈ es) (agrees : ∀ d ∈ es, num d = num e → field d = field e) :
    fetch (wordBits (num e),es.map (wordBits ∘ num),es.map field) = field e := by
  unfold fetch
  change lookup ((wordBits (num e),zipFair [] [] (es.map (wordBits ∘ num),es.map field)),[]) = _
  rw [fair]
  induction es with
  | nil => cases member
  | cons j js ih =>
    simp only [List.map_cons,Function.comp_apply,lookup_cons]
    by_cases eq : num e = num j
    · have yes : eqWord (wordBits (num e),wordBits (num j)) = true := by simp [eq]
      rw [yes,Bool.cond_true]
      exact agrees _ List.mem_cons_self eq.symm
    · have no : eqWord (wordBits (num e),wordBits (num j)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact Fin.val_ne_of_ne eq (by simpa only [value_native] using (eqWord_true _ _).mp h)
      rw [no,Bool.cond_false]
      exact ih ((List.mem_cons.mp member).resolve_left (fun h => eq (congrArg num h)))
        (fun d hd => agrees d (List.mem_cons_of_mem _ hd))

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifPorts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized selector sequences on the incident supply wires -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP MotifSelector StackInterpreter
open scoped Classical
noncomputable section

variable {J E : Type} [DecidableEq J] [Fintype E] (G : Supply J E) (j : J)

/-- Local endpoint coordinates keep the two directions of a loop distinct. -/
abbrev Port := {e // j=G.src e} ⊕ {e // j=G.dst e}

def edge : Port G j → E := Sum.elim Subtype.val Subtype.val

def endpoint {I : E → Type} (x : Half G I j) : ∀ p : Port G j, I (edge G j p)
  | .inl e => x.1 e.val e.prop
  | .inr e => x.2 e.val e.prop

def anchorPort : Port G j :=
  if h : j=G.src (G.anchor j) then .inl ⟨_,h⟩ else
    .inr ⟨_,((G.anchor_incident j).resolve_left fun e => h e.symm).symm⟩

omit [Fintype E] in
theorem endpoint_anchor {A : Type} (x : Half G (fun _ => A) j) :
    endpoint G j x (anchorPort G j) = MotifEntry.anchor G j x := by
  unfold MotifEntry.anchor anchorPort
  split <;> rfl

/-- The encoded arrays agree exactly when every incident endpoint agrees with the
specified anchor on every copy, as required by the mathematical entry reader. -/
theorem consistent_iff {u a : ℕ} (t : Half G (fun _ => Fin u → _root_.OAI.Computability.VPVNP.MotifSelector.Word a) j) :
    MotifEntry.consistent G j t = true ↔
    ∀ p : Port G j, (List.ofFn fun i => Label.mk (endpoint G j t p i)) =
      (List.ofFn fun i => Label.mk (endpoint G j t (anchorPort G j) i)) := by
  rw [endpoint_anchor]
  simp only [MotifEntry.consistent,decide_eq_true_eq,List.ofFn_inj]
  constructor
  · intro ok p
    apply funext; intro i
    apply Label.ext
    cases p with
    | inl e => exact (dite_eq_left e.prop ▸ (ok e.val).1) i
    | inr e => exact (dite_eq_left e.prop ▸ (ok e.val).2) i
  · intro same e
    constructor
    · split <;> rename_i h
      · exact fun i => congrArg Label.val (congrFun (same (.inl ⟨e,h⟩)) i)
      · trivial
    · split <;> rename_i h
      · exact fun i => congrArg Label.val (congrFun (same (.inr ⟨e,h⟩)) i)
      · trivial

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifSupply
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the selector and synchronization phase of a local motif map -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector
open scoped Classical
noncomputable section

variable {J E : Type} [DecidableEq J] [Fintype E] (G : Supply J E) (j : J)

def supplyInput {a u : ℕ} (v : E → ℕ) (x : Half G (fun e => Fin (v e+u*a) → Bool) j) : SupplyInput :=
  (bank (fun p : Port G j => (List.ofFn (endpoint G j x p),tally (v (edge G j p)))),tally u)

def columnTags (a : ℕ) (p : Port G j) (q : SupplyInput) :=
  tags a (fetch ([],[]) p q.1,q.2)

theorem columnTags_poly (a : ℕ) (p : Port G j) : Poly (columnTags G j a p) :=
  ((Easy.fst.poly.compose (fetch_poly ([],[]) p)).pair Easy.snd.poly).compose (tags_poly a)

theorem columnTags_eq {a u : ℕ} (v : E → ℕ) (x : Half G (fun e => Fin (v e+u*a) → Bool) j) (p : Port G j) :
    columnTags G j a p (supplyInput G j v x) = List.ofFn fun i =>
      Label.mk (endpoint G j (mapHalf G (fun _ => MotifEntry.readTag) x) p i) := by
  simp only [columnTags,supplyInput,fetch_bank,tags_eq]
  cases p <;> rfl

variable (a : ℕ)
  {S : Type}
  [Fintype S]
  (table : List S)
  (code : S ↪ _root_.OAI.Computability.VPVNP.MotifSelector.Word a)

def synchronized (q : SupplyInput) : Bool :=
  decide (∀ p : Port G j, columnTags G j a p q = columnTags G j a (anchorPort G j) q)

theorem synchronized_poly : Poly (synchronized G j a) := by
  have eqs (p : Port G j) := ((columnTags_poly G j a p).pair (columnTags_poly G j a (anchorPort G j))).compose (listEq_poly _)
  convert all_poly _ eqs using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  apply Bool.eq_iff_iff.mpr
  simp [synchronized]

def selectors (q : SupplyInput) : Option (List (Label S)) :=
  bif synchronized G j a q then decodeTags table code (columnTags G j a (anchorPort G j) q) else none

theorem selectors_poly : Poly (selectors G j a table code) :=
  Poly.choose (synchronized_poly G j a) ((columnTags_poly G j a (anchorPort G j)).compose (decodeTags_poly table code)) (Code.Poly.const _)

omit [Fintype S] in
theorem selectors_eq {u : ℕ} (v : E → ℕ) (x : Half G (fun e => Fin (v e+u*a) → Bool) j) :
    let t := mapHalf G (fun _ => MotifEntry.readTag) x
    selectors G j a table code (supplyInput G j v x) =
      if MotifEntry.consistent G j t then (MotifEntry.selectors? table code (MotifEntry.anchor G j t)).map
        (fun seq => List.ofFn fun i => Label.mk (seq i)) else none := by
  intro t
  have check : synchronized G j a (supplyInput G j v x) = MotifEntry.consistent G j t := by
    apply Bool.eq_iff_iff.mpr
    simp only [synchronized,decide_eq_true_eq,columnTags_eq]
    exact (consistent_iff G j t).symm
  simp only [selectors,check,columnTags_eq,endpoint_anchor,decodeTags_eq]
  cases MotifEntry.consistent G j t <;> rfl

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reconstructing both finite coordinates of a motif lookup -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector
open scoped Classical
noncomputable section

variable {D J : Type} (src dst : D → J) (j : J)

variable [Fintype D] [DecidableEq J]

variable {E S : Type} [Fintype E] [Fintype S] (G : Supply J E) (w : S → E → ℕ)

def supply (s : S) (q : Argument (S:=S)) : Label (Half G (fun e => _root_.OAI.Computability.VPVNP.MotifSelector.Word (w s e)) j) :=
  ⟨assemble G.src G.dst j (fun p =>
    let field := fetch ([],[]) p q.1.1.1
    let payload := (cutLists field.swap).1
    (read (w s (edge G j p)) (payload,start w (edge G j p) (q.1.2,q.2))).val)⟩

theorem supply_poly (s : S) : Poly (supply j G w s) := by
  apply assemble_poly
  intro p
  have bank : Poly (fun q : Argument (S:=S) => q.1.1.1) := by fun_prop
  have field := bank.compose (fetch_poly (([] : Bits.Word),([] : Tally)) p)
  have payload := field.compose ((easy_cut Easy.exchange).fstCompose.poly)
  have pos := ((show Poly (fun q : Argument (S:=S) => q.1.2) by fun_prop).pair Easy.snd.poly).compose (start_poly w (edge G j p))
  exact (payload.pair pos).compose (read_poly _)

omit [Fintype S] in
theorem supply_eq {u bits : ℕ} (seq : Fin u → S) (v : E → ℕ) (x : Half G (fun e => Fin (v e+u*bits) → Bool) j)
    (i : Fin u) (s : S) :
    (supply j G w s ((supplyInput G j v x,List.ofFn fun l => Label.mk (seq l)),tally i.val)).val =
      mapHalf G (fun e y => MotifEntry.fieldIndex (MotifEntry.payloadBits y) (MotifEntry.offset (fun l => w (seq l) e) i) (w s e)) x := by
  apply Prod.ext <;> funext e he <;>
    simp only [supply,assemble,supplyInput,fetch_bank,endpoint,edge,Sum.elim_inl,Sum.elim_inr,cutLists,
      Prod.swap,tally_length,truncate,start_eq,read_eq,mapHalf]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A fixed polynomial-time tape program for the grouped motif lookup -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP MotifSelector StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

variable {D J E S V : Type}
  [Fintype D]
  [DecidableEq J]
  [Fintype E]
  [Fintype S]
  [Fintype V]
  (src dst : D → J)
  (G : Supply J E)
  (a : D → ℕ)
  (w : S → E → ℕ)
  (j : J)
  (lookup : ∀ s, MotifDemandPadding.HalfBits src dst a j → Half G (fun e => _root_.OAI.Computability.VPVNP.MotifSelector.Word (w s e)) j → V)

def name (s : S) (q : Position S) : Label V :=
  ⟨lookup s (demand src dst j a (q.1.1.1.1,q.2)).val
    (supply j G w s ((q.1.1.1.2,q.1.2),q.2)).val⟩

theorem name_poly (s : S) : Poly (name src dst G a w j lookup s) := by
  have demandQ : Poly (fun q : Position S => (q.1.1.1.1,q.2)) := by fun_prop
  have supplyQ : Poly (fun q : Position S => ((q.1.1.1.2,q.1.2),q.2)) := by fun_prop
  exact ((demandQ.compose (demand_poly src dst j a)).pair (supplyQ.compose (supply_poly j G w s))).compose
    (Easy.finite (fun p => Label.mk (lookup s p.1.val p.2.val))).poly

variable (s₀ : S)
  {bits : ℕ}
  (table : List S)
  (code : S ↪ _root_.OAI.Computability.VPVNP.MotifSelector.Word bits)

def selectedName (q : Position S) :=
  name src dst G a w j lookup (Iter.pick (Label.mk s₀) (q.1.2,q.2)).val q

theorem selectedName_poly : Poly (selectedName src dst G a w j lookup s₀) := by
  have index : Poly (fun q : Position S => (q.1.2,q.2)) := by fun_prop
  exact select_poly _ (index.compose (Iter.facile (Label.mk s₀)).poly) _ (name_poly src dst G a w j lookup) _ (name_poly src dst G a w j lookup s₀)

def emit (q : Ready S) :=
  bif totals w (q.1.2,q.2) then
    some ((Iter.lineup q.1.1.2.2).map fun i => selectedName src dst G a w j lookup s₀ (q,i)) else none

theorem emit_poly : Poly (emit src dst G a w j lookup s₀) := by
  have test : Poly (fun q : Ready S => (q.1.2,q.2)) := by fun_prop
  have num : Poly (fun q : Ready S => q.1.1.2.2) := by fun_prop
  have rows := (Poly.identity.pair (num.compose Iter.poly_line)).compose
    (Poly.push ((([],([],[])),[]),[]) [] (selectedName_poly src dst G a w j lookup s₀))
  exact Poly.choose (test.compose (totals_poly w)) (rows.compose Easy.some.poly) (Code.Poly.const _)

/-- The tapes contain incident demand bits, incident supply fields and their low payload
lengths, the copy count, and the declared payload lengths on all supply edges. -/
def entry (q : MapInput) := (selectors G j bits table code q.1.2).bind
  (fun seq => emit src dst G a w j lookup s₀ (q,seq))

theorem entry_poly : Poly (entry src dst G a w j lookup s₀ table code) := by
  have sq : Poly (fun q : MapInput => q.1.2) := by fun_prop
  exact bind_poly [] (sq.compose (selectors_poly G j bits table code)) (emit_poly src dst G a w j lookup s₀)

variable {u : ℕ} (b : D → ℕ) (v : E → ℕ) (d : MotifEntry.DemandBits src dst b j)
  (x : Half G (fun e => Fin (v e+u*bits) → Bool) j)

def mapInput : MapInput :=
  ((bank (fun p : Ends src dst j => match p with
    | .inl e => List.ofFn (d.1 e.val e.prop)
    | .inr e => List.ofFn (d.2 e.val e.prop)),supplyInput G j v x),bank (fun e => tally (v e)))

omit [Fintype S] [Fintype V] in
theorem name_eq (seq : Fin u → S) (i : Fin u) :
    selectedName src dst G a w j lookup s₀ ((mapInput src dst G j b v d x,List.ofFn fun l => Label.mk (seq l)),tally i.val) =
      Label.mk (lookup (seq i) (MotifEntry.demandFields src dst a i j d)
        (mapHalf G (fun e y => MotifEntry.fieldIndex (MotifEntry.payloadBits y)
          (MotifEntry.offset (fun l => w (seq l) e) i) (w (seq i) e)) x)) := by
  let q : Position S := ((mapInput src dst G j b v d x,List.ofFn fun l => Label.mk (seq l)),tally i.val)
  have idx : Iter.pick (Label.mk s₀) (q.1.2,q.2) = Label.mk (seq i) :=
    Iter.entry (fun l : Fin u => Label.mk (seq l)) i (Label.mk s₀)
  refine (congrArg (fun s : Label S => name src dst G a w j lookup s.val q) idx).trans ?_
  change Label.mk (lookup (seq i) (demand src dst j a (demandInput src dst j d i)).val
    (supply j G w (seq i) ((supplyInput G j v x,List.ofFn fun l => Label.mk (seq l)),tally i.val)).val) = _
  rw [demand_eq,supply_eq]

omit [Fintype S] [Fintype V] in
theorem entry_eq (F : ∀ s j, MotifDemandPadding.HalfBits src dst a j → Half G (fun e => _root_.OAI.Computability.VPVNP.MotifSelector.Word (w s e)) j → V) :
    entry src dst G a w j (fun s => F s j) s₀ table code (mapInput src dst G j b v d x) =
      (MotifEntry.run src dst a b G w F table code v j d x).1.map (List.map Label.mk) := by
  rw [MotifEntry.run_value]
  let t := mapHalf G (fun _ => MotifEntry.readTag) x
  have stages := selectors_eq G j bits table code v x
  unfold entry
  rw [show (mapInput src dst G j b v d x).1.2 = supplyInput G j v x by rfl,stages]
  unfold MotifEntry.describe MotifEntry.labels MotifEntry.indices
  by_cases ok : MotifEntry.consistent G j t = true
  · simp only [show MotifEntry.consistent G j (mapHalf G (fun _ => MotifEntry.readTag) x) = true from ok,ite_true, if_true]
    cases h : MotifEntry.selectors? table code (MotifEntry.anchor G j t) with
    | none => simp only [Option.map_none,Option.bind_none]
    | some seq =>
      dsimp only [t] at h
      simp only [Option.map_some,Option.bind_some]
      unfold emit MotifEntry.extract
      have cost := totals_eq w seq v
      change (bif totals w (bank (fun e => tally (v e)),_) then _ else _) = _
      rw [cost]
      by_cases good : ∀ e, v e = totalWidth w seq e
      · rw [ite_eq_left good,decide_eq_true good]
        simp only [Bool.cond_true,Option.map_some,Option.some.injEq]
        change (Iter.lineup (tally u)).map _ = _
        simp only [Iter.lined,List.map_ofFn,Function.comp_def]
        exact congrArg List.ofFn (funext (name_eq src dst G a w j (fun s => F s j) s₀ b v d x seq))
      · rw [ite_eq_right good,decide_eq_false good]
        rfl
  · simp only [show ¬ MotifEntry.consistent G j (mapHalf G (fun _ => MotifEntry.readTag) x) = true from ok,
      Bool.false_eq_true,ite_false, if_false,Option.map_none,Option.bind_none]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Choosing the same finite demand-grid point as the VP/VNP kernel -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector MotifBlocks MotifGrid MotifConversion
open _root_.OAI.Computability.MultitapeWeakETH.MotifFields (covers_poly)
open scoped Classical
noncomputable section

variable {k J D E : Type} [Field k] [Fintype J] [Fintype D] [Fintype E]
  {a b : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H') (hp : ∀ i, 0 < p i)

/-- Scanning the fixed demand grid in its original order preserves the chosen table
entry even if several grid points cover the current demand vector. -/
theorem grid_poly : Poly (fun xs : Widths => Label.mk (demandGrid B hp (raw xs))) := by
  let good (xs : Widths) (z : D → ℚ) := decide (∀ i, MotifAdmission.coversCoordinate p (raw xs) i (z i) = true)
  let t := B.grid.demands
  let points : List t := t.toList.attach.map fun z => ⟨z.val, Finset.mem_toList.mp z.prop⟩
  have order : points.map Subtype.val = t.toList := by simp [points,List.map_map,Function.comp_def]
  let zero : t := ⟨_,B.grid.zero_mem_demands⟩
  have scan (zs : List t) : Poly (fun xs => Label.mk ((zs.find? (fun z => good xs z.val)).getD zero)) := by
    induction zs with
    | nil => exact Code.Poly.const (X:=Widths) (Label.mk zero)
    | cons z zs ih =>
      convert Poly.choose (covers_poly p z.val) (Code.Poly.const (Label.mk z)) ih using 1
      all_goals try with_reducible_and_instances rfl
      funext xs
      change Label.mk (((z::zs).find? (fun y => good xs y.val)).getD zero) = bif good xs z.val then _ else _
      cases ok : good xs z.val <;> simp [List.find?,ok]
  convert scan points using 1
  all_goals try with_reducible_and_instances rfl
  funext xs
  apply Label.ext
  have chosen := selectGrid_eq B hp (raw xs)
  change t.toList.find? (good xs) = some (demandGrid B hp (raw xs)).val at chosen
  rw [← order,List.find?_map] at chosen
  cases cell : points.find? (fun z => good xs z.val) with
  | none =>
    change (points.find? (fun z => good xs z.val)).map Subtype.val = _ at chosen
    rw [cell] at chosen
    cases chosen
  | some z =>
    change (points.find? (fun z => good xs z.val)).map Subtype.val = _ at chosen
    rw [cell] at chosen
    exact Subtype.ext (Option.some.inj chosen).symm

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifFixed
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A bit-time interpreter for both fixed motif blocks -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifBlocks MotifGrid MotifConversion MotifSelector
open PairSimulation LocalHistory
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

variable {k J D E : Type} [Field k] [Fintype J] [Fintype D] [Fintype E] [DecidableEq J]
  {a b : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H') (hp : ∀ i, 0 < p i)

/-- The party and actual incident bit strings together with all demand and payload widths.
The evaluator computes the repetition count from the demand widths. -/
def fixedInput (I : EntryInput B) : FixedInput J :=
  let m := mapInput a b P I.party I.demand I.payload (MotifEntry.demandBits a b I.party I.demandBits)
    (mapHalf P (fun _ => MotifEntry.inputBits) I.supplyBits)
  (((bank (fun i => tally (I.demand i)),⟨I.party⟩),m.1.1), m.1.2.1,m.2)

local instance labels : Fintype (parameterData B).Entry := Fintype.ofFinite _

/-- One fixed polynomial program returns the ordered template label ordinals. The same
program handles all copy counts, parties, field widths and values of this block. -/
theorem fixed_program (number : (parameterData B).Entry → ℕ) :
    ∃ eval : FixedInput J → Option (List Tally), Poly eval ∧ ∀ I : EntryInput B,
      eval (fixedInput B I) =
        (runEntry B hp I.demand I.payload I.party (MotifEntry.demandBits a b I.party I.demandBits)
          (mapHalf P (fun _ => MotifEntry.inputBits) I.supplyBits)).1.map (List.map (tally ∘ number)) := by
  let z (xs : FixedInput J) := demandGrid B hp (raw xs.1.1.1)
  let j (xs : FixedInput J) := xs.1.1.2
  let fields (xs : FixedInput J) : MapInput :=
    ((xs.1.2,(xs.2.1,tally (repetitions B (raw xs.1.1.1)))),xs.2.2)
  let zero : Selector B := (⟨0,B.copyCount_pos⟩,fun _ => ⟨_,B.grid.zero_mem_supplies⟩)
  let atTable (z : B.grid.demands) (j : J) := entry a b P (baseDemand B z) (basePayload B) j
    (fun s => lookup B z s j) zero (selectorTable B) (selectorCode B)
  have width : Poly (fun xs : FixedInput J => xs.1.1.1) := by fun_prop
  have reps := width.compose (copies_poly p B.scale)
  have input : Poly fields := by
    have old : Poly (fun xs : FixedInput J => xs.1.2) := by fun_prop
    have newB : Poly (fun xs : FixedInput J => xs.2.1) := by fun_prop
    exact (old.pair (newB.pair reps)).pair (Easy.snd.compose Easy.snd).poly
  have per (z : B.grid.demands) (j : J) : Poly (fun xs => atTable z j (fields xs)) :=
    input.compose (entry_poly ..)
  have party (z : B.grid.demands) : Poly (fun xs => atTable z (j xs).val (fields xs)) :=
    select_poly j (by unfold j; fun_prop) _ (per z) _ (Code.Poly.const none)
  let names (xs : FixedInput J) := atTable (z xs) (j xs).val (fields xs)
  have run : Poly names := select_poly _ (width.compose (grid_poly B hp)) _ party _ (Code.Poly.const none)
  let numbers (ls : List (Label (parameterData B).Entry)) := ls.map fun l => tally (number l.val)
  have convertNames : Poly numbers := Poly.maps _ (Easy.finite _).poly
  have save := bind_poly [] run ((Easy.snd.poly.compose convertNames).compose Easy.some.poly)
  refine ⟨fun xs => (names xs).map numbers,?_,?_⟩
  · convert save using 1
    all_goals try with_reducible_and_instances rfl
    funext xs
    cases names xs <;> rfl
  intro I
  let d := MotifEntry.demandBits a b I.party I.demandBits
  let x := mapHalf P (fun _ => MotifEntry.inputBits) I.supplyBits
  have rawEq : raw (bank (fun i => tally (I.demand i))) = I.demand := by
    funext i
    simp only [raw,fetch_bank,tally_length]
  have grid : z (fixedInput B I) = demandGrid B hp I.demand := congrArg (demandGrid B hp) rawEq
  have data : fields (fixedInput B I) = mapInput a b P I.party I.demand I.payload d x := by
    dsimp only [fields,fixedInput,mapInput,supplyInput]
    rw [rawEq]
    rfl
  change ((atTable (z (fixedInput B I)) I.party (fields (fixedInput B I))).map numbers) = _
  rw [grid,data]
  have eqn := entry_eq a b P (baseDemand B (demandGrid B hp I.demand)) (basePayload B) I.party zero
    (selectorTable B) (selectorCode B) I.demand I.payload d x (lookup B (demandGrid B hp I.demand))
  rw [show atTable (demandGrid B hp I.demand) I.party (mapInput a b P I.party I.demand I.payload d x) =
    (runEntry B hp I.demand I.payload I.party d x).1.map (List.map Label.mk) from eqn]
  cases (runEntry B hp I.demand I.payload I.party d x).1 <;> simp [numbers,Function.comp_def]

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_MotifBuffers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling a motif argument from its numerical widths and operand ranges -/

namespace OAI.Computability.MultitapeWeakETH.MotifFields

open IntegerMultiplication Code VPVNP StackInterpreter MotifSelector MotifBlocks MotifConversion
open MotifGrid PairSimulation LocalHistory Carry Staff Strip
open scoped Classical
noncomputable section

variable {X k J D E : Type} [Codec X] [Field k] [Fintype J] [Fintype D] [Fintype E] [DecidableEq J]
  {a b : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
  (party : X → Label J) (demand : D → X → Tally) (payload : E → X → Tally)
  (readD : Bool × D → X × Tally → Bits.Word) (readS : Bool × E → X × Tally → Bits.Word)

def full (e : E) (x : X) := payload e x ++
  tally (repetitions B (fun d => (demand d x).length)*B.selectorBits)

def supplyBank (j : J) (x : X) := bank fun e : Port P j =>
  (readS (endId e) (x,full B demand payload (endId e).2 x),payload (endId e).2 x)

def bufferInput (x : X) : FixedInput J :=
  (((bank (fun d => demand d x),party x),demandBank (a:=a) (b:=b) demand readD (party x).val x),
    supplyBank B demand payload readS (party x).val x,bank (fun e => payload e x))

variable (pp : Poly party) (dp : ∀ e, Poly (demand e)) (sp : ∀ e, Poly (payload e))
  (dr : ∀ e, Poly (readD e)) (sr : ∀ e, Poly (readS e))

include pp dp sp dr sr in
theorem bufferInput_poly : Poly (bufferInput B party demand payload readD readS) := by
  have dw := bank_poly demand dp
  have copies := dw.compose (copies_poly p B.scale)
  have r : Poly (fun x => tally (repetitions B (fun d => (demand d x).length))) := by
    convert copies using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    congr 2
    funext e
    simp only [raw,fetch_bank]
  let reg : Regime X := ⟨size,send,Dom.base _⟩
  have r' : Realizes reg (fun x => repetitions B (fun d => (demand d x).length)) := r
  have extent (e : E) : Poly (full B demand payload e) := (sp e).app (r'.times (Realizes.fix B.selectorBits))
  have ds (j : J) : Poly (demandBank (a:=a) (b:=b) demand readD j) := bank_poly _ fun e =>
    (Poly.identity.pair (dp (endId e).2)).compose (dr (endId e))
  have ss (j : J) : Poly (supplyBank B demand payload readS j) := bank_poly _ fun e =>
    (((Poly.identity.pair (extent (endId e).2)).compose (sr (endId e))).pair (sp (endId e).2))
  exact (((dw.pair pp).pair (select_poly party pp _ ds _ (Code.Poly.const []))).pair
    ((select_poly party pp _ ss _ (Code.Poly.const [])).pair (bank_poly payload sp)))

omit [Codec X] in
/-- The readback contract for each incident operand includes all selector bits above
the supply payload. The same input format accommodates refresh and shrinking. -/
theorem bufferInput_eq (x : X) (I : EntryInput B) (pj : party x = ⟨I.party⟩)
    (width : ∀ e, demand e x = tally (I.demand e)) (pay : ∀ e, payload e x = tally (I.payload e))
    (outD : ∀ e (h : I.party=a e), readD (false,e) (x,tally (I.demand e)) =
      List.ofFn (MotifEntry.inputBits (I.demandBits.1 e h)))
    (inD : ∀ e (h : I.party=b e), readD (true,e) (x,tally (I.demand e)) =
      List.ofFn (MotifEntry.inputBits (I.demandBits.2 e h)))
    (outS : ∀ e (h : I.party=P.src e), readS (false,e) (x,tally (supplyWidths B I.demand I.payload e)) =
      List.ofFn (MotifEntry.inputBits (I.supplyBits.1 e h)))
    (inS : ∀ e (h : I.party=P.dst e), readS (true,e) (x,tally (supplyWidths B I.demand I.payload e)) =
      List.ofFn (MotifEntry.inputBits (I.supplyBits.2 e h))) :
    bufferInput B party demand payload readD readS x = fixedInput B I := by
  have extEq (e : E) : full B demand payload e x = tally (supplyWidths B I.demand I.payload e) := by
    simp only [full,pay,width,tally_length]
    rw [← recover_tally (_ ++ _)]
    simp only [List.length_append,tally_length]
    rfl
  unfold bufferInput
  rw [pj]
  simp only [fixedInput,mapInput,supplyInput,demandBank,supplyBank,width,pay,extEq]
  congr 2
  · apply congrArg (bank (I:=Ends a b I.party) (A:=Bits.Word))
    funext e
    cases e with
    | inl e => exact outD e.val e.prop
    | inr e => exact inD e.val e.prop
  · apply congrArg (bank (I:=Port P I.party) (A:=Bits.Word × Tally))
    funext e
    cases e with
    | inl e => exact Prod.ext (outS e.val e.prop) rfl
    | inr e => exact Prod.ext (inS e.val e.prop) rfl

end
end OAI.Computability.MultitapeWeakETH.MotifFields
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NamedPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A bit-tape implementation of the private old-child packet memory -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM BurstRAM.PrivateRAM PairSimulation NodeArguments
open NativeGrid TerminalWords
open scoped Fin.CommRing
noncomputable section

/-- Memory words are bit values. Child frames begin at the node ordinal times
a common positive stride; the frame contents are the supplied, variable-size packets. -/
theorem cell_program :
    ∃ read : Input → Bool, Poly read ∧ ∀ {w : ℕ} (bank : Bank) (stride node : ℕ) (bs : Bits.Word),
      let A : Arena := ⟨0,stride⟩
      let P : Packet := ⟨node,bs⟩
      let mem (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := PrivateFields.bitValue w (read ((bank,wordBits (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),wordBits addr))
      stride < 2^w → bs.length ≤ stride → node*stride + bs.length ≤ 2^w →
      ShrinkHidden.fetch (wordBits (node : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),bank) = bs →
      P.Fits A w 0 ∧ P.Stored A (DFS.scratch 0 mem) := by
  obtain ⟨div,dc,dv⟩ := WordExpression.binary_program .div
  obtain ⟨mod,mc,mv⟩ := WordExpression.binary_program .mod
  let args (q : Input) := (q.2,q.1.2)
  let read (q : Input) := OperandSpan.cell (ShrinkHidden.fetch (div (args q),q.1.1),mod (args q))
  have ap : Poly args := (Easy.snd.pair (Easy.fst.compose Easy.snd)).poly
  have cp : Poly read := ((((ap.compose dc).pair (Easy.fst.compose Easy.fst).poly).compose ShrinkHidden.fetch_poly).pair
    (ap.compose mc)).compose OperandSpan.cell_poly
  refine ⟨read,cp,?_⟩
  intro w bank stride node bs A P mem sf len space found
  have base : A.base node = node*stride := Nat.zero_add _
  refine ⟨⟨Nat.zero_le _,len,base.symm ▸ space⟩,?_⟩
  intro i
  have bi : i.val < bs.length := i.isLt
  have si : i.val < stride := bi.trans_le len
  have positive := Nat.zero_lt_of_lt si
  let addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w := ((node*stride+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  have number : addr.val = node*stride+i.val := Fin.val_cast_of_lt ((Nat.add_lt_add_left bi _).trans_le space)
  have quo : BinaryOp.div.eval addr (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = (node : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    change Fin.ofNat _ (addr.val/(stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val) = _
    rw [number,Fin.val_cast_of_lt sf,Nat.mul_comm node stride,Nat.mul_add_div positive,Nat.div_eq_of_lt si,Nat.add_zero]
    rfl
  have rem : BinaryOp.mod.eval addr (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    change Fin.ofNat _ (addr.val%(stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val) = _
    rw [number,Fin.val_cast_of_lt sf,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt si]
    rfl
  change rawScratch (DFS.scratch 0 mem) ((A.base node+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = PrivateFields.bitValue w bs[i.val]
  rw [base]
  apply congrArg (PrivateFields.bitValue w)
  change OperandSpan.cell (ShrinkHidden.fetch (div (wordBits addr,wordBits (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),bank),
    mod (wordBits addr,wordBits (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) = _
  rw [dv,mv,quo,rem,found]
  simp only [OperandSpan.cell,capped,value_native,Fin.val_cast_of_lt (si.trans sf),ruler_length,
    Nat.min_eq_left bi.le,Iter.search _ _ _ bi]

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PlacedMemory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The private memory containing a placement fiber's independent child packets -/

namespace OAI.Computability.MultitapeWeakETH.NamedPackets

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (ordinalWord)
open scoped Classical Fin.CommRing
noncomputable section

variable {a g : ℕ} {U : Type} (X : State a g) (place : X.network.Site → U) (v : U)
  (o : Order {u // v = place u}) (h : Placed place X.network.Half v)

def placedBank (w : ℕ) : Bank :=
  (List.ofFn (fun j => wordBits ((((siteOrder X).entries.symm (o.entries j).val).val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),
    List.ofFn (fun j => packed X (o.entries j).val (h _ (o.entries j).prop)))

theorem fetch_placed {w : ℕ} (room : (siteOrder X).length ≤ 2^w)
    (u : X.network.Site) (hu : v = place u) :
    ShrinkHidden.fetch (wordBits ((((siteOrder X).entries.symm u).val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),
      placedBank X place v o h w) = packed X u (h u hu) := by
  let j := o.entries.symm ⟨u,hu⟩
  let ord (j : Fin o.length) := (siteOrder X).entries.symm (o.entries j).val
  let num (j : Fin o.length) := ((ord j).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  let field (j : Fin o.length) := packed X (o.entries j).val (h _ (o.entries j).prop)
  have inject : Function.Injective num := by
    intro x y eqn
    have same := congrArg Fin.val eqn
    change ((ord x).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val = ((ord y).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val at same
    rw [Fin.val_cast_of_lt ((ord x).isLt.trans_le room),Fin.val_cast_of_lt ((ord y).isLt.trans_le room)] at same
    exact o.entries.injective (Subtype.ext ((siteOrder X).entries.symm.injective (Fin.ext same)))
  have read := ShrinkHidden.fetch_at num field (List.finRange o.length) j (List.mem_finRange j)
    (fun d _ eqn => congrArg field (inject eqn))
  have atJ : o.entries j = ⟨u,hu⟩ := o.entries.apply_symm_apply _
  have result : field j = packed X u (h u hu) :=
    congrArg (fun z : {x // v = place x} => packed X z.val (h z.val z.prop)) atJ
  simpa only [placedBank,List.ofFn_eq_map,Function.comp_def,num,ord,field,atJ] using read.trans result

/-- A single polynomial bit reader realizes the native private packet contract
for every child in the fiber, with row addressing by the original state ordinal. -/
theorem placed_memory :
    ∃ read : Input → Bool, Poly read ∧ ∀ {a g w : ℕ} {U : Type} (X : State a g)
      (place : X.network.Site → U) (v : U) (o : Order {u // v = place u})
      (h : Placed place X.network.Half v) (stride : ℕ),
      let bank := placedBank X place v o h w
      let mem (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := PrivateFields.bitValue w (read ((bank,wordBits (stride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),wordBits addr))
      (siteOrder X).length ≤ 2^w → stride < 2^w → (siteOrder X).length*stride ≤ 2^w →
      (∀ u (hu : v = place u), (packed X u (h u hu)).length ≤ stride) →
      ∀ u (hu : v = place u),
        let P := Packet.mk ((siteOrder X).entries.symm u).val (packed X u (h u hu))
        P.Fits ⟨0,stride⟩ w 0 ∧ P.Stored ⟨0,stride⟩ (DFS.scratch 0 mem) := by
  obtain ⟨read,cost,run⟩ := cell_program
  refine ⟨read,cost,?_⟩
  intro a g w U X place v o h stride bank mem room sf space width u hu P
  have length := width u hu
  have enough := Nat.mul_le_mul_right stride ((siteOrder X).entries.symm u).isLt
  rw [Nat.succ_mul] at enough
  exact run bank stride _ _ sf length ((Nat.add_le_add_left length _).trans (enough.trans space))
    (fetch_placed X place v o h room u hu)

end
end OAI.Computability.MultitapeWeakETH.NamedPackets
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the two observations and the unused outgoing bit at each switch offset -/

namespace OAI.Computability.MultitapeWeakETH.PackedSwitches

open IntegerMultiplication Code CNFNetwork CNFNetwork.SyntaxProgram CNFNetwork.SiteCheck
open NearSquareRoot.Benes VPVNP Compression
noncomputable section

variable {m a g l : ℕ} (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
variable (v : site m g) (h : (state stages a g l).network.Half v)

def physicalColumn : Column :=
  let keys (i : Fin (m+2)) := key (g+l) t (stages i).1 (stages i).2
  ((keys v.1,keys ((finRotate _).symm v.1)),(tally g,tally l,laneBytes v.2),
    splitPacket (tally (2^l),PairSimulation.NodeArguments.packed (state stages a g l) v h))

end
end OAI.Computability.MultitapeWeakETH.PackedSwitches
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SwitchFactor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering an original factor's Boolean value from its physical switch rows -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor

open Algorithms.SubexponentialSAT IntegerMultiplication Code NearSquareRoot NearSquareRoot.Benes
open VPVNP Compression PackedSwitches SyntaxProgram SiteCheck
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (Context)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (formulaContext)
open scoped Classical
noncomputable section

variable {n m a g r : ℕ} (F : SAT.CNF (Fin n)) (fit : Fintype.card (Site F) ≤ 2^(g+r)) (wd : SAT.WidthAtMost 3 F)
  (stages : Fin (m+2) → Bool × ℕ) (t : RawTable) (ha : 2 ≤ 2^a)
  (repr : RawRepresents (exchange F fit wd) t) (bound : ∀ i, (stages i).2 < g+(r+2))
  (v : site m g) (h : (state stages a g (r+2)).network.Half v)

def physicalInput : Input :=
  (formulaContext (g+r) F,decide (v.1=0),physicalColumn stages t v h)

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.SwitchFactor
end


