-- Prove2me | Definitions.hex_91.hex_20.Def_OAIQ684E029
-- name    : OAIQ684E029
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:18:47.527096+00:00
-- url     : https://prove2.me/theorems/9120b2a5-d57f-5aa0-a20d-af64a7317c46
-- title:
--   Definitions bundle OAIQ684E029 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 581 declarations of OpenAI's Lean: 318 definitions, 14 inductive types or structures and 249 theorems. The definitions and types are `OAI.Computability.VPVNP.BurstRAM.Correct`, `OAI.Computability.VPVNP.BurstRAM.Guessed`, `OAI.Computability.VPVNP.BurstRAM.LocalSegment`, `OAI.Computability.VPVNP.BurstRAM.branchPaths`, `OAI.Computability.VPVNP.CompressorRecords.ABWidths.visit`, `OAI.Computability.VPVNP.CompressorRecords.BaseOutput.visit`, `OAI.Computability.VPVNP.CompressorRecords.BlockDataHeads.values`, `OAI.Computability.VPVNP.CompressorRecords.BlockDataHeads.visits`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.initial`, `OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.initialScalars`, `OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.Fields.shrink`, `OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.Published`, `OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.producingRole`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.phase`, `OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script.plan`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.allocationShape`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.block`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.initial`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.layout`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.refresh`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.script`, `OAI.Computability.VPVNP.CompressorRecords.BlockProgram.shrink`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.abInputs`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.intersections`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.intervals`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.subdivisionSum`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.surviving`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.survivingHeads`, `OAI.Computability.VPVNP.CompressorRecords.BlockSlices.visits`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Cut`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.memory`, `OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.state`, `OAI.Computability.VPVNP.CompressorRecords.BundleGather.Fixed.visit`, `OAI.Computability.VPVNP.CompressorRecords.BundlePrefixRAM.visit`, `OAI.Computability.VPVNP.CompressorRecords.BundleRAM.visit`, `OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter.visit`, `OAI.Computability.VPVNP.CompressorRecords.Controller.closing`, `OAI.Computability.VPVNP.CompressorRecords.Controller.config` and 292 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `VPVNP_CompressorBlockDataHeads`, `VPVNP_CompressorBlockHeaderPlan`, `VPVNP_CompressorBlockMetadata`, `VPVNP_CompressorBlockMetadataPackets`, `VPVNP_CompressorBlockProgram`, `VPVNP_CompressorBlockSlices`, `VPVNP_CompressorBranchSegments`, `VPVNP_CompressorBundleFixedGather`, `VPVNP_CompressorChoiceGrid`, `VPVNP_CompressorChoiceGridStage`, `VPVNP_CompressorChoicePreparation`, `VPVNP_CompressorChoiceRAM`, `VPVNP_CompressorChoiceRoot`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorFlatRowOperands`, `VPVNP_CompressorFlatRowWorker`, `VPVNP_CompressorFlowRebase`, `VPVNP_CompressorGreedyLevelPlan`, `VPVNP_CompressorLevelCounts`, `VPVNP_CompressorOnlineWorkerInversion`, `VPVNP_CompressorOnlineWorkerSegment`, `VPVNP_CompressorPayloadCall`, `VPVNP_CompressorPayloadWrite`, `VPVNP_CompressorRecordChoices`, `VPVNP_CompressorRecordFrame`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordGreedyInit`, `VPVNP_CompressorRecordRefreshBaseOutput`, `VPVNP_CompressorRecordRefreshDemandScan`, `VPVNP_CompressorRecordRefreshExpanderROM`, `VPVNP_CompressorRecordRefreshNewSlots`, `VPVNP_CompressorRecordRefreshSupplyScan`, `VPVNP_CompressorRecordTermScores`, `VPVNP_CompressorRecordsABWidths`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsBundlePrefixRAM`, `VPVNP_CompressorRecordsBundleRAM`, `VPVNP_CompressorRecordsBundleWidthScatter`, `VPVNP_CompressorRecordsController`, `VPVNP_CompressorRecordsDemandRAM`, `VPVNP_CompressorRecordsDirectory`, `VPVNP_CompressorRecordsLevelCalendar`, `VPVNP_CompressorRecordsLevelFields`, `VPVNP_CompressorRecordsOnline`, `VPVNP_CompressorRecordsOnlineWorkspace`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsPortRankRAM`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSchedule`, `VPVNP_CompressorRecordsSelectedScore`, `VPVNP_CompressorRecordsWorkspace`, `VPVNP_CompressorRefreshBlockPlan`, `VPVNP_CompressorRefreshLevelRecipe`, `VPVNP_CompressorSelectedTerms`, `VPVNP_CompressorShrinkABSliceRecipe`, `VPVNP_CompressorShrinkBlockInputs`, `VPVNP_CompressorShrinkBundlePlan`, `VPVNP_CompressorShrinkDemandGatherCall`, `VPVNP_CompressorShrinkMotifAbsolute`, `VPVNP_CompressorShrinkResidentOwners`, `VPVNP_CompressorShrinkResidentsPlan`, `VPVNP_CompressorShrinkSelectedPlan`, `VPVNP_CompressorShrinkTermRecipe`, `VPVNP_CompressorSourceBankFrame`, `VPVNP_CompressorSourceTransport`, `VPVNP_CompressorSourceWalk`, `VPVNP_CompressorSurvivingNative`, `VPVNP_CompressorTermWorker`, `VPVNP_CompressorTermWorkerFuel`, `VPVNP_CompressorTermWorkerRecipe`, `VPVNP_CompressorTermWorkerRun`, `VPVNP_CompressorWorkspaceBranchCut`, `VPVNP_LiveCountedStage`, `VPVNP_LiveEvaluatorRAM`, `VPVNP_LiveHeaderBounded`, `VPVNP_LiveHeaderProtectedCore`, `VPVNP_LiveStageLinkPaths`, `VPVNP_LiveStageLinkRun`, `VPVNP_LiveStageOperands`, `VPVNP_MotifAdmission`, `VPVNP_PrimedCounterCallPaths`, `VPVNP_PrimedCounterGuessFlow`, `VPVNP_PrimedCounterGuessWord`, `VPVNP_PrimedCounterKernel`, `VPVNP_PrimedCounterKernelExact`, `VPVNP_PrimedCounterRename`, `VPVNP_PrimedCounterRenameRun`, `VPVNP_PrimedScheduleRAM`, `VPVNP_PrimedStackRAMNodeRun`, `VPVNP_RAMChain`, `VPVNP_RAMExecution`, `VPVNP_ShrinkFieldBounds`, `VPVNP_SlotDemandEnergy`.
--
--   **Imports.** It imports the bundles `OAIQ684E003` and `OAIQ684E004` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ684E005`; the statements `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.capacity_eq` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.mate_footprint`.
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
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3d.hex_a0.Def_OAIQ684E004

section
-- module Solutions.OAIQ684.VPVNP_RAMExecution
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded executions of burst RAM calls

The genuine interpreter follows a supplied sequence of binary choices and
answers external reads from memory. A processor in Lemma 10.1 instead guesses
each answer. The two executions agree exactly when all reads in its local
transcript have their prescribed values. Binary choices are retained even when
their two continuations coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- Every reported read equals the external word at its address after all preceding writes in
the trace. -/
def Correct (m : Memory w) (events : List (Event w)) : Prop :=
  match events with
  | [] => True
  | .read a v :: es => v = m a.val ∧ Correct m es
  | e :: es => Correct (update m e) es

/-- Local call execution. Each external read guesses an arbitrary word. -/
inductive Guessed (P : Program w C) : ℕ → C → List (Event w) → Option (Word w) → Prop
  | done {f c r} (h : P.step c = .finish r) : Guessed P (f + 1) c [] r
  | step {f c c' es r} (h : P.step c = .localStep c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.tick :: es) r
  | branch {f c next b es r} (h : P.step c = .branch next) (tail : Guessed P f (next b) es r) :
      Guessed P (f + 1) c (.choice b :: es) r
  | read {f c a next v es r} (h : P.step c = .read a next) (tail : Guessed P f (next v) es r) :
      Guessed P (f + 1) c (.read a v :: es) r
  | write {f c a v c' es r} (h : P.step c = .write a v c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.write a v :: es) r

theorem Guessed.to_execute {P : Program w C} {f c es r} (h : Guessed P f c es r)
    {m : Memory w} (hm : Correct m es) :
    execute P f c m (choiceBits es) = some ⟨es, r⟩ := by
  induction h generalizing m with
  | done h => simp [execute, h, choiceBits]
  | step h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | branch h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | read h _ ih =>
    obtain ⟨rfl, hc⟩ := hm
    simp [execute, h, choiceBits, ih hc, Report.prepend]
  | write h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩

theorem execute_spec {P : Program w C} {f c m bits} {r : Report w}
    (h : execute P f c m bits = some r) :
    Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  induction f generalizing c m bits r with
  | zero => simp [execute] at h
  | succ f ih =>
    cases hs : P.step c with
    | reject => simp [execute, hs] at h
    | finish result =>
      by_cases hb : bits = []
      · subst bits
        simp [execute, hs] at h
        subst r
        exact ⟨.done hs, trivial, rfl⟩
      · simp [execute, hs, hb] at h
    | localStep next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.step hs hg, hm, hb⟩
    | branch next =>
      cases bits with
      | nil => simp [execute, hs] at h
      | cons b bits =>
        simp only [execute, hs, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨hg, hm, hb⟩ := ih ht
        exact ⟨.branch hs hg, hm, congrArg (b :: ·) hb⟩
    | read a next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.read hs hg, ⟨rfl, hm⟩, hb⟩
    | write a v next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.write hs hg, hm, hb⟩

/-- Correct read guesses leave one transcript per path of binary choices. -/
theorem execute_iff {P : Program w C} {f c m bits} {r : Report w} :
    execute P f c m bits = some r ↔
      Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hg, hm, rfl⟩
  exact hg.to_execute hm

theorem Guessed.length_lt {P : Program w C} {f c es r} (h : Guessed P f c es r) :
    es.length < f := by
  induction h <;> simp_all

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem probes_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedyInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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


/-- External writes of the packed output words, starting at the supplied cursor. -/
def writeRow (m : Memory w) (dest : Word w) : List (Word w) → Memory w
  | [] => m
  | v :: vs => writeRow (writeMemory m dest v) (dest + 1) vs

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMChain
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive calls with reset private memory and persistent external memory

A path is specified by its list of actual binary choices in each call. The
native run computes reads and addresses itself. A local replay uses the
reported values. Read consistency over the concatenated event log identifies
the two descriptions of a path, including when branches yield identical states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

theorem correct_append (m : Memory w) (es fs : List (Event w)) :
    Correct m (es ++ fs) ↔ Correct m es ∧ Correct (after m es) fs := by
  induction es generalizing m with
  | nil => simp [Correct, after]
  | cons e es ih => cases e <;> simp [Correct, after, update, ih, and_assoc]

/-- The local processor validates the sequence of calls using their reported
read answers, propagating the returned persistent word. -/
def LocalSegment (P : Program w C) (fuel : ℕ) : Option (Word w) → List (Report w) → Prop
  | _, [] => True
  | none, _ :: _ => False
  | some state, r :: rest =>
    Guessed P fuel (P.start state) r.events r.result ∧ LocalSegment P fuel r.result rest

/-- Extract one list of actual binary branch choices from each call report, in call order. -/
def branchPaths (rs : List (Report w)) : List (List Bool) := rs.map (fun r => choiceBits r.events)

theorem endState_append (s : Option (Word w)) (rs ts : List (Report w)) :
    endState s (rs ++ ts) = endState (endState s rs) ts := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => simpa [endState] using ih r.result

theorem runSegment_iff (P : Program w C) (fuel : ℕ) (s : Option (Word w)) (m : Memory w)
    (bits : List (List Bool)) (rs : List (Report w)) :
    runSegment P fuel s m bits = some rs ↔
      LocalSegment P fuel s rs ∧ Correct m (eventLog rs) ∧ branchPaths rs = bits := by
  induction bits generalizing rs s m with
  | nil => cases rs <;> simp [runSegment, LocalSegment, eventLog, Correct, branchPaths]
  | cons bs bits ih =>
    cases s with
    | none =>
      cases rs <;> simp [runSegment, LocalSegment, branchPaths]
    | some s =>
      cases h : execute P fuel (P.start s) m bs with
      | none =>
        cases rs with
        | nil => simp [runSegment, h, branchPaths]
        | cons r rs =>
          simp only [runSegment, h, reduceCtorEq, LocalSegment,
            eventLog, List.flatMap_cons, correct_append, branchPaths, List.map_cons,
            List.cons.injEq, false_iff]
          rintro ⟨⟨hg, _⟩, ⟨hm, _⟩, hb, _⟩
          have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
          rw [h] at hr
          contradiction
      | some t =>
        have ht := execute_spec h
        cases rs with
        | nil =>
          simp [runSegment, h, branchPaths, Option.map_eq_some_iff]
        | cons r rs =>
          simp only [runSegment, h, Option.map_eq_some_iff,
            List.cons.injEq, LocalSegment, eventLog,
            List.flatMap_cons, correct_append, branchPaths, List.map_cons]
          constructor
          · rintro ⟨l, hl, rfl, rfl⟩
            obtain ⟨hL, hM, hB⟩ := (ih _ _ _).mp hl
            exact ⟨⟨ht.1, hL⟩, ⟨ht.2.1, hM⟩, ht.2.2, hB⟩
          · rintro ⟨⟨hg, hL⟩, ⟨hm, hM⟩, hb, hB⟩
            have hr := (execute_iff (r := r) (P := P) (c := P.start s)).mpr ⟨hg, hm, hb⟩
            have he : t = r := Option.some.inj (h.symm.trans hr)
            subst r
            exact ⟨rs, (ih _ _ _).mpr ⟨hL, hM, hB⟩, rfl, rfl⟩

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandEnergy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the packed demand wires

The first inequality of §7.2 charges every actual wire exactly once. In a
thick–thick bundle the old payloads are concatenated and divided as evenly
as possible among its assigned motifs. Each remaining wire retains its old
width in the CD demand of its motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Concatenation uses at most the number of bundled wires times the maximum old width. -/
theorem bundleWidth_le (hc : 2 ≤ c) (w : Arc V H Tag L d c → ℕ) {W : ℕ}
    (hw : ∀ a, w a ≤ W) (b : Site V Tag L × Fin d) :
    P.bundleWidth w b ≤ (2 ^ c * d / 4) * W := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun a : {a : P.ThickWire // a.1.1 = b} ↦ fun _ ↦ hw a.1.1)
  simpa [bundleWidth, P.card_thick_fiber hc] using h

/-- The individual AB pieces are no wider than the largest old wire. -/
theorem abWidth_le (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering)
    (w : Arc V H Tag L d c → ℕ) {W : ℕ} (hw : ∀ a, w a ≤ W) (m : P.Motif) :
    P.abWidth number w m ≤ W := by
  let b := P.bundleWidth w (P.bundle m)
  let q := pieceCount d c
  have hq : 0 < q := (pieces_arithmetic hc hd).2
  have hk : 2 ^ c * d / 4 ≤ q := by dsimp [q]; rw [(pieces_arithmetic hc hd).1]; omega
  have hb : b ≤ W * q := (P.bundleWidth_le hc w hw _).trans
    ((Nat.mul_le_mul_right W hk).trans_eq (Nat.mul_comm q W))
  change splitWidth b q _ ≤ W
  unfold splitWidth
  split_ifs with h
  · apply (Nat.div_lt_iff_lt_mul hq).mpr
    refine lt_of_le_of_ne hb ?_
    rintro he
    simp [he] at h
  · exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hb)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageLinkRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing a linked native stage

The dispatcher adds one external read per call. Within the selected component,
registers, private memory, the persistent word and all branches have their
ordinary meanings. Transferring an accepting exit adds one external write.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {d r k w : ℕ} {pcs : Fin d → ℕ}
variable (T : (s : Fin d) → Template (pcs s) r k) (next : Fin d → Option (Fin d))
variable (pub : Fin k → Word w) (addr : Word w)

theorem update_reg (small : Fin r → Word w) (a t v x : Word w) (j : Fin r) :
    Function.update (withExtras small a t v) (reg j) x = withExtras (Function.update small j x) a t v := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    by_cases h : i = j
    · subst i; simp [withExtras, reg]
    · simp [withExtras, reg, Function.update, h]
  | right i =>
    have h : i.natAdd r ≠ j.castAdd 3 := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    simp [withExtras, reg, Function.update, h]

theorem update_extra (small : Fin r → Word w) (a t v x : Word w) (j : Fin 3) :
    Function.update (withExtras small a t v) (j.natAdd r) x =
      withExtras small (if j = 0 then x else a) (if j = 1 then x else t) (if j = 2 then x else v) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have h : i.castAdd 3 ≠ j.natAdd r := by intro hh; have := congrArg Fin.val hh; simp at this; omega
    simp [withExtras, Function.update, h]
  | right i => fin_cases i <;> fin_cases j <;> simp [withExtras, extraRegs, Function.update]

/-- Embed an arbitrary component configuration at its own relocated program counter. -/
def embedConfig (s : Fin d) (addr tag tmp : Word w) (c : Config w (pcs s) r) : Config w (codeSize pcs) (r+3) :=
  ⟨bodyPC pcs s c.pc, c.persistent, withExtras c.reg addr tag tmp, c.privateMem⟩

def mapAction {A B : Type*} (f : A → B) : CallAction w A → CallAction w B
  | .localStep c => .localStep (f c)
  | .branch q => .branch (f ∘ q)
  | .read a q => .read a (f ∘ q)
  | .write a v c => .write a v (f c)
  | .finish s => .finish s
  | .reject => .reject

theorem body_step (s : Fin d) (tag tmp : Word w) (c : Config w (pcs s) r)
    (h : ((T s).instantiate w pub).code c.pc ≠ .accept ∨ next s = none) :
    (machine T next pub addr).program.step (embedConfig s addr tag tmp c) =
      mapAction (embedConfig s addr tag tmp) (((T s).instantiate w pub).program.step c) := by
  change ((machine T next pub addr).code (bodyPC pcs s c.pc)).run (publicData pub addr) _ = _
  rw [code_body]
  change (bodyInstr s (next s) _).run _ _ = mapAction _ ((((T s).instantiate w pub).code c.pc).run pub c)
  generalize heq : ((T s).instantiate w pub).code c.pc = op at h ⊢
  cases op <;> simp only [bodyInstr, mapAction, Instr.run, embedConfig, Config.put, Config.store,
    withExtras_reg, update_reg, publicData, Fin.snoc_castSucc, Function.comp_def]
  all_goals first | rfl | (split <;> rfl) | (congr 1; funext b; cases b <;> rfl) | (rcases h with h | h <;> simp_all)

/-- Overhead at an accepting exit that transfers to another stage. -/
def transferEvents (addr : Word w) (dest : Fin d) : List (Event w) := [.tick, .write addr (tagWord w dest), .tick]

/-- On an accepting exit with a successor, append the stage transfer events and return cursor
zero. In other cases retain the component report. -/
def exitReport (next : Fin d → Option (Fin d)) (addr : Word w) (s : Fin d) (rep : Report w) : Report w :=
  match rep.result, next s with
  | none, some dest => ⟨rep.events ++ transferEvents addr dest, some 0⟩
  | _, _ => rep

theorem exitReport_prepend (s : Fin d) (rep : Report w) (ev : Event w) :
    exitReport next addr s (rep.prepend ev) = (exitReport next addr s rep).prepend ev := by
  cases rep with | mk es val => cases val <;> cases h : next s <;> simp [exitReport, Report.prepend, h]

/-- An exact native report includes one final dispatch in addition to its events. -/
def boundedExit (next : Fin d → Option (Fin d)) (addr : Word w) (s : Fin d) (fuel : ℕ)
    (rep : Report w) : Option (Report w) :=
  let out := exitReport next addr s rep
  if out.events.length < fuel then some out else none

theorem bind_prepend (s : Fin d) (f : ℕ) (ev : Event w) (rep : Option (Report w)) :
    (rep.bind (boundedExit next addr s f)).map (Report.prepend ev) =
      (rep.map (Report.prepend ev)).bind (boundedExit next addr s (f+1)) := by
  cases rep with
  | none => rfl
  | some r =>
    simp only [Option.bind_some, Option.map_some, boundedExit]
    rw [exitReport_prepend]
    simp only [Report.prepend, List.length_cons, Nat.add_lt_add_iff_right]
    split <;> rfl

theorem addr_ne_tmp : addrReg r ≠ tmpReg r := by
  intro h; have hh := congrArg Fin.val h; dsimp [addrReg, tmpReg] at hh; omega

theorem body_transfer (s dest : Fin d) (tag tmp : Word w) (c : Config w (pcs s) r)
    (ha : ((T s).instantiate w pub).code c.pc = .accept) (hd : next s = some dest)
    (fuel : ℕ) (m : Memory w) (bits : List Bool) :
    execute (machine T next pub addr).program fuel (embedConfig s addr tag tmp c) m bits =
      (execute ((T s).instantiate w pub).program fuel c m bits).bind (boundedExit next addr s fuel) := by
  rcases fuel with _ | _ | _ | _ | fuel <;> cases bits <;>
    simp [execute, Machine.program, code_body, ha, hd, bodyInstr, Instr.run, Config.put, embedConfig,
      Function.update_of_ne addr_ne_tmp, boundedExit, exitReport, transferEvents, Report.prepend, tagWord]

/-- Exact finite-fuel semantics of a relocated component. In particular no
additional successful paths are admitted by increasing the caller's fuel. -/
theorem execute_body (s : Fin d) (tag tmp : Word w) (fuel : ℕ) (c : Config w (pcs s) r)
    (m : Memory w) (bits : List Bool) :
    execute (machine T next pub addr).program fuel (embedConfig s addr tag tmp c) m bits =
      (execute ((T s).instantiate w pub).program fuel c m bits).bind (boundedExit next addr s fuel) := by
  induction fuel generalizing c m bits with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : ((T s).instantiate w pub).code c.pc ≠ .accept ∨ next s = none
    · rw [execute, body_step T next pub addr s tag tmp c h, execute]
      cases hs : ((T s).instantiate w pub).program.step c with
      | localStep c' => simp only [mapAction, ih]; exact bind_prepend ..
      | read a q => simp only [mapAction, Function.comp_apply, ih]; exact bind_prepend ..
      | write a v c' => simp only [mapAction, ih]; exact bind_prepend ..
      | branch q => cases bits <;> simp only [mapAction, Function.comp_apply, ih, Option.bind_none]
                    exact bind_prepend ..
      | reject => rfl
      | finish out =>
        have hout : out ≠ none ∨ next s = none := by
          rcases h with h | h
          · left; rintro rfl
            change ((((T s).instantiate w pub).code c.pc).run pub c) = _ at hs
            cases hi : ((T s).instantiate w pub).code c.pc <;> simp_all [Instr.run]
          · exact Or.inr h
        cases bits <;> cases out <;> cases hnext : next s <;>
          simp_all [mapAction, boundedExit, exitReport]
    · push Not at h
      obtain ⟨dest, hd⟩ := Option.ne_none_iff_exists'.mp h.2
      exact body_transfer T next pub addr s dest tag tmp c h.1 hd _ _ _

/-- The dispatch instructions before the first opcode of the chosen component. -/
def dispatchEvents (addr : Word w) (s : Fin d) : List (Event w) :=
  .tick :: .read addr (tagWord w s) :: List.replicate (2 * (s.val + 1)) .tick

/-- Prepend dispatch events to a component report, retaining its result. -/
def prependLog (es : List (Event w)) (rep : Report w) : Report w := ⟨es ++ rep.events, rep.result⟩

def control (pc : Fin (codeSize pcs)) (state addr tag tmp : Word w) : Config w (codeSize pcs) (r+3) :=
  ⟨pc, state, withExtras (fun _ => 0) addr tag tmp, fun _ => 0⟩

theorem update_addr (small : Fin r → Word w) (a t v x : Word w) :
    Function.update (withExtras small a t v) (addrReg r) x = withExtras small x t v := by
  simpa [addrReg, Fin.natAdd] using update_extra small a t v x (0 : Fin 3)

theorem update_tag (small : Fin r → Word w) (a t v x : Word w) :
    Function.update (withExtras small a t v) (tagReg r) x = withExtras small a x v := by
  simpa [tagReg, Fin.natAdd] using update_extra small a t v x (1 : Fin 3)

theorem update_tmp (small : Fin r → Word w) (a t v x : Word w) :
    Function.update (withExtras small a t v) (tmpReg r) x = withExtras small a t x := by
  simpa [tmpReg, Fin.natAdd] using update_extra small a t v x (2 : Fin 3)

theorem scan_pair (j : Fin d) (tag tmp st : Word w) (f : ℕ) (m : Memory w) (bits : List Bool) :
    let L := (machine T next pub addr).program
    let pc := if tag = tagWord w j then bodyPC pcs j (T j).entry else scan pcs j.succ
    execute L (f+2) (control (scan pcs j.castSucc) st addr tag tmp) m bits =
      (execute L f (control pc st addr tag (tagWord w j)) m bits).map (prependLog [.tick,.tick]) := by
  dsimp only
  simp only [execute, Machine.program, control, code_scan, Instr.run, Config.put,
    update_tmp, code_compareTag, withExtras_tmp, withExtras_tag, Option.map_map]
  rfl

theorem tagWord_injective (hfits : d ≤ 2^w) : Function.Injective (tagWord w (d := d)) := by
  intro i j he
  apply Fin.ext
  simpa [tagWord, Nat.mod_eq_of_lt (i.isLt.trans_le hfits), Nat.mod_eq_of_lt (j.isLt.trans_le hfits)]
    using congrArg Fin.val he

theorem scan_run (s : Fin d) (hfits : d ≤ 2^w) (st : Word w) (f : ℕ) (m : Memory w)
    (bits : List Bool) (u : ℕ) (j : Fin d) (hjs : j.val + u = s.val) (tmp : Word w) :
    let L := (machine T next pub addr).program
    execute L (f + 2 * (u + 1)) (control (scan pcs j.castSucc) st addr (tagWord w s) tmp) m bits =
      (execute L f (control (bodyPC pcs s (T s).entry) st addr (tagWord w s) (tagWord w s)) m bits).map
        (prependLog (List.replicate (2 * (u + 1)) .tick)) := by
  dsimp only
  induction u generalizing j tmp with
  | zero =>
    have h : j = s := Fin.ext (by omega)
    subst j
    simpa using scan_pair T next pub addr s (tagWord w s) tmp st f m bits
  | succ u ih =>
    have hj : j.val < s.val := by omega
    let j' : Fin d := ⟨j.val+1, by have := s.isLt; omega⟩
    have hneq : tagWord w s ≠ tagWord w j := fun he => (Fin.ne_of_gt hj) (tagWord_injective hfits he)
    rw [show f + 2 * (u + 1 + 1) = (f + 2 * (u + 1)) + 2 by omega,
      scan_pair, ite_eq_right hneq, show j.succ = j'.castSucc from rfl,
      ih j' (by dsimp [j']; omega), Option.map_map]
    congr 1

theorem control_start (st : Word w) :
    (machine T next pub addr).program.start st = control (boot pcs 0) st 0 0 0 := by
  change Config.mk _ _ (fun _ => 0) _ = Config.mk _ _ _ _
  congr 1
  funext i
  cases i using Fin.addCases with
  | left i => simp [withExtras]
  | right i => simp [withExtras, extraRegs]

/-- Native call semantics, with the tag read, every comparison tick and the
optional transition write displayed. `fuel` is the number of dispatches left
for the component and its optional handoff. -/
theorem execute_linked (s : Fin d) (hfits : d ≤ 2^w) (st : Word w) (fuel : ℕ) (m : Memory w)
    (htag : m addr.val = tagWord w s) (bits : List Bool) :
    let L := (machine T next pub addr).program
    let S := ((T s).instantiate w pub).program
    execute L (fuel + (dispatchEvents addr s).length) (L.start st) m bits =
      ((execute S fuel (S.start st) m bits).bind (boundedExit next addr s fuel)).map
        (prependLog (dispatchEvents addr s)) := by
  dsimp only
  rw [control_start]
  have hr := scan_run T next pub addr s hfits st fuel m bits s.val (⟨0, by have := s.isLt; omega⟩ : Fin d)
    (by simp) 0
  dsimp only at hr
  have he := execute_body T next pub addr s (tagWord w s) (tagWord w s) fuel
    (((T s).instantiate w pub).program.start st) m bits
  change execute _ _ (control (bodyPC pcs s (T s).entry) st addr (tagWord w s) (tagWord w s)) _ _ = _ at he
  simp only [dispatchEvents, List.length_cons, List.length_replicate, ← Nat.add_assoc]
  rw [execute]
  have hpub : (machine T next pub addr).publicData (Fin.last k) = addr := by
    change publicData pub addr (Fin.last k) = addr
    simp [publicData]
  simp only [control, Machine.program, code_boot0, Instr.run, Config.put, hpub,
    update_addr, execute, code_boot1, withExtras_addr, htag, update_tag]
  change (((execute (machine T next pub addr).program (fuel + 2 * (s.val + 1))
    (control (scan pcs 0) st addr (tagWord w s) 0) m bits).map (Report.prepend (.read addr (tagWord w s)))).map
    (Report.prepend .tick)) = ((execute ((T s).instantiate w pub).program fuel
      (((T s).instantiate w pub).program.start st) m bits).bind (boundedExit next addr s fuel)).map
      (prependLog (dispatchEvents addr s))
  have hzero : (⟨0, by have := s.isLt; omega⟩ : Fin d).castSucc = (0 : Fin (d+1)) := Fin.ext (by simp)
  rw [hzero] at hr
  rw [hr, he, Option.map_map, Option.map_map]
  rfl

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading a descriptor frame into native registers

The compressor's component templates have finite parameter banks. At call
entry a fixed prelude_ reads the bank from consecutive external words. The
relocated body executes each original public-word instruction as a register
copy, so repeated accesses to a parameter inside a long private computation
require no additional probes. The bank is a snapshot taken before the body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Frame

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

/-- Public-word instructions are the only instructions whose operation
changes. Component destinations never address a cached parameter. -/
def bodyCode : Instr w p r k → Instr w (PCs p k) (Regs r k) 1
  | .constant a v j => .constant (ordinary k a) v (bodyPC k j)
  | .publicWord a i j => .copy (ordinary k a) (cacheReg r i) (bodyPC k j)
  | .stateWord a j => .stateWord (ordinary k a) (bodyPC k j)
  | .copy a b j => .copy (ordinary k a) (ordinary k b) (bodyPC k j)
  | .binary op a b c j => .binary op (ordinary k a) (ordinary k b) (ordinary k c) (bodyPC k j)
  | .loadPrivate a b j => .loadPrivate (ordinary k a) (ordinary k b) (bodyPC k j)
  | .storePrivate a b j => .storePrivate (ordinary k a) (ordinary k b) (bodyPC k j)
  | .jumpEq a b y n => .jumpEq (ordinary k a) (ordinary k b) (bodyPC k y) (bodyPC k n)
  | .jumpLt a b y n => .jumpLt (ordinary k a) (ordinary k b) (bodyPC k y) (bodyPC k n)
  | .choose y n => .choose (bodyPC k y) (bodyPC k n)
  | .readExternal a b j => .readExternal (ordinary k a) (ordinary k b) (bodyPC k j)
  | .writeExternal a b j => .writeExternal (ordinary k a) (ordinary k b) (bodyPC k j)
  | .returnState a => .returnState (ordinary k a)
  | .accept => .accept
  | .reject => .reject

variable (T : Template p r k)

def code : (Fin k × Fin 4) ⊕ Fin p → Instr (literalWidth T) (PCs p k) (Regs r k) 1
  | .inl (j,0) => .publicWord (addressReg r k) 0 (prePC p j 1)
  | .inl (j,1) => .constant (cacheReg r j) (Fin.ofNat _ j.val) (prePC p j 2)
  | .inl (j,2) => .binary .add (cacheReg r j) (addressReg r k) (cacheReg r j) (prePC p j 3)
  | .inl (j,3) => .readExternal (cacheReg r j) (cacheReg r j) (nextPC T (j.val+1))
  | .inr j => bodyCode ((T.code j).resize _)

/-- A single fixed compiled template whose sole public word is the
address of the descriptor frame. An empty bank needs no prelude_. -/
def compile : Template (PCs p k) (Regs r k) 1 where
  literalWidth := literalWidth T
  entry := nextPC T 0
  code i := code T ((labels p k).symm i)

/-- Instantiate the compiled framed template with the external frame base as its public
operand. -/
def machine (base : Word w) := (compile T).instantiate w (fun _ ↦ base)

theorem code_0 (base : Word w) (j : Fin k) :
    (machine T base).code (prePC p j 0) = .publicWord (addressReg r k) 0 (prePC p j 1) := by
  simp [machine, compile, Template.instantiate, prePC, code, Instr.resize]

theorem code_1 (base : Word w) (j : Fin k) :
    (machine T base).code (prePC p j 1) = .constant (cacheReg r j) (j.val : Word w)
      (prePC p j 2) := by
  simp [machine, compile, Template.instantiate, prePC, code, Instr.resize, Nat.mod_eq_of_lt
    (literal_fits T j)]

theorem code_2 (base : Word w) (j : Fin k) :
    (machine T base).code (prePC p j 2) =
      .binary .add (cacheReg r j) (addressReg r k) (cacheReg r j) (prePC p j 3) := by
  simp [machine, compile, Template.instantiate, prePC, code, Instr.resize]

theorem code_3 (base : Word w) (j : Fin k) :
    (machine T base).code (prePC p j 3) =
      .readExternal (cacheReg r j) (cacheReg r j) (nextPC T (j.val+1)) := by
  simp [machine, compile, Template.instantiate, prePC, code, Instr.resize]

theorem code_body (base : Word w) (j : Fin p) :
    (machine T base).code (bodyPC k j) = bodyCode ((T.code j).resize w) := by
  simp only [machine, compile, Template.instantiate, bodyPC, Equiv.symm_apply_apply, code]
  have h (v : Word T.literalWidth) : v.val < 2^literalWidth T :=
    v.isLt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  generalize T.code j = op
  cases op <;> simp [Instr.resize, bodyCode, Nat.mod_eq_of_lt (h _)]

def registers (small : Fin r → Word w) (cache : Fin k → Word w) (addr : Word w) :
    Fin (Regs r k) → Word w := Fin.append small (Fin.snoc cache addr)

theorem update_cache (f : Fin r → Word w) (cache : Fin k → Word w) (addr : Word w)
    (i : Fin k) (v : Word w) :
    Function.update (registers f cache addr) (cacheReg r i) v = registers f
      (Function.update cache i v) addr := by
  unfold registers cacheReg
  rw [update_right]
  congr 1
  funext t
  cases t using Fin.lastCases with
  | last => simp [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
  | cast j => by_cases h : j = i <;> simp [Function.update, h]

theorem update_addr (f : Fin r → Word w) (cache : Fin k → Word w) (addr v : Word w) :
    Function.update (registers f cache addr) (addressReg r k) v = registers f cache v := by
  unfold registers addressReg
  rw [update_right]
  congr 1
  funext t
  cases t using Fin.lastCases with
  | last => simp
  | cast j => simp

def embed (cache : Fin k → Word w) (addr : Word w) (c : Config w p r) : Config w (PCs p k)
    (Regs r k) :=
  ⟨bodyPC k c.pc, c.persistent, registers c.reg cache addr, c.privateMem⟩

def mapAction {C D : Type*} (f : C → D) : CallAction w C → CallAction w D
  | .localStep c => .localStep (f c)
  | .branch g => .branch (f ∘ g)
  | .read a g => .read a (f ∘ g)
  | .write a v c => .write a v (f c)
  | .finish s => .finish s
  | .reject => .reject

theorem body_step (base addr : Word w) (pub : Fin k → Word w) (c : Config w p r) :
    (machine T base).program.step (embed pub addr c) =
      mapAction (embed pub addr) ((T.instantiate w pub).program.step c) := by
  change ((machine T base).code (bodyPC k c.pc)).run _ _ = mapAction _
    (((T.code c.pc).resize w).run pub c)
  rw [code_body]
  generalize (T.code c.pc).resize w = op
  cases op <;> simp only [bodyCode, Instr.run, embed, mapAction, Config.put, Config.store,
    registers,
    ordinary, cacheReg, Fin.append_left, Fin.append_right, Fin.snoc_castSucc, update_left,
      Function.comp_def]
  all_goals first | rfl | (split <;> rfl) | (congr 1; funext b; cases b <;> rfl)

/-- Within the relocated body, every finite-fuel execution is exactly the
original execution with its cached public data. This includes arbitrary
external writes (even to the frame), adaptive reads, and all choices. -/
theorem execute_body (base addr : Word w) (pub : Fin k → Word w) (fuel : ℕ) (c : Config w p r)
    (m : Memory w) (bs : List Bool) :
    execute (machine T base).program fuel (embed pub addr c) m bs =
      execute (T.instantiate w pub).program fuel c m bs := by
  induction fuel generalizing c m bs with
  | zero => rfl
  | succ fuel ih =>
    rw [execute, body_step, execute]
    cases hs : (T.instantiate w pub).program.step c <;> simp only [mapAction, Function.comp_apply]
    all_goals first | rfl | rw [ih] | (cases bs <;> simp [ih])

/-- The source machine's public bank is the external frame at call entry. -/
def data (base : Word w) (m : Memory w) : Fin k → Word w :=
  fun j ↦ m (base + (j.val : Word w)).val

def chunk (base : Word w) (m : Memory w) (j : ℕ) : List (Event w) :=
  let a := base + (j : Word w)
  [.tick,.tick,.tick,.read a (m a.val)]

/-- Chronological trace of the descriptor-frame loads starting at offset j. -/
def loadEvents (base : Word w) (m : Memory w) (j : ℕ) : ℕ → List (Event w)
  | 0 => []
  | n+1 => chunk base m j ++ loadEvents base m (j+1) n

/-- Each frame parameter adds one probe and three private ticks. The
continuation's report retains every branch bit and memory update. -/
theorem frame_cost (base : Word w) (m : Memory w) (j n : ℕ) (rep : Report w) :
    let out := LiveStageLink.prependLog (loadEvents base m j n) rep
    out.events.length = 4*n+rep.events.length ∧ out.probes = n+rep.probes ∧
      choiceBits out.events = choiceBits rep.events ∧ after m out.events = after m rep.events ∧
      out.result = rep.result := by
  induction n generalizing j with
  | zero => simp [LiveStageLink.prependLog, loadEvents]
  | succ n ih =>
    obtain ⟨hl,hp,hb,hm,hr⟩ := ih (j+1)
    dsimp only [LiveStageLink.prependLog] at *
    simp only [loadEvents, chunk, List.cons_append, List.nil_append, List.length_cons,
      Report.probes, countProbes, choiceBits] at *
    exact ⟨by omega, by omega, hb, hm, hr⟩

def control (atPC : Fin (PCs p k)) (c : Config w p r) (bank : Fin k → Word w)
    (addr : Word w) :
    Config w (PCs p k) (Regs r k) := ⟨atPC,c.persistent,registers c.reg bank addr,c.privateMem⟩

theorem exec_tick {P : Program w (Config w (PCs p k) (Regs r k))}
    {c c' : Config w (PCs p k) (Regs r k)} (hs : P.step c = .localStep c') (f : ℕ)
    (m : Memory w) (bs : List Bool) : execute P (f+1) c m bs =
      (execute P f c' m bs).map (Report.prepend .tick) := by simp only [execute, hs]

theorem exec_read {P : Program w (Config w (PCs p k) (Regs r k))}
    {c : Config w (PCs p k) (Regs r k)} {a : Word w} {g : Word w → Config w (PCs p k) (Regs r k)}
    (hs : P.step c = .read a g) (f : ℕ) (m : Memory w) (bs : List Bool) :
    execute P (f+1) c m bs = (execute P f (g (m a.val)) m bs).map (Report.prepend (.read a
      (m a.val))) := by
  simp only [execute, hs]

theorem execute_load (base addr : Word w) (m : Memory w) (bs : List Bool) (j : Fin k)
    (c : Config w p r) (bank : Fin k → Word w) (f : ℕ) :
    execute (machine T base).program (f+4) (control (nextPC T j.val) c bank addr) m bs =
      (execute (machine T base).program f (control (nextPC T (j.val+1)) c
        (Function.update bank j (data base m j)) base) m bs).map (LiveStageLink.prependLog
          (chunk base m j)) := by
  let L := (machine T base).program
  let a := base + (j.val : Word w)
  let c0 := control (nextPC T j.val) c bank addr
  let c1 := control (prePC p j 1) c bank base
  let c2 := control (prePC p j 2) c (Function.update bank j (j.val : Word w)) base
  let c3 := control (prePC p j 3) c (Function.update bank j a) base
  let next (v : Word w) := control (nextPC T (j.val+1)) c (Function.update bank j v) base
  have s0 : L.step c0 = .localStep c1 := by
    change ((machine T base).code (nextPC T j.val)).run _ c0 = _
    simp only [nextPC, j.isLt, ↓reduceDIte, code_0, Instr.run]
    change CallAction.localStep (c0.put _ (addressReg r k) base) = _
    simp [c0, c1, control, Config.put, update_addr]
  have s1 : L.step c1 = .localStep c2 := by
    change ((machine T base).code (prePC p j 1)).run _ c1 = _
    rw [code_1]
    simp [Instr.run, c1, c2, control, Config.put, update_cache]
  have s2 : L.step c2 = .localStep c3 := by
    change ((machine T base).code (prePC p j 2)).run _ c2 = _
    rw [code_2]
    have haddr : c2.reg (addressReg r k) = base := by simp only [c2, control, registers,
      addressReg, Fin.append_right, Fin.snoc_last]
    have hi : c2.reg (cacheReg r j) = (j.val : Word w) := by simp [c2, control, registers, cacheReg]
    change CallAction.localStep (c2.put _ (cacheReg r j) (c2.reg (addressReg r k) + c2.reg
      (cacheReg r j))) = _
    rw [haddr, hi]
    simp [c2, c3, control, Config.put, update_cache, Function.update_idem, a]
  have s3 : L.step c3 = .read a next := by
    change ((machine T base).code (prePC p j 3)).run _ c3 = _
    rw [code_3]
    have haddr : c3.reg (cacheReg r j) = a := by simp [c3, control, registers, cacheReg]
    change CallAction.read (c3.reg (cacheReg r j)) _ = _
    rw [haddr]
    congr 1
    funext v
    simp [c3, next, control, Config.put, update_cache, Function.update_idem]
  rw [exec_tick s0, exec_tick s1, exec_tick s2, exec_read s3]
  simp [Report.prepend, Option.map_map, Function.comp_def, chunk, next, a, data]
  rfl

def partialBank (pub : Fin k → Word w) (j : ℕ) : Fin k → Word w :=
  fun i ↦ if i.val < j then pub i else 0

theorem update_partial (pub : Fin k → Word w) (j : Fin k) :
    Function.update (partialBank pub j.val) j (pub j) = partialBank pub (j.val+1) := by
  funext i
  by_cases h : i = j
  · subst i; simp [partialBank]
  · have hv : i.val ≠ j.val := fun e ↦ h (Fin.ext e)
    simp [Function.update_of_ne h, partialBank, show i.val < j.val+1 ↔ i.val < j.val by omega]

theorem execute_remaining (base addr : Word w) (m : Memory w) (bs : List Bool)
    (c : Config w p r) (hc : c.pc = T.entry) (f j n : ℕ) (hlen : j + n = k) :
    execute (machine T base).program (f+4*n)
        (control (nextPC T j) c (partialBank (data base m) j) addr) m bs =
      (execute (T.instantiate w (data base m)).program f c m bs).map
        (LiveStageLink.prependLog (loadEvents base m j n)) := by
  induction n generalizing j addr with
  | zero =>
    have hj : j = k := by simpa using hlen
    subst j
    have full : partialBank (data base m) k = (data base m : Fin k → Word w) := by
      funext i; simp [partialBank, i.isLt]
    simp only [Nat.mul_zero, Nat.add_zero, full, nextPC, lt_self_iff_false, ↓reduceDIte, loadEvents]
    rw [← hc]
    change execute _ f (embed (data base m) addr c) m bs = _
    rw [execute_body]
    cases execute (T.instantiate w (data base m)).program f c m bs <;> rfl
  | succ n ih =>
    let i : Fin k := ⟨j,by omega⟩
    rw [show f+4*(n+1) = (f+4*n)+4 by omega, execute_load T base addr m bs i,
      update_partial (data base m) i, ih base (j+1) (by omega)]
    simp [loadEvents, LiveStageLink.prependLog, Option.map_map, Function.comp_def, i]
    rfl

/-- Exact native execution from fresh call entry for every component fuel
and branch stream. The original persistent input is passed through the
prelude_. Subsequent calls take a new snapshot of their current frame. -/
theorem execute_frame (base : Word w) (state : Word w) (f : ℕ) (m : Memory w) (bs : List Bool) :
    let P := (machine T base).program
    let Q := (T.instantiate w (data base m)).program
    execute P (f+4*k) (P.start state) m bs =
      (execute Q f (Q.start state) m bs).map (LiveStageLink.prependLog
        (loadEvents base m 0 k)) := by
  let Q := (T.instantiate w (data base m)).program
  have hs : (machine T base).program.start state =
      control (nextPC T 0) (Q.start state) (partialBank (data base m) 0) 0 := by
    change Config.mk _ _ (fun _ ↦ 0) _ = Config.mk _ _ (registers (fun _ ↦ 0) _ 0) _
    congr 1
    funext i
    cases i using Fin.addCases with
    | left i => simp [registers]
    | right i =>
      cases i using Fin.lastCases with
      | last => simp only [registers, Fin.append_right, Fin.snoc_last]
      | cast j => simp [registers, partialBank]
  dsimp only
  rw [hs, execute_remaining T base 0 m bs (Q.start state) rfl f 0 k (by omega)]

theorem extend_fuel {C : Type*} {P : Program w C} {f : ℕ} {c : C} {es result}
    (h : Guessed P f c es result) (pad : ℕ) : Guessed P (f+pad) c es result := by
  induction h with
  | done hs => simpa [Nat.succ_add] using Guessed.done (f := _+pad) hs
  | step hs _ ih => simpa [Nat.succ_add] using Guessed.step hs ih
  | branch hs _ ih => simpa [Nat.succ_add] using Guessed.branch hs ih
  | read hs _ ih => simpa [Nat.succ_add] using Guessed.read hs ih
  | write hs _ ih => simpa [Nat.succ_add] using Guessed.write hs ih

/-- At every caller fuel cap, including a cap too small to finish the
prelude_, the original component has exactly the remaining fuel. -/
theorem execute_cap (base : Word w) (state : Word w) (cap : ℕ) (m : Memory w) (bs : List Bool) :
    let P := (machine T base).program
    let Q := (T.instantiate w (data base m)).program
    execute P cap (P.start state) m bs =
      (execute Q (cap-4*k) (Q.start state) m bs).map (LiveStageLink.prependLog
        (loadEvents base m 0 k)) := by
  dsimp only
  by_cases hf : 4*k ≤ cap
  · simpa only [Nat.sub_add_cancel hf] using execute_frame T base state (cap-4*k) m bs
  · have he : cap-4*k = 0 := by omega
    rw [he]
    cases h : execute (machine T base).program cap ((machine T base).program.start state) m bs with
    | none => rfl
    | some rep =>
      obtain ⟨hg,hm,hb⟩ := execute_spec h
      have hg' := extend_fuel hg (4*k-cap)
      rw [show cap+(4*k-cap) = 0+4*k by omega] at hg'
      have h' := execute_iff.mpr ⟨hg',hm,hb⟩
      rw [execute_frame T base state 0 m bs] at h'
      contradiction

end CompressorRecords.Frame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsController
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

def headCode (g : ℕ) : Fin 21 → Instr (width g) (PCs g) (Regs g) 5
  | 0 => .publicWord (reg g 0) 2 (head g 1)
  | 1 => .readExternal (reg g 1) (reg g 0) (head g 2)
  | 2 => .publicWord (reg g 2) 3 (head g 3)
  | 3 => .readExternal (reg g 2) (reg g 2) (head g 4)
  | 4 => .jumpLt (reg g 1) (reg g 2) (head g 5) (head g 19)
  | 5 => .publicWord (reg g 3) 1 (head g 6)
  | 6 => .constant (reg g 4) (Fin.ofNat _ (g+3)) (head g 7)
  | 7 => .binary .mul (reg g 4) (reg g 1) (reg g 4) (head g 8)
  | 8 => .binary .add (reg g 3) (reg g 3) (reg g 4) (head g 9)
  | 9 => .readExternal (reg g 5) (reg g 3) (head g 10)
  | 10 => .constant (reg g 4) 1 (head g 11)
  | 11 => .binary .add (reg g 3) (reg g 3) (reg g 4) (head g 12)
  | 12 => .readExternal (reg g 6) (reg g 3) (head g 13)
  | 13 => .binary .add (reg g 3) (reg g 3) (reg g 4) (head g 14)
  | 14 => .publicWord (reg g 7) 0 (head g 15)
  | 15 => .publicWord (reg g 8) 4 (head g 16)
  | 16 => .binary .add (reg g 1) (reg g 1) (reg g 4) (loadPC g 0)
  | 17 => .writeExternal (reg g 0) (reg g 1) (head g 18)
  | 18 => .writeExternal (reg g 8) (reg g 5) (head g 20)
  | 19 => .accept
  | _ => .returnState (reg g 6)

def slotCode {g : ℕ} (j : Fin (g+1)) : Fin 6 → Instr (width g) (PCs g) (Regs g) 5
  | 0 => .constant (reg g 9) (Fin.ofNat _ j.val) (slot j 1)
  | 1 => .binary .add (reg g 9) (reg g 3) (reg g 9) (slot j 2)
  | 2 => .readExternal (bank j) (reg g 9) (loadPC g (j.val+1))
  | 3 => .constant (reg g 9) (Fin.ofNat _ j.val) (slot j 4)
  | 4 => .binary .add (reg g 9) (reg g 7) (reg g 9) (slot j 5)
  | 5 => .writeExternal (reg g 9) (bank j) (storePC g (j.val+1))

/-- The program size depends only on the largest arity among the fixed worker tables. -/
def table (g : ℕ) : Template (PCs g) (Regs g) 5 where
  literalWidth := width g
  entry := head g 0
  code pc := match (labels g).symm pc with
    | .inl i => headCode g i
    | .inr (j,i) => slotCode j i

/-- The directory controller instantiated at the live word width with its five public workspace
addresses. -/
abbrev machine (g : ℕ) (pub : Fin 5 → Word w) := (table g).instantiate w pub

/-- Modular address arithmetic of the native program. -/
def rowBase (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) : Word w :=
  pub 1 + m (pub 2).val * ((g+3 : ℕ) : Word w)

/-- Read a directory or frame field at a word offset from the given source address. -/
def field (src : Word w) (m : Memory w) (i : ℕ) : Word w := m (src + (i : Word w)).val

def prefixEvents (pub : Fin 5 → Word w) (m : Memory w) : List (Event w) :=
  [.tick, .read (pub 2) (m (pub 2).val), .tick, .read (pub 3) (m (pub 3).val), .tick]

def readEvents (src : Word w) (m : Memory w) (i : ℕ) : ℕ → List (Event w)
  | 0 => []
  | n+1 => [.tick, .tick, .read (src+(i : Word w)) (field src m i)] ++ readEvents src m (i+1) n

def writeEvents (dst : Word w) (v : ℕ → Word w) (i : ℕ) : ℕ → List (Event w)
  | 0 => []
  | n+1 => [.tick, .tick, .write (dst+(i : Word w)) (v i)] ++ writeEvents dst v (i+1) n

def rowHeader (base : Word w) (pub : Fin 5 → Word w) (m : Memory w) : List (Event w) :=
  prefixEvents pub m ++ [.tick, .tick, .tick, .tick, .read base (m base.val),
    .tick, .tick, .read (base+1) (m (base+1).val), .tick, .tick, .tick, .tick]

/-- Full transcript including the snapshot of the stop word and all padded operands. -/
def rowReport (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) : Report w :=
  let base := rowBase g pub m
  let src := base + 2
  ⟨rowHeader base pub m ++ readEvents src m 0 (g+1) ++
    writeEvents (pub 0) (field src m) 0 (g+1) ++
    [.write (pub 2) (m (pub 2).val+1), .write (pub 4) (m base.val)],
    some (m (base+1).val)⟩

theorem code_head (g : ℕ) (pub : Fin 5 → Word w) (i : Fin 21) :
    (machine g pub).code (head g i) = (headCode g i).resize w := by
  simp [machine, table, Template.instantiate, head]

theorem code_slot {g : ℕ} (pub : Fin 5 → Word w) (j : Fin (g+1)) (i : Fin 6) :
    (machine g pub).code (slot j i) = (slotCode j i).resize w := by
  simp [machine, table, Template.instantiate, slot]

def config {g : ℕ} (pc : Fin (PCs g)) (s : Word w) (lo : Fin 10 → Word w)
    (hi : Fin (g+1) → Word w) : Config w (PCs g) (Regs g) := ⟨pc,s,Fin.append lo hi,fun _ ↦ 0⟩

theorem start_eq (g : ℕ) (pub : Fin 5 → Word w) (s : Word w) :
    (machine g pub).program.start s = config (head g 0) s (fun _ ↦ 0) (fun _ ↦ 0) := by
  change Config.mk _ _ (fun _ ↦ 0) _ = Config.mk _ _ _ _
  congr 1
  funext j
  cases j using Fin.addCases <;> simp

theorem step_cfg {g : ℕ} (pub : Fin 5 → Word w) (pc : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) :
    (machine g pub).program.step (config pc s lo hi) =
      ((machine g pub).code pc).run pub (config pc s lo hi) := rfl

theorem cfg_put {g : ℕ} (pc next : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (r : Fin 10) (v : Word w) :
    (config pc s lo hi).put next (reg g r) v = config next s (Function.update lo r v) hi := by
  simp [Config.put, config, reg, update_left]

theorem cfg_bank {g : ℕ} (pc next : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (j : Fin (g+1)) (v : Word w) :
    (config pc s lo hi).put next (bank j) v = config next s lo (Function.update hi j v) := by
  simp [Config.put, config, bank, update_right]

theorem reg_cfg {g : ℕ} (pc : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (r : Fin 10) :
    (config pc s lo hi).reg (reg g r) = lo r := by simp [config, reg]

theorem bank_cfg {g : ℕ} (pc : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (j : Fin (g+1)) :
    (config pc s lo hi).reg (bank j) = hi j := by simp [config, bank]

theorem load_one {g : ℕ} (pub : Fin 5 → Word w) (j : Fin (g+1)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (m : Memory w) (bs : List Bool) (f : ℕ) :
    let a := lo 3 + (j.val : Word w)
    execute (machine g pub).program (f+3) (config (loadPC g j.val) s lo hi) m bs =
      (execute (machine g pub).program f (config (loadPC g (j.val+1)) s
        (Function.update lo 9 a) (Function.update hi j (m a.val))) m bs).map
        (LiveStageLink.prependLog [.tick,.tick,.read a (m a.val)]) := by
  have lit := literal_fit g j.val (by have := j.isLt; omega)
  rw [show loadPC g j.val = slot j 0 by simp [loadPC, j.isLt]]
  simp (config := {decide := true}) [execute, step_cfg, code_slot, slotCode, Instr.resize, Instr.run,
    cfg_put, cfg_bank, reg_cfg, BinaryOp.eval, Nat.mod_eq_of_lt lit, Function.update_idem,
    Function.comp_def, Report.prepend]
  rfl

theorem store_one {g : ℕ} (pub : Fin 5 → Word w) (j : Fin (g+1)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (m : Memory w) (bs : List Bool) (f : ℕ) :
    let a := lo 7 + (j.val : Word w)
    execute (machine g pub).program (f+3) (config (storePC g j.val) s lo hi) m bs =
      (execute (machine g pub).program f (config (storePC g (j.val+1)) s
        (Function.update lo 9 a) hi) (writeMemory m a (hi j)) bs).map
        (LiveStageLink.prependLog [.tick,.tick,.write a (hi j)]) := by
  have lit := literal_fit g j.val (by have := j.isLt; omega)
  rw [show storePC g j.val = slot j 3 by simp [storePC, j.isLt]]
  simp (config := {decide := true}) [execute, step_cfg, code_slot, slotCode, Instr.resize, Instr.run,
    cfg_put, reg_cfg, bank_cfg, BinaryOp.eval, Nat.mod_eq_of_lt lit, Function.update_idem,
    Function.comp_def, Report.prepend]
  rfl

theorem cfg_move {g : ℕ} (pc next : Fin (PCs g)) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) :
    Config.mk next (config pc s lo hi).persistent (config pc s lo hi).reg
      (config pc s lo hi).privateMem = config next s lo hi := rfl

def closing (lo : Fin 10 → Word w) : List (Event w) :=
  [.write (lo 0) (lo 1), .write (lo 8) (lo 5)]

theorem store_tail (g : ℕ) (pub : Fin 5 → Word w) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (m : Memory w)
    (bs : List Bool) (f : ℕ) (v : ℕ → Word w) (hv : ∀ j, hi j = v j.val)
    (i n : ℕ) (hlen : i+n = g+1) :
    execute (machine g pub).program (f+3+3*n) (config (storePC g i) s lo hi) m bs =
      if bs = [] then some ⟨writeEvents (lo 7) v i n ++ closing lo, some (lo 6)⟩ else none := by
  induction n generalizing i lo m with
  | zero =>
    simp only [Nat.add_zero] at hlen
    subst i
    by_cases h : bs = [] <;>
      simp [storePC, execute, step_cfg, code_head, headCode, Instr.resize, Instr.run,
        reg_cfg, cfg_move, h, writeEvents, closing, Report.prepend]
  | succ n ih =>
    let j : Fin (g+1) := ⟨i, by omega⟩
    have eqf : f+3+3*(n+1) = (f+3+3*n)+3 := by omega
    rw [eqf, store_one pub j, ih _ _ (i+1) (by omega)]
    by_cases h : bs = [] <;> simp (config := {decide := true}) [h, hv, writeEvents, closing,
      LiveStageLink.prependLog, j]

theorem load_tail (g : ℕ) (pub : Fin 5 → Word w) (s : Word w)
    (lo : Fin 10 → Word w) (hi : Fin (g+1) → Word w) (m : Memory w)
    (bs : List Bool) (f i n : ℕ) (hlen : i+n = g+1)
    (hv : ∀ j : Fin (g+1), j.val < i → hi j = field (lo 3) m j.val) :
    execute (machine g pub).program (f+3+3*(g+1)+3*n) (config (loadPC g i) s lo hi) m bs =
      if bs = [] then some ⟨readEvents (lo 3) m i n ++
        writeEvents (lo 7) (field (lo 3) m) 0 (g+1) ++ closing lo, some (lo 6)⟩ else none := by
  induction n generalizing i lo hi with
  | zero =>
    simp only [Nat.add_zero] at hlen
    subst i
    simp only [Nat.mul_zero, Nat.add_zero, loadPC, lt_self_iff_false, ↓reduceDIte, readEvents,
      List.nil_append]
    exact store_tail g pub s lo hi m bs f _ (fun j ↦ hv j j.isLt) 0 (g+1) (by omega)
  | succ n ih =>
    let j : Fin (g+1) := ⟨i, by omega⟩
    let a := lo 3 + (i : Word w)
    have hx : ∀ t : Fin (g+1), t.val < i+1 →
        Function.update hi j (m a.val) t = field (Function.update lo 9 a 3) m t.val := by
      intro t ht
      by_cases h : t = j
      · subst t; simp (config := {decide := true}) [j, a, field]
      · have hh : t.val ≠ i := fun e ↦ h (Fin.ext e)
        simp (config := {decide := true}) [Function.update_of_ne h, hv t (by omega)]
    have eqf : f+3+3*(g+1)+3*(n+1) = (f+3+3*(g+1)+3*n)+3 := by omega
    rw [eqf, load_one pub j, ih _ _ (i+1) (by omega) hx]
    by_cases h : bs = [] <;> simp (config := {decide := true}) [h, readEvents, field, closing,
      LiveStageLink.prependLog, j]

def ready (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) : Fin 10 → Word w :=
  let base := rowBase g pub m
  ![pub 2, m (pub 2).val + 1, m (pub 3).val, base+2, 1, m base.val,
    m (base+1).val, pub 0, pub 4, 0]

set_option maxHeartbeats 600000 in
theorem row_header_run (g : ℕ) (pub : Fin 5 → Word w) (s : Word w)
    (m : Memory w) (bs : List Bool) (f : ℕ) (active : m (pub 2).val < m (pub 3).val) :
    execute (machine g pub).program (f+17) ((machine g pub).program.start s) m bs =
      (execute (machine g pub).program f (config (loadPC g 0) s (ready g pub m) (fun _ ↦ 0)) m bs).map
        (LiveStageLink.prependLog (rowHeader (rowBase g pub m) pub m)) := by
  have stride : ((g : Word (width g)) + 3).val = g+3 := by
    rw [← show ((g+3 : ℕ) : Word (width g)) = (g : Word (width g))+3 by simp]
    exact Nat.mod_eq_of_lt (literal_fit g (g+3) (by omega))
  have one := Nat.mod_eq_of_lt (literal_fit g 1 (by omega))
  rw [start_eq]
  simp (config := {decide := true}) [execute, step_cfg, code_head, headCode, Instr.resize, Instr.run,
    stride, one,
    cfg_put, reg_cfg, cfg_move, active, BinaryOp.eval,
    Function.comp_def, Report.prepend]
  congr 1
  · funext z; simp [LiveStageLink.prependLog, rowHeader, prefixEvents, rowBase]
  · congr 2
    funext i
    fin_cases i <;> simp (config := {decide := true}) [ready, rowBase, add_assoc]
    exact one_add_one_eq_two

/-- The complete native directory-row call, at any sufficient cap and for any proposed stream. -/
theorem execute_row (g : ℕ) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (bs : List Bool) (fuel : ℕ) (active : m (pub 2).val < m (pub 3).val)
    (cap : 20+6*(g+1) ≤ fuel) :
    execute (machine g pub).program fuel ((machine g pub).program.start s) m bs =
      if bs = [] then some (rowReport g pub m) else none := by
  let pad := fuel - (20+6*(g+1))
  rw [show fuel = (pad+3+3*(g+1)+3*(g+1))+17 by dsimp [pad]; omega, row_header_run g pub s m bs _ active,
    load_tail g pub s (ready g pub m) (fun _ ↦ 0) m bs pad 0 (g+1) (by omega) (by simp)]
  by_cases h : bs = [] <;> simp [h, ready, rowReport, LiveStageLink.prependLog, closing,
    List.append_assoc]

theorem probes_append (a b : List (Event w)) :
    countProbes (a++b) = countProbes a + countProbes b := by
  induction a with
  | nil => simp [countProbes]
  | cons e a ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

theorem choices_append (a b : List (Event w)) :
    choiceBits (a++b) = choiceBits a ++ choiceBits b := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [choiceBits, ih]

theorem read_cost (src : Word w) (m : Memory w) (i n : ℕ) :
    (readEvents src m i n).length = 3*n ∧ countProbes (readEvents src m i n) = n ∧
      choiceBits (readEvents src m i n) = [] := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hl,hp,hc⟩ := ih (i+1)
    simp [readEvents, countProbes, choiceBits, hl, hp, hc, Nat.mul_succ, Nat.add_comm]
    omega

theorem write_cost (dst : Word w) (v : ℕ → Word w) (i n : ℕ) :
    (writeEvents dst v i n).length = 3*n ∧ countProbes (writeEvents dst v i n) = n ∧
      choiceBits (writeEvents dst v i n) = [] := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨hl,hp,hc⟩ := ih (i+1)
    simp [writeEvents, countProbes, choiceBits, hl, hp, hc, Nat.mul_succ, Nat.add_comm]
    omega

theorem rowReport_cost (g : ℕ) (pub : Fin 5 → Word w) (m : Memory w) :
    (rowReport g pub m).events.length = 19+6*(g+1) ∧
      countProbes (rowReport g pub m).events = 6+2*(g+1) ∧
      choiceBits (rowReport g pub m).events = [] := by
  let src := rowBase g pub m + 2
  obtain ⟨hl,hp,hc⟩ := read_cost src m 0 (g+1)
  obtain ⟨hl',hp',hc'⟩ := write_cost (pub 0) (field src m) 0 (g+1)
  simp only [rowReport, show rowBase g pub m + 2 = src by rfl, List.length_append, probes_append,
    choices_append, hl, hp, hc, hl', hp', hc']
  simp [rowHeader, prefixEvents, countProbes, choiceBits]
  omega

end CompressorRecords.Controller

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relocating the operands of a native component template

The live stage linker uses one shared register and public-word format. This
embedding allows arbitrary finite component tables, including their private
loads, stores and jumps, to participate in that format. No extra instruction,
probe or choice is introduced by operand relocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {r k r' k' p w : ℕ}

def projectAction (ρ : Fin r ↪ Fin r') :
    CallAction w (Config w p r') → CallAction w (Config w p r)
  | .localStep c => .localStep (restrictConfig ρ c)
  | .branch q => .branch (restrictConfig ρ ∘ q)
  | .read a q => .read a (restrictConfig ρ ∘ q)
  | .write a v c => .write a v (restrictConfig ρ c)
  | .finish s => .finish s
  | .reject => .reject

theorem project_step (T : Template p r k) (ρ : Fin r ↪ Fin r') (π : Fin k → Fin k')
    (pub : Fin k' → Word w) (c : Config w p r') :
    projectAction ρ (((widen T ρ π).instantiate w pub).program.step c) =
      (T.instantiate w (pub ∘ π)).program.step (restrictConfig ρ c) := by
  simp only [Machine.program, Template.instantiate, widen, relocate_resize]
  change projectAction ρ ((relocate ρ π ((T.code c.pc).resize w)).run pub c) =
    ((T.code c.pc).resize w).run (pub ∘ π) (restrictConfig ρ c)
  generalize (T.code c.pc).resize w = op
  cases op <;> simp only [relocate, Instr.run, projectAction, Function.comp_def, restrict_put]
  all_goals rfl

/-- The enclosing register file executes the component on its own embedded
operands, with identical event logs, returned words, and rejection behavior. -/
theorem execute_widen (T : Template p r k) (ρ : Fin r ↪ Fin r') (π : Fin k → Fin k')
    (pub : Fin k' → Word w) (fuel : ℕ) (c : Config w p r') (m : Memory w) (bits : List Bool) :
    execute ((widen T ρ π).instantiate w pub).program fuel c m bits =
      execute (T.instantiate w (pub ∘ π)).program fuel (restrictConfig ρ c) m bits := by
  induction fuel generalizing c m bits with
  | zero => rfl
  | succ f ih =>
    rw [execute, execute, ← project_step]
    cases hs : ((widen T ρ π).instantiate w pub).program.step c <;> simp only [projectAction, Function.comp_apply]
    all_goals first | rfl | (rw [ih]) | (cases bits <;> simp [ih])

/-- At each fresh call boundary operand relocation has zero overhead. -/
theorem execute_widen_start (T : Template p r k) (ρ : Fin r ↪ Fin r') (π : Fin k → Fin k')
    (pub : Fin k' → Word w) (fuel : ℕ) (st : Word w) (m : Memory w) (bits : List Bool) :
    let large := ((widen T ρ π).instantiate w pub).program
    let small := (T.instantiate w (pub ∘ π)).program
    execute large fuel (large.start st) m bits = execute small fuel (small.start st) m bits :=
  execute_widen T ρ π pub fuel _ m bits

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderBounded
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A public cursor bound for a native stage

Three local instructions compare the persistent cursor with a public capacity.
Below that capacity the original table runs. At or above it the stage accepts,
so the enclosing stage linker can hand control to the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveHeaderBounded

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

variable (T : Template p r k) (pub : Fin k → Word w) (bound : Word w)

def embedAction : CallAction w (Config w p r) → CallAction w (Config w (4+p) r)
  | .localStep c => .localStep (embed c)
  | .branch q => .branch (embed ∘ q)
  | .read a q => .read a (embed ∘ q)
  | .write a v c => .write a v (embed c)
  | .finish s => .finish s
  | .reject => .reject

theorem step_body (c : Config w p (r+2)) :
    (machine T pub bound).program.step (embed c) =
      embedAction (((wide T).instantiate w (publicData pub bound)).program.step c) := by
  change ((machine T pub bound).code (body c.pc)).run (publicData pub bound) (embed c) = _
  rw [code_body]
  change (shift _).run _ _ = embedAction ((((wide T).instantiate w (publicData pub bound)).code c.pc).run _ c)
  cases ((wide T).instantiate w (publicData pub bound)).code c.pc <;>
    simp only [shift, Instr.run, embedAction, embed, Config.put, Config.store, Function.comp_def]
  all_goals first | rfl | (simp only [apply_ite body] <;> rfl)

theorem execute_body (fuel : ℕ) (c : Config w p (r+2)) (m : Memory w) (bits : List Bool) :
    execute (machine T pub bound).program fuel (embed c) m bits =
      execute ((wide T).instantiate w (publicData pub bound)).program fuel c m bits := by
  induction fuel generalizing c m bits with
  | zero => rfl
  | succ f ih =>
    rw [execute, step_body, execute]
    cases ((wide T).instantiate w (publicData pub bound)).program.step c <;>
      simp only [embedAction, Function.comp_apply]
    all_goals first | rfl | (rw [ih]) | (cases bits <;> simp [ih])

theorem boot_run (fuel : ℕ) (st : Word w) (m : Memory w) (bits : List Bool) :
    let P := (machine T pub bound).program
    execute P (fuel+3) (P.start st) m bits =
      (execute P fuel (bootConfig (if st < bound then body T.entry else pre p 3) st bound) m bits).map
        (fun rep => ⟨.tick :: .tick :: .tick :: rep.events, rep.result⟩) := by
  dsimp only
  have hpub : (machine T pub bound).publicData (Fin.last k) = bound := by simp [machine, Template.instantiate, publicData]
  change execute _ (fuel+3) (Config.mk (pre p 0) st (fun _ => 0) (fun _ => 0)) _ _ = _
  simp only [execute, Machine.program, code_pre, guardCode, Instr.run, Config.put, hpub,
    Function.update_of_ne cursor_ne_bound, Function.update_self, Option.map_map]
  rfl

/-- The only overhead on an active call is three ticks. The original choices,
probes, result, and remaining fuel have their exact native semantics. -/
theorem execute_active (fuel : ℕ) (st : Word w) (hlt : st < bound) (m : Memory w) (bits : List Bool) :
    let P := (machine T pub bound).program
    let S := (T.instantiate w pub).program
    execute P (fuel+3) (P.start st) m bits = (execute S fuel (S.start st) m bits).map
      (fun rep => ⟨.tick :: .tick :: .tick :: rep.events, rep.result⟩) := by
  dsimp only
  rw [boot_run, ite_eq_left hlt]
  let c : Config w p (r+2) := ⟨T.entry, st, bootRegs st bound, fun _ => 0⟩
  change (execute _ fuel (embed c) m bits).map _ = _
  rw [execute_body, wide, LiveStageLink.execute_widen]
  have hpub : publicData pub bound ∘ Fin.castSucc = pub := by funext j; simp [publicData]
  rw [hpub]
  have hcfg : LiveStageLink.restrictConfig (regs r) c = (T.instantiate w pub).program.start st := by
    change Config.mk _ _ _ _ = Config.mk _ _ _ _
    congr 1
    funext j
    have h₀ : (regs r) j ≠ cursorReg r := by
      intro he; have hv := congrArg Fin.val he; simp [regs, cursorReg] at hv; omega
    have h₁ : (regs r) j ≠ boundReg r := by
      intro he; have hv := congrArg Fin.val he; simp [regs, boundReg] at hv; omega
    simp [c, bootRegs, Function.comp_apply, h₀, h₁]
  rw [hcfg]

/-- At the capacity the unique successful input is the empty choice string. -/
theorem execute_closed (fuel : ℕ) (st : Word w) (hle : bound ≤ st) (m : Memory w) (bits : List Bool) :
    let P := (machine T pub bound).program
    execute P (fuel+4) (P.start st) m bits =
      if bits = [] then some ⟨[.tick,.tick,.tick], none⟩ else none := by
  dsimp only
  rw [show fuel+4 = (fuel+1)+3 by omega, boot_run, ite_eq_right (not_lt.mpr hle)]
  cases bits <;> simp [execute, Machine.program, bootConfig, code_pre, guardCode, Instr.run]

end LiveHeaderBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedScheduleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composing successive calls of the primed coefficient counter

Each item of the two input scans, the site parses, and the final comparisons
has a fixed absolute call number. The machine passes that number in its
persistent word. The only possible successful execution on prescribed header
memory therefore has exactly one list of choices per item, and carries the
actual external memory through all phases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedSchedule

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Reports of adjacent phases compose with exact transfer of persistent
state, external memory, and branch lists. -/
theorem runSegment_append (P : Program w C) (fuel : ℕ) (s : Option (Word w)) (m : Memory w)
    (bs cs : List (List Bool)) :
    runSegment P fuel s m (bs++cs) =
      (runSegment P fuel s m bs).bind fun rs =>
        (runSegment P fuel (endState s rs) (after m (eventLog rs)) cs).map (rs++·) := by
  induction bs generalizing s m with
  | nil => simp [runSegment, endState, after, eventLog]
  | cons b bs ih =>
    cases s with
    | none => rfl
    | some s =>
      simp only [List.cons_append, runSegment]
      cases hx : execute P fuel (P.start s) m b with
      | none => rfl
      | some r =>
        dsimp only
        rw [ih]
        cases hy : runSegment P fuel r.result (after m r.events) bs with
        | none => rfl
        | some rs =>
          simp only [Option.bind_some, Option.map_some, eventLog, List.flatMap_cons, endState,
            after, List.foldl_append, List.cons_append]
          cases runSegment P fuel (endState r.result rs)
              ((List.flatMap Report.events rs).foldl update (r.events.foldl update m)) cs <;> rfl

end PrimedSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageLinkPaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Consecutive calls and overhead of the linked program

The component interpreter reads the stage tag at each call boundary, runs its
own instruction table, and updates the shared memory from its report. It agrees
exactly with the linked finite instruction table on every path, including
malformed tags, unused branch bits, and calls after termination.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {d r k w : ℕ} {pcs : Fin d → ℕ}
variable (T : (s : Fin d) → Template (pcs s) r k) (next : Fin d → Option (Fin d))
variable (pub : Fin k → Word w) (addr : Word w)

/-- The full external trace, including the deterministic dispatcher and transfer. -/
def linkedReport (next : Fin d → Option (Fin d)) (addr : Word w) (s : Fin d) (rep : Report w) : Report w :=
  prependLog (dispatchEvents addr s) (exitReport next addr s rep)

theorem probe_append (es fs : List (Event w)) : countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

theorem bits_append (es fs : List (Event w)) : choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => simp [choiceBits]
  | cons e es ih => cases e <;> simp [choiceBits, ih]

theorem ticks (n : ℕ) : countProbes (List.replicate n (.tick : Event w)) = 0 ∧
    choiceBits (List.replicate n (.tick : Event w)) = [] := by
  induction n with
  | zero => simp [countProbes, choiceBits]
  | succ n ih => simpa [List.replicate_succ, countProbes, choiceBits] using ih

theorem after_ticks (n : ℕ) (m : Memory w) : after m (List.replicate n .tick) = m := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, after, update] using ih

/-- The linker never guesses an additional bit and never merges two paths with
identical computed states but different original branch choices. -/
theorem linkedReport_choiceBits (s : Fin d) (rep : Report w) :
    choiceBits (linkedReport next addr s rep).events = choiceBits rep.events := by
  cases rep with | mk es val =>
    cases val <;> cases h : next s <;>
      simp [linkedReport, prependLog, exitReport, dispatchEvents, transferEvents, h,
        bits_append, choiceBits, (ticks (w := w) _).2]

/-- Each call adds the tag read and at most one transfer write. -/
theorem linkedReport_probes (s : Fin d) (rep : Report w) :
    (linkedReport next addr s rep).probes = rep.probes + 1 +
      if rep.result = none ∧ (next s).isSome then 1 else 0 := by
  cases rep with | mk es val =>
    cases val <;> cases h : next s <;>
      simp [Report.probes, linkedReport, prependLog, exitReport, dispatchEvents, transferEvents, h,
        probe_append, countProbes, (ticks (w := w) _).1] <;> omega

/-- The external memory transition is exactly that of the component, followed
by the one tag write when its accepting exit is connected to a further stage. -/
theorem linkedReport_after (s : Fin d) (rep : Report w) (m : Memory w) :
    after m (linkedReport next addr s rep).events = match rep.result, next s with
      | none, some dest => writeMemory (after m rep.events) addr (tagWord w dest)
      | _, _ => after m rep.events := by
  have ha (u v : List (Event w)) : after m (u ++ v) = after (after m u) v := by
    simp [after, List.foldl_append]
  have hprefix : after m (dispatchEvents addr s) = m := by
    simpa [dispatchEvents, after, update] using after_ticks (2 * (s.val + 1)) m
  cases rep with | mk es val =>
    cases val <;> cases h : next s <;>
      simp only [linkedReport, prependLog, exitReport, h, ha, hprefix, transferEvents]
    all_goals rfl

theorem guessed_addFuel {C : Type*} {P : Program w C} {f : ℕ} {c : C} {es out}
    (h : Guessed P f c es out) (pad : ℕ) : Guessed P (f + pad) c es out := by
  induction h with
  | done hs => simpa [Nat.succ_add] using Guessed.done (f := _ + pad) hs
  | step hs _ ih => simpa [Nat.succ_add] using Guessed.step hs ih
  | branch hs _ ih => simpa [Nat.succ_add] using Guessed.branch hs ih
  | read hs _ ih => simpa [Nat.succ_add] using Guessed.read hs ih
  | write hs _ ih => simpa [Nat.succ_add] using Guessed.write hs ih

theorem guessed_length {C : Type*} {P : Program w C} {f : ℕ} {c : C} {es out}
    (h : Guessed P f c es out) : es.length < f := by induction h <;> simp_all

/-- An ordinary successful component call can be used directly at any linked cap
with `2d+5` units of slack. Its exact branch string and computed report are retained. -/
theorem execute_linked_of_stage {f cap : ℕ} (s : Fin d) (hfits : d ≤ 2^w)
    (hcap : f + 2*d + 5 ≤ cap) (st : Word w) (m : Memory w) (htag : m addr.val = tagWord w s)
    (bits : List Bool) (rep : Report w)
    (hcall : execute ((T s).instantiate w pub).program f (((T s).instantiate w pub).program.start st) m bits = some rep) :
    execute (machine T next pub addr).program cap ((machine T next pub addr).program.start st) m bits =
      some (linkedReport next addr s rep) := by
  let startup := (dispatchEvents addr s).length
  have hs : startup ≤ 2*d+2 := by have := s.isLt; simp [startup, dispatchEvents] <;> omega
  have hf : f ≤ cap - startup := by omega
  obtain ⟨hg, hm, hbits⟩ := execute_spec hcall
  have hr : execute ((T s).instantiate w pub).program (cap-startup)
      (((T s).instantiate w pub).program.start st) m bits = some rep := by
    apply execute_iff.mpr
    refine ⟨?_, hm, hbits⟩
    simpa only [Nat.add_sub_cancel' hf] using guessed_addFuel hg (cap-startup-f)
  have hb : (exitReport next addr s rep).events.length < cap-startup := by
    have hlen := guessed_length hg
    have hroom : f + 3 ≤ cap-startup := by omega
    cases rep with | mk es out =>
      change es.length < f at hlen
      cases out <;> cases he : next s <;> simp [exitReport, transferEvents, he] <;> omega
  have h := execute_linked T next pub addr s hfits st (cap-startup) m htag bits
  simpa only [show cap-startup+(dispatchEvents addr s).length = cap by omega, hr, Option.bind_some,
    boundedExit, ite_eq_left hb, Option.map_some, linkedReport] using h

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed dispatcher for the compressor descriptor passes

The controller occupies tag zero. A worker has a finite native table and
its own public parameter format. On each worker call the active frame
supplies an exclusive cursor bound followed by the parameters. At the
bound the stage linker writes tag zero and returns to the controller. Thus
level counts and pass repetitions change memory and cursors while the
dispatcher table is fixed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

/-- Maximum number of public operands among the catalog’s passes, or zero for an empty catalog.
This fixes the width of the directory’s parameter bank. -/
def arity {d : ℕ} (C : Catalog d) : ℕ := Finset.univ.sup fun i ↦ (C i).params

theorem params_le_arity {d : ℕ} (C : Catalog d) (i : Fin d) : (C i).params ≤ arity C :=
  Finset.le_sup (f := fun j ↦ (C j).params) (Finset.mem_univ i)

variable {w d p r : ℕ}

/-- Wrap a native pass in a frame loader and a cursor guard. Its sole public word points to the
frame, whose first word is the exclusive stop and whose remaining words supply the pass
operands. -/
def worker (P : Pass) : Pass := ⟨_,_,_,Frame.compile (guarded P)⟩

/-- Limit and original public words in the order seen by the running worker. -/
def stopWord (base : Word w) (m : Memory w) : Word w := m base.val

/-- Read native operand `j` at active-frame offset `j + 1`, immediately after the exclusive
stop stored at offset zero. -/
def parameters {k : ℕ} (base : Word w) (m : Memory w) (j : Fin k) : Word w :=
  Frame.data base m (j.succ : Fin (k+1))

theorem fields_correct (P : Pass) (base : Word w) (m : Memory w) :
    (Frame.data base m : Fin (P.params+1) → Word w) ∘ field =
      LiveHeaderBounded.publicData (parameters base m) (stopWord base m) := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [field, Frame.data, stopWord, LiveHeaderBounded.publicData ]
  | cast j => simp [field, parameters, LiveHeaderBounded.publicData ]

/-- Report for an active worker call. The frame loads and three cursor-guard ticks precede the
native pass events, and the call returns the native result. -/
def workerReport (P : Pass) (base : Word w) (m : Memory w) (rep : Report w) : Report w :=
  LiveStageLink.prependLog (Frame.loadEvents base m 0 (P.params+1))
    (LiveHeaderBounded.activeReport rep)

theorem execute_guarded (P : Pass) (base state : Word w) (m : Memory w) (bits : List Bool)
    (f : ℕ) :
    let S := ((guarded P).instantiate w (Frame.data base m)).program
    let B := (LiveHeaderBounded.machine P.table (parameters base m) (stopWord base m)).program
    execute S f (S.start state) m bits = execute B f (B.start state) m bits := by
  dsimp only
  rw [show guarded P = LiveStageLink.widen (LiveHeaderBounded.bounded P.table)
    (Function.Embedding.refl _) field from rfl, LiveStageLink.execute_widen_start, fields_correct]

theorem execute_worker (P : Pass) (base state : Word w) (m : Memory w) (bits : List Bool)
    (hlt : state < stopWord base m) (fuel : ℕ) :
    let W := ((worker P).table.instantiate w (fun _ ↦ base)).program
    let S := (P.table.instantiate w (parameters base m)).program
    execute W (fuel+3+4*(P.params+1)) (W.start state) m bits =
      (execute S fuel (S.start state) m bits).map (workerReport P base m) := by
  dsimp only
  change execute (Frame.machine (guarded P) base).program _ ((Frame.machine (guarded P)
    base).program.start state) m bits = _
  rw [Frame.execute_frame (guarded P) base state (fuel+3) m bits, execute_guarded,
    LiveHeaderBounded.execute_active P.table (parameters base m) (stopWord base m) fuel state hlt,
    Option.map_map]
  rfl

def stopReport (P : Pass) (base : Word w) (m : Memory w) :=
  LiveStageLink.prependLog (Frame.loadEvents base m 0 (P.params+1))
    (LiveHeaderBounded.closedReport w)

theorem execute_worker_stop (P : Pass) (base state : Word w) (m : Memory w) (bits : List Bool)
    (hle : stopWord base m ≤ state) (extra : ℕ) :
    let W := ((worker P).table.instantiate w (fun _ ↦ base)).program
    execute W (extra+4+4*(P.params+1)) (W.start state) m bits =
      if bits = [] then some (stopReport P base m) else none := by
  dsimp only
  change execute (Frame.machine (guarded P) base).program _ ((Frame.machine (guarded P)
    base).program.start state) m bits = _
  rw [Frame.execute_frame (guarded P) base state (extra+4) m bits, execute_guarded,
    LiveHeaderBounded.execute_closed P.table (parameters base m) (stopWord base m) extra state hle]
  cases bits <;> rfl

/-- Shared public words of the enclosing stage linker. The internal tag is
separate from the enclosing live program's stage tag. -/
structure Ports (w : ℕ) where
  /-- Base address of the active worker frame, which stores the exclusive cursor bound followed
  by the worker’s public operands. -/
  activeFrame : Word w
  /-- Base address of the descriptor directory from which the controller loads each scheduled
  row. -/
  directory : Word w
  /-- Address of the control cell holding the index of the next directory row to launch. -/
  ordinal : Word w
  /-- Address of the cell holding the directory row count. The controller finishes when the
  ordinal reaches this count. -/
  rows : Word w
  /-- Address of the internal dispatch tag. Zero selects the controller and tag `i + 1` selects
  worker `i`. -/
  tag : Word w

/-- The five shared public words in operand order are the active-frame base, directory base,
ordinal address, row-count address, and dispatch-tag address. -/
def Ports.data (ports : Ports w) : Fin 5 → Word w :=
    ![ports.activeFrame,ports.directory,ports.ordinal,ports.rows,ports.tag]

variable (C : Catalog d) (controller : Template p r 5)

/-- Active-frame and dispatcher cells that must survive an ordinary pass. -/
def Ready (i : Fin d) (ports : Ports w) (pub : Fin (C i).params → Word w) (bound : Word w)
    (m : Memory w) : Prop :=
  m ports.tag.val = LiveStageLink.tagWord w i.succ ∧
    stopWord ports.activeFrame m = bound ∧ parameters ports.activeFrame m = pub

/-- Each source report is below the stop and returns a new cursor. At the
end the native guard observes the stop. This allows arbitrary cursor steps. -/
def ValidTrace (i : Fin d) (ports : Ports w) (pub : Fin (C i).params → Word w) (bound : Word w) :
    Word w → Memory w → List (Report w) → Prop
  | st, m, [] => Ready C i ports pub bound m ∧ bound ≤ st
  | st, m, rep :: rs => Ready C i ports pub bound m ∧ st < bound ∧
      ∃ next, rep.result = some next ∧ ValidTrace i ports pub bound next (after m rep.events) rs

end CompressorRecords.Schedule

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

/-- The current directory row's word address, computed from the published directory base, row
ordinal and catalog arity. -/
def rowBase (m : Memory w) := Controller.rowBase (arity C) ports.data m

/-- Memory after the controller launches an active row, with its worker operands and stop bound
installed in the active frame. -/
def prepared (m : Memory w) := after m (Controller.rowReport (arity C) ports.data m).events

/-- The worker's initial cursor, read from offset one of the current directory row. -/
def start (m : Memory w) := m (rowBase C ports m + 1).val
/-- The worker's exclusive stopping cursor, read from offset two of the current directory row. -/
def bound (m : Memory w) := m (rowBase C ports m + 2).val
/-- The public parameter words of the selected worker, read in order immediately after the
row's stop bound. -/
def words (i : Fin d) (m : Memory w) : Fin (C i).params → Word w :=
  fun j ↦ Controller.field (rowBase C ports m + 2) m (j.val+1)

/-- One scheduled worker invocation. Its operand words, starting state,
and bound are read from its row in the entry memory. -/
structure Row (d w : ℕ) where
  /-- Entry memory in which the directory controller finds the row and reads its operands. -/
  input : Memory w
  /-- Catalog index of the worker selected for this row. -/
  worker : Fin d
  /-- Instruction fuel supplied to each call of the row's source worker. -/
  fuel : ℕ
  /-- The ordered choice-bit streams supplied to the source worker's data calls. -/
  choices : List (List Bool)
  /-- The source worker reports for the row's data calls, in execution order. -/
  reports : List (Report w)

namespace Row

/-- Memory passed to the first worker data call after the controller has installed this row's
active frame. -/
def dataMemory (row : Row d w) := prepared C ports row.input

/-- Memory after replaying all source worker reports from the prepared data memory. -/
def endMemory (row : Row d w) := after (row.dataMemory C ports) (eventLog row.reports)

/-- The active row starts under the controller tag, has positive fuel, and its source reports
form an actual run respecting the loaded frame and cursor bound. -/
structure Valid (row : Row d w) : Prop where
  controllerTag : row.input ports.tag.val = 0
  active : row.input ports.ordinal.val < row.input ports.rows.val
  positiveFuel : 0 < row.fuel
  sourceRun : runSegment ((C row.worker).table.instantiate w
    (words C ports row.worker row.input)).program
    row.fuel (some (start C ports row.input)) (row.dataMemory C ports) row.choices =
      some row.reports
  frame : ValidTrace C row.worker ports (words C ports row.worker row.input)
    (bound C ports row.input)
    (start C ports row.input) (row.dataMemory C ports) row.reports

end Row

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

/-- Locate the scheduler's active frame, directory, ordinal, row count, and tag relative to the
pair workspace base, allowing room for the maximum worker arity. -/
def ports (g : ℕ) (base : Word w) : Schedule.Ports w :=
  ⟨base+9, base+((11+g : ℕ) : Word w), base+7, base+8, base+6⟩

/-- The six public scheduler pointers stored in the workspace header. The internal scheduler
tag and its stage linker share one tag cell. -/
def bank (g : ℕ) (base : Word w) : Fin 6 → Word w :=
  LiveStageLink.publicData (ports g base).data (ports g base).tag

/-- The header's two tag parameters refer to the same external cell. -/
def Installed (g : ℕ) (base : Word w) (m : Memory w) : Prop :=
  (Frame.data base m : Fin 6 → Word w) = bank g base

variable (C : Schedule.Catalog d)

/-- Prefix a scheduler report with the events that load its six parameter words from the
workspace header. -/
def report (base : Word w) (m : Memory w) (rep : Report w) : Report w :=
  LiveStageLink.prependLog (Frame.loadEvents base m 0 6) rep

theorem report_effect (base : Word w) (m : Memory w) (rep : Report w) :
    (report base m rep).events.length = 24+rep.events.length ∧
      (report base m rep).probes = 6+rep.probes ∧
      choiceBits (report base m rep).events = choiceBits rep.events ∧
      after m (report base m rep).events = after m rep.events ∧
      (report base m rep).result = rep.result := Frame.frame_cost base m 0 6 rep

end CompressorRecords.Workspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifAdmission
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer admission tests for a fixed rational wire motif

Theorem 6.1 of *VP and VNP differ over every field* selects a demand grid
point and a block repetition count from the input widths. The outer supply
index is admitted by testing a rational quadratic bound. Clearing the fixed
mass denominators gives integer algorithms for all three operations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifAdmission

open MotifGrid

variable {I : Type*} [Fintype I]

/-- Explicit quadratic bounds on both integers compared by the payload test
on a linearly sized candidate box. -/
theorem admit_operands_le (q : I → ℚ) (v : I → ℕ) (u L : ℕ) (R : ℚ) (K M : ℕ)
    (hu : u ≤ K * (M + 1)) (hv : ∀ i, v i ≤ K * (M + 1)) :
    energy q v * R.den ^ 2 ≤ ((∑ i, weight q i) * K ^ 2 * R.den ^ 2) * (M + 1) ^ 2 ∧
      (u * L * R.num.natAbs) ^ 2 * denominator q ≤
        ((K * L * R.num.natAbs) ^ 2 * denominator q) * (M + 1) ^ 2 := by
  constructor
  · apply (Nat.mul_le_mul_right (R.den ^ 2) (energy_le q v _ hv)).trans_eq
    ring
  · have h := Nat.mul_le_mul_right (denominator q) <|
      Nat.pow_le_pow_left (Nat.mul_le_mul_right R.num.natAbs (Nat.mul_le_mul_right L hu)) 2
    exact h.trans_eq (by ring)

/-- Quadratic bounds for the integer comparisons used to select a grid point.
Both coefficients are fixed for a fixed grid table. -/
theorem grid_operands_le (p : I → ℚ) (b : I → ℕ) (M : ℕ) (hb : ∀ i, b i ≤ M)
    (i : I) (r : ℚ) :
    (b i * r.den) ^ 2 * denominator p ≤ (r.den ^ 2 * denominator p) * (M + 1) ^ 2 ∧
      energy p b * r.num.natAbs ^ 2 ≤
        ((∑ j, weight p j) * r.num.natAbs ^ 2) * (M + 1) ^ 2 := by
  have hb' j : b j ≤ M + 1 := (hb j).trans (Nat.le_succ M)
  constructor
  · apply (Nat.mul_le_mul_right (denominator p) (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right r.den (hb' i)) 2)).trans_eq
    ring
  · apply (Nat.mul_le_mul_right (r.num.natAbs ^ 2) (energy_le p b _ hb')).trans_eq
    ring

end MotifAdmission

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkFieldBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths and local map descriptions in the shrinking step

With a fixed six-party conversion block, every supply width (including its
selectors), outer coordinate, and matrix-entry degree is linear in the
maximum old width plus one. At each packed site each of the six parties has
exactly `dQ` resident maps and each of the four absorbed types has `dQ`
resident fields. The resulting local bounds depend only on the block and
degree, allowing different widths and different selections on every lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector MotifDemandPadding
open SurvivingSlots

namespace PackingData

open ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c) (hc : 2 ≤ c) (hd : 0 < d)
variable (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ) {W : ℕ}
variable (hw : ∀ a, w a ≤ W)

include hc hd hw

/-- Dividing the thick bundle among its assigned demands keeps even the
AB demand within the maximum old width. The CD demand uses its old wire. -/
theorem shrinkDemandWidths_le (m : P.Motif) (e : Bool) :
    P.shrinkDemandWidths number w m e ≤ W := by
  cases e
  · exact P.abWidth_le hc hd number w hw m
  · exact hw m.val

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the outer compressor term choices

In the second shrinking scan of Appendix E, and in the corresponding port-block
scan, the term index consists of one integer per supply edge. The reader checks
each binary word against the payload cap and tests the quadratic energy of the
result. Its successful streams are in bijection with the outer indices of
Theorem 6.1. The readers compose in motif order and along branch-dependent
compression passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- A successful read consumes just the specified edge order, including the
leading zero bits of each word. Rejection can occur after the cap check or
after the total energy test. -/
theorem read_outer_iff {n : ℕ} (order : Fin n ≃ S) (hq : ∀ e, 0 < q e) (demand : D → ℕ)
    (w : ℕ) (hw : outerCap B demand < 2 ^ w) (bits tail : List Bool) (v : ↥(outerIndices B demand)) :
    (outerReader B order hq demand w hw).read bits = some (v, tail) ↔
      bits = (List.ofFn (fun i => PrimedCounter.digits (coordinateBits B demand w)
        (v.val (order i)))).flatten ++ tail := by
  rw [ChoiceReader.read_iff]
  unfold outerReader ChoiceReader.restrict ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_encode]
  rfl

theorem outerReader_length {n : ℕ} (order : Fin n ≃ S) (hq : ∀ e, 0 < q e)
    (demand : D → ℕ) (w : ℕ) (hw : outerCap B demand < 2 ^ w) (v : ↥(outerIndices B demand)) :
    ((outerReader B order hq demand w hw).encode v).length = n * coordinateBits B demand w := by
  unfold outerReader ChoiceReader.restrict ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_length]
  simp [ChoiceReader.bounded, PrimedCounter.digits]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

namespace PassOrigin

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

/-- Number of physically distinct demand vectors for this pass. -/
def motifCount (o : PassOrigin B f hf p) : ℕ := match o with
  | .shrink _ h X => (shrinkMotifOrder (h ▸ X)).length
  | .refresh (g := g) X => Fintype.card X.Base * 2 ^ g

end PassOrigin

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

def lit (A : Calendar d) (n : ℕ) : Word (literalWidth A) := Fin.ofNat _ n

def headCode (A : Calendar d) : Fin 31 → Instr (literalWidth A) (PCs A) 11 5
  | 0 => .publicWord 0 2 (head A 1)
  | 1 => .readExternal 1 0 (head A 2)
  | 2 => .publicWord 2 3 (head A 3)
  | 3 => .readExternal 2 2 (head A 4)
  | 4 => .jumpLt 1 2 (head A 5) (head A 24)
  | 5 => .constant 3 (lit A A.initial.length) (head A 6)
  | 6 => .jumpLt 1 3 (head A 7) (head A 9)
  | 7 => .copy 4 1 (head A 8)
  | 8 => .constant 5 (lit A 0) (head A 14)
  | 9 => .binary .sub 6 1 3 (head A 10)
  | 10 => .constant 7 (lit A A.block.length) (head A 11)
  | 11 => .binary .div 5 6 7 (head A 12)
  | 12 => .binary .mod 4 6 7 (head A 13)
  | 13 => .binary .add 4 3 4 (head A 14)
  | 14 => .publicWord 8 1 (head A 15)
  | 15 => .constant 9 (lit A A.rowPitch) (head A 16)
  | 16 => .binary .mul 9 9 2 (head A 17)
  | 17 => .binary .add 8 8 9 (head A 18)
  | 18 => .publicWord 9 1 (head A 26)
  | 19 => .binary .mul 9 9 5 (head A 20)
  | 20 => .binary .add 8 8 9 (head A 21)
  | 21 => .publicWord 7 4 (lookup A 0)
  | 22 => .writeExternal 7 10 (head A 23)
  | 23 => .returnState 8
  | 24 => .accept
  | 25 => .reject
  | 26 => .constant 10 (lit A 1) (head A 27)
  | 27 => .binary .sub 9 9 10 (head A 28)
  | 28 => .readExternal 9 9 (head A 29)
  | 29 => .constant 10 (lit A A.levelsPerBlock) (head A 30)
  | _ => .binary .mul 9 9 10 (head A 19)

def slotCode (A : Calendar d) (i : Fin A.size) : Fin 3 → Instr (literalWidth A) (PCs A) 11 5
  | 0 => .constant 10 (lit A i.val) (slot A i 1)
  | 1 => .jumpEq 4 10 (slot A i 2) (lookup A (i.val+1))
  | 2 => .constant 10 (lit A (A.planner i).succ.val) (head A 22)

/-- Finite instruction table that reads the current ordinal, locates its block header and
dispatches its planner, or accepts at the schedule end. -/
def table (A : Calendar d) : Template (PCs A) 11 5 where
  literalWidth := literalWidth A
  entry := head A 0
  code pc := match (labels A).symm pc with
    | .inl i => headCode A i
    | .inr (i,q) => slotCode A i q

def boot (pub : Fin 5 → Word w) (m : Memory w) : List (Event w) :=
  [.tick,.read (pub 2) (m (pub 2).val),.tick,.read (pub 3) (m (pub 3).val),.tick]

def finishing (A : Calendar d) (pub : Fin 5 → Word w) (i : Fin A.size)
    (rs : Fin 11 → Word w) (m : Memory w) : Report w :=
  let gap := pub 1-1
  ⟨List.replicate 7 .tick ++ [.read gap (m gap.val)] ++
    List.replicate (2*i.val+3+5) .tick ++ [.write (pub 4) (LiveStageLink.tagWord w (A.planner i).succ)],
    some (pub 1 + (A.rowPitch : Word w)*rs 2 + (m gap.val*(A.levelsPerBlock : Word w))*rs 5)⟩

/-- Level headers immediately follow the directory with one fixed-pitch row
per ordinal. The planner receives the address of the current header. -/
def header (A : Calendar d) (pub : Fin 5 → Word w) (m : Memory w) :=
  pub 1 + (A.rowPitch : Word w)*m (pub 3).val +
    (m (pub 1-1).val*(A.levelsPerBlock : Word w))*(A.level (m (pub 2).val).val : Word w)

/-- Planner tag and current header selected by the cursor calculation. -/
def dispatchReport (A : Calendar d) (pub : Fin 5 → Word w) (m : Memory w) (i : Fin A.size) : Report w :=
  let ord := m (pub 2).val
  let steps := if ord.val < A.initial.length then 4 else 7
  let gap := pub 1-1
  ⟨boot pub m ++ List.replicate (7+steps) .tick ++ [.read gap (m gap.val)] ++
    List.replicate (2*i.val+3+5) .tick ++
    [.write (pub 4) (LiveStageLink.tagWord w (A.planner i).succ)], some (header A pub m)⟩

theorem ticks (m : Memory w) (n : ℕ) :
    after m (List.replicate n .tick) = m ∧ countProbes (List.replicate n (.tick : Event w)) = 0 ∧
    choiceBits (List.replicate n (.tick : Event w)) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => simpa only [List.replicate_succ, after, List.foldl_cons, update, countProbes,
      choiceBits] using ih

theorem ticks_write (n : ℕ) (a v : Word w) :
    countProbes (List.replicate n .tick ++ [.write a v]) = 1 ∧
      choiceBits (List.replicate n .tick ++ [.write a v]) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simpa only [List.replicate_succ, List.cons_append, countProbes, choiceBits] using ih

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Number of external reads charged for one right-hand side, one for a memory load and zero
for all register operations and inputs. -/
def RHS.reads : RHS r k → ℕ
  | .read _ => 1
  | _ => 0

/-- Total external reads performed by the computation lines before the row is written, counting
repeated loads separately. -/
def Recipe.reads (R : Recipe r k g) : ℕ := (R.lines.map fun a ↦ a.rhs.reads).sum

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- One fixed finite native recipe for a phase of the online calendar. -/
def Phase.recipe (P : Phase g) : Recipe P.registerCount 5 g where
  lines := (List.finRange (g+4)).flatMap P.emit
  dest := P.out 0
  tag := P.out (0 : Fin (g+3)).succ
  start := P.out (0 : Fin (g+2)).succ.succ
  stop := P.out (0 : Fin (g+1)).succ.succ.succ
  params i := P.out i.succ.succ.succ.succ

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

/-- Compute the number of input ports visited in a level by multiplying its site count by its
slot degree. -/
def slots (step : ℕ) := (sites step).mul (degree step)

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- Pack the actual chronological directory before the headers. Capacities of
all persistent per-level arrays and the relative field offsets are preserved. -/
def tightDirectory (L : DescriptorSpace.Layout) (rows : ℕ) : DescriptorSpace.Layout :=
  { L with shape := { L.shape with initialRows := rows, levelPasses := 0, sitePasses := 0 } }

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- The finite plan of row-building recipes for the initial and repeated phases, together with
the number of levels advanced by each block. -/
structure Config (C : Catalog d) (initial phases : ℕ) where
  /-- How many level headers the calendar advances when it moves to the next block. -/
  levelsPerBlock : ℕ
  /-- The recipe and its register count at each initial or repeated phase, producing a
  directory row of the catalog's fixed arity. -/
  recipes : Fin (initial+phases) → Σ r, RowRecipe.Recipe r 5 (arity C)

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- Build the planner calendar for this configuration using the catalog's row pitch and the
configured number of levels per block. -/
def calendar := LevelCalendar.recipeCalendar d initial phases (arity C+3) plan.levelsPerBlock

def dataSlot (P : Pass) : Slot := ⟨worker P,fun _ ↦ 0⟩

/-- The stage slots and their operand mappings, ordered as launcher, data workers, calendar and
row recipes. -/
def slots : Fin D₀ → Slot :=
  Fin.addCases (Fin.cons (fullSlot (Controller.table (arity C))) (fun i ↦ dataSlot (C i)))
    (Fin.cons (fullSlot (LevelCalendar.table (calendar plan))) (fun j ↦ fullSlot (plan.recipes j).2.acceptTable))

def regs := Finset.univ.sup fun s ↦ (slots plan s).regs
def embedRegs (s : Fin D₀) : Fin (slots plan s).regs ↪ Fin (regs plan) :=
  Fin.castLEEmb (Finset.le_sup (f := fun t ↦ (slots plan t).regs) (Finset.mem_univ s))

/-- Embed each stage's instructions into the online program's shared register bank and public
operand table. -/
def tables (s : Fin D₀) := LiveStageLink.widen (slots plan s).table (embedRegs plan s) (slots plan s).publicIndex

/-- The fixed online RAM template linking the widened stage tables with their accepting
handoffs. -/
def template := LiveStageLink.linked (tables plan) (handoff d q₀)

/-- Instantiate the linked online stages with the runtime workspace ports and stage-tag
address. -/
def program (ports : Ports w) := (LiveStageLink.machine (tables plan) (handoff d q₀) ports.data ports.tag).program

/-- Wrap a source-stage report in the online dispatcher's events and apply the accepting
handoff for its stage. -/
def linked (ports : Ports w) (s : Fin D₀) (rep : Report w) :=
  LiveStageLink.linkedReport (handoff d q₀) ports.tag s rep

def source_p1 (slot : Slot) (ports : Ports w) (state : Word w) (m : Memory w) (bs : List Bool) (f : ℕ) :=
  let P := (slot.table.instantiate w (ports.data ∘ slot.publicIndex)).program
  execute P f (P.start state) m bs

theorem call (ports : Ports w) (s : Fin D₀) (state : Word w) (m : Memory w) (bs : List Bool)
    (htag : m ports.tag.val = LiveStageLink.tagWord w s) (fits : D₀ ≤ 2^w)
    {f cap : ℕ} (hcap : f+2*D₀+5 ≤ cap) {rep : Report w}
    (hr : source_p1 (slots plan s) ports state m bs f = some rep) :
    execute (program plan ports) cap ((program plan ports).start state) m bs =
      some (linked ports s rep) := by
  apply LiveStageLink.execute_linked_of_stage _ _ _ _ s fits hcap _ _ htag bs rep
  rw [tables, LiveStageLink.execute_widen_start]
  exact hr

/-- The data worker's closing source report, including the active-frame loads for its bound and
parameters before acceptance. -/
def closedSource (P : Pass) (ports : Ports w) (m : Memory w) :=
  LiveStageLink.prependLog (Frame.loadEvents ports.activeFrame m 0 (P.params+1)) (LiveHeaderBounded.closedReport w)

theorem worker_active (ports : Ports w) (i : Fin d) (state : Word w) (m : Memory w) (bs : List Bool)
    (htag : m ports.tag.val = LiveStageLink.tagWord w i.succ) (fits : D₀ ≤ 2^w)
    (guard : state < stopWord ports.activeFrame m) {f cap : ℕ}
    (hcap : f+3+4*((C i).params+1)+2*D₀+5 ≤ cap) (rep : Report w)
    (hr : let S := ((C i).table.instantiate w (parameters ports.activeFrame m)).program
      execute S f (S.start state) m bs = some rep) :
    execute (program plan ports) cap ((program plan ports).start state) m bs =
      some (linked ports (workerIndex q₀ i) (workerReport (C i) ports.activeFrame m rep)) := by
  apply call plan ports _ state m bs htag fits hcap
  simp only [slots,workerIndex,Fin.addCases_left,Fin.cons_succ]
  change execute (((worker (C i)).table.instantiate w (fun _ ↦ ports.activeFrame)).program) _
    (((worker (C i)).table.instantiate w (fun _ ↦ ports.activeFrame)).program.start state) m bs = _
  rw [execute_worker _ _ _ _ _ guard,hr]
  rfl

theorem worker_stop (ports : Ports w) (i : Fin d) (state : Word w) (m : Memory w)
    (htag : m ports.tag.val = LiveStageLink.tagWord w i.succ) (fits : D₀ ≤ 2^w)
    (guard : stopWord ports.activeFrame m ≤ state) {cap : ℕ}
    (hcap : 4+4*((C i).params+1)+2*D₀+5 ≤ cap) :
    execute (program plan ports) cap ((program plan ports).start state) m [] =
      some (linked ports (workerIndex q₀ i) (closedSource (C i) ports m)) := by
  apply call plan ports _ state m [] htag fits hcap
  simp only [slots,workerIndex,Fin.addCases_left,Fin.cons_succ]
  exact execute_worker_stop (C i) ports.activeFrame state m [] guard 0

theorem returned (ports : Ports w) (index : Fin D₀) (m : Memory w) (rep : Report w)
    {st : Word w} (hs : rep.result = some st) :
    let out := linked ports index rep
    out.result = some st ∧ after m out.events = after m rep.events ∧
      out.probes = rep.probes+1 ∧ choiceBits out.events = choiceBits rep.events := by
  refine ⟨?_,?_,?_,LiveStageLink.linkedReport_choiceBits ..⟩
  · simp [linked, LiveStageLink.linkedReport, LiveStageLink.prependLog, LiveStageLink.exitReport, hs]
  · rw [linked,LiveStageLink.linkedReport_after,hs]
  · rw [linked,LiveStageLink.linkedReport_probes,hs]; simp

/-- Wrap one successful data call with its active-frame loads and the online stage dispatch. -/
def activeReport (C : Catalog d) (q : ℕ) (ports : Ports w) (i : Fin d) (m : Memory w) (rep : Report w) :=
  LiveStageLink.linkedReport (handoff d q) ports.tag (workerIndex q i) (workerReport (C i) ports.activeFrame m rep)

/-- The linked closing report at the worker's exclusive bound, handing control back to the
calendar. -/
def stopReport (C : Catalog d) (q : ℕ) (ports : Ports w) (i : Fin d) (m : Memory w) :=
  LiveStageLink.linkedReport (handoff d q) ports.tag (workerIndex q i) (closedSource (C i) ports m)

theorem active_effect (ports : Ports w) (i : Fin d) (m : Memory w) (rep : Report w)
    {s : Word w} (h : rep.result = some s) :
    let out := activeReport C q₀ ports i m rep
    out.result = some s ∧ after m out.events = after m rep.events ∧
      out.probes = rep.probes+(C i).params+2 ∧ choiceBits out.events = choiceBits rep.events := by
  have cost := Frame.frame_cost ports.activeFrame m 0 ((C i).params+1) (LiveHeaderBounded.activeReport rep)
  obtain ⟨hr,hm,hp,hb⟩ := returned ports (workerIndex q₀ i) m (workerReport (C i) ports.activeFrame m rep) h
  exact ⟨hr, hm.trans cost.2.2.2.1, hp.trans (by rw [workerReport,cost.2.1]; change _ + rep.probes + 1 = _; omega),
    hb.trans cost.2.2.1⟩

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

namespace Script

variable (A : Script)

/-- Each occurrence gets its own finite worker label, even when several
occurrences run the same native table on different operands. -/
def phase (j : Fin A.size) : PhaseRecipe.Phase (Schedule.arity A.catalog) :=
  Phase.ofParams (params_le_arity A.catalog j) j.succ.val (A.visit j).initial (A.visit j).stop
    (A.visit j).params

/-- Compile the visit recipes and block level advance into the online scheduler's
configuration. -/
def plan : Schedule.Online.Config A.catalog A.initial.length A.block.length where
  levelsPerBlock := A.levelsPerBlock
  recipes j := ⟨(A.phase j).registerCount,(A.phase j).recipe⟩

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading local worker operands in a whole-level scan

For each parameter and for the local cursor, the prologue computes
`base + globalRow * stride`, optionally reads the word there, and adds a
fixed offset. The source-worker registers remain zero until its body starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_left)
open _root_.OAI.Computability.VPVNP.CompressorRecords.Frame (update_right)
open _root_.OAI.Computability.VPVNP.LiveStageLink (probe_append)
open _root_.OAI.Computability.VPVNP.LiveStageLink (bits_append)

variable {w r k : ℕ}

/-- Combine the body registers, cached operands, and three temporaries into a single register
bank. -/
def registers (core : Fin r → Word w) (cached : Fin (k+1) → Word w) (temps : Fin 3 → Word w) :
    Fin (Registers r k) → Word w := Fin.append core (Fin.append cached temps)

@[simp] theorem registers_ordinary (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin r) : registers core cache temps (ordinary k j) = core j := Fin.append_left ..
@[simp] theorem registers_slot (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin (k+1)) : registers core cache temps (slot r j) = cache j := by
  simp [registers,slot]
@[simp] theorem registers_scratch (core : Fin r → Word w) (cache : Fin (k+1) → Word w) (temps : Fin 3 → Word w)
    (j : Fin 3) : registers core cache temps (scratch r k j) = temps j := by simp [registers,scratch]

variable (load : Fin (k+1) → Bool)
  (s : Word w)
  (m : Memory w)

/-- Instructions that cache all operands for the current global row and calculate the successor
row cursor. -/
def prologue (r : ℕ) (load : Fin (k+1) → Bool) : List (Op (Registers r k) (Params k)) :=
  [.stateWord (scratch r k 0)] ++ (List.finRange (k+1)).flatMap (operand r load) ++
    [.constant (scratch r k 1) 1,.binary .add (scratch r k 2) (scratch r k 0) (scratch r k 1)]

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlatRowWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed whole-level worker for repeated local descriptor calls

The original worker runs with the computed public operands and local cursor.
A successful return advances the global row cursor, while choice streams,
external effects and rejection agree with the original body.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.FlatRows

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open _root_.OAI.Computability.VPVNP.PrimedStackRAM (contains_indexed)

variable {w p r k : ℕ} (T : Template p r k) (load : Fin (k+1) → Bool)

/-- Number of program counters for the prologue, original body, and final return instruction. -/
abbrev PCs (p r : ℕ) (load : Fin (k+1) → Bool) := (prologue r load).length+p+1

/-- Relocate an original body program counter past the operand-loading prologue. -/
def bodyPC (i : Fin p) : Fin (PCs p r load) :=
  ⟨(prologue r load).length+i.val,by unfold PCs; have := i.isLt; omega⟩

/-- Map a prologue counter into the flattened program, transferring to the original entry when
the prologue finishes. -/
def prePC (j : Fin ((prologue r load).length+1)) : Fin (PCs p r load) :=
  if h : j.val < (prologue r load).length then ⟨j.val,by unfold PCs; omega⟩ else bodyPC (r := r) load T.entry

def badPC : Fin (PCs p r load) := Fin.last ((prologue r load).length+p)

def liftOp : Instr w p r k → Instr w (PCs p r load) (Registers r k) (Params k)
  | .constant a x t => .constant (ordinary k a) x (bodyPC load t)
  | .publicWord a j t => .copy (ordinary k a) (slot r j.castSucc) (bodyPC load t)
  | .stateWord a t => .copy (ordinary k a) (slot r (Fin.last k)) (bodyPC load t)
  | .copy a b t => .copy (ordinary k a) (ordinary k b) (bodyPC load t)
  | .binary op a b c t => .binary op (ordinary k a) (ordinary k b) (ordinary k c) (bodyPC load t)
  | .loadPrivate a b t => .loadPrivate (ordinary k a) (ordinary k b) (bodyPC load t)
  | .storePrivate a b t => .storePrivate (ordinary k a) (ordinary k b) (bodyPC load t)
  | .jumpEq a b y n => .jumpEq (ordinary k a) (ordinary k b) (bodyPC load y) (bodyPC load n)
  | .jumpLt a b y n => .jumpLt (ordinary k a) (ordinary k b) (bodyPC load y) (bodyPC load n)
  | .choose y n => .choose (bodyPC load y) (bodyPC load n)
  | .readExternal a b t => .readExternal (ordinary k a) (ordinary k b) (bodyPC load t)
  | .writeExternal a b t => .writeExternal (ordinary k a) (ordinary k b) (bodyPC load t)
  | .returnState _ => .returnState (scratch r k 2)
  | .accept => .accept
  | .reject => .reject

/-- The whole-level template. The operand array is indexed by (local public
parameter or local cursor, base/stride/bias). -/
def compile : Template (PCs p r load) (Registers r k) (Params k) where
  literalWidth := max 2 T.literalWidth
  entry := prePC T load 0
  code i :=
    let ops := prologue r load
    if hp : i.val < ops.length then
      ((ops[i.val]).emit (prePC T load ⟨i.val+1,by change i.val < (prologue r load).length at hp; omega⟩) (badPC load)).resize _
    else if hb : i.val-ops.length < p then
      liftOp load ((T.code ⟨i.val-ops.length,hb⟩).resize _)
    else .reject

end CompressorRecords.FlatRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessWord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native binary-word choice subroutine

Three registers hold the partial value, the weight of the next bit, and zero.
Doubling the weight wraps to zero exactly after the last of the machine word's
bits. The eight-opcode fragment works at every word width, including zero, and
may be embedded at arbitrary program counters with an arbitrary continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter.GuessWord

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {p r k w : ℕ}

/-- A local prefix of genuine native steps. The relation records every consumed
branch bit and tick, and performs no external probe. -/
inductive Prefix (M : Machine w p r k) : Config w p r → List (Event w) → Config w p r → Prop
  | nil (c) : Prefix M c [] c
  | tick {c next last es} (step : M.program.step c = .localStep next) (tail : Prefix M next es last) :
      Prefix M c (.tick :: es) last
  | choice {c g b last es} (step : M.program.step c = .branch g) (tail : Prefix M (g b) es last) :
      Prefix M c (.choice b :: es) last

variable {M : Machine w p r k} {c c' c'' : Config w p r} {es fs : List (Event w)}

theorem Prefix.append (h : Prefix M c es c') (h' : Prefix M c' fs c'') :
    Prefix M c (es ++ fs) c'' := by
  induction h with
  | nil => exact h'
  | tick hs _ ih => exact .tick hs (ih h')
  | choice hs _ ih => exact .choice hs (ih h')

/-- A valid prefix composes with the genuine RAM interpreter on every
continuation, preserving the external memory and every unconsumed bit. -/
theorem Prefix.execute (h : Prefix M c es c') (fuel : ℕ) (mem : Memory w) (more : List Bool) :
    BurstRAM.execute M.program (fuel + es.length) c mem (choiceBits es ++ more) =
      (BurstRAM.execute M.program fuel c' mem more).map (fun rep => ⟨es ++ rep.events, rep.result⟩) := by
  induction h with
  | nil c => cases hh : BurstRAM.execute M.program fuel c mem more <;> simp [choiceBits, hh]
  | tick hs ht ih | choice hs ht ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    simp [choiceBits, BurstRAM.execute, hs, ih, Option.map_map, Function.comp_def, Report.prepend]

/-- A stream that stops before the last required binary choice rejects,
independently of the continuation and the available instruction fuel. -/
theorem Prefix.execute_short (h : Prefix M c es c') (fuel : ℕ) (mem : Memory w)
    (bits rest : List Bool) (b : Bool) (hs : choiceBits es = bits ++ b :: rest) :
    BurstRAM.execute M.program fuel c mem bits = none := by
  induction h generalizing bits fuel with
  | nil =>
    have hh := congrArg List.length hs
    simp [choiceBits] at hh
  | tick hstep _ ih =>
    cases fuel with
    | zero => rfl
    | succ fuel => simp [BurstRAM.execute, hstep, ih fuel bits hs]
  | @choice c g bit last es hstep htail ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases bits with
      | nil => simp [BurstRAM.execute, hstep]
      | cons t bits =>
        obtain ⟨rfl, he⟩ := List.cons.inj hs
        simp [BurstRAM.execute, hstep, ih fuel bits he]

theorem step_at {pc : Fin 8 → Fin p} {reg : Fin 3 ↪ Fin r} {done : Fin p}
    (hc : Contains M pc reg done) (i : Fin 8) (hpc : c.pc = pc i) :
    M.program.step c = (instruction w pc reg done i).run M.publicData c := by
  simp [Machine.program, hpc, hc i]

theorem next_bit {pc : Fin 8 → Fin p} {reg : Fin 3 ↪ Fin r} {done : Fin p}
    (hc : Contains M pc reg done) (hpc : c.pc = pc 3) (hz : c.reg (reg 2) = 0)
    (hplace : c.reg (reg 1) ≠ 0) (b : Bool) :
    let gain := if b then c.reg (reg 1) else c.reg (reg 2)
    let ca := c.put (pc 7) (reg 0) (c.reg (reg 0) + gain)
    let cb := ca.put (pc 3) (reg 1) (ca.reg (reg 1) + ca.reg (reg 1))
    Prefix M c [.tick, .choice b, .tick, .tick] cb := by
  dsimp only
  have ht : M.program.step c = .localStep {c with pc := pc 4} := by
    rw [step_at hc 3 hpc]
    change CallAction.localStep {c with pc := if c.reg (reg 2) < c.reg (reg 1) then pc 4 else done} = _
    have hpos : 0 < c.reg (reg 1) := Fin.pos_iff_ne_zero.mpr hplace
    simp [hz, hpos]
  apply Prefix.tick ht
  let ct := {c with pc := pc 4}
  have hb : M.program.step ct = .branch (fun b => {ct with pc := if b then pc 5 else pc 6}) :=
    step_at hc 4 rfl
  apply Prefix.choice hb
  cases b with
  | false =>
    apply Prefix.tick (step_at hc 6 rfl)
    exact Prefix.tick (step_at hc 7 rfl) (.nil _)
  | true =>
    apply Prefix.tick (step_at hc 5 rfl)
    exact Prefix.tick (step_at hc 7 rfl) (.nil _)

theorem weight_ne_zero {i : ℕ} (hi : i < w) : ((2^i : ℕ) : Word w) ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)] at he
  exact (Nat.two_pow_pos i).ne' he

/-- Execute the exact choices remaining at a loop entry. -/
theorem loop {pc : Fin 8 → Fin p} {reg : Fin 3 ↪ Fin r} {done : Fin p}
    (hc : Contains M pc reg done) (bits : List Bool) (c : Config w p r)
    (i : ℕ) (hwidth : i + bits.length = w) (hpc : c.pc = pc 3)
    (hz : c.reg (reg 2) = 0) (hp : c.reg (reg 1) = ((2^i : ℕ) : Word w)) :
    ∃ out, Prefix M c (events bits) out ∧ out.pc = done ∧
      out.reg (reg 0) = c.reg (reg 0) + c.reg (reg 1) * (value bits : Word w) ∧
      (∀ j, j ∉ Set.range reg → out.reg j = c.reg j) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent ∧ out.reg (reg 1) = 0 ∧ out.reg (reg 2) = 0 := by
  induction bits generalizing i c with
  | nil =>
    have he : c.reg (reg 1) = 0 := by
      simp only [List.length_nil, Nat.add_zero] at hwidth
      rw [hp, hwidth]
      exact Fin.ext (Nat.mod_self _)
    refine ⟨{c with pc := done}, Prefix.tick ?_ (.nil _), rfl, by simp [value], fun _ _ => rfl, rfl, rfl, he, hz⟩
    rw [step_at hc 3 hpc]
    change CallAction.localStep {c with pc := if c.reg (reg 2) < c.reg (reg 1) then pc 4 else done} = _
    simp [he, hz]
  | cons b bits ih =>
    let gain := if b then c.reg (reg 1) else c.reg (reg 2)
    let ca := c.put (pc 7) (reg 0) (c.reg (reg 0) + gain)
    let cb := ca.put (pc 3) (reg 1) (ca.reg (reg 1) + ca.reg (reg 1))
    have hv : i < w := by simp only [List.length_cons] at hwidth; omega
    have pref := next_bit hc hpc hz (hp ▸ weight_ne_zero hv) b
    have hpow : ((2^(i+1) : ℕ) : Word w) = ((2^i : ℕ) : Word w) + ((2^i : ℕ) : Word w) := by
      rw [pow_succ, Nat.mul_two, Nat.cast_add]
    have hplace : cb.reg (reg 1) = ((2^(i+1) : ℕ) : Word w) := by
      simp [cb, ca, Config.put, hp, hpow]
    obtain ⟨out, hpref, hdone, hacc, hother, hpriv, hpersist, hzero⟩ := ih cb (i+1)
      (by simp only [List.length_cons] at hwidth; omega) rfl
      (by simp [cb, ca, Config.put, hz]) hplace
    refine ⟨out, pref.append hpref, hdone, ?_, ?_, hpriv, hpersist, hzero⟩
    · rw [hacc]
      cases b <;>
        simp [cb, ca, Config.put, gain, hz, value] <;> ring
    · intro j hj
      have hj₀ : j ≠ reg 0 := fun e => hj ⟨0, e.symm⟩
      have hj₁ : j ≠ reg 1 := fun e => hj ⟨1, e.symm⟩
      rw [hother j hj]
      simp [cb, ca, Config.put, Function.update_of_ne hj₀, Function.update_of_ne hj₁]

/-- The complete event list including the three register initializations. -/
def trace (v : Word w) : List (Event w) := [.tick, .tick, .tick] ++ events (wordBits v)

/-- Exact register file at loop exit. Both temporary registers contain zero. -/
def resultRegs (reg : Fin 3 ↪ Fin r) (rs : Fin r → Word w) (v : Word w) : Fin r → Word w :=
  Function.update (Function.update (Function.update rs (reg 2) 0) (reg 1) 0) (reg 0) v

/-- From its entry the native subroutine consumes exactly the canonical bits of
the output word, uses `4*w+4` private instructions, and returns to its chosen
continuation. Every external address and every other register is preserved. -/
theorem native_exact (M : Machine w p r k) (pc : Fin 8 → Fin p) (reg : Fin 3 ↪ Fin r) (done : Fin p)
    (hc : Contains M pc reg done) (c : Config w p r) (hpc : c.pc = pc 0) (v : Word w) :
    Prefix M c (trace v) ⟨done, c.persistent, resultRegs reg c.reg v, c.privateMem⟩ := by
  let z := c.put (pc 1) (reg 2) 0
  let a := z.put (pc 2) (reg 0) 0
  let start := a.put (pc 3) (reg 1) 1
  have hinit : Prefix M c [.tick, .tick, .tick] start :=
    .tick (step_at hc 0 hpc) (.tick (step_at hc 1 rfl) (.tick (step_at hc 2 rfl) (.nil _)))
  obtain ⟨out, pref, he, hr, hrest, hp, hs, hw, hz⟩ := loop hc (wordBits v) start 0 (by simp) rfl
    (by simp [start, a, z, Config.put]) (by simp [start])
  have hr₀ : out.reg (reg 0) = v := by simpa [start, a, Config.put] using hr
  have hout : out = ⟨done, c.persistent, resultRegs reg c.reg v, c.privateMem⟩ := by
    have hregs : out.reg = resultRegs reg c.reg v := by
      funext j
      by_cases hj : j ∈ Set.range reg
      · obtain ⟨i, rfl⟩ := hj
        fin_cases i <;> simp [resultRegs, hr₀, hw, hz]
      · have hnot (i : Fin 3) : j ≠ reg i := fun e => hj ⟨i, e.symm⟩
        rw [hrest j hj]
        simp [resultRegs, start, a, z, Config.put, Function.update_of_ne (hnot _)]
    cases out
    congr
  rw [← hout]
  exact hinit.append pref

theorem native (M : Machine w p r k) (pc : Fin 8 → Fin p) (reg : Fin 3 ↪ Fin r) (done : Fin p)
    (hc : Contains M pc reg done) (c : Config w p r) (hpc : c.pc = pc 0) (v : Word w) :
    ∃ out es, Prefix M c es out ∧ es.length = 4*w+4 ∧ choiceBits es = wordBits v ∧
      out.pc = done ∧ out.reg (reg 0) = v ∧ (∀ j, j ∉ Set.range reg → out.reg j = c.reg j) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  refine ⟨_, _, native_exact M pc reg done hc c hpc v, by simp [trace], by simp [trace, choiceBits],
    rfl, by simp [resultRegs], ?_, rfl, rfl⟩
  intro j hj
  have hnot (i : Fin 3) : j ≠ reg i := fun e => hj ⟨i, e.symm⟩
  simp [resultRegs, Function.update_of_ne (hnot _)]

/-- Every complete word-width string is the encoding of its unique output. -/
theorem exists_wordBits (bs : List Bool) (h : bs.length = w) : ∃ v : Word w, wordBits v = bs := by
  let f (i : Fin w) := bs.get (i.cast h.symm)
  refine ⟨(RAMSerialization.wordBits w).symm f, ?_⟩
  rw [wordBits, Equiv.apply_symm_apply]
  apply List.ext_getElem (List.length_ofFn.trans h.symm)
  intro i hi hi'
  simp [f]

theorem native_short {M : Machine w p r k} {pc : Fin 8 → Fin p} {reg : Fin 3 ↪ Fin r} {done : Fin p}
    (hc : Contains M pc reg done) (c : Config w p r) (hpc : c.pc = pc 0) (bits : List Bool)
    (hs : bits.length < w) (fuel : ℕ) (mem : Memory w) :
    BurstRAM.execute M.program fuel c mem bits = none := by
  let tail := List.replicate (w - bits.length - 1) false
  obtain ⟨v, hv⟩ := exists_wordBits (w := w) (bits ++ false :: tail) (by simp [tail]; omega)
  obtain ⟨out, es, he, _, hb, _⟩ := native M pc reg done hc c hpc v
  exact he.execute_short fuel mem bits tail false (hb.trans hv)

end PrimedCounter.GuessWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessFlow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling the word-guess loop in the auxiliary program

The word chooser is a structured block in the same finite control graph as
the input passes, stack operations, mark checks, and histogram comparison.
Its native correctness holds at any linked occurrence in that graph.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter.GuessWord

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM

variable {r k p w : ℕ}

/-- Structured representation of the eight instructions for one word. -/
def flow (reg : Fin 3 ↪ Fin r) : Flow r k :=
  .seq (.line (.constant (reg 2) 0)) <|
  .seq (.line (.constant (reg 0) 0)) <|
  .seq (.line (.constant (reg 1) 1)) <|
  .whileLt (reg 2) (reg 1) <| .seq
    (.branch (.line (.binary .add (reg 0) (reg 0) (reg 1)))
             (.line (.binary .add (reg 0) (reg 0) (reg 2))))
    (.line (.binary .add (reg 1) (reg 1) (reg 1)))

/-- Local labels in instruction order, from the first constant to the doubling. -/
def flowLabels (reg : Fin 3 ↪ Fin r) : Fin 8 → (flow (k := k) reg).Label :=
  ![.inl (), .inr (.inl ()), .inr (.inr (.inl ())), .inr (.inr (.inr (.inl ()))),
    .inr (.inr (.inr (.inr (.inl (.inl ()))))),
    .inr (.inr (.inr (.inr (.inl (.inr (.inl ())))))),
    .inr (.inr (.inr (.inr (.inl (.inr (.inr ())))))),
    .inr (.inr (.inr (.inr (.inr ()))))]

theorem contains_flow {M : Machine w p r k} {reg : Fin 3 ↪ Fin r}
    {label : (flow (k := k) reg).Label → Fin p} {done bad : Fin p}
    (hc : Flow.Linked M (flow reg) label done bad) :
    Contains M (label ∘ flowLabels reg) reg done := by
  intro i
  fin_cases i <;> exact hc.atLabel (flowLabels reg _)

/-- A full word read inside a compiled compound program reaches the next
linked block with its output register set to the chosen word. -/
theorem flow_native {M : Machine w p r k} {reg : Fin 3 ↪ Fin r}
    {label : (flow (k := k) reg).Label → Fin p} {done bad : Fin p}
    (hc : Flow.Linked M (flow reg) label done bad) (c : Config w p r)
    (hpc : c.pc = label (flow reg).entry) (v : Word w) :
    ∃ out es, Prefix M c es out ∧ es.length = 4*w+4 ∧ choiceBits es = wordBits v ∧
      out.pc = done ∧ out.reg (reg 0) = v ∧ (∀ j, j ∉ Set.range reg → out.reg j = c.reg j) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent :=
  native M _ reg done (contains_flow hc) c hpc v

theorem flow_native_exact {M : Machine w p r k} {reg : Fin 3 ↪ Fin r}
    {label : (flow (k := k) reg).Label → Fin p} {done bad : Fin p}
    (hc : Flow.Linked M (flow reg) label done bad) (c : Config w p r)
    (hpc : c.pc = label (flow reg).entry) (v : Word w) :
    Prefix M c (trace v) ⟨done, c.persistent, resultRegs reg c.reg v, c.privateMem⟩ :=
  native_exact M _ reg done (contains_flow hc) c hpc v

end PrimedCounter.GuessWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native RAM admission for a compressor motif

Appendix E scans the outer indices of Theorem 6.1 in supply-edge order. This
finite instruction table reads each coordinate as a full machine word, checks
its cap, stores the payload, and accumulates the cleared quadratic score. Both
valid and rejected prefixes can be embedded in larger native programs. For a
complete call the successful streams are exactly the encodings admitted by
the motif inequality. The complete call reads the repetition count from persistent state and
computes its cap and energy limit using fixed motif coefficients.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open PrimedCounter.GuessWord

namespace MotifChoiceRAM

variable {w d p : ℕ}

/-- The public datum at a coordinate is its fixed cleared quadratic coefficient.
Only the three numerical bounds/counters in the incoming registers depend on the call. -/
def coordinate (i : Fin d) : Flow (6+d) d :=
  let r := low d
  .seq (PrimedCounter.GuessWord.flow (reader d)) <|
  .seq (.line (.guardLt (r 0) (r 3))) <|
  .seq (.line (.copy (slot i) (r 0))) <|
  .seq (.line (.publicWord (r 1) i)) <|
  .seq (.line (.binary .mul (r 0) (r 0) (r 0))) <|
  .seq (.line (.binary .mul (r 0) (r 1) (r 0)))
       (.line (.binary .add (r 4) (r 4) (r 0)))

/-- The final comparison is performed even when the supply arity is zero. -/
def scan : List (Fin d) → Flow (6+d) d
  | [] => .line (.guardLt (low d 4) (low d 5))
  | i :: is => .seq (coordinate i) (scan is)

theorem bits_append {w : ℕ} (es fs : List (Event w)) :
    choiceBits (es ++ fs) = choiceBits es ++ choiceBits fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [choiceBits, ih]

theorem line_step {r k : ℕ} {M : Machine w p r k} {op : Op r k}
    {label : (Flow.line op).Label → Fin p} {stop bad : Fin p}
    (h : Flow.Linked M (.line op) label stop bad) (c : Config w p r)
    (hc : c.pc = label ()) :
    M.program.step c = ((op.emit stop bad).resize w).run M.publicData c := by
  change (M.code c.pc).run _ _ = _
  rw [hc, h.atLabel ()]
  rfl

def entryPC {r k : ℕ} {M : Machine w p r k} {a : Flow r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (_ : Flow.Linked M a label stop bad) : Fin p := label a.entry

/-- A successful coordinate choice executes the native eight-label word reader
and six deterministic instructions. The coordinate slot is retained for the descriptor. -/
theorem coordinate_prefix {M : Machine w p (6+d) d} {i : Fin d}
    {label : (coordinate i).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (coordinate i) label stop bad) (c : Config w p (6+d))
    (hpc : c.pc = label (coordinate i).entry) (v : Word w)
    (hcap : v < c.reg (low d 3)) :
    ∃ out es, Prefix M c es out ∧ es.length = 4*w+10 ∧ choiceBits es = wordBits v ∧
      out.pc = stop ∧ out.reg (low d 3) = c.reg (low d 3) ∧
      out.reg (low d 4) = c.reg (low d 4) + M.publicData i * (v*v) ∧
      out.reg (low d 5) = c.reg (low d 5) ∧
      (∀ j, out.reg (slot j) = if j = i then v else c.reg (slot j)) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  let g := hc.seqRight
  let a := g.seqRight
  let b := a.seqRight
  let s := b.seqRight
  let t := s.seqRight
  obtain ⟨q,es,hpre,hlen,hbits,hq,hw,ho,hpriv,hstate⟩ := flow_native hc.seqLeft c hpc v
  change q.reg (low d 0) = v at hw
  have keep (j : Fin 6) (hj : 3 ≤ j.val) := ho _ (outside_reader j hj)
  have slots (j : Fin d) := ho _ (slot_outside j)
  have guard := line_step g.seqLeft q hq
  let qa : Config w p (6+d) := {q with pc := entryPC a}
  let qb := qa.put (entryPC b) (slot i) v
  let qs := qb.put (entryPC s) (low d 1) (M.publicData i)
  let qt := qs.put (entryPC t) (low d 0) (v*v)
  let qu := qt.put (entryPC t.seqRight) (low d 0) (M.publicData i * (v*v))
  let qf := qu.put stop (low d 4) (c.reg (low d 4) + M.publicData i * (v*v))
  have hg : M.program.step q = .localStep qa := by
    rw [guard]; simp only [Op.emit, Instr.resize, Instr.run, hw, keep 3 (by decide), hcap, ↓reduceIte]
    rfl
  have ha : M.program.step qa = .localStep qb := by
    rw [line_step a.seqLeft qa rfl]; simp only [Op.emit, Instr.resize, Instr.run, qa, hw]; rfl
  have hb : M.program.step qb = .localStep qs := by rw [line_step b.seqLeft qb rfl]; rfl
  have hs : M.program.step qs = .localStep qt := by
    rw [line_step s.seqLeft qs rfl]
    simp (config := {decide := true}) [Op.emit, Instr.resize, Instr.run, BinaryOp.eval, qt, qs, qb, qa,
      Config.put, hw, Function.update]
    rfl
  have ht : M.program.step qt = .localStep qu := by
    rw [line_step t.seqLeft qt rfl]
    simp (config := {decide := true}) [Op.emit, Instr.resize, Instr.run, BinaryOp.eval, qu, qt, qs,
      Config.put, Function.update]
    rfl
  have hu : M.program.step qu = .localStep qf := by
    rw [line_step t.seqRight qu rfl]
    simp (config := {decide := true}) [Op.emit, Instr.resize, Instr.run, BinaryOp.eval, qf, qu, qt, qs,
      qb, qa, Config.put, Function.update, keep 4 (by decide)]
  let ticks : List (Event w) := [.tick,.tick,.tick,.tick,.tick,.tick]
  have hticks : Prefix M q ticks qf := .tick hg (.tick ha (.tick hb (.tick hs (.tick ht (.tick hu (.nil _))))))
  refine ⟨qf, es ++ ticks, hpre.append hticks, ?_, ?_, rfl, ?_, by simp [qf], ?_, ?_, hpriv,hstate⟩
  · simp [ticks, hlen]
  · simp [ticks, bits_append, hbits, choiceBits]
  · simp (config := {decide := true}) [qf, qu, qt, qs, qb, qa, Config.put, Function.update, keep 3 (by decide)]
  · simp (config := {decide := true}) [qf, qu, qt, qs, qb, qa, Config.put, Function.update, keep 5 (by decide)]
  · intro j
    simp [qf, qu, qt, qs, qb, qa, Config.put, Function.update, slots]

/-- Full-word choices in the prescribed order of the descriptor scan. -/
def encoding (is : List (Fin d)) (v : Fin d → Word w) : List Bool :=
  is.flatMap (fun i => wordBits (v i))

/-- Energy is accumulated over the coordinates actually visited by the scan. -/
def score (is : List (Fin d)) (weights v : Fin d → Word w) : ℕ :=
  (is.map (fun i => (weights i).val * (v i).val ^ 2)).sum

/-- The accepting prefix uses one final guard and `4*w+10` native steps per
coordinate, and every visited slot holds exactly its encoded coordinate. -/
theorem scan_prefix {M : Machine w p (6+d) d} (is : List (Fin d))
    {label : (scan is).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (scan is) label stop bad) (c : Config w p (6+d))
    (hpc : c.pc = label (scan is).entry) (v : Fin d → Word w)
    (hcap : ∀ i ∈ is, v i < c.reg (low d 3))
    (hscore : (c.reg (low d 4)).val + score is M.publicData v < (c.reg (low d 5)).val) :
    ∃ out es, Prefix M c es out ∧ es.length = is.length * (4*w+10) + 1 ∧
      choiceBits es = encoding is v ∧ out.pc = stop ∧
      (out.reg (low d 4)).val = (c.reg (low d 4)).val + score is M.publicData v ∧
      (∀ j, out.reg (slot j) = if j ∈ is then v j else c.reg (slot j)) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  induction is generalizing c with
  | nil =>
    have ht : c.reg (low d 4) < c.reg (low d 5) := by simpa [score] using hscore
    have hs : M.program.step c = .localStep {c with pc := stop} := by
      rw [line_step hc c hpc]; simp [Op.emit, Instr.resize, Instr.run, ht]
    refine ⟨_, [.tick], .tick hs (.nil _), by simp, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · simp [score]
    · simp
  | cons i is ih =>
    obtain ⟨q,es,hpre,hlen,hbits,hq,hcap',hs,hlimit,hslots,hpriv,hstate⟩ :=
      coordinate_prefix hc.seqLeft c hpc (v i) (hcap i (by simp))
    have htotal := hscore
    simp only [score, List.map_cons, List.sum_cons] at htotal
    have hbound := (c.reg (low d 5)).isLt
    have hnew : (q.reg (low d 4)).val = (c.reg (low d 4)).val +
        (M.publicData i).val * (v i).val ^ 2 := by rw [hs]; apply scoreWord_exact; omega
    obtain ⟨out,fs,hpost,hflen,hfbits,ho,he,hvs,hp,ht⟩ := ih hc.seqRight q hq
      (fun j hj => hcap' ▸ hcap j (List.mem_cons_of_mem _ hj))
      (by rw [hnew,hlimit]; simpa [score, Nat.add_assoc] using htotal)
    refine ⟨out,es++fs,hpre.append hpost,?_,?_,ho,?_,?_,hp.trans hpriv,ht.trans hstate⟩
    · simp [hlen,hflen,Nat.add_mul]; omega
    · simp [bits_append,hbits,hfbits,encoding]
    · simp [he,hnew,score,Nat.add_assoc]
    · intro j
      by_cases hj : j ∈ is <;> by_cases hji : j = i <;> simp_all

/-- An out-of-range coordinate transfers to the actual rejecting continuation
immediately after the word read and its guard, before performing arithmetic. -/
theorem coordinate_reject {M : Machine w p (6+d) d} {i : Fin d}
    {label : (coordinate i).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (coordinate i) label stop bad) (c : Config w p (6+d))
    (hpc : c.pc = label (coordinate i).entry) (v : Word w)
    (hcap : ¬ v < c.reg (low d 3)) :
    ∃ out es, Prefix M c es out ∧ es.length = 4*w+5 ∧ choiceBits es = wordBits v ∧ out.pc = bad := by
  obtain ⟨q,es,hpre,hlen,hbits,hq,hw,ho,_⟩ := flow_native hc.seqLeft c hpc v
  change q.reg (low d 0) = v at hw
  have hg : M.program.step q = .localStep {q with pc := bad} := by
    rw [line_step hc.seqRight.seqLeft q hq]
    simp [Op.emit, Instr.resize, Instr.run, hw, ho _ (outside_reader 3 (by decide)), hcap]
  refine ⟨_,es ++ [.tick],hpre.append (.tick hg (.nil _)),?_,?_,rfl⟩
  · simp [hlen]
  · simp [bits_append,hbits,choiceBits]

theorem reject_at {r k : ℕ} (M : Machine w p r k) (c : Config w p r) (m : Memory w)
    (bits : List Bool) (fuel : ℕ) (h : M.code c.pc = .reject) : execute M.program fuel c m bits = none := by
  cases fuel <;> simp [execute,Machine.program,h,Instr.run]

theorem score_mono (is : List (Fin d)) (weight v t : Fin d → Word w)
    (h : ∀ i ∈ is, v i ≤ t i) : score is weight v ≤ score is weight t := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (weight i).val * (v i).val ^ 2 + score is weight v ≤
      (weight i).val * (t i).val ^ 2 + score is weight t
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h i (by simp)) _))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem encoding_congr (is : List (Fin d)) {v t : Fin d → Word w} (h : ∀ i ∈ is, v i = t i) :
    encoding is v = encoding is t := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change wordBits (v i) ++ encoding is v = wordBits (t i) ++ encoding is t
    rw [h i (by simp), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem score_congr (is : List (Fin d)) (weights : Fin d → Word w) {v t : Fin d → Word w}
    (h : ∀ i ∈ is, v i = t i) : score is weights v = score is weights t := by
  apply Nat.le_antisymm <;> apply score_mono
  · intro i hi; rw [h i hi]
  · intro i hi; rw [h i hi]

/-- Every successful machine stream consists of complete words, has exactly the
prescribed length, and passes both numerical tests. The fit condition covers the entire
box so that an overweight candidate cannot gain admission by wrapping around. -/
theorem scan_sound {M : Machine w p (6+d) d} (is : List (Fin d)) (hnd : is.Nodup)
    {label : (scan is).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (scan is) label stop bad) (hstop : M.code stop = .accept)
    (hbad : M.code bad = .reject) (c : Config w p (6+d)) (hpc : c.pc = label (scan is).entry)
    (mem : Memory w) (bits : List Bool)
    (hfit : (c.reg (low d 4)).val + score is M.publicData (fun _ => c.reg (low d 3)) < 2^w)
    (hrun : (execute M.program (is.length * (4*w+10) + 2) c mem bits).isSome) :
    ∃ v : Fin d → Word w, bits = encoding is v ∧ (∀ i ∈ is, v i < c.reg (low d 3)) ∧
      (c.reg (low d 4)).val + score is M.publicData v < (c.reg (low d 5)).val := by
  induction is generalizing c bits with
  | nil =>
    have hs := line_step hc c hpc
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at hrun
    rw [execute, hs] at hrun
    by_cases ht : c.reg (low d 4) < c.reg (low d 5)
    · have he : bits = [] := by
        cases bits <;> simp_all [Op.emit, Instr.resize, Instr.run, execute, Machine.program]
      exact ⟨fun _ => 0,he,by simp,by simpa [score] using ht⟩
    · simp [Op.emit, Instr.resize, Instr.run, ht, execute, Machine.program, hbad] at hrun
  | cons i is ih =>
    let tailFuel := is.length * (4*w+10) + 2
    by_cases short : bits.length < w
    · have hh := native_short (contains_flow hc.seqLeft.seqLeft) c hpc bits short
        ((i :: is).length * (4*w+10) + 2) mem
      rw [hh] at hrun; contradiction
    obtain ⟨x,hx⟩ := exists_wordBits (w := w) (bits.take w) (by simp [Nat.le_of_not_gt short])
    let tail := bits.drop w
    have hsplit : bits = wordBits x ++ tail := by rw [hx]; exact (List.take_append_drop w bits).symm
    by_cases hcap : x < c.reg (low d 3)
    · obtain ⟨q,es,hpre,hlen,hbits,hq,hcap',hs,hlimit,_⟩ := coordinate_prefix hc.seqLeft c hpc x hcap
      have hlen' : (i :: is).length * (4*w+10) + 2 = tailFuel + es.length := by
        simp [tailFuel,hlen,Nat.add_mul]; omega
      rw [hsplit, ← hbits, hlen', hpre.execute] at hrun
      have ht : (execute M.program tailFuel q mem tail).isSome := by simpa using hrun
      have headLe : (M.publicData i).val * x.val ^ 2 ≤
          (M.publicData i).val * (c.reg (low d 3)).val ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Fin.le_iff_val_le_val.mp hcap.le) _)
      have hfit' := hfit
      change (c.reg (low d 4)).val + ((M.publicData i).val * (c.reg (low d 3)).val ^ 2 +
        score is M.publicData (fun _ => c.reg (low d 3))) < 2^w at hfit'
      have hnew : (q.reg (low d 4)).val = (c.reg (low d 4)).val + (M.publicData i).val * x.val ^ 2 := by
        rw [hs]; apply scoreWord_exact; omega
      obtain ⟨v,he,hbox,hscore⟩ := ih (List.nodup_cons.mp hnd).2 hc.seqRight q hq tail
        (by rw [hnew,hcap']; omega) ht
      let v' := Function.update v i x
      have same (j : Fin d) (hj : j ∈ is) : v' j = v j :=
        Function.update_of_ne (by rintro rfl; exact (List.nodup_cons.mp hnd).1 hj) ..
      refine ⟨v',?_,?_,?_⟩
      · change bits = wordBits (v' i) ++ encoding is v'
        rw [encoding_congr is same, ← he]; simpa [v'] using hsplit
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · simpa [v'] using hcap
        · rw [same j h, ← hcap']; exact hbox j h
      · change (c.reg (low d 4)).val + ((M.publicData i).val * (v' i).val ^ 2 +
          score is M.publicData v') < _
        rw [score_congr is M.publicData same, ← Nat.add_assoc, ← hlimit]
        simpa [v',hnew] using hscore
    · obtain ⟨q,es,hpre,hlen,hbits,hq⟩ := coordinate_reject hc.seqLeft c hpc x hcap
      have hlen' : (i :: is).length * (4*w+10) + 2 = (tailFuel+5) + es.length := by
        simp [tailFuel,hlen,Nat.add_mul]; omega
      rw [hsplit, ← hbits, hlen', hpre.execute, reject_at M q mem tail _ (hq ▸ hbad)] at hrun
      contradiction

/-- Complete calls of the linked native scan are exactly the canonical encodings
of admitted vectors. Extra or truncated streams fail, including at zero supply arity. -/
theorem scan_execute_iff {M : Machine w p (6+d) d} (is : List (Fin d)) (hnd : is.Nodup)
    {label : (scan is).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (scan is) label stop bad) (hstop : M.code stop = .accept)
    (hbad : M.code bad = .reject) (c : Config w p (6+d)) (hpc : c.pc = label (scan is).entry)
    (mem : Memory w) (bits : List Bool)
    (hfit : (c.reg (low d 4)).val + score is M.publicData (fun _ => c.reg (low d 3)) < 2^w) :
    (execute M.program (is.length * (4*w+10) + 2) c mem bits).isSome ↔
      ∃ v : Fin d → Word w, bits = encoding is v ∧ (∀ i ∈ is, v i < c.reg (low d 3)) ∧
        (c.reg (low d 4)).val + score is M.publicData v < (c.reg (low d 5)).val := by
  refine ⟨scan_sound is hnd hc hstop hbad c hpc mem bits hfit, ?_⟩
  rintro ⟨v,rfl,hcap,hscore⟩
  obtain ⟨out,es,hpre,hlen,hbits,hout,_⟩ := scan_prefix is hc c hpc v hcap hscore
  have he := hpre.execute 1 mem []
  simp only [List.append_nil, hbits, hlen] at he
  rw [show is.length * (4*w+10) + 2 = 1 + (is.length * (4*w+10) + 1) by omega, he]
  simp [execute, Machine.program, hout, hstop, Instr.run]

/-- With supply slots in numerical order the scan consumes the concatenation
of the little-endian word representations, including leading zero bits. -/
theorem full_encoding (v : Fin d → Word w) :
    encoding (List.finRange d) v = (List.ofFn (fun i => wordBits (v i))).flatten := by
  simp [encoding, List.flatMap_def, List.finRange, List.map_ofFn, Function.comp_def]

/-- The public quadratic coefficients include the squared radius denominator;
the accumulator therefore computes the complete left side of the admission test. -/
theorem full_score {S : Type*} [Fintype S] (order : Fin d ≃ S) (q : S → ℚ) (R : ℚ)
    (weights v : Fin d → Word w)
    (hweights : ∀ i, (weights i).val = MotifAdmission.weight q (order i) * R.den ^ 2) :
    score (List.finRange d) weights v =
      MotifAdmission.energy q (fun e => (v (order.symm e)).val) * R.den ^ 2 := by
  simp only [score, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hweights,
    MotifAdmission.energy, Finset.sum_mul]
  rw [← order.sum_comp (fun e => MotifAdmission.weight q e * (v (order.symm e)).val ^ 2 * R.den ^ 2)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply]
  ring

/-- With positive supply masses and representable bounds, acceptance of the actual
machine agrees with the integer admission test used in the outer sum of Theorem 6.1. -/
theorem scan_admit_iff {S : Type*} [Fintype S] (order : Fin d ≃ S) (q : S → ℚ)
    (hq : ∀ e, 0 < q e) (u L : ℕ) (R : ℚ) {M : Machine w p (6+d) d}
    {label : (scan (List.finRange d)).Label → Fin p} {stop bad : Fin p}
    (hc : Flow.Linked M (scan (List.finRange d)) label stop bad) (hstop : M.code stop = .accept)
    (hbad : M.code bad = .reject) (c : Config w p (6+d)) (hpc : c.pc = label (scan (List.finRange d)).entry)
    (hweights : ∀ i, (M.publicData i).val = MotifAdmission.weight q (order i) * R.den ^ 2)
    (hcap : (c.reg (low d 3)).val = MotifAdmission.payloadCap q u L R + 1)
    (hzero : (c.reg (low d 4)).val = 0)
    (hlimit : (c.reg (low d 5)).val = (u * L * R.num.natAbs) ^ 2 * MotifAdmission.denominator q + 1)
    (hfit : score (List.finRange d) M.publicData (fun _ => c.reg (low d 3)) < 2^w)
    (mem : Memory w) (bits : List Bool) :
    (execute M.program (d * (4*w+10) + 2) c mem bits).isSome ↔
      ∃ v : Fin d → Word w, bits = encoding (List.finRange d) v ∧
        MotifAdmission.admit q (fun e => (v (order.symm e)).val) u L R = true := by
  have he := scan_execute_iff (List.finRange d) (List.nodup_finRange _) hc hstop hbad c hpc mem bits
    (by simpa [hzero] using hfit)
  simp only [List.length_finRange, hzero, Nat.zero_add, hlimit, Nat.lt_succ_iff] at he
  rw [he]
  apply exists_congr
  intro v
  rw [full_score order q R M.publicData v hweights]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,hv⟩; exact decide_eq_true hv
  · intro hv
    refine ⟨?_, of_decide_eq_true hv⟩
    intro i _
    apply Fin.lt_def.mpr
    rw [hcap, Nat.lt_succ_iff]
    simpa using MotifAdmission.payload_le_cap q hq (fun e => (v (order.symm e)).val) u L R hv (order i)

end MotifChoiceRAM
end CompressorRecords

namespace CompressorRecords.MotifChoiceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter.GuessWord

variable {n w pcCount : ℕ}

/-- The unit term has no payload. Write the zero descriptor without guessing
bits, even when the incoming register file still holds the preceding motif. -/
def unitSlots : List (Fin n) → Flow (6 + n) n
  | [] => .line (.constant (low n 4) 0)
  | i :: rest => .seq (.line (.constant (slot i) 0)) (unitSlots rest)

theorem constantStep {M : Machine w pcCount (6 + n) n} {dst : Fin (6 + n)}
    {label : (Flow.line (k := n) (.constant dst 0)).Label → Fin pcCount} {stop bad : Fin pcCount}
    (hc : Flow.Linked M (.line (.constant dst 0)) label stop bad) (c : Config w pcCount (6+n))
    (hpc : c.pc = label ()) :
    M.program.step c = .localStep (c.put stop dst 0) := by
  change (M.code c.pc).run _ _ = _
  rw [hpc, hc.atLabel ()]
  rfl

theorem unitSlots_prefix {M : Machine w pcCount (6+n) n} (is : List (Fin n))
    {label : (unitSlots is).Label → Fin pcCount} {stop bad : Fin pcCount}
    (hc : Flow.Linked M (unitSlots is) label stop bad) (c : Config w pcCount (6+n))
    (hpc : c.pc = label (unitSlots is).entry) :
    ∃ out es, Prefix M c es out ∧ es.length = is.length + 1 ∧ choiceBits es = [] ∧
      out.pc = stop ∧ (∀ j, out.reg (slot j) = if j ∈ is then 0 else c.reg (slot j)) ∧
      out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  induction is generalizing c with
  | nil =>
    have h := constantStep hc c hpc
    refine ⟨_, [.tick], .tick h (.nil _), rfl, rfl, rfl, ?_, rfl, rfl⟩
    intro j
    have hn : slot j ≠ low n 4 := by
      intro he
      have hval := congrArg Fin.val he
      change 6 + j.val = 4 at hval
      omega
    simp [Config.put, hn]
  | cons i is ih =>
    let q := c.put (label (.inr (unitSlots is).entry)) (slot i) 0
    have hs : M.program.step c = .localStep q := constantStep hc.seqLeft c hpc
    obtain ⟨out,es,hpre,hlen,hbits,hdone,hslot,hpriv,hpersist⟩ := ih hc.seqRight q rfl
    refine ⟨out, .tick :: es, .tick hs hpre, by simp [hlen], hbits, hdone, ?_, hpriv, hpersist⟩
    intro j
    rw [hslot]
    by_cases hj : j ∈ is
    · simp [hj]
    · by_cases he : j = i
      · subst j
        simp [hj, q, Config.put]
      · have hne : slot j ≠ slot i := fun h => he ((Fin.natAddEmb 6).injective h)
        simp [hj, he, q, Config.put, hne]

/-- The repetition count arrives in scratch register two, and the energy
accumulator in register four starts at zero. Both branches have fixed code. -/
def choosePayload (n : ℕ) : Flow (6+n) n :=
  .ifEq (low n 2) (low n 4) (unitSlots (List.finRange n)) (scan (List.finRange n))

theorem dispatchStep {M : Machine w pcCount (6+n) n} {label : (choosePayload n).Label → Fin pcCount}
    {stop bad : Fin pcCount} (hc : Flow.Linked M (choosePayload n) label stop bad)
    (c : Config w pcCount (6+n)) (hpc : c.pc = label (choosePayload n).entry) :
    let dest := if c.reg (low n 2) = c.reg (low n 4) then
      label (.inr (.inl (unitSlots (List.finRange n)).entry)) else
      label (.inr (.inr (scan (List.finRange n)).entry))
    M.program.step c = .localStep {c with pc := dest} := by
  change (M.code c.pc).run _ _ = _
  rw [hpc, hc.atLabel _]
  rfl

theorem choosePayload_unit {M : Machine w pcCount (6+n) n} {label : (choosePayload n).Label → Fin pcCount}
    {stop bad : Fin pcCount} (hc : Flow.Linked M (choosePayload n) label stop bad)
    (c : Config w pcCount (6+n)) (hpc : c.pc = label (choosePayload n).entry)
    (hzero : c.reg (low n 2) = c.reg (low n 4)) :
    ∃ out es, Prefix M c es out ∧ es.length = n + 2 ∧ choiceBits es = [] ∧ out.pc = stop ∧
      (∀ i, out.reg (slot i) = 0) ∧ out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  let next := {c with pc := label (.inr (.inl (unitSlots (List.finRange n)).entry))}
  have hs : M.program.step c = .localStep next := by simp [dispatchStep hc c hpc, hzero, next]
  obtain ⟨out, es, hp, hl, hb, ho, hslot, hpriv, hpersist⟩ := unitSlots_prefix _ hc.ifEqYes next rfl
  exact ⟨out, .tick :: es, .tick hs hp, by simp [hl], hb, ho, fun i => by simpa using hslot i, hpriv, hpersist⟩

theorem choosePayload_vector {M : Machine w pcCount (6+n) n} {label : (choosePayload n).Label → Fin pcCount}
    {stop bad : Fin pcCount} (hc : Flow.Linked M (choosePayload n) label stop bad)
    (c : Config w pcCount (6+n)) (hpc : c.pc = label (choosePayload n).entry)
    (hpos : c.reg (low n 2) ≠ c.reg (low n 4)) (v : Fin n → Word w)
    (hcap : ∀ i, v i < c.reg (low n 3)) (hscore : (c.reg (low n 4)).val +
      score (List.finRange n) M.publicData v < (c.reg (low n 5)).val) :
    ∃ out es, Prefix M c es out ∧ es.length = n * (4*w+10) + 2 ∧
      choiceBits es = encoding (List.finRange n) v ∧ out.pc = stop ∧
      (∀ i, out.reg (slot i) = v i) ∧ out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  let next := {c with pc := label (.inr (.inr (scan (List.finRange n)).entry))}
  have hs : M.program.step c = .localStep next := by simp [dispatchStep hc c hpc, hpos, next]
  obtain ⟨out, es, hp, hl, hb, ho, _, hslot, hpriv, hpersist⟩ :=
    scan_prefix _ hc.ifEqNo next rfl v (fun i _ => hcap i) hscore
  exact ⟨out, .tick :: es, .tick hs hp, by simp [hl], hb, ho, fun i => by simpa using hslot i, hpriv, hpersist⟩

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- The native call's complete streams are exactly those of the outer-index
reader, including the unit branch. All bound checks take place on machine
words whose exact numerical contents are given by the register hypotheses. -/
theorem choosePayload_execute_iff (order : Fin n ≃ S) (hq : ∀ e, 0 < q e) (demand : D → ℕ)
    {M : Machine w pcCount (6+n) n} {label : (choosePayload n).Label → Fin pcCount}
    {stop bad : Fin pcCount} (hc : Flow.Linked M (choosePayload n) label stop bad)
    (hstop : M.code stop = .accept) (hbad : M.code bad = .reject) (c : Config w pcCount (6+n))
    (hpc : c.pc = label (choosePayload n).entry)
    (hweights : ∀ i, (M.publicData i).val = MotifAdmission.weight q (order i) * B.radius.den ^ 2)
    (hreps : (c.reg (low n 2)).val = repetitions B demand)
    (hcap : (c.reg (low n 3)).val = outerCap B demand + 1)
    (hzero : (c.reg (low n 4)).val = 0)
    (hlimit : (c.reg (low n 5)).val =
      (repetitions B demand * B.scale * B.radius.num.natAbs) ^ 2 * MotifAdmission.denominator q + 1)
    (hfit : score (List.finRange n) M.publicData (fun _ => c.reg (low n 3)) < 2^w)
    (mem : Memory w) (bits : List Bool) :
    let hw : outerCap B demand < 2^w := by have _hv := (c.reg (low n 3)).isLt; omega
    (execute M.program (n * (4*w+10) + 3) c mem bits).isSome ↔
      ∃ v, (outerReader B order hq demand w hw).read bits = some (v, []) := by
  dsimp only
  have hcfit : outerCap B demand < 2 ^ w := by have _hv := (c.reg (low n 3)).isLt; omega
  by_cases hu : repetitions B demand = 0
  · have hz : c.reg (low n 2) = c.reg (low n 4) := Fin.ext (hreps.trans (hu.trans hzero.symm))
    obtain ⟨out, es, hp, hl, hb, ho, _⟩ := choosePayload_unit hc c hpc hz
    have hlen : es.length ≤ n * (4*w+10) + 2 := by
      have h := Nat.le_mul_of_pos_right n (by omega : 0 < 4*w+10)
      omega
    let extra := n * (4*w+10) + 2 - es.length
    have hrun := hp.execute (extra + 1) mem bits
    simp only [hb, List.nil_append] at hrun
    rw [show n * (4*w+10) + 3 = extra + 1 + es.length by dsimp [extra]; omega, hrun]
    have hstopRun : M.program.step out = .finish none := by simp [Machine.program, ho, hstop, Instr.run]
    have empty (v : ↥(outerIndices B demand)) : (outerReader B order hq demand w hcfit).encode v = [] := by
      apply List.length_eq_zero_iff.mp
      simp [outerReader_length, coordinateBits, hu]
    have h₀ : (fun _ => 0) ∈ outerIndices B demand := (mem_outerIndices_iff B hq _ _).mpr (by
      simp [MotifAdmission.admit, MotifAdmission.energy])
    simp only [execute, hstopRun, ChoiceReader.read_iff, List.append_nil]
    by_cases hbits : bits = []
    · simpa [hbits, empty] using (show ∃ a, a ∈ outerIndices B demand from ⟨_, h₀⟩)
    · simp [hbits, empty]
  · have hn : c.reg (low n 2) ≠ c.reg (low n 4) := fun he => hu (hreps.symm.trans ((congrArg Fin.val he).trans hzero))
    let next := {c with pc := label (.inr (.inr (scan (List.finRange n)).entry))}
    have hs : M.program.step c = .localStep next := by simp [dispatchStep hc c hpc, hn, next]
    have hm := scan_admit_iff order q hq (repetitions B demand) B.scale B.radius hc.ifEqNo hstop hbad next rfl
      hweights hcap hzero hlimit hfit mem bits
    rw [execute, hs, Option.isSome_map, hm]
    constructor
    · rintro ⟨v, rfl, hv⟩
      let a := fun e => (v (order.symm e)).val
      refine ⟨⟨a, (mem_outerIndices_iff B hq _ _).mpr hv⟩, (read_outer_iff B order hq demand w hcfit _ _ _).mpr ?_⟩
      rw [show coordinateBits B demand w = w from ite_eq_right hu, full_encoding, List.append_nil]
      congr 2
      funext i
      simp [a, PrimedCounter.digits]
    · rintro ⟨v, hr⟩
      have hadm := (mem_outerIndices_iff B hq _ _).mp v.property
      let z (i : Fin n) : BurstRAM.Word w := ⟨v.val (order i), (MotifAdmission.payload_le_cap q hq _ _ _ _ hadm _).trans_lt hcfit⟩
      refine ⟨z, ?_, ?_⟩
      · have he := (read_outer_iff B order hq demand w hcfit bits [] v).mp hr
        rw [he, full_encoding, List.append_nil]
        simp only [coordinateBits, hu, ↓reduceIte]
        congr 2
        funext i
        apply congrArg BurstRAM.wordBits
        exact Fin.ext (Nat.mod_eq_of_lt (z i).isLt)
      · simpa [z] using hadm

/-- For fixed rational motif data a constant plus twice the binary logarithm of
`M+1` suffices for the entire native reader. This covers the one-past guards,
all public weights, and the largest energy considered in the overflow proof. -/
theorem native_word_fit {D S : Type*} [Fintype D] [Fintype S]
    (p : D → ℚ) (q : S → ℚ) (L : ℕ) (hL : 0 < L) (R : ℚ) :
    ∃ K : ℕ, ∀ (M : ℕ) (b : D → ℕ), (∀ i, b i ≤ M) →
      let u := MotifAdmission.copies p b L
      let box := MotifAdmission.payloadCap q u L R + 1
      let limit := (u * L * R.num.natAbs) ^ 2 * MotifAdmission.denominator q + 1
      let modulus := 2 ^ (K + 2 * Nat.clog 2 (M + 1))
      u < modulus ∧ box < modulus ∧ limit < modulus ∧
        MotifAdmission.energy q (fun _ => box) * R.den ^ 2 < modulus ∧
        ∀ e, MotifAdmission.weight q e * R.den ^ 2 < modulus := by
  let U := (∑ i, MotifAdmission.weight p i) + 1
  let V := U * L * R.num.natAbs * MotifAdmission.denominator q
  let A := max U (V + 1)
  let B := (∑ e, MotifAdmission.weight q e) * A ^ 2 * R.den ^ 2
  let C := (A * L * R.num.natAbs) ^ 2 * MotifAdmission.denominator q
  let total := A + B + C + 1
  refine ⟨total.size, fun M b hb => ?_⟩
  dsimp only
  let u := MotifAdmission.copies p b L
  let box := MotifAdmission.payloadCap q u L R + 1
  have hu : u ≤ A * (M+1) := (MotifAdmission.copies_le p b L M hL hb).trans
    (Nat.mul_le_mul_right _ (le_max_left U (V+1)))
  have hcap : MotifAdmission.payloadCap q u L R ≤ V * (M+1) :=
    MotifAdmission.payloadCap_le p q b L M R hL hb
  have hbox : box ≤ A * (M+1) := calc
    box ≤ (V+1) * (M+1) := by dsimp [box]; rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ A * (M+1) := Nat.mul_le_mul_right _ (le_max_right U (V+1))
  obtain ⟨hleft,hright⟩ := MotifAdmission.admit_operands_le q (fun _ => box) u L R A M hu (fun _ => hbox)
  change MotifAdmission.energy q (fun _ => box) * R.den ^ 2 ≤ B * (M+1)^2 at hleft
  change (u * L * R.num.natAbs) ^ 2 * MotifAdmission.denominator q ≤ C * (M+1)^2 at hright
  have fit (x c : ℕ) (hc : c ≤ total) (hx : x ≤ c * (M+1)^2) : x < 2^(total.size + 2 * Nat.clog 2 (M+1)) :=
    Nat.size_le.mp (MotifAdmission.operand_bits_le x total M (hx.trans (Nat.mul_le_mul_right _ hc)))
  have grow : A * (M+1) ≤ A * (M+1)^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have positive : 0 < (M+1)^2 := by positivity
  refine ⟨fit u A (by dsimp [total]; omega) (hu.trans grow),
    fit box A (by dsimp [total]; omega) (hbox.trans grow),
    fit _ (C+1) (by dsimp [total]; omega) ?_,
    fit _ B (by dsimp [total]; omega) hleft, ?_⟩
  · change (u * L * R.num.natAbs) ^ 2 * MotifAdmission.denominator q + 1 ≤ (C+1) * (M+1)^2
    rw [Nat.add_mul, Nat.one_mul]; omega
  · intro e
    apply fit _ B (by dsimp [total]; omega)
    apply le_trans _ hleft
    apply Nat.mul_le_mul_right
    calc
      MotifAdmission.weight q e ≤ MotifAdmission.weight q e * box ^ 2 :=
        Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
      _ ≤ MotifAdmission.energy q (fun _ => box) :=
        Finset.single_le_sum (f := fun i => MotifAdmission.weight q i * box ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

end CompressorRecords.MotifChoiceRAM

namespace CompressorRecords.MotifChoiceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter.GuessWord
open scoped Fin.CommRing

variable {r k w d : ℕ}

/-- Multiply by a coefficient built into the fixed instruction table in binary.
The source survives, and the destination is initialized afresh. -/
def scaleDigits (dst src : Fin r) : List Bool → Flow r k
  | [] => .line (.constant dst 0)
  | b :: bs =>
    let double := Flow.line (.binary .add dst dst dst)
    let addSrc := Flow.line (.binary .add dst dst src)
    .seq (scaleDigits dst src bs) (if b then double.seq addSrc else double)

/-- Encode fixed motif coefficients in the code, independently of the actual
machine word width or the length-dependent public data. -/
def scaleFixed (dst src : Fin r) (n : ℕ) : Flow r k :=
  scaleDigits dst src (wordBits (⟨n, Nat.lt_size_self n⟩ : Word n.size))

abbrev Straight {r k w : ℕ} (pub : Fin k → Word w) (state : Word w) (mem : Memory w)
    (code : Flow r k) (rs rs' : Regs w r) :=
  Flow.Exec pub state code rs mem (List.replicate code.length .tick) rs' mem

theorem seq_straight {pub : Fin k → Word w} {state : Word w} {mem : Memory w}
    {a b : Flow r k} {x y z : Regs w r} (h : Straight pub state mem a x y) (h' : Straight pub state mem b y z) :
    Straight pub state mem (a.seq b) x z := by
  simpa only [Straight, Flow.length, List.replicate_add] using Flow.Exec.seq h h'

theorem scaleDigits_straight (dst src : Fin r) (hds : src ≠ dst) (digits : List Bool)
    (pub : Fin k → Word w) (state : Word w) (mem : Memory w) (rs : Regs w r) :
    Straight pub state mem (scaleDigits dst src digits) rs
      (Function.update rs dst (rs src * (value digits : Word w))) := by
  induction digits with
  | nil =>
    apply Flow.Exec.line
    simp [Op.effect, value]
  | cons b bs ih =>
    let t := rs src * (value bs : Word w)
    let mid := Function.update rs dst t
    have hs : Straight pub state mem (.line (.binary .add dst dst dst)) mid
        (Function.update rs dst (t+t)) := by
      apply Flow.Exec.line
      simp [Op.effect, BinaryOp.eval, mid]
    cases b with
    | false =>
      apply seq_straight ih
      have hval : rs src * (value (false :: bs) : Word w) = t+t := by simp [value, t] <;> ring
      rw [hval]; exact hs
    | true =>
      apply seq_straight ih
      apply seq_straight hs
      have hval : rs src * (value (true :: bs) : Word w) = t+t+rs src := by simp [value, t] <;> ring
      rw [hval]
      apply Flow.Exec.line
      simp [Op.effect, BinaryOp.eval, hds]

theorem scaleFixed_straight (dst src : Fin r) (hds : src ≠ dst) (n : ℕ)
    (pub : Fin k → Word w) (state : Word w) (mem : Memory w) (rs : Regs w r) :
    Straight pub state mem (scaleFixed dst src n) rs (Function.update rs dst (rs src * (n : Word w))) := by
  simpa only [scaleFixed, value_wordBits] using
    scaleDigits_straight dst src hds (wordBits (⟨n,Nat.lt_size_self n⟩ : Word n.size)) pub state mem rs

/-- The input repetition word is register 2. The code sets register 3 to one
past the coordinate cap, register 5 to one past the energy limit, and clears
the scratch and energy registers before dispatching on the repetition word. -/
def prepareBounds (d : ℕ) (factor denominator : ℕ) : Flow (6+d) d :=
  let r := low d
  .seq (scaleFixed (r 4) (r 2) factor) <|
  .seq (scaleFixed (r 3) (r 4) denominator) <|
  .seq (.line (.binary .mul (r 1) (r 4) (r 4))) <|
  .seq (scaleFixed (r 5) (r 1) denominator) <|
  .seq (.line (.constant (r 0) 1)) <|
  .seq (.line (.binary .add (r 3) (r 3) (r 0))) <|
  .seq (.line (.binary .add (r 5) (r 5) (r 0))) <|
  .seq (.line (.constant (r 4) 0)) <|
  .seq (.line (.constant (r 0) 0))
       (.line (.constant (r 1) 0))

theorem binary_straight (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w r)
    (op : BinaryOp) (dst x y : Fin r) : Straight pub s m (.line (.binary op dst x y)) rs
      (Function.update rs dst (op.eval (rs x) (rs y))) := .line rfl

theorem const_straight (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w r)
    (dst : Fin r) (v : Word 2) : Straight pub s m (.line (.constant dst v)) rs
      (Function.update rs dst (Fin.ofNat (2^w) v.val)) := .line rfl

def postRegs {code : Flow r k} {pub : Fin k → Word w} {s m rs out}
    (_ : Straight pub s m code rs out) : Regs w r := out

/-- Exact register effects at the continuation of threshold preparation. The
hypotheses concern only the two final natural bounds, since the intermediate
word computations agree with the integer expressions modulo the word modulus. -/
theorem prepareBounds_exec (factor denominator u : ℕ) (pub : Fin d → Word w)
    (s : Word w) (m : Memory w) (rs : Regs w (6+d)) (hu : (rs (low d 2)).val = u)
    (hcap : u * factor * denominator + 1 < 2^w)
    (hlimit : (u * factor)^2 * denominator + 1 < 2^w) :
    ∃ out, Flow.Exec pub s (prepareBounds d factor denominator) rs m
        (List.replicate (prepareBounds d factor denominator).length .tick) out m ∧
      out (low d 0) = 0 ∧ out (low d 1) = 0 ∧ out (low d 2) = rs (low d 2) ∧
      (out (low d 3)).val = u * factor * denominator + 1 ∧ out (low d 4) = 0 ∧
      (out (low d 5)).val = (u * factor)^2 * denominator + 1 ∧ ∀ j, out (slot j) = rs (slot j) := by
  have h₁ := scaleFixed_straight (low d 4) (low d 2) (by simp (config := {decide := true})) factor pub s m rs
  have h₂ := scaleFixed_straight (low d 3) (low d 4) (by simp (config := {decide := true})) denominator pub s m (postRegs h₁)
  have h₃ := binary_straight pub s m (postRegs h₂) .mul (low d 1) (low d 4) (low d 4)
  have h₄ := scaleFixed_straight (low d 5) (low d 1) (by simp (config := {decide := true})) denominator pub s m (postRegs h₃)
  have h₅ := const_straight pub s m (postRegs h₄) (low d 0) 1
  have h₆ := binary_straight pub s m (postRegs h₅) .add (low d 3) (low d 3) (low d 0)
  have h₇ := binary_straight pub s m (postRegs h₆) .add (low d 5) (low d 5) (low d 0)
  have h₈ := const_straight pub s m (postRegs h₇) (low d 4) 0
  have h₉ := const_straight pub s m (postRegs h₈) (low d 0) 0
  have h₁₀ := const_straight pub s m (postRegs h₉) (low d 1) 0
  have hr := seq_straight h₁ (seq_straight h₂ (seq_straight h₃ (seq_straight h₄ (seq_straight h₅
    (seq_straight h₆ (seq_straight h₇ (seq_straight h₈ (seq_straight h₉ h₁₀))))))))
  have castu : (u : Word w) = rs (low d 2) := by rw [← hu]; simp
  have hc : ((u * factor * denominator + 1 : ℕ) : Word w).val = u * factor * denominator + 1 :=
    Nat.mod_eq_of_lt hcap
  have hl : (((u * factor)^2 * denominator + 1 : ℕ) : Word w).val = (u * factor)^2 * denominator + 1 :=
    Nat.mod_eq_of_lt hlimit
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_two, castu] at hc hl
  refine ⟨postRegs h₁₀, hr, ?_⟩
  simp (config := {decide := true}) [postRegs, BinaryOp.eval, Function.update, hc, hl, pow_two]

end CompressorRecords.MotifChoiceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceRoot
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native computation of the number of motif copies

Binary search on the integer interval from zero to the demand energy computes
the least integer whose square, multiplied by the fixed denominator, reaches
that energy. The search runs the same native instruction table for all inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RepetitionRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w k : ℕ}

/-- Registers 0 and 1 contain the numerator and denominator. Registers 2 and
3 hold the inclusive search interval, 4 and 5 hold one and two, and 6 and 7
hold the midpoint and its test score. -/
def body : Flow 8 k :=
  .seq (.line (.binary .add 6 2 3)) <|
  .seq (.line (.binary .div 6 6 5)) <|
  .seq (.line (.binary .mul 7 6 6)) <|
  .seq (.line (.binary .mul 7 7 1)) <|
  .ifLt 7 0 (.line (.binary .add 2 6 4)) (.line (.copy 3 6))

/-- Bisection includes the zero-energy case, for which the loop has no iterations. -/
def root : Flow 8 k :=
  .seq (.line (.constant 2 0)) <|
  .seq (.line (.copy 3 0)) <|
  .seq (.line (.constant 4 1)) <|
  .seq (.line (.constant 5 2)) (.whileLt 2 3 body)

theorem bin (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w 8)
    (op : BinaryOp) (dst x y : Fin 8) :
    Flow.Exec pub s (.line (.binary op dst x y)) rs m [.tick] (update rs dst (op.eval (rs x) (rs y))) m :=
  .line rfl

theorem next (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w 8)
    {n d lo hi : ℕ} (hn : (rs 0).val = n) (hd : (rs 1).val = d)
    (hlo : (rs 2).val = lo) (hhi : (rs 3).val = hi) (h₁ : (rs 4).val = 1) (h₂ : (rs 5).val = 2)
    (hlt : lo < hi) (hsum : lo + hi < 2^w) (hscore : hi^2 * d < 2^w) :
    let mid := (lo + hi) / 2
    let below := mid^2 * d < n
    ∃ out, Flow.Exec pub s body rs m (List.replicate 6 .tick) out m ∧
      (out 0).val = n ∧ (out 1).val = d ∧ (out 4).val = 1 ∧ (out 5).val = 2 ∧
      (out 2).val = (if below then mid + 1 else lo) ∧
      (out 3).val = (if below then hi else mid) := by
  dsimp only
  let mid := (lo+hi)/2
  let t := update rs 6 (rs 2 + rs 3)
  let a := update t 6 (BinaryOp.div.eval (t 6) (t 5))
  let b := update a 7 (a 6 * a 6)
  let c := update b 7 (b 7 * b 1)
  have hm : mid < hi := by dsimp [mid]; omega
  have hav : (a 6).val = mid := by
    simp (config := {decide := true}) [a,t,update,BinaryOp.eval,
      Fin.val_add,hlo,hhi,h₂,Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt (hm.trans (hhi ▸ (rs 3).isLt)),mid]
  have hcv : (c 7).val = mid^2 * d := by
    have hfit := (Nat.mul_le_mul_right d (Nat.pow_le_pow_left hm.le 2)).trans_lt hscore
    have hab : b 1 = rs 1 := by simp (config := {decide := true}) [b,a,t,update,Function.update]
    change ((b 7 * b 1) : Word w).val = _
    rw [hab]
    change ((a 6 * a 6) * rs 1).val = _
    rw [Fin.val_mul, Fin.val_mul, Nat.mod_mul_mod, hav, hd, ← pow_two, Nat.mod_eq_of_lt hfit]
  have common (i : Fin 8) (hi₆ : i ≠ 6) (hi₇ : i ≠ 7) : c i = rs i := by
    simp [c,b,a,t,update,Function.update_of_ne hi₆, Function.update_of_ne hi₇]
  have midReg : (c 6).val = mid := by simpa (config := {decide := true}) [c,b,update,Function.update] using hav
  have prefixExec (out : Regs w 8)
      (h : Flow.Exec pub s (.ifLt 7 0 (.line (.binary .add 2 6 4)) (.line (.copy 3 6)))
        c m [.tick,.tick] out m) : Flow.Exec pub s body rs m (List.replicate 6 .tick) out m :=
    .seq (bin pub s m rs .add 6 2 3) (.seq (bin pub s m t .div 6 6 5)
      (.seq (bin pub s m a .mul 7 6 6) (.seq (bin pub s m b .mul 7 7 1) h)))
  by_cases hz : mid^2 * d < n
  · have ht : c 7 < c 0 := by rw [Fin.lt_def, hcv, common 0 (by decide) (by decide), hn]; exact hz
    let out := update c 2 (c 6 + c 4)
    have hnext : (out 2).val = mid+1 := by
      change (c 6 + c 4).val = _
      rw [Fin.val_add,midReg,common 4 (by decide) (by decide),h₁,Nat.mod_eq_of_lt
        ((show mid+1 ≤ hi by omega).trans_lt (hhi ▸ (rs 3).isLt))]
    refine ⟨out, prefixExec out (.ifLtYes ht (bin pub s m c .add 2 6 4)), ?_⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ (out 2).val = (if mid^2*d < n then mid+1 else lo) ∧
      (out 3).val = (if mid^2*d < n then hi else mid)
    rw [ite_eq_left hz, ite_eq_left hz, hnext]
    simp (config := {decide := true}) [out, update, common, hn, hd, hhi, h₁, h₂]
  · have ht : ¬ c 7 < c 0 := by rw [Fin.lt_def,hcv,common 0 (by decide) (by decide),hn]; exact hz
    let out := update c 3 (c 6)
    refine ⟨out, prefixExec out (.ifLtNo ht (.line rfl)), ?_⟩
    simp (config := {decide := true}) [out,update,common, hn,hd,hlo,h₁,h₂,hz,midReg,mid]

theorem search (pub : Fin k → Word w) (s : Word w) (m : Memory w) {n d : ℕ}
    (hdpos : 0 < d) (hfit : 2*n < 2^w) (hsq : n^2 * d < 2^w) (steps : ℕ) :
    ∀ (rs : Regs w 8), (rs 0).val = n → (rs 1).val = d → (rs 4).val = 1 → (rs 5).val = 2 →
      (rs 2).val ≤ MotifAdmission.ceilRoot n d → MotifAdmission.ceilRoot n d ≤ (rs 3).val →
      (rs 3).val ≤ n → (rs 3).val - (rs 2).val < 2^steps →
      ∃ count out, Flow.Exec pub s (.whileLt 2 3 body) rs m (List.replicate count .tick) out m ∧
        count ≤ 7*steps+1 ∧ (out 2).val = MotifAdmission.ceilRoot n d := by
  induction steps with
  | zero =>
    intro rs _ _ _ _ hlo hhi _ hspan
    have heq : rs 2 = rs 3 := Fin.ext (by simp at hspan; omega)
    exact ⟨1, rs, .whileDone (by simp [heq]), by simp, by simpa [heq] using Nat.le_antisymm hlo (heq ▸ hhi)⟩
  | succ steps ih =>
    intro rs hn hd h₁ h₂ hlo hhi hmax hspan
    by_cases ht : rs 2 < rs 3
    · let lo := (rs 2).val
      let hi := (rs 3).val
      let mid := (lo+hi)/2
      have hlt : lo < hi := ht
      have hsum : lo+hi < 2^w := by dsimp [lo,hi]; omega
      have hscore := (Nat.mul_le_mul_right d (Nat.pow_le_pow_left hmax 2)).trans_lt hsq
      obtain ⟨out, hrun, hn', hd', h₁', h₂', ha,hb⟩ := next pub s m rs hn hd rfl rfl h₁ h₂ hlt hsum hscore
      change (out 2).val = (if mid^2*d < n then mid+1 else lo) at ha
      change (out 3).val = (if mid^2*d < n then hi else mid) at hb
      have hbounds : (out 2).val ≤ MotifAdmission.ceilRoot n d ∧ MotifAdmission.ceilRoot n d ≤ (out 3).val ∧
          (out 3).val ≤ n ∧ (out 3).val - (out 2).val < 2^steps := by
        have hs : hi-lo < 2^steps * 2 := by simpa [lo, hi, pow_succ] using hspan
        change lo ≤ _ at hlo
        change _ ≤ hi at hhi
        change hi ≤ n at hmax
        by_cases hz : mid^2*d < n
        · have hr : mid < MotifAdmission.ceilRoot n d :=
            lt_of_not_ge fun h => (Nat.not_le_of_gt hz) ((MotifAdmission.ceilRoot_le_iff _ _ _ hdpos).mp h)
          simp only [hz, ↓reduceIte] at ha hb
          dsimp [mid] at *
          omega
        · have hr := (MotifAdmission.ceilRoot_le_iff n d mid hdpos).mpr (Nat.le_of_not_gt hz)
          simp only [hz, ↓reduceIte] at ha hb
          dsimp [mid] at *
          omega
      obtain ⟨t,last,hloop,hlen,he⟩ := ih out hn' hd' h₁' h₂' hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2
      refine ⟨7+t,last,?_,by omega,he⟩
      simpa only [List.replicate_add, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append] using Flow.Exec.whileStep ht hrun hloop
    · have heq : (rs 2).val = MotifAdmission.ceilRoot n d := Nat.le_antisymm hlo (hhi.trans (Fin.not_lt.mp ht))
      exact ⟨1,rs,.whileDone ht,by omega,heq⟩

/-- Complete computation of the integral ceiling test with at most seven
instructions per binary digit of the numerator, including all loop tests.
Every recorded event is a private deterministic tick. -/
theorem root_exec (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w 8)
    (n d : ℕ) (hn : (rs 0).val = n) (hd : (rs 1).val = d) (hdpos : 0 < d)
    (htwo : 2 < 2^w) (hsum : 2*n < 2^w) (hsq : n^2*d < 2^w) :
    ∃ count out, Flow.Exec pub s root rs m (List.replicate count .tick) out m ∧
      count ≤ 7*n.size+5 ∧ (out 2).val = MotifAdmission.ceilRoot n d := by
  let a := update rs 2 0
  let b := update a 3 (a 0)
  let c := update b 4 (Fin.ofNat (2^w) 1)
  let t := update c 5 (Fin.ofNat (2^w) 2)
  have hr : MotifAdmission.ceilRoot n d ≤ n := (MotifAdmission.ceilRoot_le_iff _ _ _ hdpos).mpr
    ((Nat.le_self_pow (by decide) n).trans (Nat.le_mul_of_pos_right _ hdpos))
  have one : 1 % 2^w = 1 := Nat.mod_eq_of_lt (by omega)
  have two : 2 % 2^w = 2 := Nat.mod_eq_of_lt htwo
  have hn' : (t 0).val = n := by simp (config := {decide := true}) [t,c,b,a,update,Function.update, hn]
  have hd' : (t 1).val = d := by simp (config := {decide := true}) [t,c,b,a,update,Function.update, hd]
  have hlo : (t 2).val = 0 := by simp (config := {decide := true}) [t,c,b,a,update,Function.update]
  have hhi : (t 3).val = n := by simp (config := {decide := true}) [t,c,b,a,update,Function.update,hn]
  have h₁ : (t 4).val = 1 := by simpa (config := {decide := true}) [t,c,update,Function.update] using one
  have h₂ : (t 5).val = 2 := by simpa [t,update] using two
  obtain ⟨count,out,he,hlen,hroot⟩ := search pub s m hdpos hsum hsq n.size t hn' hd' h₁ h₂
    (hlo ▸ Nat.zero_le _) (hhi ▸ hr) (hhi ▸ le_rfl) (by simpa [hhi,hlo] using Nat.lt_size_self n)
  refine ⟨4+count,out,?_,by omega,hroot⟩
  have init₁ : Flow.Exec pub s (.line (.constant 2 0)) rs m [.tick] a m := .line rfl
  have init₂ : Flow.Exec pub s (.line (.copy 3 0)) a m [.tick] b m := .line rfl
  have init₃ : Flow.Exec pub s (.line (.constant 4 1)) b m [.tick] c m := .line rfl
  have init₄ : Flow.Exec pub s (.line (.constant 5 2)) c m [.tick] t m := .line rfl
  simpa only [root, List.replicate_add, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
    using Flow.Exec.seq init₁ (.seq init₂ (.seq init₃ (.seq init₄ he)))

end CompressorRecords.RepetitionRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading actual demand widths and preparing a compressor term

The local demand widths are contiguous words in external memory. Starting at
their base address, a fixed call reads each width once, accumulates the cleared
quadratic energy, and computes the repetition count by native bisection. The
next call uses that count for the actual motif's outer payload choice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandPreparation

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w d : ℕ}

/-- The weights occupy the first public positions. The last position holds the
fixed squared block scale times the common denominator of the demand masses. -/
def readCoordinate (i : Fin d) : Flow 8 (d+1) :=
  .seq (.line (.read 3 2)) <|
  .seq (.line (.publicWord 4 i.castSucc)) <|
  .seq (.line (.binary .mul 5 3 3)) <|
  .seq (.line (.binary .mul 5 4 5)) <|
  .seq (.line (.binary .add 0 0 5)) (.line (.binary .add 2 2 6))

/-- Reading the fixed denominator closes the scan. -/
def scan : List (Fin d) → Flow 8 (d+1)
  | [] => .line (.publicWord 1 (Fin.last d))
  | i :: is => .seq (readCoordinate i) (scan is)

def score (pub : Fin (d+1) → Word w) (mem : Memory w) (addr : Word w) :
    List (Fin d) → Word w
  | [] => 0
  | i :: is => pub i.castSucc * mem addr.val ^ 2 + score pub mem (addr + 1) is

theorem score_ofFn (pub : Fin (d+1) → Word w) (mem : Memory w) (n : ℕ)
    (ids : Fin n → Fin d) (addr : Word w) :
    score pub mem addr (List.ofFn ids) = ∑ j, pub (ids j).castSucc * mem (addr + (j.val : Word w)).val ^ 2 := by
  induction n generalizing addr with
  | zero => simp [score]
  | succ n ih =>
    rw [List.ofFn_succ, score, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show addr + 1 + (i.val : Word w) = addr + (i.val + 1 : Word w) by abel]

def rowEvents (addr val : Word w) : List (Event w) := [.read addr val,.tick,.tick,.tick,.tick,.tick]

theorem read_exec (pub : Fin (d+1) → Word w) (s : Word w) (mem : Memory w)
    (rs : Regs w 8) (one : rs 6 = 1) (i : Fin d) :
    ∃ out, Flow.Exec pub s (readCoordinate i) rs mem (rowEvents (rs 2) (mem (rs 2).val)) out mem ∧
      out 0 = rs 0 + pub i.castSucc * (mem (rs 2).val)^2 ∧ out 2 = rs 2 + 1 ∧ out 6 = 1 := by
  let a := Function.update rs 3 (mem (rs 2).val)
  let b := Function.update a 4 (pub i.castSucc)
  let c := Function.update b 5 (b 3 * b 3)
  let f := Function.update c 5 (c 4 * c 5)
  let g := Function.update f 0 (f 0 + f 5)
  let out := Function.update g 2 (g 2 + g 6)
  have h₁ : Flow.Exec pub s (.line (.read 3 2)) rs mem [.read (rs 2) (mem (rs 2).val)] a mem := .line rfl
  have h₂ : Flow.Exec pub s (.line (.publicWord 4 i.castSucc)) a mem [.tick] b mem := .line rfl
  have h₃ : Flow.Exec pub s (.line (.binary .mul 5 3 3)) b mem [.tick] c mem := .line rfl
  have h₄ : Flow.Exec pub s (.line (.binary .mul 5 4 5)) c mem [.tick] f mem := .line rfl
  have h₅ : Flow.Exec pub s (.line (.binary .add 0 0 5)) f mem [.tick] g mem := .line rfl
  have h₆ : Flow.Exec pub s (.line (.binary .add 2 2 6)) g mem [.tick] out mem := .line rfl
  exact ⟨out, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ h₆)))), by
    simp (config := {decide := true}) [out,g,f,c,b,a,Function.update,one,pow_two]⟩

theorem scan_exec (pub : Fin (d+1) → Word w) (s : Word w) (mem : Memory w)
    (is : List (Fin d)) (rs : Regs w 8) (one : rs 6 = 1) :
    ∃ es out, Flow.Exec pub s (scan is) rs mem es out mem ∧ choiceBits es = [] ∧
      es.length = 6 * is.length + 1 ∧ countProbes es = is.length ∧ after mem es = mem ∧
      out 0 = rs 0 + score pub mem (rs 2) is ∧ out 1 = pub (Fin.last d) := by
  induction is generalizing rs with
  | nil =>
    refine ⟨[.tick],Function.update rs 1 (pub (Fin.last d)),.line rfl,rfl,rfl,rfl,rfl,?_⟩
    simp (config := {decide := true}) [score,Function.update]
  | cons i is ih =>
    obtain ⟨mid,h₁,hs,ha,ho⟩ := read_exec pub s mem rs one i
    obtain ⟨es,out,h₂,hb,hl,hp,hmem,hv,hd⟩ := ih mid ho
    refine ⟨rowEvents _ _ ++ es,out,.seq h₁ h₂,?_,?_,?_,?_,?_,hd⟩
    · simpa [rowEvents,choiceBits] using hb
    · simp [rowEvents,hl]; omega
    · simp [rowEvents,countProbes,hp,Nat.add_comm]
    · exact hmem
    · rw [hv,hs,ha,score,add_assoc]

/-- Recover the demand vector in the fixed order from actual machine memory. -/
def demandAt {D : Type*} (order : Fin d ≃ D) (addr : Word w) (mem : Memory w) (e : D) : ℕ :=
  (mem (addr + ((order.symm e).val : Word w)).val).val

theorem demandAt_address {D : Type*} (order : Fin d ≃ D) (addr : Word w) (mem : Memory w)
    (fit : addr.val + d ≤ 2^w) (i : Fin d) :
    demandAt order addr mem (order i) = (mem (addr.val + i.val)).val := by
  simp only [demandAt,Equiv.symm_apply_apply,Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem score_eq_energy {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ)
    (pub : Fin (d+1) → Word w) (mem : Memory w) (addr : Word w)
    (hw : ∀ i : Fin d, (pub i.castSucc).val = MotifAdmission.weight p (order i)) :
    score pub mem addr (List.finRange d) = (MotifAdmission.energy p (demandAt order addr mem) : Word w) := by
  rw [List.finRange,score_ofFn]
  simp only [MotifAdmission.energy, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Fintype.sum_equiv order
  intro i
  simp [demandAt, ← hw]

/-- Shared deterministic prefix for the rounded-grid and repetition procedures.
Its first register holds the quadratic energy of the actual demand words. -/
def energyPrefix (d : ℕ) : Flow 8 (d+1) :=
  .seq (.line (.stateWord 2)) <|
  .seq (.line (.constant 0 0)) <|
  .seq (.line (.constant 6 1)) (scan (List.finRange d))

/-- After reading the fixed demand motif, bisection computes its copy count. -/
def repetitionCall (d : ℕ) : Flow 8 (d+1) := (energyPrefix d).seq RepetitionRAM.root

theorem energyPrefix_exec {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ)
    (pub : Fin (d+1) → Word w) (addr : Word w) (mem : Memory w) (rs : Regs w 8)
    (hw : ∀ i : Fin d, (pub i.castSucc).val = MotifAdmission.weight p (order i)) :
    ∃ es out, Flow.Exec pub addr (energyPrefix d) rs mem es out mem ∧ choiceBits es = [] ∧
      countProbes es = d ∧ after mem es = mem ∧ es.length = 6*d+4 ∧
      out 0 = (MotifAdmission.energy p (demandAt order addr mem) : Word w) ∧ out 1 = pub (Fin.last d) := by
  let a := Function.update rs 2 addr
  let b := Function.update a 0 0
  let c := Function.update b 6 (Fin.ofNat (2^w) 1)
  have init₁ : Flow.Exec pub addr (.line (.stateWord 2)) rs mem [.tick] a mem := .line rfl
  have init₂ : Flow.Exec pub addr (.line (.constant 0 0)) a mem [.tick] b mem := .line rfl
  have init₃ : Flow.Exec pub addr (.line (.constant 6 1)) b mem [.tick] c mem := .line rfl
  obtain ⟨es,out,h,hb,hl,hp,hm,he,hd⟩ := scan_exec pub addr mem (List.finRange d) c rfl
  refine ⟨.tick :: .tick :: .tick :: es,out,.seq init₁ (.seq init₂ (.seq init₃ h)),hb,by simpa [countProbes] using hp,hm,
    by simp [hl],?_,hd⟩
  rw [he,show c 0 = 0 by simp (config := {decide := true}) [c,b,Function.update], zero_add]
  exact score_eq_energy order p pub mem addr hw

theorem noChoices_ticks (t : ℕ) : choiceBits (List.replicate t (.tick : Event w)) = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ,choiceBits] using ih

theorem probes_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes, ih, Nat.add_assoc]

theorem ticks_after (mem : Memory w) (t : ℕ) : after mem (List.replicate t .tick) = mem := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ, after, BurstRAM.update] using ih

theorem noProbes_ticks (t : ℕ) : countProbes (List.replicate t (.tick : Event w)) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [List.replicate_succ,countProbes] using ih

/-- The complete demand-to-repetition execution preserves memory, reads exactly
the demand coordinates, and consumes no branch choices. -/
theorem repetition_exec {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ)
    (L : ℕ) (hL : 0 < L) (pub : Fin (d+1) → Word w) (addr : Word w) (mem : Memory w) (rs : Regs w 8)
    (hw : ∀ i : Fin d, (pub i.castSucc).val = MotifAdmission.weight p (order i))
    (hden : (pub (Fin.last d)).val = L^2 * MotifAdmission.denominator p) (htwo : 2 < 2^w)
    (hsum : 2 * MotifAdmission.energy p (demandAt order addr mem) < 2^w)
    (hsq : (MotifAdmission.energy p (demandAt order addr mem))^2 * (L^2 * MotifAdmission.denominator p) < 2^w) :
    ∃ es out, Flow.Exec pub addr (repetitionCall d) rs mem es out mem ∧
      choiceBits es = [] ∧ countProbes es = d ∧ after mem es = mem ∧
      es.length ≤ 6*d + 7*(MotifAdmission.energy p (demandAt order addr mem)).size + 9 ∧
      (out 2).val = MotifAdmission.copies p (demandAt order addr mem) L := by
  obtain ⟨es,out,hr,hb,hp,hm,hl,he,hd⟩ := energyPrefix_exec order p pub addr mem rs hw
  let n := MotifAdmission.energy p (demandAt order addr mem)
  have he' : (out 0).val = n := by rw [he]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨t,last,hroot,ht,hval⟩ := RepetitionRAM.root_exec pub addr mem out n (L^2 * MotifAdmission.denominator p)
    he' (hd ▸ hden) (Nat.mul_pos (pow_pos hL _) (MotifAdmission.denominator_pos p)) htwo hsum hsq
  let ticks := List.replicate t (Event.tick : Event w)
  refine ⟨es ++ ticks,last,.seq hr hroot,?_,?_,?_,?_,hval⟩
  · simp [Flow.choiceBits_append,hb,ticks,noChoices_ticks]
  · simp [probes_append,hp,ticks,noProbes_ticks]
  · rw [show after mem (es ++ ticks) = after (after mem es) ticks by simp [after], hm]
    exact ticks_after mem t
  · simp only [List.length_append, hl, ticks, List.length_replicate]
    dsimp [n] at ht
    omega

/-- A fixed coefficient plus four logarithmic digits per demand-width bit
covers the midpoint sums, all squared comparisons, and the fixed public table. -/
theorem preparation_fit {D : Type*} [Fintype D] (p : D → ℚ) (L : ℕ) :
    ∃ K : ℕ, ∀ M (b : D → ℕ), (∀ i, b i ≤ M) →
      let energy := MotifAdmission.energy p b
      let den := L^2 * MotifAdmission.denominator p
      let modulus := 2^(K + 4*Nat.clog 2 (M+1))
      2 < modulus ∧ 2*energy < modulus ∧ energy^2*den < modulus ∧ den < modulus ∧
        ∀ i, MotifAdmission.weight p i < modulus := by
  let W := ∑ i, MotifAdmission.weight p i
  let den := L^2 * MotifAdmission.denominator p
  let C := 2 + 2*W + W^2*den + den + W
  refine ⟨C.size, fun M b hb => ?_⟩
  dsimp only
  let A := M + 1
  let E := MotifAdmission.energy p b
  have hE : E ≤ W * A^2 := MotifAdmission.energy_le p b A (fun i => (hb i).trans (Nat.le_succ _))
  have grow : A^2 ≤ A^4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have fit (z c : ℕ) (hz : z ≤ c*A^4) (hc : c ≤ C) : z < 2^(C.size + 4*Nat.clog 2 A) := by
    rw [pow_add, Nat.mul_comm 4, pow_mul]
    apply hz.trans_lt
    apply mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (hc.trans_lt (Nat.lt_size_self _))
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 4) (pow_pos (Nat.succ_pos _) _) (Nat.zero_le _)
  have fixed (c : ℕ) (hc : c ≤ C) : c < 2^(C.size + 4*Nat.clog 2 A) :=
    fit c c (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)) hc
  have hsum : 2*E ≤ (2*W)*A^4 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hE.trans (Nat.mul_le_mul_left _ grow))
  have hsq : E^2*den ≤ (W^2*den)*A^4 :=
    (Nat.mul_le_mul_right den (Nat.pow_le_pow_left hE 2)).trans_eq (by ring)
  refine ⟨fixed 2 (by dsimp [C]; omega), fit _ _ hsum (by dsimp [C]; omega),
    fit _ _ hsq (by dsimp [C]; omega), fixed den (by dsimp [C]; omega), fun i => ?_⟩
  apply fixed
  exact (Finset.single_le_sum (f := MotifAdmission.weight p) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (show W ≤ C by dsimp [C]; omega)

/-- The fixed integer data stored at the public indices of the preparation program. -/
def publicWords {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (L : ℕ) (w : ℕ) :
    Fin (d+1) → Word w :=
  Fin.lastCases (Fin.ofNat _ (L^2 * MotifAdmission.denominator p))
    (fun i => Fin.ofNat _ (MotifAdmission.weight p (order i)))

/-- Instantiate the repetition-count worker with the ordered demand weights and the supplied
repetition parameter. -/
def repetitionMachine {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (L : ℕ) (w : ℕ) :=
  ((repetitionCall d).template (some 2)).instantiate w (publicWords order p L w)

/-- A deterministic structured derivation gives a complete native call at
every budget covering its executed instructions and the returning halt. -/
theorem execute_return {r k : ℕ} (code : Flow r k) (pub : Fin k → Word w) (result : Fin r)
    (state : Word w) (mem mem' : Memory w) (es : List (Event w)) (out : Regs w r)
    (hr : Flow.Exec pub state code (fun _ => 0) mem es out mem') (hbits : choiceBits es = [])
    (budget : ℕ) (hlen : es.length ≤ budget) :
    let machine := (code.template (some result)).instantiate w pub
    execute machine.program (budget+1) (machine.program.start state) mem [] = some ⟨es,some (out result)⟩ := by
  let machine := (code.template (some result)).instantiate w pub
  have hbad : machine.code code.rejectPC = .reject := by
    change ((code.template (some result)).code code.rejectPC).resize w = _
    rw [Flow.template_reject]; rfl
  have hout : machine.code code.exitPC = .returnState result := by
    change ((code.template (some result)).code code.exitPC).resize w = _
    rw [Flow.template_exit]; rfl
  have he := hr.execute (Flow.template_linked code (some result) pub) hbad (fun _ => 0) (budget-es.length+1) []
  simp only [hbits, List.nil_append] at he
  change execute machine.program (es.length + (budget-es.length+1)) (machine.program.start state) mem [] = _ at he
  change execute machine.program (budget+1) (machine.program.start state) mem [] = _
  rw [show budget+1 = es.length + (budget-es.length+1) by omega, he]
  change (execute machine.program (budget-es.length+1) ⟨code.exitPC,state,out,fun _ => 0⟩ mem' []).map _ = _
  simp only [execute,Machine.program,hout,Instr.run,ite_true, if_true,Option.map_some,Flow.prependEvents,List.append_nil]

/-- The first actual call returns the computed repetition word from the demand
array. Its event count is logarithmic in the largest demand width. -/
theorem repetition_native {D : Type*} [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (L : ℕ) (hL : 0 < L) :
    ∃ K : ℕ, ∀ M w, K + 4*Nat.clog 2 (M+1) ≤ w → ∀ (addr : Word w) (mem : Memory w),
      (∀ i, demandAt order addr mem i ≤ M) →
      let machine := repetitionMachine order p L w
      let b := demandAt order addr mem
      let budget := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 9
      ∃ es, execute machine.program (budget+1) (machine.program.start addr) mem [] =
        some ⟨es,some (Fin.ofNat _ (MotifAdmission.copies p b L))⟩ ∧ choiceBits es = [] ∧
        countProbes es = d ∧ after mem es = mem ∧ es.length ≤ budget := by
  obtain ⟨K,hK⟩ := preparation_fit p L
  refine ⟨K,fun M w hW addr mem hb => ?_⟩
  obtain ⟨ht,hs,hsq,hd,hweights⟩ := hK M (demandAt order addr mem) hb
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hW
  let pub := publicWords order p L w
  have hpub (i : Fin d) : (pub i.castSucc).val = MotifAdmission.weight p (order i) := by
    simp [pub, publicWords, Nat.mod_eq_of_lt ((hweights (order i)).trans_le hpow)]
  have hden : (pub (Fin.last d)).val = L^2 * MotifAdmission.denominator p := by
    simp only [pub,publicWords,Fin.lastCases_last]
    exact Nat.mod_eq_of_lt (hd.trans_le hpow)
  obtain ⟨es,out,hr,hb',hp,hm,hlen,ho⟩ := repetition_exec order p L hL pub addr mem (fun _ => 0)
    hpub hden (ht.trans_le hpow) (hs.trans_le hpow) (hsq.trans_le hpow)
  let budget := 6*d + 7*((∑ i, MotifAdmission.weight p i).size + 2*Nat.clog 2 (M+1)) + 9
  have hbits := MotifAdmission.operand_bits_le (MotifAdmission.energy p (demandAt order addr mem))
    (∑ i, MotifAdmission.weight p i) M
    (MotifAdmission.energy_le p (demandAt order addr mem) (M+1) (fun i => (hb i).trans (Nat.le_succ M)))
  have hl : es.length ≤ budget := hlen.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hbits) _) _)
  have hr' := execute_return (repetitionCall d) pub 2 addr mem mem es out hr hb' budget hl
  refine ⟨es,?_,hb',hp,hm,hl⟩
  have ho' : out 2 = Fin.ofNat _ (MotifAdmission.copies p (demandAt order addr mem) L) := by
    rw [← ho]; simp
  exact ho' ▸ hr'


open MotifGrid MotifBlocks MotifConversion MotifSelector

end CompressorRecords.DemandPreparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native lookup of the rounded demand-grid point

For a fixed rational grid, the public data list the address offsets and the
two cleared coefficients of every comparison. The instruction table reads the
demand widths, tests each row in order and returns the first covering index.
The table length is the sentinel for a failed search.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GridRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM MotifAdmission
open scoped Fin.CommRing

variable {D : Type*} {d t w : ℕ}

/-- Fixed public words, ordered by grid row, demand coordinate and field. -/
def coefficients [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (x : Fin (t*d*3)) : Word w :=
  let (a, f) := finProdFinEquiv.symm x
  let (j, i) := finProdFinEquiv.symm a
  let r := rows j (order i)
  if f = 0 then i.val else if f = 1 then (r.den^2 * denominator p : ℕ) else (r.num.natAbs^2 : ℕ)

theorem coefficient_slot [Fintype D] (order : Fin d ≃ D) (p : D → ℚ)
    (rows : Fin t → D → ℚ) (j : Fin t) (i : Fin d) (f : Fin 3) :
    coefficients (w := w) order p rows (slot j i f) =
      if f = 0 then i.val else if f = 1 then ((rows j (order i)).den^2 * denominator p : ℕ)
      else ((rows j (order i)).num.natAbs^2 : ℕ) := by
  simp [coefficients,slot]

theorem operandsFit_of_width [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (b : D → ℕ) (M : ℕ) (hb : ∀ e, b e ≤ M)
    (hfit : operandConstant order p rows * (M+1)^2 < 2^w) : OperandsFit order p rows b w := by
  intro j i
  let c := fun j i => (rows j (order i)).den^2 * denominator p +
    (∑ e, weight p e) * (rows j (order i)).num.natAbs^2
  have h : c j i ≤ operandConstant order p rows :=
    (Finset.single_le_sum (f := c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, c j i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  obtain ⟨hl,hr⟩ := grid_operands_le p b M hb (order i) (rows j (order i))
  rw [mul_pow, mul_assoc] at hl
  exact ⟨hl.trans_lt ((Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans h)).trans_lt hfit),
    hr.trans_lt ((Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans h)).trans_lt hfit)⟩

def keep : Flow 8 (t*d*3) := .line (.copy 5 5)
def clear : Flow 8 (t*d*3) := .line (.constant 5 0)

/-- One coordinate comparison. The sign of a fixed rational is resolved at
table generation. A negative coordinate clears the row's validity bit. -/
def compareCoordinate (order : Fin d ≃ D) (rows : Fin t → D → ℚ) (j : Fin t) (i : Fin d) :
    Flow 8 (t*d*3) :=
  .seq (.line (.stateWord 2)) <|
  .seq (.line (.publicWord 4 (slot j i 0))) <|
  .seq (.line (.binary .add 2 2 4)) <|
  .seq (.line (.read 3 2)) <|
  .seq (.line (.binary .mul 3 3 3)) <|
  .seq (.line (.publicWord 4 (slot j i 1))) <|
  .seq (.line (.binary .mul 3 3 4)) <|
  .seq (.line (.publicWord 4 (slot j i 2))) <|
  .seq (.line (.binary .mul 7 0 4))
    (.ifLt 7 3 clear (if 0 ≤ rows j (order i) then keep else clear))

def compareEvents (a x : Word w) : List (Event w) :=
  [.tick,.tick,.tick,.read a x,.tick,.tick,.tick,.tick,.tick,.tick,.tick]

theorem compare_exec [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (s : Word w) (mem : Memory w) (rs : Regs w 8) (j : Fin t) (i : Fin d)
    (he : (rs 0).val = energy p (DemandPreparation.demandAt order s mem))
    (fit : OperandsFit order p rows (DemandPreparation.demandAt order s mem) w) :
    let a := s + (i.val : Word w)
    ∃ out, Flow.Exec (coefficients order p rows) s (compareCoordinate order rows j i) rs mem
      (compareEvents a (mem a.val)) out mem ∧
      out 0 = rs 0 ∧ out 1 = rs 1 ∧ out 6 = rs 6 ∧
      out 5 = (if coversCoordinate p (DemandPreparation.demandAt order s mem) (order i)
        (rows j (order i)) then rs 5 else 0) := by
  dsimp only
  let pub := coefficients (w := w) order p rows
  let r := rows j (order i)
  let b := DemandPreparation.demandAt order s mem
  let a := s + (i.val : Word w)
  let x := mem a.val
  have hx : b (order i) = x.val := by simp [b,x,a,DemandPreparation.demandAt]
  let u := Function.update rs 2 s
  let v := Function.update u 4 (pub (slot j i 0))
  let z := Function.update v 2 (v 2 + v 4)
  have hz : z 2 = a := by simp (config := {decide := true}) [z,v,u,a,pub,coefficient_slot,Function.update]
  let g := Function.update z 3 x
  let h := Function.update g 3 (g 3 * g 3)
  let l := Function.update h 4 (pub (slot j i 1))
  let m := Function.update l 3 (l 3 * l 4)
  let n := Function.update m 4 (pub (slot j i 2))
  let y := Function.update n 7 (n 0 * n 4)
  have lhs : (y 3).val = b (order i)^2 * (r.den^2 * denominator p) := by
    have hw : y 3 = ((b (order i)^2 * (r.den^2 * denominator p) : ℕ) : Word w) := by
      simp (config := {decide := true}) [y,n,m,l,h,g,pub,coefficient_slot,Function.update,hx,r,pow_two]
    rw [hw,Fin.val_natCast,Nat.mod_eq_of_lt (fit j i).1]
  have rhs : (y 7).val = energy p b * r.num.natAbs^2 := by
    have hw : y 7 = ((energy p b * r.num.natAbs^2 : ℕ) : Word w) := by
      simp (config := {decide := true}) [y,n,m,l,h,g,z,v,u,pub,coefficient_slot,
        Function.update,← he,r,b]
    rw [hw,Fin.val_natCast,Nat.mod_eq_of_lt (fit j i).2]
  have start (last : Regs w 8) (branch : Flow.Exec pub s
      (.ifLt 7 3 clear (if 0 ≤ rows j (order i) then keep else clear)) y mem [.tick,.tick] last mem) :
      Flow.Exec pub s (compareCoordinate order rows j i) rs mem (compareEvents a x) last mem := by
    have rd : Flow.Exec pub s (.line (.read 3 2)) z mem [.read a x] g mem := by
      apply Flow.Exec.line
      simp only [Op.effect,hz,g,x]
    exact .seq (.line (rs' := u) rfl) (.seq (.line (rs' := v) rfl) (.seq (.line (rs' := z) rfl)
      (.seq rd (.seq (.line (rs' := h) rfl) (.seq (.line (rs' := l) rfl)
      (.seq (.line (rs' := m) rfl) (.seq (.line (rs' := n) rfl)
      (.seq (.line (rs' := y) rfl) branch))))))))
  have cov : coversCoordinate p b (order i) r = true ↔ 0 ≤ r ∧ ¬ y 7 < y 3 := by
    simp [coversCoordinate,Fin.lt_def,lhs,rhs,mul_pow,mul_assoc,not_lt]
  have common (dst : Fin 8) (h2 : dst ≠ 2) (h3 : dst ≠ 3) (h4 : dst ≠ 4) (h7 : dst ≠ 7) :
      y dst = rs dst := by simp [y,n,m,l,h,g,z,v,u,Function.update,h2,h3,h4,h7]
  change ∃ out, Flow.Exec pub s _ rs mem (compareEvents a x) out mem ∧
    out 0 = rs 0 ∧ out 1 = rs 1 ∧ out 6 = rs 6 ∧
    out 5 = (if coversCoordinate p b (order i) r then rs 5 else 0)
  by_cases lt : y 7 < y 3
  · refine ⟨_,start _ (.ifLtYes lt (.line (rs' := Function.update y 5 0) rfl)),?_⟩
    simp (config := {decide := true}) [Function.update,common,cov,lt]
  · by_cases sign : 0 ≤ r
    · have hb : (if 0 ≤ rows j (order i) then keep else clear) = (keep : Flow 8 (t*d*3)) := ite_eq_left sign
      refine ⟨_,start _ (.ifLtNo lt (by rw [hb]; exact .line (rs' := Function.update y 5 (y 5)) rfl)),?_⟩
      simp (config := {decide := true}) [Function.update,common,cov,lt,sign]
    · have hb : (if 0 ≤ rows j (order i) then keep else clear) = (clear : Flow 8 (t*d*3)) := ite_eq_right sign
      refine ⟨_,start _ (.ifLtNo lt (by rw [hb]; exact .line (rs' := Function.update y 5 0) rfl)),?_⟩
      simp (config := {decide := true}) [Function.update,common,cov,lt,sign]

def coordinates (order : Fin d ≃ D) (rows : Fin t → D → ℚ) (j : Fin t) :
    List (Fin d) → Flow 8 (t*d*3)
  | [] => keep
  | i :: is => .seq (compareCoordinate order rows j i) (coordinates order rows j is)

theorem coordinates_exec [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (s : Word w) (mem : Memory w) (rs : Regs w 8) (j : Fin t) (ids : List (Fin d))
    (he : (rs 0).val = energy p (DemandPreparation.demandAt order s mem))
    (fit : OperandsFit order p rows (DemandPreparation.demandAt order s mem) w) :
    ∃ es out, Flow.Exec (coefficients order p rows) s (coordinates order rows j ids) rs mem es out mem ∧
      choiceBits es = [] ∧ countProbes es = ids.length ∧ after mem es = mem ∧
      es.length = 11*ids.length + 1 ∧ out 0 = rs 0 ∧ out 1 = rs 1 ∧ out 6 = rs 6 ∧
      out 5 = (if ids.all fun i => coversCoordinate p (DemandPreparation.demandAt order s mem)
        (order i) (rows j (order i)) then rs 5 else 0) := by
  induction ids generalizing rs with
  | nil =>
    refine ⟨_,_,.line (rs' := Function.update rs 5 (rs 5)) rfl,rfl,rfl,rfl,rfl,?_⟩
    simp (config := {decide := true}) [Function.update]
  | cons i ids ih =>
    obtain ⟨mid,h1,e1,r1,o1,v1⟩ := compare_exec order p rows s mem rs j i he fit
    obtain ⟨es,out,h2,bits,probes,mem',len,e2,r2,o2,v2⟩ := ih mid (e1 ▸ he)
    refine ⟨_ ++ es,out,.seq h1 h2,?_,?_,?_,?_,e2.trans e1,r2.trans r1,o2.trans o1,?_⟩
    · simpa [compareEvents,choiceBits] using bits
    · simp [compareEvents,countProbes,probes,Nat.add_comm]
    · exact mem'
    · simp [compareEvents,len]; omega
    · rw [v2,v1,List.all_cons]
      cases coversCoordinate p (DemandPreparation.demandAt order s mem) (order i) (rows j (order i)) <;>
        cases ids.all (fun x => coversCoordinate p (DemandPreparation.demandAt order s mem)
          (order x) (rows j (order x))) <;> rfl

def rowsFrom (order : Fin d ≃ D) (rows : Fin t → D → ℚ) : List (Fin t) → Flow 8 (t*d*3)
  | [] => .line (.copy 1 1)
  | j :: js =>
    .seq (.line (.constant 5 1)) <|
    .seq (coordinates order rows j (List.finRange d)) <|
    .ifEq 5 6 (.line (.copy 1 1))
      (.seq (.line (.binary .add 1 1 6)) (rowsFrom order rows js))

/-- Ordered first-cover search starting with the energy in register zero.
The first covering index, or the length sentinel, is returned in register one. -/
def grid (order : Fin d ≃ D) (rows : Fin t → D → ℚ) : Flow 8 (t*d*3) :=
  .seq (.line (.constant 6 1)) (.seq (.line (.constant 1 0)) (rowsFrom order rows (List.finRange t)))

theorem probes_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes,ih,Nat.add_assoc]

theorem rows_exec [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (s : Word w) (mem : Memory w) (rs : Regs w 8) (ids : List (Fin t))
    (he : (rs 0).val = energy p (DemandPreparation.demandAt order s mem))
    (ho : rs 6 = 1) (hw : 1 < 2^w)
    (fit : OperandsFit order p rows (DemandPreparation.demandAt order s mem) w) :
    ∃ es out, Flow.Exec (coefficients order p rows) s (rowsFrom order rows ids) rs mem es out mem ∧
      choiceBits es = [] ∧ countProbes es ≤ ids.length*d ∧ after mem es = mem ∧
      es.length ≤ (11*d+4)*ids.length+1 ∧ out 1 = rs 1 +
        ((ids.findIdx fun j => coversRow p (DemandPreparation.demandAt order s mem) (rows j) : ℕ) : Word w) := by
  induction ids generalizing rs with
  | nil =>
    refine ⟨_,_,.line (rs' := Function.update rs 1 (rs 1)) rfl,rfl,by simp [countProbes],rfl,by simp,?_⟩
    simp [Function.update]
  | cons j js ih =>
    let b := DemandPreparation.demandAt order s mem
    let start := Function.update rs 5 (1 : Word w)
    have reset : Flow.Exec (coefficients order p rows) s (.line (.constant 5 1)) rs mem [.tick] start mem := .line rfl
    have hs (i : Fin 8) (hi : i ≠ 5) : start i = rs i := Function.update_of_ne hi ..
    obtain ⟨es,mid,h1,bits,probes,mem',len,hE,hR,hO,hV⟩ :=
      coordinates_exec order p rows s mem start j (List.finRange d) (hs 0 (by decide) ▸ he) fit
    rw [List.length_finRange] at probes len
    rw [all_coversRow] at hV
    have ho' := hO.trans ((hs 6 (by decide)).trans ho)
    have hr' := hR.trans (hs 1 (by decide))
    change mid 5 = (if coversRow p b (rows j) then start 5 else 0) at hV
    by_cases hc : coversRow p b (rows j) = true
    · have test : mid 5 = mid 6 := by simp [hV,hc,start,ho']
      have hyes : Flow.Exec (coefficients order p rows) s (.line (.copy 1 1)) mid mem
          [.tick] (Function.update mid 1 (mid 1)) mem := .line rfl
      refine ⟨_,_,.seq reset (.seq h1 (.ifEqYes test hyes)),?_,?_,?_,?_,?_⟩
      · simp [choiceBits,Flow.choiceBits_append,bits]
      · simp [countProbes,probes_append,probes,Nat.succ_mul]
      · change after mem (es ++ [.tick,.tick]) = mem
        rw [show after mem (es ++ [.tick,.tick]) = after (after mem es) [.tick,.tick] from List.foldl_append,mem']
        rfl
      · simp [len,Nat.mul_succ]; omega
      · simp [List.findIdx_cons,hc,b,hr',Function.update] at *
    · have hn : (0 : Word w) ≠ 1 := by
        intro h
        have h' := congrArg Fin.val h
        simp [Nat.mod_eq_of_lt hw] at h'
      have test : mid 5 ≠ mid 6 := by simp [hV,hc,ho',hn]
      let next := Function.update mid 1 (mid 1 + mid 6)
      have inc : Flow.Exec (coefficients order p rows) s (.line (.binary .add 1 1 6)) mid mem
          [.tick] next mem := .line rfl
      have en : (next 0).val = energy p b := by
        rw [show next 0 = mid 0 from Function.update_of_ne (by decide) ..,hE,hs 0 (by decide)]
        exact he
      have on : next 6 = 1 := (Function.update_of_ne (by decide) ..).trans ho'
      obtain ⟨fs,out,h2,fb,fp,fm,fl,fv⟩ := ih next en on
      refine ⟨_,_,.seq reset (.seq h1 (.ifEqNo test (.seq inc h2))),?_,?_,?_,?_,?_⟩
      · simp [choiceBits,Flow.choiceBits_append,bits,fb]
      · simp [countProbes,probes_append,probes,Nat.succ_mul]; omega
      · change after mem (es ++ (.tick :: .tick :: fs)) = mem
        rw [show after mem (es ++ (.tick :: .tick :: fs)) =
          after (after mem es) (.tick :: .tick :: fs) from List.foldl_append,mem']
        exact fm
      · simp [len,Nat.mul_succ]; omega
      · change out 1 = rs 1 + (((j :: js).findIdx fun a => coversRow p b (rows a) : ℕ) : Word w)
        rw [fv,List.findIdx_cons,Bool.eq_false_of_not_eq_true hc,cond_false]
        simp [next,ho',hr',b,add_assoc,add_comm,add_left_comm]

/-- Exact row-selection semantics and worst-case work for an arbitrary finite
ordered table, including empty tables and grids with negative coordinates. -/
theorem grid_exec [Fintype D] (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (s : Word w) (mem : Memory w) (rs : Regs w 8)
    (he : (rs 0).val = energy p (DemandPreparation.demandAt order s mem))
    (hw : 1 < 2^w) (ht : t < 2^w)
    (fit : OperandsFit order p rows (DemandPreparation.demandAt order s mem) w) :
    ∃ es out, Flow.Exec (coefficients order p rows) s (grid order rows) rs mem es out mem ∧
      choiceBits es = [] ∧ countProbes es ≤ t*d ∧ after mem es = mem ∧
      es.length ≤ (11*d+4)*t+3 ∧ (out 1).val = firstRow p (DemandPreparation.demandAt order s mem) rows := by
  let a := Function.update rs 6 (1 : Word w)
  let c := Function.update a 1 (0 : Word w)
  have init1 : Flow.Exec (coefficients order p rows) s (.line (.constant 6 1)) rs mem [.tick] a mem := .line rfl
  have init2 : Flow.Exec (coefficients order p rows) s (.line (.constant 1 0)) a mem [.tick] c mem := .line rfl
  have hE : (c 0).val = energy p (DemandPreparation.demandAt order s mem) := by
    simpa (config := {decide := true}) [c,a,Function.update] using he
  have hO : c 6 = 1 := by simp (config := {decide := true}) [c,a,Function.update]
  obtain ⟨es,out,h,bits,probes,mem',len,hv⟩ := rows_exec order p rows s mem c (List.finRange t) hE hO hw fit
  rw [List.length_finRange] at len probes
  refine ⟨_,out,.seq init1 (.seq init2 h),bits,probes,mem',by simp; omega,?_⟩
  have hindex : (List.finRange t).findIdx (fun j => coversRow p (DemandPreparation.demandAt order s mem) (rows j)) =
      firstRow p (DemandPreparation.demandAt order s mem) rows := by
    have hm : (List.finRange t).map rows = List.ofFn rows := by simp [List.finRange,List.map_ofFn,Function.comp_def]
    rw [firstRow,← hm,List.findIdx_map]
    rfl
  have hi : firstRow p (DemandPreparation.demandAt order s mem) rows < 2^w :=
    (List.findIdx_le_length (xs := List.ofFn rows) (p := _)).trans_lt (by simpa using ht)
  rw [hv,hindex,show c 1 = 0 from Function.update_self ..,zero_add,Fin.val_natCast,Nat.mod_eq_of_lt hi]

end CompressorRecords.GridRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterRename
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register and public-word placement for the pair counter

The input passes and the preorder parser use their own local operand numbers.
Relabeling the operands embeds each finite block into the common auxiliary
machine. A native write to a register still has exactly the specified effect
on the embedded register file.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM

variable {r k R K w : ℕ}

/-- Restricting the updated large register file gives the same operation as
executing directly on the small register file. Reads, writes, guard failures
and the emitted RAM event agree exactly. -/
theorem effect_rename (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (op : Op r k)
    (data : Fin K → Word w) (state : Word w) (rs : Regs w R) (mem : Memory w) :
    ((renameOp reg pub op).effect data state rs mem).map (fun (e,r',m') => (e,r' ∘ reg,m')) =
      op.effect (data ∘ pub) state (rs ∘ reg) mem := by
  cases op <;> simp [renameOp, Op.effect, restrict_update, Function.comp_apply]

/-- Relabel the operands of an entire structured graph, preserving its branch
order and all of its loop back edges. -/
def renameFlow (reg : Fin r → Fin R) (pub : Fin k → Fin K) : Flow r k → Flow R K
  | .line op => .line (renameOp reg pub op)
  | .seq a b => .seq (renameFlow reg pub a) (renameFlow reg pub b)
  | .ifEq x y a b => .ifEq (reg x) (reg y) (renameFlow reg pub a) (renameFlow reg pub b)
  | .ifLt x y a b => .ifLt (reg x) (reg y) (renameFlow reg pub a) (renameFlow reg pub b)
  | .branch a b => .branch (renameFlow reg pub a) (renameFlow reg pub b)
  | .whileLt x y a => .whileLt (reg x) (reg y) (renameFlow reg pub a)

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterRenameRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- One relocated opcode can only write an embedded register. -/
theorem line_outside (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (op : Op r k)
    (data : Fin K → Word w) (state : Word w) (rs : Regs w R) (mem : Memory w)
    {e out m'} (he : (renameOp reg pub op).effect data state rs mem = some (e,out,m'))
    (j : Fin R) (hj : j ∉ Set.range reg) : out j = rs j := by
  have hn (i : Fin r) : j ≠ reg i := fun hh => hj ⟨i, hh.symm⟩
  cases op <;> simp only [renameOp, Op.effect] at he
  all_goals first | split at he | skip
  all_goals first | contradiction | (cases Option.some.inj he; simp [Function.update_of_ne (hn _)])

/-- Lift a finite small-register computation to the enclosing register space.
All unrelated enclosing registers retain their prior values. -/
theorem liftExec (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (data : Fin K → Word w)
    {state : Word w} {a : Flow r k} {small m es out m'}
    (he : Flow.Exec (data ∘ pub) state a small m es out m')
    (rs : Regs w R) (hr : rs ∘ reg = small) :
    ∃ rs', Flow.Exec data state (renameFlow reg pub a) rs m es rs' m' ∧
      rs' ∘ reg = out ∧ ∀ j, j ∉ Set.range reg → rs' j = rs j := by
  induction he generalizing rs with
  | @line op small m e small' m' h =>
    subst small
    have hx := (effect_rename reg pub op data state rs m).trans h
    obtain ⟨⟨ev, rs', m''⟩, hh, heq⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨rfl, heq, rfl⟩ := Prod.mk.inj heq
    exact ⟨rs', .line hh, rfl, line_outside reg pub op data state rs m hh⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨mid, hm, he, ho⟩ := ih₁ rs hr
    obtain ⟨out, hrun, he', ho'⟩ := ih₂ mid he
    exact ⟨out, .seq hm hrun, he', fun j hj => (ho' j hj).trans (ho j hj)⟩
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr
    subst_vars
    first | exact ⟨out, .ifEqYes ht ho, rfl, hh⟩ | exact ⟨out, .ifEqNo ht ho, rfl, hh⟩
          | exact ⟨out, .ifLtYes ht ho, rfl, hh⟩ | exact ⟨out, .ifLtNo ht ho, rfl, hh⟩
  | branchYes _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr
    exact ⟨out, .branchYes ho, he, hh⟩
  | branchNo _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr
    exact ⟨out, .branchNo ho, he, hh⟩
  | whileDone ht =>
    subst_vars
    exact ⟨rs, .whileDone ht, rfl, fun _ _ => rfl⟩
  | whileStep ht _ _ ih₁ ih₂ =>
    obtain ⟨mid, hb, he, ho⟩ := ih₁ rs hr
    obtain ⟨out, hrun, he', ho'⟩ := ih₂ mid he
    rw [← hr] at ht
    exact ⟨out, .whileStep ht hb hrun, he', fun j hj => (ho' j hj).trans (ho j hj)⟩

end PrimedCounter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGridStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing rounded-grid selection and outer term choice on demand records

The demand scanner and the fixed grid tests share a register file in one
compiled call. The call returns the first covering grid row. The term reader
computes its repetition count from the same demand records and chooses the
outer supply vector. The code uses the ordered grid fixed by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandGridRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter

variable {w r l k : ℕ}

/-- The two fixed tables share a register file and occupy disjoint parts of
the public constants. Their normal control edge is the sequence instruction
link, so no dynamic memory entry is supplied for the energy. -/
def join (left : Flow r l) (right : Flow r k) : Flow r (l+k) :=
  .seq (renameFlow id (Fin.castAdd k) left) (renameFlow id (Fin.natAdd l) right)

theorem widen {v K : ℕ} (a : Flow r v) (idx : Fin v → Fin K) (data : Fin K → Word w)
    (values : Fin v → Word w) (hval : data ∘ idx = values)
    {state : Word w} {rs mid : Regs w r} {mem mem' : Memory w} {es : List (Event w)}
    (h : Flow.Exec values state a rs mem es mid mem') :
    Flow.Exec data state (renameFlow id idx a) rs mem es mid mem' := by
  obtain ⟨out, hr, ha, _⟩ := liftExec (Function.Embedding.refl (Fin r)) idx data
    (hval ▸ h) rs rfl
  change out = mid at ha
  exact ha ▸ hr

theorem join_exec {left : Flow r l} {right : Flow r k} {p : Fin l → Word w} {q : Fin k → Word w}
    {state : Word w} {rs mid out : Regs w r} {m m' m'' : Memory w} {es fs : List (Event w)}
    (h₁ : Flow.Exec p state left rs m es mid m') (h₂ : Flow.Exec q state right mid m' fs out m'') :
    Flow.Exec (Fin.append p q) state (join left right) rs m (es ++ fs) out m'' := by
  apply Flow.Exec.seq
  · exact widen left (Fin.castAdd k) _ p (funext fun i => Fin.append_left ..) h₁
  · exact widen right (Fin.natAdd l) _ q (funext fun i => Fin.append_right ..) h₂


variable {D : Type*} [Fintype D] {d t : ℕ}

/-- Instruction sequence that prepares the demand energy before scanning the candidate grid
rows. -/
def code (order : Fin d ≃ D) (rows : Fin t → D → ℚ) :=
  join (DemandPreparation.energyPrefix d) (GridRAM.grid order rows)

/-- Instantiate the demand-grid program with the chosen demand order, energy weights and
candidate-row coefficients. -/
def machine (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ) (w : ℕ) :=
  ((code order rows).template (some 1)).instantiate w
    (Fin.append (DemandPreparation.publicWords order p 1 w) (GridRAM.coefficients order p rows))

/-- This call begins at the ordinary machine entry point. Its return word
indexes the same first covering point as the mathematical grid search. -/
theorem native (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ) :
    ∃ K : ℕ, ∀ M w, K + 4*Nat.clog 2 (M+1) ≤ w → ∀ (addr : Word w) (mem : Memory w),
      (∀ i, DemandPreparation.demandAt order addr mem i ≤ M) →
      let prog := machine order p rows w
      let b := DemandPreparation.demandAt order addr mem
      let fuel := 6*d + (11*d+4)*t + 8
      ∃ es, execute prog.program fuel (prog.program.start addr) mem [] =
        some ⟨es, some (Fin.ofNat _ (GridRAM.firstRow p b rows))⟩ ∧
        choiceBits es = [] ∧ countProbes es ≤ d + t*d ∧ after mem es = mem ∧ es.length < fuel := by
  obtain ⟨k₀,h₀⟩ := DemandPreparation.preparation_fit p 1
  let C := GridRAM.operandConstant order p rows
  let K := max k₀ (max C.size t.size)
  refine ⟨K,fun M w hW addr mem hD => ?_⟩
  let b := DemandPreparation.demandAt order addr mem
  let pv := DemandPreparation.publicWords order p 1 w
  have hk₀ : k₀ ≤ K := le_max_left _ _
  have hC : C.size ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ht : t.size ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨htwo,hs,_,_,hweights⟩ := h₀ M b hD
  have hp₀ := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k₀ + 4*Nat.clog 2 (M+1) ≤ w by omega)
  have hpub (i : Fin d) : (pv i.castSucc).val = MotifAdmission.weight p (order i) := by
    simp [pv, DemandPreparation.publicWords, Nat.mod_eq_of_lt ((hweights (order i)).trans_le hp₀)]
  obtain ⟨es,mid,he,heb,hep,hem,hel,energy,_⟩ :=
    DemandPreparation.energyPrefix_exec order p pv addr mem (fun _ => 0) hpub
  have heval : (mid 0).val = MotifAdmission.energy p b := by
    rw [energy]; apply Nat.mod_eq_of_lt
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt (hs.trans_le hp₀)
  have hbox : C*(M+1)^2 < 2^w := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show C.size + 2*Nat.clog 2 (M+1) ≤ w by omega))
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (Nat.lt_size_self _) (Nat.pow_le_pow_left
      (Nat.le_pow_clog (by decide) _) 2) (pow_pos (Nat.succ_pos _) _) (Nat.zero_le _)
  obtain ⟨fs,out,hg,hgb,hgp,hgm,hgl,ho⟩ := GridRAM.grid_exec order p rows addr mem mid heval
    ((by decide : 1 < 2).trans (htwo.trans_le hp₀)) (Nat.size_le.mp (by omega))
    (GridRAM.operandsFit_of_width order p rows b M hD hbox)
  let budget := 6*d + (11*d+4)*t + 7
  have hl : (es ++ fs).length ≤ budget := by simp only [List.length_append,hel]; dsimp [budget]; omega
  have hb : choiceBits (es++fs) = [] := by simp [Flow.choiceBits_append,heb,hgb]
  have hrun := DemandPreparation.execute_return (code order rows) (Fin.append pv (GridRAM.coefficients order p rows))
    1 addr mem mem (es++fs) out (join_exec he hg) hb budget hl
  have ho' : out 1 = Fin.ofNat _ (GridRAM.firstRow p b rows) := by rw [← ho]; simp
  refine ⟨es++fs,ho' ▸ hrun,hb,?_,?_,by change _ < budget+1; omega⟩
  · rw [DemandPreparation.probes_append, hep]
    exact Nat.add_le_add_left hgp d
  · rw [show after mem (es++fs) = after (after mem es) fs from List.foldl_append, hem, hgm]


open MotifGrid MotifBlocks MotifConversion MotifSelector

end CompressorRecords.DemandGridRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadWrite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing the selected motif payload to descriptor memory

The incoming persistent word gives the base of a contiguous descriptor. The
admission block receives the prepared registers of the motif choice reader.
After admission, the write block copies every supply coordinate, in order,
from its retained register to an external memory word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open PrimedCounter.GuessWord MotifChoiceRAM
open scoped Fin.CommRing

variable {w n p : ℕ}

theorem overlay_slot (m : Memory w) (base : ℕ) (v : Fin n → Word w) (i : Fin n) :
    overlay m base (List.ofFn v) (base+i.val) = v i := by
  simp [overlay, i.isLt]

theorem overlay_outside (m : Memory w) (base : ℕ) (v : Fin n → Word w) (a : ℕ)
    (h : a < base ∨ base+n ≤ a) : overlay m base (List.ofFn v) a = m a := by
  rcases h with h | h
  · simp [overlay, Nat.not_le.mpr h]
  · have hn : n ≤ a-base := by omega
    simp [overlay, List.getElem?_eq_none (by simpa using hn : (List.ofFn v).length ≤ a-base)]

theorem overlay_cons (m : Memory w) (base : ℕ) (v : Word w) (vs : List (Word w))
    (h : base < 2^w) :
    overlay m base (v :: vs) = overlay (writeMemory m (base : Word w) v) (base+1) vs := by
  funext a
  have hb : (base : Word w).val = base := Nat.mod_eq_of_lt h
  rcases lt_trichotomy a base with ha | rfl | ha
  · simp [overlay, writeMemory, hb, ha.ne, Nat.not_le.mpr ha, show ¬ base+1 ≤ a by omega]
  · simp [overlay, writeMemory, hb]
  · have hs : a-base = (a-(base+1))+1 := by omega
    simp [overlay, writeMemory, hb, ha.ne', hs, ha.le, Nat.succ_le_of_lt ha]

/-- The cursor and its increment use registers 0 and 1. Each coordinate costs
one external write and one cursor increment. The terminal copy provides a
continuation even for a motif with empty supply. -/
def writeSlots : List (Fin n) → Flow (6+n) n
  | [] => .line (.copy (low n 0) (low n 0))
  | i :: rest =>
    .seq (.line (.write (low n 0) (slot i))) <|
    .seq (.line (.binary .add (low n 0) (low n 0) (low n 1))) (writeSlots rest)

/-- Instructions that take the descriptor base from persistent state and write every retained
supply coordinate to its slot. -/
def writePayload (n : ℕ) : Flow (6+n) n :=
  .seq (.line (.stateWord (low n 0))) <|
  .seq (.line (.constant (low n 1) 1)) (writeSlots (List.finRange n))

/-- A single linked table admits a motif vector and writes it at the persistent
base address. -/
def chooseAndStore (n : ℕ) : Flow (6+n) n := .seq (choosePayload n) (writePayload n)

def storeEvents (base : ℕ) : List (Word w) → List (Event w)
  | [] => [.tick]
  | v :: vs => .write (base : Word w) v :: .tick :: storeEvents (base+1) vs

theorem storeEvents_cost (base : ℕ) (vs : List (Word w)) :
    (storeEvents base vs).length = 2*vs.length+1 ∧ countProbes (storeEvents base vs) = vs.length ∧
      choiceBits (storeEvents base vs) = [] := by
  induction vs generalizing base with
  | nil => simp [storeEvents, countProbes, choiceBits]
  | cons v vs ih =>
    obtain ⟨hl,hp,hb⟩ := ih (base+1)
    simp [storeEvents, countProbes, choiceBits, hl, hp, hb]; omega

theorem storeEvents_after (base : ℕ) (vs : List (Word w)) (m : Memory w)
    (h : base+vs.length ≤ 2^w) :
    after m (storeEvents base vs) = overlay m base vs := by
  induction vs generalizing base m with
  | nil => simp [storeEvents, after, update]
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [overlay_cons m base v vs (by omega)]
    exact ih (base+1) _ (by omega)

theorem writeSlots_exec (is : List (Fin n)) (base : ℕ) (v : Fin n → Word w)
    (pub : Fin n → Word w) (state : Word w) (rs : Regs w (6+n)) (m : Memory w)
    (haddr : rs (low n 0) = (base : Word w)) (hone : rs (low n 1) = 1)
    (hslot : ∀ i, rs (slot i) = v i) (hfit : base + is.length ≤ 2^w) :
    ∃ out, Flow.Exec pub state (writeSlots is) rs m (storeEvents base (is.map v)) out
      (overlay m base (is.map v)) := by
  induction is generalizing rs m base with
  | nil =>
    rw [List.map_nil, overlay_nil]
    exact ⟨_, .line rfl⟩
  | cons i is ih =>
    let m' := writeMemory m (base : Word w) (v i)
    let rs' := Function.update rs (low n 0) ((base+1 : ℕ) : Word w)
    have hwrite : Flow.Exec pub state (.line (.write (low n 0) (slot i))) rs m
        [.write (base : Word w) (v i)] rs m' := by
      apply Flow.Exec.line
      simp only [Op.effect,haddr,hslot,m']
    have hinc : Flow.Exec pub state (.line (.binary .add (low n 0) (low n 0) (low n 1)))
        rs m' [.tick] rs' m' := by
      apply Flow.Exec.line
      simp [Op.effect,BinaryOp.eval,haddr,hone,rs']
    simp only [List.length_cons] at hfit
    obtain ⟨out,hr⟩ := ih (base+1) rs' m' (by simp [rs']) (by simp [rs',hone])
      (fun j => by simp [rs',hslot]) (by omega)
    rw [List.map_cons,overlay_cons m base _ _ (by omega)]
    exact ⟨out,.seq hwrite (.seq hinc hr)⟩

/-- Exact events of the write block, including the two setup instructions. -/
def writeEvents (base : Word w) (v : Fin n → Word w) : List (Event w) :=
  .tick :: .tick :: storeEvents base.val (List.ofFn v)

theorem writePayload_exec (pub : Fin n → Word w) (base : Word w) (rs : Regs w (6+n))
    (m : Memory w) (v : Fin n → Word w) (hslot : ∀ i, rs (slot i) = v i)
    (hfit : base.val + n ≤ 2^w) :
    ∃ out, Flow.Exec pub base (writePayload n) rs m (writeEvents base v) out
      (overlay m base.val (List.ofFn v)) := by
  let q := Function.update rs (low n 0) base
  let r := Function.update q (low n 1) 1
  have ha : Flow.Exec pub base (.line (.stateWord (low n 0))) rs m [.tick] q m := .line rfl
  have hb : Flow.Exec pub base (.line (.constant (low n 1) 1)) q m [.tick] r m := .line rfl
  obtain ⟨out,ht⟩ := writeSlots_exec (List.finRange n) base.val v pub base r m
    (by simp [r,q,Ne.symm low_ne]) (by simp [r]) (fun i => by simp [r,q,hslot]) (by simpa using hfit)
  rw [← List.ofFn_eq_map] at ht
  exact ⟨out,.seq ha (.seq hb ht)⟩

theorem writeEvents_spec (base : Word w) (v : Fin n → Word w) (m : Memory w)
    (hfit : base.val + n ≤ 2^w) :
    (writeEvents base v).length = 2*n+3 ∧ countProbes (writeEvents base v) = n ∧
      choiceBits (writeEvents base v) = [] ∧ after m (writeEvents base v) = overlay m base.val (List.ofFn v) := by
  obtain ⟨hl,hp,hb⟩ := storeEvents_cost base.val (List.ofFn v)
  have hm := storeEvents_after base.val (List.ofFn v) m (by simpa using hfit)
  simp only [List.length_ofFn] at hl hp
  exact ⟨by simp [writeEvents,hl], hp, hb, hm⟩

/-- The arithmetic input contract of the admission reader. Zero repetitions
produce the unit descriptor, whose coordinates are all zero. -/
def Admitted (pub : Fin n → Word w) (rs : Regs w (6+n)) (v : Fin n → Word w) : Prop :=
  if rs (low n 2) = rs (low n 4) then ∀ i, v i = 0 else
    (∀ i, v i < rs (low n 3)) ∧
      (rs (low n 4)).val + score (List.finRange n) pub v < (rs (low n 5)).val

/-- Choice stream for the payload, empty on the forced branch and otherwise the ordered word
encoding of the supply vector. -/
def payloadBits (rs : Regs w (6+n)) (v : Fin n → Word w) : List Bool :=
  if rs (low n 2) = rs (low n 4) then [] else encoding (List.finRange n) v

/-- Number of admission steps for the forced branch or the full word-by-word vector choice, as
selected by the prepared registers. -/
def admissionSteps (rs : Regs w (6+n)) : ℕ :=
  if rs (low n 2) = rs (low n 4) then n+2 else n*(4*w+10)+2

theorem admitted_prefix {M : Machine w p (6+n) n}
    {label : (choosePayload n).Label → Fin p} {stop bad : Fin p}
    (hl : Flow.Linked M (choosePayload n) label stop bad)
    (c : Config w p (6+n)) (hpc : c.pc = label (choosePayload n).entry)
    (v : Fin n → Word w) (ha : Admitted M.publicData c.reg v) :
    ∃ out es, Prefix M c es out ∧ es.length = admissionSteps c.reg ∧
      choiceBits es = payloadBits c.reg v ∧ out.pc = stop ∧
      (∀ i, out.reg (slot i) = v i) ∧ out.privateMem = c.privateMem ∧ out.persistent = c.persistent := by
  by_cases hu : c.reg (low n 2) = c.reg (low n 4)
  · obtain ⟨out,es,h,hl',hb,hpc',hz,hp,hs⟩ := choosePayload_unit hl c hpc hu
    have hz' : ∀ i, v i = 0 := by simpa [Admitted,hu] using ha
    exact ⟨out,es,h,by simpa [admissionSteps,hu] using hl',by simpa [payloadBits,hu] using hb,
      hpc',fun i => (hz i).trans (hz' i).symm,hp,hs⟩
  · simp only [Admitted,hu,↓reduceIte] at ha
    obtain ⟨hc,hs⟩ := ha
    simpa only [admissionSteps,payloadBits,hu,↓reduceIte] using choosePayload_vector hl c hpc hu v hc hs

theorem prefix_memory {M : Machine w p (6+n) n} {c c' : Config w p (6+n)} {es}
    (h : Prefix M c es c') (m : Memory w) :
    countProbes es = 0 ∧ after m es = m := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | tick _ _ ih | choice _ _ ih => exact ih

theorem probes_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes,ih,Nat.add_assoc]

/-- Exact execution of the linked admission and emission code. It hands the
next native instruction its original bit suffix and the updated external
memory. The probe count is exactly the number of supply coordinates. -/
theorem chooseAndStore_execute {M : Machine w p (6+n) n}
    {label : (chooseAndStore n).Label → Fin p} {stop bad : Fin p}
    (hl : Flow.Linked M (chooseAndStore n) label stop bad) (hbad : M.code bad = .reject)
    (base : Word w) (priv : Word w → Word w) (rs : Regs w (6+n)) (m : Memory w)
    (v : Fin n → Word w) (ha : Admitted M.publicData rs v) (hfit : base.val+n ≤ 2^w) :
    ∃ es out, es.length = admissionSteps rs + (2*n+3) ∧ countProbes es = n ∧
      choiceBits es = payloadBits rs v ∧ after m es = overlay m base.val (List.ofFn v) ∧
      ∀ fuel bits, execute M.program (es.length + fuel)
        ⟨label (chooseAndStore n).entry,base,rs,priv⟩ m (payloadBits rs v ++ bits) =
        (execute M.program fuel ⟨stop,base,out,priv⟩ (overlay m base.val (List.ofFn v)) bits).map
          (Flow.prependEvents es) := by
  let c : Config w p (6+n) := ⟨label (chooseAndStore n).entry,base,rs,priv⟩
  obtain ⟨q,es,hpre,hlen,hbits,hpc,hslot,hpriv,hbase⟩ := admitted_prefix hl.seqLeft c rfl v ha
  have hq : q = ⟨label (.inr (writePayload n).entry),base,q.reg,priv⟩ := by
    cases q
    simp_all [c]
  obtain ⟨out,hstore⟩ := writePayload_exec M.publicData base q.reg m v hslot hfit
  obtain ⟨hslen,hsprobes,hsbits,hsm⟩ := writeEvents_spec base v m hfit
  obtain ⟨hprobes,hm⟩ := prefix_memory hpre m
  refine ⟨es ++ writeEvents base v,out,by simp [hlen,hslen,c],by simp [probes_append,hprobes,hsprobes],
    by simp [Flow.choiceBits_append,hbits,c,hsbits],?_,fun fuel bits => ?_⟩
  · rw [show after m (es ++ _) = after (after m es) (writeEvents base v) from List.foldl_append,hm,hsm]
  · have h₁ := hpre.execute ((writeEvents base v).length + fuel) m bits
    have h₂ := hstore.execute hl.seqRight hbad priv fuel bits
    rw [hsbits, List.nil_append] at h₂
    rw [hq] at h₁
    change choiceBits es = payloadBits rs v at hbits
    rw [hbits] at h₁
    rw [List.length_append, Nat.add_assoc, Nat.add_comm es.length, ← show c =
      ⟨label (chooseAndStore n).entry,base,rs,priv⟩ from rfl, h₁]
    erw [h₂, Option.map_map]
    congr 1
    funext r
    simp [Flow.prependEvents, List.append_assoc]

def linear {r k : ℕ} : Flow r k → Prop
  | .line _ => True
  | .seq a b => linear a ∧ linear b
  | _ => False

theorem linear_trace {r k : ℕ} {a : Flow r k} {pub : Fin k → Word w} {s rs m es out m'}
    (h : Flow.Exec pub s a rs m es out m') (ha : linear a) :
    es.length = a.length ∧ choiceBits es = [] := by
  induction h with
  | line he => exact ⟨rfl,Flow.line_choices he⟩
  | seq _ _ iha ihb =>
    obtain ⟨hla,hba⟩ := iha ha.1
    obtain ⟨hlb,hbb⟩ := ihb ha.2
    simp [Flow.length,Flow.choiceBits_append,hla,hlb,hba,hbb]
  | ifEqYes | ifEqNo | ifLtYes | ifLtNo | branchYes | branchNo | whileDone | whileStep => contradiction

theorem writer_linear : linear (writePayload n) ∧ (writePayload n).length = 2*n+3 := by
  have slots (is : List (Fin n)) : linear (writeSlots is) ∧ (writeSlots is).length = 2*is.length+1 := by
    induction is with
    | nil => simp [writeSlots,linear,Flow.length]
    | cons i is ih => simp [writeSlots,linear,Flow.length,ih]; omega
  obtain ⟨hl,hlen⟩ := slots (List.finRange n)
  simp [writePayload,linear,Flow.length,hl,hlen]; omega

theorem split_seq {r k : ℕ} {a b : Flow r k} {pub : Fin k → Word w} {s rs m es out m'}
    (h : Flow.Exec pub s (.seq a b) rs m es out m') :
    ∃ fs mid mem gs, Flow.Exec pub s a rs m fs mid mem ∧ Flow.Exec pub s b mid mem gs out m' ∧
      es = fs ++ gs := by
  cases h with
  | seq h₁ h₂ => exact ⟨_,_,_,_,h₁,h₂,rfl⟩

/-- Appending the writer preserves exactly the complete bit streams of the
standalone admission template. The additional budget is its exact native
step count. The assertion holds at every admission budget. -/
theorem template_store_iff (pub : Fin n → Word w) (base : Word w) (priv : Word w → Word w)
    (rs : Regs w (6+n)) (m : Memory w) (hfit : base.val+n ≤ 2^w) (fuel : ℕ) (bits : List Bool) :
    let code := chooseAndStore n
    let choice := choosePayload n
    (execute ((code.template none).instantiate w pub).program (fuel+(2*n+3))
      ⟨code.pc code.entry,base,rs,priv⟩ m bits).isSome ↔
    (execute ((choice.template none).instantiate w pub).program fuel
      ⟨choice.pc choice.entry,base,rs,priv⟩ m bits).isSome := by
  dsimp only
  let code := chooseAndStore n
  let choice := choosePayload n
  have whole := Flow.template_execute_iff code none pub base priv rs m (fuel+(2*n+3)) bits
  have part := Flow.template_execute_iff choice none pub base priv rs m fuel bits
  rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨out,m',he,_,hlen,hbits⟩ := (whole r).mp hr
    obtain ⟨es,r₁,m₁,fs,left,right,hevents⟩ := split_seq (a := choice) (b := writePayload n) he
    obtain ⟨hfl,hfb⟩ := linear_trace right writer_linear.1
    rw [writer_linear.2] at hfl
    simp only [hevents,List.length_append,hfl] at hlen
    simp only [hevents,Flow.choiceBits_append,hfb,List.append_nil] at hbits
    exact ⟨⟨es,none⟩,(part _).mpr ⟨r₁,m₁,left,rfl,by dsimp; omega,hbits⟩⟩
  · rintro ⟨r,hr⟩
    obtain ⟨mid,mem,he,_,hlen,hbits⟩ := (part r).mp hr
    let v := fun i => mid (slot i)
    obtain ⟨out,hs⟩ := writePayload_exec pub base mid mem v (fun _ => rfl) hfit
    obtain ⟨hsl,_,hsb,_⟩ := writeEvents_spec base v mem hfit
    refine ⟨⟨r.events ++ writeEvents base v,none⟩,(whole _).mpr ⟨out,_,.seq he hs,rfl,?_,?_⟩⟩
    · simp only [List.length_append,hsl]; omega
    · simp [Flow.choiceBits_append,hsb,hbits]

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPayloadCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native descriptor call from a stored repetition count

The persistent word gives the first payload address. Its predecessor holds
the repetition word computed for this motif. The call reads that word, sets
the bounds, admits the outer vector, and writes all of its supply coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open MotifChoiceRAM
open scoped Fin.CommRing

variable {w n : ℕ}

/-- Read the repetition word immediately preceding the output slice. -/
def loadRepetition (n : ℕ) : Flow (6+n) n :=
  .seq (.line (.stateWord (low n 0))) <|
  .seq (.line (.constant (low n 1) 1)) <|
  .seq (.line (.binary .sub (low n 0) (low n 0) (low n 1))) (.line (.read (low n 2) (low n 0)))

/-- Native flow that reads a motif's stored repetition word, prepares the admission bounds,
chooses its payload, and writes it. -/
def storedCall (n factor denominator : ℕ) : Flow (6+n) n :=
  .seq ((loadRepetition n).seq (prepareBounds n factor denominator)) (chooseAndStore n)

def loadEvents (base : Word w) (mem : Memory w) : List (Event w) :=
  [.tick,.tick,.tick,.read (base-1) (mem (base-1).val)]

theorem load_exec (pub : Fin n → Word w) (base : Word w) (rs : Regs w (6+n)) (m : Memory w) :
    ∃ out, Flow.Exec pub base (loadRepetition n) rs m (loadEvents base m) out m ∧
      out (low n 2) = m (base-1).val := by
  let q := Function.update rs (low n 0) base
  let r := Function.update q (low n 1) 1
  let t := Function.update r (low n 0) (base-1)
  let z := Function.update t (low n 2) (m (base-1).val)
  have ha : Flow.Exec pub base (.line (.stateWord (low n 0))) rs m [.tick] q m := .line rfl
  have hb : Flow.Exec pub base (.line (.constant (low n 1) 1)) q m [.tick] r m := .line rfl
  have hc : Flow.Exec pub base (.line (.binary .sub (low n 0) (low n 0) (low n 1))) r m [.tick] t m := by
    apply Flow.Exec.line
    simp (config := { decide := true }) [Op.effect,BinaryOp.eval,r,q,t,Function.update]
  have hd : Flow.Exec pub base (.line (.read (low n 2) (low n 0))) t m
      [.read (base-1) (m (base-1).val)] z m := by
    apply Flow.Exec.line
    simp [Op.effect,t,z]
  exact ⟨z,.seq ha (.seq hb (.seq hc hd)),by simp [z]⟩

theorem accept_linked {p r k : ℕ} {a : Flow r k} {M : Machine w p r k}
    {label : a.Label → Fin p} {stop bad : Fin p} (hl : Flow.Linked M a label stop bad)
    (hstop : M.code stop = .accept) (hbad : M.code bad = .reject)
    (state : Word w) (priv : Word w → Word w) (fuel : ℕ) (rs : Regs w r) (m : Memory w) (bits : List Bool) :
    execute M.program fuel ⟨label a.entry,state,rs,priv⟩ m bits =
      execute ((a.template none).instantiate w M.publicData).program fuel ⟨a.pc a.entry,state,rs,priv⟩ m bits := by
  let N := (a.template none).instantiate w M.publicData
  have hb : N.code a.rejectPC = .reject := by simp [N,Template.instantiate,Flow.template_reject,Instr.resize]
  have hs : N.code a.exitPC = .accept := by simp [N,Template.instantiate,Flow.template_exit,Instr.resize]
  have hn := Flow.template_linked a none M.publicData
  rw [hl.execute hbad state priv fuel a.entry rs m bits, hn.execute hb state priv fuel a.entry rs m bits]
  congr 1
  funext left regs mem bs
  cases left with
  | zero => rfl
  | succ left =>
    change execute M.program (left+1) ⟨stop,state,regs,priv⟩ mem bs =
      execute N.program (left+1) ⟨a.exitPC,state,regs,priv⟩ mem bs
    simp [execute,Machine.program,hstop,hs,Instr.run]

theorem ticks_spec (t : ℕ) (m : Memory w) :
    let es := List.replicate t (.tick : Event w)
    choiceBits es = [] ∧ countProbes es = 0 ∧ after m es = m := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [List.replicate_succ]
    exact ih

theorem count_append (es fs : List (Event w)) :
    countProbes (es ++ fs) = countProbes es + countProbes fs := by
  induction es with
  | nil => simp [countProbes]
  | cons e es ih => cases e <;> simp [countProbes,ih,Nat.add_assoc]

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- Word-width instance of the stored-payload worker with the selected supply order and scaled
admission weights as public operands. -/
def storedMachine (order : Fin n ≃ S) (w : ℕ) :=
  ((storedCall n (factor B) (denominator B)).template none).instantiate w
    (fun i => Fin.ofNat (2^w) (MotifAdmission.weight q (order i) * B.radius.den^2))

/-- Fuel bound for reading the repetition count, preparing bounds, admitting coordinates, and
writing the payload. -/
def storedFuel (n w : ℕ) : ℕ :=
  (4 + (prepareBounds n (factor B) (denominator B)).length) + (n*(4*w+10)+3+(2*n+3))

theorem outer_admitted (order : Fin n ≃ S) (hq : ∀ e, 0 < q e) (demand : D → ℕ)
    (hw : outerCap B demand < 2^w) (rs : Regs w (6+n)) (weights : Fin n → BurstRAM.Word w)
    (hreps : (rs (low n 2)).val = repetitions B demand) (hzero : rs (low n 4) = 0)
    (hcap : (rs (low n 3)).val = outerCap B demand + 1)
    (hlimit : (rs (low n 5)).val =
      (repetitions B demand * B.scale * B.radius.num.natAbs)^2 * MotifAdmission.denominator q + 1)
    (hweights : ∀ i, (weights i).val = MotifAdmission.weight q (order i) * B.radius.den^2)
    (v : ↥(outerIndices B demand)) :
    let vec := fun i => (v.val (order i) : BurstRAM.Word w)
    Admitted weights rs vec ∧ payloadBits rs vec = (outerReader B order hq demand w hw).encode v := by
  dsimp only
  let vec := fun i => (v.val (order i) : BurstRAM.Word w)
  have ha := (mem_outerIndices_iff B hq _ _).mp v.property
  have hbox e := MotifAdmission.payload_le_cap q hq _ _ _ _ ha e
  have hval (i : Fin n) : (vec i).val = v.val (order i) := Nat.mod_eq_of_lt ((hbox _).trans_lt hw)
  by_cases hu : repetitions B demand = 0
  · have hz : rs (low n 2) = rs (low n 4) := by rw [hzero]; exact Fin.ext (hreps.trans hu)
    simp only [Admitted,payloadBits,hz,↓reduceIte]
    constructor
    · intro i
      have h := hbox (order i)
      simp only [MotifAdmission.payloadCap,hu,zero_mul,Nat.le_zero] at h
      rw [h]; rfl
    · apply Eq.symm
      apply List.length_eq_zero_iff.mp
      simp [outerReader_length,coordinateBits,hu]
  · have hz : rs (low n 2) ≠ rs (low n 4) := by
      intro he
      apply hu
      rw [← hreps,he,hzero]; rfl
    simp only [Admitted,payloadBits,hz,↓reduceIte]
    refine ⟨⟨fun i => ?_,?_⟩,?_⟩
    · apply Fin.lt_def.mpr
      change (vec i).val < _
      rw [hval,hcap]; exact Nat.lt_succ_of_le (hbox _)
    · change (rs (low n 4)).val + score (List.finRange n) weights vec < _
      rw [hzero,hlimit,full_score order q B.radius weights vec hweights]
      simpa only [Fin.val_zero,Nat.zero_add,hval,Equiv.apply_symm_apply,Nat.lt_succ_iff] using
        (of_decide_eq_true ha)
    · have hr : (outerReader B order hq demand w hw).read ((outerReader B order hq demand w hw).encode v) =
          some (v,[]) := (ChoiceReader.read_iff ..).mpr (by simp)
      have he := (read_outer_iff B order hq demand w hw _ [] v).mp hr
      rw [he,List.append_nil,full_encoding,show coordinateBits B demand w = w from ite_eq_right hu]
      rfl

theorem setup_exec (u factor den : ℕ) (pub : Fin n → BurstRAM.Word w) (base : BurstRAM.Word w)
    (m : Memory w) (hrep : (m (base-1).val).val = u)
    (hcap : u*factor*den+1 < 2^w) (hlimit : (u*factor)^2*den+1 < 2^w) :
    let prep := prepareBounds n factor den
    ∃ es rs, Flow.Exec pub base ((loadRepetition n).seq prep) (fun _ => 0) m es rs m ∧
      es.length = 4+prep.length ∧ choiceBits es = [] ∧ countProbes es = 1 ∧ after m es = m ∧
      (rs (low n 2)).val = u ∧ (rs (low n 3)).val = u*factor*den+1 ∧ rs (low n 4) = 0 ∧
      (rs (low n 5)).val = (u*factor)^2*den+1 := by
  let prep := prepareBounds n factor den
  obtain ⟨mid,hload,hu⟩ := load_exec pub base (fun _ => 0) m
  obtain ⟨out,hr,_,_,h2,h3,h4,h5,_⟩ := prepareBounds_exec factor den u pub base m mid
    (by rw [hu,hrep]) hcap hlimit
  obtain ⟨htbits,htp,htm⟩ := ticks_spec prep.length m
  let ticks := List.replicate prep.length (.tick : Event w)
  have hm : after m (loadEvents base m) = m := rfl
  refine ⟨loadEvents base m ++ ticks,out,.seq hload hr,?_,?_,?_,?_,by rw [h2,hu,hrep],h3,h4,h5⟩
  · simp [loadEvents,ticks,prep]; omega
  · rw [Flow.choiceBits_append,htbits]; rfl
  · rw [count_append,htp]; rfl
  · rw [show after m (loadEvents base m ++ ticks) = after (after m (loadEvents base m)) ticks from
      List.foldl_append,hm,htm]

/-- Starting at reset with the descriptor base as persistent state, the
accepted streams are precisely the motif's outer encodings. On each stream
the output memory contains the chosen coordinates and agrees elsewhere with
the input. The call reads the repetition word once and writes each supply coordinate once. -/
theorem stored_outer_paths (order : Fin n ≃ S) (hq : ∀ e, 0 < q e) :
    ∃ K : ℕ, ∀ M (demand : D → ℕ), (∀ i, demand i ≤ M) → ∀ w,
      K + 2*Nat.clog 2 (M+1) ≤ w → ∀ (base : BurstRAM.Word w) (m : Memory w), base.val+n ≤ 2^w →
      (m (base-1).val).val = repetitions B demand →
      ∃ hw : outerCap B demand < 2^w,
        (∀ bits, (execute (storedMachine B order w).program (storedFuel B n w)
          ((storedMachine B order w).program.start base) m bits).isSome ↔
          ∃ v, (outerReader B order hq demand w hw).read bits = some (v,[])) ∧
        ∀ v : ↥(outerIndices B demand), ∃ es,
          execute (storedMachine B order w).program (storedFuel B n w)
            ((storedMachine B order w).program.start base) m ((outerReader B order hq demand w hw).encode v) =
              some ⟨es,none⟩ ∧ after m es = overlay m base.val (List.ofFn fun i => (v.val (order i) : BurstRAM.Word w)) ∧
          countProbes es = n+1 ∧ es.length < storedFuel B n w ∧
          choiceBits es = (outerReader B order hq demand w hw).encode v := by
  obtain ⟨K,hK⟩ := native_word_fit p q B.scale B.scale_pos B.radius
  refine ⟨K,fun M demand hD w hW base m haddr hu => ?_⟩
  obtain ⟨_,hc,hl,hs,ht⟩ := hK M demand hD
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hW
  let u := repetitions B demand
  let den := denominator B
  let fac := factor B
  let code := storedCall n fac den
  let machine := storedMachine B order w
  let pub := machine.publicData
  let prep := prepareBounds n fac den
  let chooseFuel := n*(4*w+10)+3
  let remaining := chooseFuel+(2*n+3)
  have hpub i : (pub i).val = MotifAdmission.weight q (order i) * B.radius.den^2 :=
    Nat.mod_eq_of_lt ((ht _).trans_le hpow)
  have hcap : u*fac*den+1 < 2^w := by
    simpa [u,fac,factor,den,denominator,MotifAdmission.payloadCap,repetitions,Nat.mul_assoc] using hc.trans_le hpow
  have hlim : (u*fac)^2*den+1 < 2^w := by
    simpa [u,fac,factor,den,denominator,repetitions,Nat.mul_assoc] using hl.trans_le hpow
  obtain ⟨pre,rs,hpre,hplen,hpbits,hpp,hpm,h2,h3,h4,h5⟩ := setup_exec u fac den pub base m hu hcap hlim
  have hbox : (rs (low n 3)).val = outerCap B demand+1 := by
    simpa [u,fac,factor,den,denominator,MotifAdmission.payloadCap,Nat.mul_assoc] using h3
  have hbound : (rs (low n 5)).val =
      (u*B.scale*B.radius.num.natAbs)^2*MotifAdmission.denominator q+1 := by
    simpa [fac,factor,den,denominator,Nat.mul_assoc] using h5
  have hw : outerCap B demand < 2^w := by have hh := (rs (low n 3)).isLt; omega
  have hscore : score (List.finRange n) pub (fun _ => rs (low n 3)) < 2^w := by
    rw [full_score order q B.radius _ _ hpub]
    simpa [hbox,outerCap,repetitions] using hs.trans_le hpow
  have link := Flow.template_linked (w := w) code none pub
  have hstop : machine.code code.exitPC = .accept := by
    change ((code.template none).code code.exitPC).resize w = _
    rw [Flow.template_exit]; rfl
  have hbad : machine.code code.rejectPC = .reject := by
    change ((code.template none).code code.rejectPC).resize w = _
    rw [Flow.template_reject]; rfl
  let mid : Config w (code.length+2) (6+n) := ⟨code.pc (.inr (chooseAndStore n).entry),base,rs,fun _ => 0⟩
  have start (bits : List Bool) :
      execute machine.program (storedFuel B n w) (machine.program.start base) m bits =
        (execute machine.program remaining mid m bits).map (Flow.prependEvents pre) := by
    have hr := hpre.execute link.seqLeft hbad (fun _ => 0) remaining bits
    rw [hpbits,List.nil_append,hplen] at hr
    exact hr
  refine ⟨hw,?_,fun v => ?_⟩
  · intro bits
    rw [start,Option.isSome_map]
    have hlift := accept_linked link.seqRight hstop hbad base (fun _ => 0) remaining rs m bits
    change execute machine.program remaining mid m bits = _ at hlift
    rw [hlift]
    refine (template_store_iff pub base (fun _ => 0) rs m haddr chooseFuel bits).trans ?_
    let choice := choosePayload n
    let ch := (choice.template none).instantiate w pub
    have ca : ch.code choice.exitPC = .accept := by simp [ch,Template.instantiate,Flow.template_exit,Instr.resize]
    have cb : ch.code choice.rejectPC = .reject := by simp [ch,Template.instantiate,Flow.template_reject,Instr.resize]
    exact choosePayload_execute_iff B order hq demand (Flow.template_linked choice none pub) ca cb
      ⟨choice.pc choice.entry,base,rs,fun _ => 0⟩ rfl hpub h2 hbox (by simp [h4]) hbound hscore m bits
  · let vec := fun i => (v.val (order i) : BurstRAM.Word w)
    let bits := (outerReader B order hq demand w hw).encode v
    obtain ⟨ha,hb⟩ := outer_admitted B order hq demand hw rs pub h2 h4 hbox hbound hpub v
    obtain ⟨es,out,hlen,hprobes,hbits,hm,hfinish⟩ :=
      chooseAndStore_execute link.seqRight hbad base (fun _ => 0) rs m vec ha haddr
    have hsmall : admissionSteps rs ≤ n*(4*w+10)+2 := by
      have h := Nat.le_mul_of_pos_right n (by omega : 0 < 4*w+10)
      unfold admissionSteps
      split <;> omega
    have he : es.length < remaining := by dsimp [remaining,chooseFuel]; omega
    let extra := remaining-es.length-1
    have hrem : es.length+(extra+1) = remaining := by dsimp [extra]; omega
    have hr := hfinish (extra+1) []
    rw [hrem,List.append_nil,hb] at hr
    change execute machine.program remaining mid m bits =
      (execute machine.program (extra+1) ⟨code.exitPC,base,out,fun _ => 0⟩ _ []).map _ at hr
    simp only [execute,Machine.program,hstop,Instr.run,ite_true, if_true,Option.map_some,Flow.prependEvents,List.append_nil] at hr
    change execute machine.program remaining mid m bits = some ⟨es,none⟩ at hr
    refine ⟨pre++es,?_,?_,?_,?_,?_⟩
    · rw [start,hr]; rfl
    · rw [show after m (pre++es) = after (after m pre) es from List.foldl_append,hpm,hm]
    · rw [count_append,hpp,hprobes,Nat.add_comm]
    · change (pre++es).length < (4+prep.length)+remaining
      rw [List.length_append,hplen]; exact Nat.add_lt_add_left he _
    · rw [Flow.choiceBits_append,hpbits,List.nil_append,hbits,hb]

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsABWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native equal-piece widths and prefix offsets for all AB bundles

The source index enumerates the piece ranks of each bundle consecutively.
One probe retrieves its total thick width. Two writes give the width and
prefix offset of this particular piece. Division by zero at a zero remainder
implements the zero indicator in the machine's prescribed word arithmetic.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ABWidths

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

/-- Public words give the number of pieces, rectangle stride, total-width column,
AB width and AB offset bases. The latter two rectangles share their row stride. -/
def visit : List (Op 13 5) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 4 2, .binary .add 4 4 2, .read 5 4, .binary .div 6 5 1, .binary .mod 7 5 1,
   .constant 8 1, .binary .add 9 3 8, .binary .div 9 7 9, .binary .div 9 9 9,
   .binary .add 10 6 9, .binary .sub 11 3 7, .binary .mul 11 9 11, .binary .add 11 7 11,
   .binary .mul 6 3 6, .binary .add 11 6 11, .publicWord 6 1, .binary .mul 2 2 6,
   .binary .add 2 2 3, .publicWord 4 3, .binary .add 4 4 2, .write 4 10,
   .publicWord 4 4, .binary .add 4 4 2, .write 4 11, .binary .add 0 0 8]

end CompressorRecords.ABWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-bank worker for gathering the complete pair of bundle key tables

The cursor visits a packed port's thick-wire entries followed by its motif
entries. The physical rectangular arrays keep all thick rows first and all
motif rows second. Integer division and a single bit computed from the
within-port position give the correct physical row without changing the
public parameter bank between calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod)

variable {w : ℕ}

/-- Public words are the total per port, thick entries per port, port count,
row stride, ID base, classifier key base, and gathered key base. -/
def visit : List (Op 8 7) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 4 1, .constant 5 1, .binary .add 6 3 5, .binary .div 6 4 6,
   .binary .div 6 6 6, .binary .sub 6 5 6, .publicWord 7 2, .binary .mul 7 6 7,
   .binary .add 2 2 7, .publicWord 7 3, .binary .mul 2 2 7, .binary .mul 7 6 4,
   .binary .sub 3 3 7, .binary .add 2 2 3, .publicWord 7 4, .binary .add 7 7 2,
   .read 1 7, .publicWord 7 5, .binary .add 7 7 1, .read 1 7,
   .publicWord 7 6, .binary .add 7 7 2, .write 7 1, .binary .add 0 0 5]

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-degree rank worker indexed by the old outgoing port

The burst call loads the port's classified owner, its key, and its owner's
count. It scans a fixed number of cells in the owner's key row. A saturating
countdown masks the unused tail of a thick row, so the initial contents of the
tail cells are immaterial. The resulting rank is written at the old port's
absolute address, and the returned cursor advances to the next port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

def samples (m : Memory w) (ptr : Word w) : ℕ → List (Word w)
  | 0 => []
  | n+1 => m ptr.val :: samples m (ptr+1) n

def setup : Ops :=
  [.stateWord 0, .publicWord 6 0, .binary .add 6 6 0, .read 8 6,
   .publicWord 6 1, .binary .add 6 6 0, .read 2 6,
   .publicWord 6 4, .binary .add 6 6 8, .read 3 6,
   .publicWord 6 3, .binary .mul 1 8 6, .publicWord 6 2,
   .binary .add 1 6 1, .constant 5 1]

def step : Ops :=
  [.read 6 1, .binary .add 6 6 5, .binary .div 6 2 6, .binary .div 6 6 6,
   .binary .div 7 3 3, .binary .sub 3 3 7, .binary .mul 6 7 6,
   .binary .add 4 4 6, .binary .add 1 1 5]

def walk : ℕ → Ops
  | 0 => []
  | n+1 => step ++ walk n

def finish : Ops :=
  [.publicWord 6 5, .binary .add 6 6 0, .write 6 4, .binary .add 0 0 5]

/-- One straight-line template for all old ports of the same fixed degree. -/
def visit (cap : ℕ) : Ops := setup ++ walk cap ++ finish

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorting the old widths by absolute bundle and rank

One burst call per old outgoing port reads its bucket, its rank, and its width.
It copies the width directly into that rank of the corresponding bundle row.
Each row is visited in old-port scan order but is stored in sorted key order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleLists

variable {w : ℕ}

/-- The scatter worker reads one old port's bucket, rank, and width, stores the width in the
ranked bundle row, and advances the cursor. -/
def visit : List (Op 7 5) :=
  [.stateWord 0, .publicWord 1 0, .binary .add 1 1 0, .read 2 1,
   .publicWord 1 1, .binary .add 1 1 0, .read 3 1,
   .publicWord 1 2, .binary .add 1 1 0, .read 4 1,
   .publicWord 1 3, .binary .mul 2 2 1, .publicWord 1 4, .binary .add 2 1 2,
   .binary .add 2 2 3, .write 2 4, .constant 1 1, .binary .add 0 0 1]

end CompressorRecords.BundleWidthScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundlePrefixRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native prefix sums of sorted thick-wire widths

A persistent cursor visits each live width in row order. On the first visit
to a bundle the running total is reset, regardless of the previous memory
contents. The start of each wire and the final total of each bundle are
written to separate descriptor tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundlePrefixRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Public words give the live row size, physical row stride, sorted-width
base, wire-start base, and row-total base. -/
def visit : List (Op 8 5) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 4 1, .binary .mul 4 2 4, .binary .add 4 4 3,
   .publicWord 5 2, .binary .add 5 5 4, .read 5 5,
   .publicWord 6 4, .binary .add 6 6 2, .read 7 6,
   .constant 1 1, .binary .add 3 3 1, .binary .div 3 1 3, .binary .sub 3 1 3,
   .binary .mul 7 3 7, .publicWord 3 3, .binary .add 3 3 4, .write 3 7,
   .binary .add 7 7 5, .write 6 7, .binary .add 0 0 1]

end CompressorRecords.BundlePrefixRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkABSliceRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Whole-level calendar visits for the shrinking AB slice bank

Each fixed field count or rank pair contributes one catalog visit. The global
cursor ranges over assigned bundles. Register operands are computed from
that ordinal and the level's four sorted width/offset heads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkABSliceRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open IndexedStarts ShrinkABSliceTable SliceRAM
open scoped Fin.CommRing

variable {w : ℕ}

/-- Compile a local AB worker into a visit that scans every bundle at one fixed local cursor. -/
def flat {r p k : ℕ} (core : Template p r k) (I : Inputs) (par : Fin k → Affine) (cursor : ℕ) : Visit :=
  ⟨⟨_,_,_,FlatRows.compile core (fun _ => false)⟩,.lit 0,I.rows,arguments par cursor⟩

/-- Select the clear, pair or reference worker and build its whole-level visit at the specified
local index. -/
def stage {m n : ℕ} (I : Inputs) : Stage m n → Visit
  | .clear i => flat (template clearOps 0) I (clearParams I m n) i.val
  | .pair i => flat IndexedPair.table I (pairParams I m n) i.val
  | .refs i => flat adjTemplate I (refParams I m n) i.val

/-- The catalog visits implementing the complete AB schedule for the given input columns and
field counts. -/
def visits (I : Inputs) (m n : ℕ) : List Visit := (phases m n).map (stage I)

end CompressorRecords.ShrinkABSliceRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorScalars
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the six level scalars for the online compressor

A header describes the current graph and the fixed pass that will consume it.
The initial burst reads the generated cursor parameter frame. Each subsequent
burst reads the preceding level header. Its vertex count grows by the tag radix
for a shrink and by the old degree for a refresh. Its lane count is the preceding
residual radix. The destination address is the worker's first public operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace.Scalars

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression
open scoped Fin.CommRing

variable {a b c w : ℕ}

/-- The source state points at the eight-word frame installed by the cursor
parameter program. Frame cells 3, 4 and 5 are the cursor count and the two radices. -/
def initialRow (p : Pass a b) : FormulaRow 3 where
  dest := .publicWord 0
  fields := fields p ((Expr.header 3).mul (.header 4)) (.header 2) (.header 5)

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initial and per-substep header visits

The initial cursor frame occupies scalar offsets six through thirteen.
Every level starts with a scalar visit and an array-head visit. At block
boundaries the next level is published with terminal metadata. Starting
another block relabels the same header in place, so a last block can end
with no residual lanes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderPlan

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe BlockPlanner LevelFields DescriptorSpace
open scoped Fin.CommRing

/-- A single deterministic visit sets the six input scalars of the first level. -/
def initialScalars (a : ℕ) : Visit :=
  formula (Scalars.initialRow (.terminal a)) persistentFrame firstHeader

/-- The startup sequence that publishes initial scalar dimensions, publishes array heads and
scans the persistent cursor frame. -/
def initial (F : Shape) (a : ℕ) : List Visit :=
  [initialScalars a, heads F firstHeader, BlockPlanner.cursor persistentFrame]

end CompressorRecords.BlockHeaderPlan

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

/-- Every read recorded in the event list addresses a cell satisfying the data predicate. -/
def Reads (data : ℕ → Prop) (es : List (Event w)) : Prop :=
  ∀ a v, Event.read a v ∈ es → data a.val

/-- Every write recorded in the event list addresses a cell satisfying the data predicate. -/
def Writes (data : ℕ → Prop) (es : List (Event w)) : Prop :=
  ∀ a v, Event.write a v ∈ es → data a.val

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyLevelPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the ordered greedy scans for a shrinking level

The initializer receives the current level's base mate pointers in its public
frame. The color and tag labels occupy separate arenas, each immediately
followed by its fixed-stride records. A read starts at the first record and
stops at the address just past the last record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyLevelPlan

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe BlockPlanner Greedy
open scoped Fin.CommRing

/-- Exclusive end of the greedy scratch region, one word past the shared zero cell. -/
def greedyStop (step a : ℕ) (origin : Expr) := (zeroAddress step a origin).add (.lit 1)

end CompressorRecords.GreedyLevelPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native classification of old segments in a shrinking pass

For each old outgoing port, the worker follows the actual incidence once and
reads the shrinking placement at both endpoints. It emits a bundle identifier
and a key for the segment's order within that bundle. Thick-to-thick wires use
the source owner and old outgoing slot. The other wires use the thin endpoint's
assigned bundle. The old width column is already indexed by this same port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)

variable {w : ℕ}

/-- Public words are the degree, residual radix, tag radix, mask radix,
number of external bundles, actual outgoing column, thickness, owner and
assigned columns, and the output bucket and key columns. -/
def visit : Ops :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .publicWord 3 2, .publicWord 4 3,
   .binary .div 5 0 1, .binary .mod 6 0 1] ++ readColumn 5 0 7 ++ [.binary .div 7 7 1] ++
  readColumn 6 5 8 ++ readColumn 6 7 9 ++ readColumn 7 5 10 ++ readColumn 8 5 11 ++
  readColumn 8 7 12 ++ classify ++ writeColumn 9 20 ++ writeColumn 10 22 ++
  [.constant 23 1, .binary .add 0 0 23]

end CompressorRecords.BundleRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

/-- Native scatter visit that reads an old port's owner, sorted rank and key, writes its
lane-extended key at the owner and rank, and advances the cursor. -/
def visit : List (Op 7 7) :=
  [.stateWord 0, .publicWord 1 0, .binary .add 1 1 0, .read 2 1,
   .publicWord 1 1, .binary .add 1 1 0, .read 3 1,
   .publicWord 1 2, .binary .add 1 1 0, .read 4 1,
   .publicWord 1 3, .binary .mul 2 2 1, .publicWord 1 4, .binary .add 2 1 2,
   .binary .add 2 2 3, .publicWord 5 5, .binary .div 5 0 5, .publicWord 6 6,
   .binary .mod 5 5 6, .binary .mul 4 4 6, .binary .add 4 4 5,
   .write 2 4, .constant 1 1, .binary .add 0 0 1]

end CompressorRecords.MotifAbsolute

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveHeaderProtectedCore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory frames under arbitrary instruction caps and public cursor guards -/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

theorem Guessed.add_fuel {P : Program w C} {f : ℕ} {c : C} {es : List (Event w)} {out : Option (Word w)}
    (hg : Guessed P f c es out) (pad : ℕ) : Guessed P (f+pad) c es out := by
  induction hg with
  | done hs => simpa [Nat.succ_add] using Guessed.done (f := _+pad) hs
  | step hs _ ih => simpa [Nat.succ_add] using Guessed.step hs ih
  | branch hs _ ih => simpa [Nat.succ_add] using Guessed.branch hs ih
  | read hs _ ih => simpa [Nat.succ_add] using Guessed.read hs ih
  | write hs _ ih => simpa [Nat.succ_add] using Guessed.write hs ih

/-- Extra instruction fuel preserves a successful native path and its report. -/
theorem execute_extend {P : Program w C} {f : ℕ} {c : C} {m : Memory w} {bs : List Bool} {r : Report w}
    (hr : execute P f c m bs = some r) (pad : ℕ) : execute P (f+pad) c m bs = some r := by
  obtain ⟨hg,hm,hbits⟩ := execute_spec hr
  apply execute_iff.mpr
  refine ⟨?_,hm,hbits⟩
  exact hg.add_fuel pad

theorem execute_empty_forces_anyFuel {P : Program w C} {f g : ℕ} {c : C} {m : Memory w} {bits : List Bool}
    {r t : Report w} (h : execute P f c m [] = some r) (ht : execute P g c m bits = some t) :
    bits = [] ∧ t = r := by
  have forced := execute_prefix_unique (suffix := bits) h ht
  exact ⟨forced.1,forced.2.symm⟩

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandGatherCall
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the two demand widths of a shrinking motif

Each visit copies a pair of words from two strided source arrays into adjacent
cells of the demand array. The cursor enumerates rows and columns in row-major
order. The visit reads both widths before writing the pair, so its memory
formula holds even when source and destination addresses coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandGather

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Parameter zero is the number of visited columns in a row. Parameters one
and two are the source row strides, three and four the source bases, and five
the output base. Registers five and six retain the two widths until the writes. -/
def ops : List (Op 7 6) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 1 1, .binary .mul 4 2 1, .publicWord 1 3,
   .binary .add 4 1 4, .binary .add 4 4 3, .read 5 4,
   .publicWord 1 2, .binary .mul 4 2 1, .publicWord 1 4,
   .binary .add 4 1 4, .binary .add 4 4 3, .read 6 4,
   .publicWord 1 5, .binary .add 1 1 0, .binary .add 1 1 0, .write 1 5,
   .constant 4 1, .binary .add 1 1 4, .write 1 6, .binary .add 0 0 4]

/-- The scheduled worker that copies a motif's two demand widths into adjacent words and
returns the next motif cursor. -/
def pass : Schedule.Pass := ⟨_, _, _, template ops 0⟩

end CompressorRecords.ShrinkDemandGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFlowRebase
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Calling a native flow with a register as its persistent argument

The enclosing call keeps its own persistent word. Each persistent-word load in
a component becomes a copy from a register outside its ordinary operand bank.
The component therefore observes one fixed input throughout loops and branches.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Rebased

open BurstRAM PrimedStackRAM PrimedInputRAM PrimedCounter

variable {w r k R K : ℕ}

/-- Relabel an instruction's operands, replacing a persistent-state load by a copy from the
designated argument register. -/
def opAt (reg : Fin r → Fin R) (pub : Fin k → Fin K) (arg : Fin R) : Op r k → Op R K
  | .stateWord dst => .copy (reg dst) arg
  | op => renameOp reg pub op

theorem effect (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (arg : Fin R) (op : Op r k)
    (data : Fin K → Word w) (state : Word w) (rs : Regs w R) (mem : Memory w) :
    ((opAt reg pub arg op).effect data state rs mem).map (fun (e,r',m') => (e,r' ∘ reg,m')) =
      op.effect (data ∘ pub) (rs arg) (rs ∘ reg) mem := by
  have upd (dst : Fin r) (v : Word w) :
      Function.update rs (reg dst) v ∘ reg = Function.update (rs ∘ reg) dst v := by
    funext j
    by_cases h : j = dst <;> simp [h,Function.comp_apply]
  cases op <;> simp [opAt,renameOp,Op.effect,upd,Function.comp_apply]

/-- Rebase a whole flow on an argument register while relabeling registers, public operands,
and branch conditions. -/
def code (reg : Fin r → Fin R) (pub : Fin k → Fin K) (arg : Fin R) : Flow r k → Flow R K
  | .line op => .line (opAt reg pub arg op)
  | .seq a b => .seq (code reg pub arg a) (code reg pub arg b)
  | .ifEq x y a b => .ifEq (reg x) (reg y) (code reg pub arg a) (code reg pub arg b)
  | .ifLt x y a b => .ifLt (reg x) (reg y) (code reg pub arg a) (code reg pub arg b)
  | .branch a b => .branch (code reg pub arg a) (code reg pub arg b)
  | .whileLt x y a => .whileLt (reg x) (reg y) (code reg pub arg a)

/-- One relocated opcode can only write an embedded register. -/
theorem line_outside (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (arg : Fin R) (op : Op r k)
    (data : Fin K → Word w) (state : Word w) (rs : Regs w R) (mem : Memory w)
    {e out m'} (he : (opAt reg pub arg op).effect data state rs mem = some (e,out,m'))
    (j : Fin R) (hj : j ∉ Set.range reg) : out j = rs j := by
  have hn (i : Fin r) : j ≠ reg i := fun hh => hj ⟨i, hh.symm⟩
  cases op <;> simp only [opAt, renameOp, Op.effect] at he
  all_goals first | split at he | skip
  all_goals first | contradiction | (cases Option.some.inj he; simp [Function.update_of_ne (hn _)])

/-- Lift a finite small-register computation to the enclosing register space.
All unrelated enclosing registers retain their prior values. -/
theorem liftExec (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (arg : Fin R) (outside : arg ∉ Set.range reg) (data : Fin K → Word w)
    {state argument : Word w} {a : Flow r k} {small m es out m'}
    (he : Flow.Exec (data ∘ pub) argument a small m es out m')
    (rs : Regs w R) (hr : rs ∘ reg = small) (harg : rs arg = argument) :
    ∃ rs', Flow.Exec data state (code reg pub arg a) rs m es rs' m' ∧
      rs' ∘ reg = out ∧ ∀ j, j ∉ Set.range reg → rs' j = rs j := by
  induction he generalizing rs with
  | @line op small m e small' m' h =>
    subst small
    have hx := (effect reg pub arg op data state rs m).trans (harg ▸ h)
    obtain ⟨⟨ev, rs', m''⟩, hh, heq⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨rfl, heq, rfl⟩ := Prod.mk.inj heq
    exact ⟨rs', .line hh, rfl, line_outside reg pub arg op data state rs m hh⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨mid, hm, he, ho⟩ := ih₁ rs hr harg
    obtain ⟨out, hrun, he', ho'⟩ := ih₂ mid he ((ho arg outside).trans harg)
    exact ⟨out, .seq hm hrun, he', fun j hj => (ho' j hj).trans (ho j hj)⟩
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr harg
    subst_vars
    first | exact ⟨out, .ifEqYes ht ho, rfl, hh⟩ | exact ⟨out, .ifEqNo ht ho, rfl, hh⟩
          | exact ⟨out, .ifLtYes ht ho, rfl, hh⟩ | exact ⟨out, .ifLtNo ht ho, rfl, hh⟩
  | branchYes _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr harg
    exact ⟨out, .branchYes ho, he, hh⟩
  | branchNo _ ih =>
    obtain ⟨out, ho, he, hh⟩ := ih rs hr harg
    exact ⟨out, .branchNo ho, he, hh⟩
  | whileDone ht =>
    subst_vars
    exact ⟨rs, .whileDone ht, rfl, fun _ _ => rfl⟩
  | whileStep ht _ _ ih₁ ih₂ =>
    obtain ⟨mid, hb, he, ho⟩ := ih₁ rs hr harg
    obtain ⟨out, hrun, he', ho'⟩ := ih₂ mid he ((ho arg outside).trans harg)
    rw [← hr] at ht
    exact ⟨out, .whileStep ht hb hrun, he', fun j hj => (ho' j hj).trans (ho j hj)⟩

/-- Conversely, every successful enclosing execution restricts to a genuine
execution of the original program. Both directions include the exact event log. -/
theorem restrictExec (reg : Fin r ↪ Fin R) (pub : Fin k → Fin K) (arg : Fin R) (outside : arg ∉ Set.range reg) (data : Fin K → Word w)
    {state : Word w} (a : Flow r k) {rs m es out m'}
    (he : Flow.Exec data state (code reg pub arg a) rs m es out m') :
    Flow.Exec (data ∘ pub) (rs arg) a (rs ∘ reg) m es (out ∘ reg) m' ∧
      ∀ j, j ∉ Set.range reg → out j = rs j := by
  generalize hcmd : code reg pub arg a = cmd at he
  induction he generalizing a with
  | @line op rs m e out m' h =>
    cases a <;> simp only [code, reduceCtorEq, Flow.line.injEq] at hcmd
    subst op
    constructor
    · apply Flow.Exec.line
      rw [← effect reg pub arg _ data state rs m, h]
      rfl
    · exact line_outside reg pub arg _ data state rs m h
  | seq _ _ ih₁ ih₂ =>
    cases a <;> simp only [code, reduceCtorEq, Flow.seq.injEq] at hcmd
    obtain ⟨ha, hb⟩ := hcmd
    obtain ⟨h₁, o₁⟩ := ih₁ _ ha
    obtain ⟨h₂, o₂⟩ := ih₂ _ hb
    rw [o₁ arg outside] at h₂
    exact ⟨.seq h₁ h₂, fun j hj => (o₂ j hj).trans (o₁ j hj)⟩
  | ifEqYes ht _ ih | ifEqNo ht _ ih | ifLtYes ht _ ih | ifLtNo ht _ ih =>
    cases a <;> simp only [code, reduceCtorEq, Flow.ifEq.injEq, Flow.ifLt.injEq] at hcmd
    obtain ⟨rfl, rfl, ha, hb⟩ := hcmd
    first
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.ifEqYes ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.ifEqNo ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.ifLtYes ht h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.ifLtNo ht h, ho⟩
  | branchYes _ ih | branchNo _ ih =>
    cases a <;> simp only [code, reduceCtorEq, Flow.branch.injEq] at hcmd
    obtain ⟨ha, hb⟩ := hcmd
    first
    | obtain ⟨h, ho⟩ := ih _ ha; exact ⟨.branchYes h, ho⟩
    | obtain ⟨h, ho⟩ := ih _ hb; exact ⟨.branchNo h, ho⟩
  | whileDone ht =>
    cases a <;> simp only [code, reduceCtorEq, Flow.whileLt.injEq] at hcmd
    obtain ⟨rfl, rfl, _⟩ := hcmd
    exact ⟨.whileDone ht, fun _ _ => rfl⟩
  | whileStep ht _ _ ih₁ ih₂ =>
    cases a <;> simp only [code, reduceCtorEq, Flow.whileLt.injEq] at hcmd
    obtain ⟨rfl, rfl, rfl⟩ := hcmd
    obtain ⟨h₁, o₁⟩ := ih₁ _ rfl
    obtain ⟨h₂, o₂⟩ := ih₂ (.whileLt _ _ _) rfl
    rw [o₁ arg outside] at h₂
    exact ⟨.whileStep ht h₁ h₂, fun j hj => (o₂ j hj).trans (o₁ j hj)⟩

end CompressorRecords.Rebased

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterCallPaths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading back a native call of the scheduled pair counter

The final tick compares the next cursor with the total count. Recovering
the structured execution before that tick yields both the consumed binary
tape and the post-call external memory used by the next scheduled item.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedCounter.Call

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PrimedInputRAM

variable {r k w : ℕ}

theorem line_memory (pub : Fin k → Word w) (state : Word w) (op : Op r k) (rs : Regs w r)
    (m : Memory w) {e rs' m'} (he : op.effect pub state rs m = some (e,rs',m')) :
    after m [e] = m' := by
  cases op <;> simp only [Op.effect] at he
  all_goals first | split at he | skip
  all_goals first | contradiction | (cases Option.some.inj he; rfl)

/-- Report replay has exactly the external-memory effect of the structured body. -/
theorem exec_memory {pub : Fin k → Word w} {state : Word w} {a : Flow r k} {rs m es rs' m'}
    (he : Flow.Exec pub state a rs m es rs' m') : after m es = m' := by
  induction he with
  | line h => exact line_memory _ _ _ _ _ h
  | seq _ _ h₁ h₂ =>
    rw [show ∀ a b : List (Event w), ∀ m, after m (a++b) = after (after m a) b by simp [after], h₁, h₂]
  | ifEqYes _ _ ih | ifEqNo _ _ ih | ifLtYes _ _ ih | ifLtNo _ _ ih | branchYes _ ih | branchNo _ ih =>
    exact ih
  | whileDone => rfl
  | whileStep _ _ _ h₁ h₂ =>
    simpa only [after, List.foldl_cons, update, List.foldl_append] using
      (congrArg (fun m => after m _ ) h₁).trans h₂

end PrimedCounter.Call

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native worker for a strided motif scan

One call starts at the current motif ordinal. Its address prelude_ multiplies
the ordinal by each of the two strides. The grid search, repetition routine
and payload writer have disjoint reset register banks. Between them two native
stores save the grid and repetition results in the row just computed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter
open scoped Fin.CommRing

variable {w n g r k : ℕ}

/-- Compute the demand and term addresses, output field addresses, and next motif ordinal from
the persistent cursor. -/
def prelude_ : Flow 7 4 :=
  .seq (.line (.stateWord 0)) <|
  .seq (.line (.publicWord 1 1)) <|
  .seq (.line (.binary .mul 1 0 1)) <|
  .seq (.line (.publicWord 6 0)) <|
  .seq (.line (.binary .add 1 1 6)) <|
  .seq (.line (.publicWord 2 3)) <|
  .seq (.line (.binary .mul 2 0 2)) <|
  .seq (.line (.publicWord 6 2)) <|
  .seq (.line (.binary .add 2 2 6)) <|
  .seq (.line (.constant 6 1)) <|
  .seq (.line (.binary .add 3 2 6)) <|
  .seq (.line (.binary .add 4 3 6)) (.line (.binary .add 5 0 6))

/-- Assemble the fixed stages and choose their private register locations. -/
def headerCode (n : ℕ) (grid : Flow 8 g) (reps : Flow 8 r) (k : ℕ) : Flow (Registers n) (Ports g r k) :=
  .seq (renameFlow (headReg n) addrPort prelude_) <|
  .seq (Rebased.code (gridReg n) gridPort (headReg n 1) grid) <|
  .seq (.line (.write (headReg n 2) (gridReg n 1))) <|
  .seq (Rebased.code (repReg n) repPort (headReg n 1) reps)
    (.line (.write (headReg n 3) (repReg n 2)))

/-- Combine the strided address prelude_, grid and repetition stores, and payload writer in one
worker. -/
def code (grid : Flow 8 g) (reps : Flow 8 r) (payload : Flow (6+n) k) : Flow (Registers n) (Ports g r k) :=
  .seq (headerCode n grid reps k) (Rebased.code (payloadReg n) payloadPort (headReg n 4) payload)

/-- Schedule the fused worker with the successor motif ordinal as its return word. -/
def pass (grid : Flow 8 g) (reps : Flow 8 r) (payload : Flow (6+n) k) : Schedule.Pass :=
  ⟨_,_,_,(code grid reps payload).template (some (headReg n 5))⟩

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveEvaluatorRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checking one tape cell of a live evaluator transition

Each scheduled cell call reads one old symbol and one proposed new symbol.
The head-relative window is shifted cyclically at its endpoints. At a clipped
endpoint, the overwritten old symbol must be blank and the newly exposed
cell is checked against that blank. Thus every input and every output cell
is examined, including when the radius is zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveEvaluatorRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM

variable {w k : ℕ}

/-- Loop-free fragments have a fixed maximum instruction count across
all branch choices, independent of word width and tape radius. -/
def loopFree {r k : ℕ} : Flow r k → Bool
  | .line _ => true
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .branch a b => loopFree a && loopFree b
  | .whileLt .. => false

theorem length_le_of_loopFree {r k : ℕ} {a : Flow r k} {pub : Fin k → Word w} {st : Word w}
    {rs m es out mem} (run : Flow.Exec pub st a rs m es out mem) (h : loopFree a = true) :
    es.length ≤ a.length := by
  induction run with
  | line => exact le_rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [loopFree, Bool.and_eq_true] at h
    simpa only [List.length_append, Flow.length] using Nat.add_le_add (ih₁ h.1) (ih₂ h.2)
  | ifEqYes _ _ ih | ifLtYes _ _ ih | branchYes _ ih =>
    simp only [loopFree, Bool.and_eq_true] at h
    have hl := ih h.1
    simp only [List.length_cons, Flow.length]; omega
  | ifEqNo _ _ ih | ifLtNo _ _ ih | branchNo _ ih =>
    simp only [loopFree, Bool.and_eq_true] at h
    have hl := ih h.2
    simp only [List.length_cons, Flow.length]; omega
  | whileDone | whileStep => contradiction

end LiveEvaluatorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMNodeRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of the complete preorder-node table

The evaluator below reads the same finite word encodings as the linked loops
and retains the unused choice suffix for the surrounding program. A missing
choice or failed guard aborts the native execution at every sufficient fuel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedCounter

variable {r k p w : ℕ}

/-- Result of a successful RAM segment, including its event trace, final registers and memory,
and the choice bits available to the continuation. -/
structure Output (w r : ℕ) where
  /-- RAM events in execution order, including ticks, choices, and memory probes. -/
  events : List (Event w)
  /-- Register contents passed to the next segment. -/
  regs : Regs w r
  /-- External memory after the segment has executed its writes. -/
  mem : Memory w
  /-- Suffix of the choice stream left for the next segment. -/
  bits : List Bool

/-- Partial execution of a RAM segment from public words, a state word, registers, memory, and
a choice stream. Success returns the trace and the state needed by the continuation. -/
abbrev Kernel (w r k : ℕ) :=
  (Fin k → Word w) → Word w → Regs w r → Memory w → List Bool → Option (Output w r)

/-- Consume one word’s worth of choice bits, record the guessing loop’s trace, and update its
three registers. A short stream causes rejection. -/
def guessKernel (reg : Fin 3 ↪ Fin r) : Kernel w r k := fun _ _ rs mem bits =>
  (takeWord w bits).map fun (v, tail) =>
    ⟨GuessWord.trace v, GuessWord.resultRegs reg rs v, mem, tail⟩

def extend (es : List (Event w)) (rep : Report w) : Report w := ⟨es ++ rep.events, rep.result⟩

/-- Bounded refinement for every containing table and every continuation. -/
structure Refines (a : Flow r k) (budget : ℕ) (f : Kernel w r k) : Prop where
  bounded {pub st rs mem bits out} (h : f pub st rs mem bits = some out) : out.events.length ≤ budget
  execute {p : ℕ} {M : Machine w p r k} {label : a.Label → Fin p} {stop bad : Fin p}
      (hl : Flow.Linked M a label stop bad) (hb : M.code bad = .reject)
      (st : Word w) (rs : Regs w r) (priv : Word w → Word w) (m : Memory w)
      (bs : List Bool) (fuel : ℕ) (hf : budget ≤ fuel) :
      BurstRAM.execute M.program fuel ⟨label a.entry,st,rs,priv⟩ m bs =
        (f M.publicData st rs m bs).bind fun o =>
          (BurstRAM.execute M.program (fuel-o.events.length) ⟨stop,st,o.regs,priv⟩ o.mem o.bits).map
            (extend o.events)

theorem takeWord_short {bits : List Bool} (hn : takeWord w bits = none) : bits.length < w := by
  by_contra! hlen
  obtain ⟨v,hv⟩ := GuessWord.exists_wordBits (w := w) (bits.take w) (by simp [hlen])
  have h := (takeWord_eq_some_iff (w := w) bits v (bits.drop w)).mpr (by rw [hv, List.take_append_drop])
  rw [hn] at h
  contradiction

theorem guess_refine (reg : Fin 3 ↪ Fin r) :
    Refines (GuessWord.flow (k := k) reg) (4*w+4) (guessKernel (w := w) reg) := by
  constructor
  · intro pub st rs mem bits o h
    obtain ⟨⟨v,t⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (show (GuessWord.trace v).length = 4*w+4 by simp [GuessWord.trace]).le
  · intro p M label stop bad hl _ st rs priv m bs fuel hf
    cases h : takeWord w bs with
    | none =>
      simp only [guessKernel, h, Option.map_none, Option.bind_none]
      exact GuessWord.native_short (GuessWord.contains_flow hl) _ rfl bs (takeWord_short h) fuel m
    | some t =>
      obtain ⟨v,tail⟩ := t
      have hbits := (takeWord_eq_some_iff ..).mp h
      have hp := GuessWord.flow_native_exact hl (⟨label _,st,rs,priv⟩ : Config w p r) rfl v
      have he := hp.execute (fuel-(4*w+4)) m tail
      have hlen : (GuessWord.trace v).length = 4*w+4 := by simp [GuessWord.trace]
      have hchoice : choiceBits (GuessWord.trace v) = wordBits v := by simp [GuessWord.trace, choiceBits]
      rw [hlen, Nat.sub_add_cancel hf, hchoice, ← hbits] at he
      simp only [guessKernel, h, Option.map_some, Option.bind_some, hlen]
      exact he

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterKernelExact
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Observing a bounded kernel through its compiled flow

The standalone accept continuation observes the event log and exact use of the choice tape.
Returning a designated register observes its final value. External memory is recovered by
replaying the same log, provided the kernel records its writes faithfully.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedCounter

variable {w r k budget : ℕ} {a : Flow r k} {f : Kernel w r k}
  {pub : Fin k → Word w} {st : Word w} {rs : Regs w r} {m : Memory w}

/-- A kernel records the actual external-memory effect of each successful run. -/
def Replays (f : Kernel w r k) : Prop :=
  ∀ {pub st rs m bits o}, f pub st rs m bits = some o → after m o.events = o.mem

theorem exit_run (result : Option (Fin r)) (pub : Fin k → Word w) (st : Word w)
    (rs : Regs w r) (m : Memory w) (bits : List Bool) (fuel : ℕ) :
    execute ((a.template result).instantiate w pub).program (fuel+1)
        ⟨a.exitPC,st,rs,fun _ => 0⟩ m bits =
      if bits = [] then some ⟨[], result.map rs⟩ else none := by
  cases result <;> cases bits <;>
    simp [execute, Machine.program, Template.instantiate, Flow.template_exit, Instr.resize, Instr.run]

theorem Refines.return_run (h : Refines a budget f) (result : Option (Fin r))
    (pub : Fin k → Word w) (st : Word w) (rs : Regs w r) (m : Memory w)
    (bits : List Bool) (fuel : ℕ) (hf : budget < fuel) :
    BurstRAM.execute ((a.template result).instantiate w pub).program fuel ⟨a.pc a.entry,st,rs,fun _ => 0⟩ m bits =
      (f pub st rs m bits).bind fun o =>
        if o.bits = [] then some ⟨o.events, result.map o.regs⟩ else none := by
  let M := (a.template result).instantiate w pub
  have hb : M.code a.rejectPC = .reject := by
    simp [M, Template.instantiate, Flow.template_reject, Instr.resize]
  have hr := h.execute (Flow.template_linked a result pub) hb st rs (fun _ => 0) m bits fuel hf.le
  rw [hr]
  change (f pub st rs m bits).bind _ = _
  cases hs : f pub st rs m bits with
  | none => rfl
  | some o =>
    have hn := h.bounded hs
    obtain ⟨n, hn⟩ : ∃ n, fuel - o.events.length = n + 1 := ⟨fuel-o.events.length-1, by omega⟩
    simp only [Option.bind_some, hn, exit_run]
    split <;> simp_all
    change (⟨o.events ++ [], _⟩ : Report w) = _
    simp

/-- On a finite derivation's exact tape, a bounded refining kernel succeeds and returns
the same events, registers and external memory. -/
theorem Refines.kernel_of_exec (h : Refines a budget f) (replay : Replays f)
    {es : List (Event w)} {rs' : Regs w r} {m' : Memory w} (he : Flow.Exec pub st a rs m es rs' m') :
    f pub st rs m (choiceBits es) = some ⟨es, rs', m', []⟩ := by
  let fuel := budget + es.length + 1
  have run (result : Option (Fin r)) :
      ((f pub st rs m (choiceBits es)).bind fun o =>
        if o.bits = [] then some (⟨o.events, result.map o.regs⟩ : Report w) else none) =
        some ⟨es,result.map rs'⟩ := by
    rw [← h.return_run result pub st rs m _ fuel (by dsimp [fuel]; omega)]
    exact (Flow.template_execute_iff a result pub st (fun _ => 0) rs m fuel _ _).mpr
      ⟨rs', m', he, rfl, by dsimp [fuel]; omega, rfl⟩
  have h₀ := run none
  cases hx : f pub st rs m (choiceBits es) with
  | none => simp [hx] at h₀
  | some x =>
    have hb : x.bits = [] := by
      by_contra hn
      simp [hx, hn] at h₀
    have hes : x.events = es := by simpa [hx, hb] using h₀
    have hrs : x.regs = rs' := by
      funext i
      have hi := run (some i)
      simpa [hx, hb, hes] using hi
    have hm : x.mem = m' := (replay hx).symm.trans (hes ▸ Call.exec_memory he)
    cases x
    congr

/-- Exact-use characterization, including rejected tapes. -/
theorem Refines.kernel_iff_exec (h : Refines a budget f) (replay : Replays f)
    (bits : List Bool) (es : List (Event w)) (rs' : Regs w r) (m' : Memory w) :
    f pub st rs m bits = some ⟨es, rs', m', []⟩ ↔
      Flow.Exec pub st a rs m es rs' m' ∧ bits = choiceBits es := by
  constructor
  · intro hx
    have hr := h.return_run none pub st rs m bits (budget+1) (by omega)
    simp only [hx, Option.bind_some, ite_true, if_true, Option.map_none] at hr
    obtain ⟨r₁, m₁, he, _, _, hbits⟩ :=
      (Flow.template_execute_iff a none pub st (fun _ => 0) rs m (budget+1) bits _).mp hr
    change choiceBits es = bits at hbits
    have hs := h.kernel_of_exec replay he
    change f pub st rs m (choiceBits es) = some _ at hs
    rw [hbits, hx] at hs
    cases Option.some.inj hs
    exact ⟨he, hbits.symm⟩
  · rintro ⟨he,rfl⟩
    exact h.kernel_of_exec replay he

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choice suffixes and structured executions of the preorder counter

The kernel for a node consumes a canonical word for a leaf and three words for
a binary node. Its remaining choice suffix can be passed to any further block.
These equivalences describe every successful derivation and every rejecting tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM PrimedInputRAM PrimedCounter

variable {w r k : ℕ}

/-- The kernel realizes exactly the finite executions whose choice prefix is available. -/
def KernelExec (a : Flow r k) (f : Kernel w r k) : Prop :=
  ∀ {pub st rs m bits o}, f pub st rs m bits = some o ↔
    Flow.Exec pub st a rs m o.events o.regs o.mem ∧ bits = choiceBits o.events ++ o.bits

theorem guess_events_memory (bs : List Bool) (m : Memory w) :
    after m (GuessWord.events bs) = m := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem guess_replays (reg : Fin 3 ↪ Fin r) : Replays (guessKernel (w := w) (k := k) reg) := by
  intro pub st rs m bits o h
  obtain ⟨⟨v,t⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact guess_events_memory (wordBits v) m

theorem guess_kernel_exec (reg : Fin 3 ↪ Fin r) :
    KernelExec (GuessWord.flow (k := k) reg) (guessKernel (w := w) reg) := by
  intro pub st rs m bits o
  have h := guess_refine (w := w) (k := k) reg
  have replay : Replays (guessKernel (w := w) (k := k) reg) := guess_replays reg
  constructor
  · intro hx
    obtain ⟨⟨v,t⟩, hv, rfl⟩ := Option.map_eq_some_iff.mp hx
    have ht : takeWord w (wordBits v) = some (v,[]) := (takeWord_eq_some_iff ..).mpr (by simp)
    have ho : guessKernel reg pub st rs m (wordBits v) =
        some ⟨GuessWord.trace v, GuessWord.resultRegs reg rs v, m, []⟩ := by simp [guessKernel, ht]
    exact ⟨((h.kernel_iff_exec replay ..).mp ho).1,
      by simpa [GuessWord.trace, choiceBits] using (takeWord_eq_some_iff ..).mp hv⟩
  · rintro ⟨he,rfl⟩
    have hx := h.kernel_of_exec replay he
    obtain ⟨⟨v,t⟩, hv, hout⟩ := Option.map_eq_some_iff.mp hx
    cases o with
    | mk es rs' m' tail =>
      simp only [Output.mk.injEq] at hout
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hout
      have ht : takeWord w (choiceBits (GuessWord.trace v) ++ tail) = some (v,tail) :=
        (takeWord_eq_some_iff ..).mpr (by simp [GuessWord.trace, choiceBits])
      simp [guessKernel, ht]

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerFuel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Execution time of the stored motif choice

A successful stored payload call fits the published fuel bound from any register
file, memory and public input. The word reader runs its loop once per bit.
The remaining instructions are straight-line code apart from the dispatch on
zero repetitions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PayloadWrite

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM
open MotifChoiceRAM LiveEvaluatorRAM

variable {n w : ℕ}

theorem guess_exec_length {r k : ℕ} (reg : Fin 3 ↪ Fin r)
    {pub : Fin k → Word w} {st rs m es out mem}
    (h : Flow.Exec pub st (PrimedCounter.GuessWord.flow reg) rs m es out mem) :
    es.length ≤ 4*w+4 := by
  let o : Output w r := ⟨es, out, mem, []⟩
  have hg := (guess_kernel_exec (w := w) (k := k) reg (bits := choiceBits es) (o := o)).mpr
    ⟨h, (List.append_nil _).symm⟩
  exact (guess_refine reg).bounded hg

theorem coordinate_exec_length (i : Fin n) {pub : Fin n → Word w} {st rs m es out mem}
    (h : Flow.Exec pub st (coordinate i) rs m es out mem) : es.length ≤ 4*w+10 := by
  cases h with
  | seq guess compute =>
    have hg := guess_exec_length _ guess
    have hc := length_le_of_loopFree compute rfl
    change _ ≤ 6 at hc
    rw [List.length_append]
    omega

theorem scan_exec_length (is : List (Fin n)) {pub : Fin n → Word w} {st rs m es out mem}
    (h : Flow.Exec pub st (scan is) rs m es out mem) : es.length ≤ is.length*(4*w+10)+1 := by
  induction is generalizing rs m es with
  | nil =>
    change Flow.Exec _ _ (.line _) _ _ _ _ _ at h
    cases h
    simp
  | cons i is ih =>
    cases h with
    | seq coord rest =>
      have hc := coordinate_exec_length i coord
      have hr := ih rest
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      omega

theorem prepareBounds_loopFree (d factor denominator : ℕ) :
    loopFree (prepareBounds d factor denominator) = true := by
  have digits {r k : ℕ} (dst src : Fin r) (bs : List Bool) :
      loopFree (scaleDigits (k := k) dst src bs) = true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [scaleDigits, loopFree, ih]
  simp [prepareBounds, scaleFixed, loopFree, digits]

theorem unitSlots_loopFree {n : ℕ} (is : List (Fin n)) :
    loopFree (unitSlots is) = true := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [unitSlots, loopFree, ih]

theorem unitSlots_length {n : ℕ} (is : List (Fin n)) :
    (unitSlots is).length = is.length + 1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [unitSlots, Flow.length, ih]; omega

theorem writePayload_loopFree (n : ℕ) : loopFree (writePayload n) = true := by
  have slots (is : List (Fin n)) : loopFree (writeSlots is) = true := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [writeSlots, loopFree, ih]
  simp [writePayload, loopFree, slots]

theorem writePayload_length (n : ℕ) : (writePayload n).length = 2*n+3 := by
  have slots (is : List (Fin n)) : (writeSlots is).length = 2*is.length+1 := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [writeSlots, Flow.length, ih]; omega
  simp [writePayload, Flow.length, slots]; omega

theorem choosePayload_exec_length {pub : Fin n → Word w} {st rs m es out mem}
    (h : Flow.Exec pub st (choosePayload n) rs m es out mem) : es.length ≤ n*(4*w+10)+2 := by
  cases h with
  | ifEqYes _ unit =>
    have hu := length_le_of_loopFree unit (unitSlots_loopFree _)
    rw [unitSlots_length, List.length_finRange] at hu
    have hn := Nat.le_mul_of_pos_right n (show 0 < 4*w+10 by omega)
    rw [List.length_cons]
    omega
  | ifEqNo _ scan =>
    have hs := scan_exec_length _ scan
    rw [List.length_finRange] at hs
    rw [List.length_cons]
    omega

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}

/-- Every finite execution of the stored choice fits the standalone call's fuel,
including the fuel unit needed at its accept continuation. -/
theorem storedCall_exec_length_lt (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
    {pub : Fin n → BurstRAM.Word w} {base rs m es out mem}
    (run : Flow.Exec pub base (storedCall n (B.scale*B.radius.num.natAbs) (MotifAdmission.denominator q))
      rs m es out mem) : es.length < storedFuel B n w := by
  cases run with
  | seq setup store =>
    cases setup with
    | seq load prep =>
      cases store with
      | seq choose write =>
        have hl := length_le_of_loopFree load rfl
        change _ ≤ 4 at hl
        have hp := length_le_of_loopFree prep (prepareBounds_loopFree ..)
        have hc := choosePayload_exec_length choose
        have hw := length_le_of_loopFree write (writePayload_loopFree _)
        rw [writePayload_length] at hw
        simp only [List.length_append]
        change _ < (4+(prepareBounds n (B.scale*B.radius.num.natAbs) (MotifAdmission.denominator q)).length) +
          (n*(4*w+10)+3+(2*n+3))
        omega

end CompressorRecords.PayloadWrite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native execution of a complete term-descriptor visit

The strided worker uses one fixed pass table for all motif ordinals.
Its only nondeterministic instructions read the selected outer vector.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM BurstRAM.PrivateRAM PrimedInputRAM PrimedStackRAM PrimedCounter
open MotifGrid MotifBlocks MotifConversion MotifSelector
open scoped Fin.CommRing

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n w : ℕ}

noncomputable abbrev gridCode (order : Fin d ≃ D) := DemandGridRAM.code order (DemandGridRAM.fixedRows B)

abbrev payloadCode (n : ℕ) :=
  PayloadWrite.storedCall n (B.scale*B.radius.num.natAbs) (MotifAdmission.denominator q)

/-- The same finite instruction table handles every row at every machine width. -/
noncomputable def motifPass (order : Fin d ≃ D) (n : ℕ) : Schedule.Pass :=
  pass (gridCode B order) (DemandPreparation.repetitionCall d) (payloadCode B n)

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed planner operands for the motif worker

The four physical address formulas are supplied by the level planner. Every
remaining operand is the reduction of a fixed natural coefficient. The word
reader determines the width by doubling a one-bit mask until it vanishes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PhaseRecipe MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n t w : ℕ}

/-- Planner formulas in exactly the worker's public-operand order. -/
noncomputable def motifExprs (order : Fin d ≃ D) (supply : Fin n ≃ S) (head : Fin 4 → Expr) :
    Fin (motifPass B order n).params → Expr :=
  Fin.append head <| Fin.append
    (Fin.append (demandLiterals order p 1) (gridLiterals order p (DemandGridRAM.fixedRows B))) <|
    Fin.append (demandLiterals order p B.scale)
      (fun i => .lit (MotifAdmission.weight q (supply i) * B.radius.den^2))

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for the shrinking motif gather and selection

Both phases visit one row per CD occurrence. The packed AB width and offset
rectangles precede the dense pair array, followed by the selected term rows.
The sorted CD widths occupy the second half of the sorted-width rectangle.
The planner obtains its shape scalars and allocation heads from level expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermRecipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression Compression.PackingData MotifConversion MotifGrid MotifBlocks
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.Compression.PackingData (pieces_arithmetic)

variable (a stride : ℕ) (I : Inputs)

/-- The runtime bundle count obtained from base vertices, tags, residual lanes and input
degree. -/
def bundles := (I.vertices.mul ((Expr.lit (2^(Shrink.J a))).mul I.residualLanes)).mul I.degree
/-- Total number of dense term visits, one for every bundle and motif rank. -/
def count := (bundles a I).mul (.lit (ranks a))
/-- The head of the sorted CD widths, following the entire thick-width rectangle. -/
def cdStart := I.sortedWidth.add ((bundles a I).mul I.sortedStride)
/-- Head of the dense two-word AB/CD demand pairs, following the AB width and offset
rectangles. -/
def dense := I.abStart.add ((Expr.lit 2).mul (count a I))
/-- Head of the selected term records, immediately after all dense demand pairs. -/
def term := (dense a I).add ((Expr.lit 2).mul (count a I))

/-- The rank counts, sorted stride and AB, CD and dense output heads used by the paired demand
gather. -/
def gatherOperands : Fin 6 → Expr :=
  ![.lit (ranks a),.lit (ranks a),I.sortedStride,I.abStart,cdStart a I,dense a I]

/-- The selector's dense demand base and stride of two, followed by the selected term base and
record stride. -/
def termHeads : Fin 4 → Expr := ![dense a I,.lit 2,term a I,.lit stride]

end CompressorRecords.ShrinkTermRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

/-- Per-bucket capacity used throughout the shrinking rank and width rectangles at this degree
exponent. -/
abbrev cap := ShrinkRankSpace.cap a

/-- Compute the number of directed bundles from the base vertices, tag count, residual lanes
and input degree. -/
def bundles := ((LevelFields.vertices step).mul ((Expr.lit (2^(Shrink.J a))).mul
  (LevelFields.residualLanes step))).mul (LevelFields.degree step)

/-- Address where preliminary placement begins, immediately after the greedy allocation. -/
def preliminary := GreedyLevelPlan.greedyStop step a origin
/-- Base address of one of the four preliminary placement columns, each reserving one word per
old site. -/
def placementColumn (j : Fin 4) := (preliminary step a origin).add
  ((Expr.lit j.val).mul (LevelFields.sites step))
/-- Start of the old-port owner column following the four preliminary site columns. -/
def owner := (preliminary step a origin).add ((Expr.lit 4).mul (LevelFields.sites step))
/-- Start of the classifier-key column following the owner word for every old port. -/
def key := (owner step a origin).add (LevelFields.slots step)
/-- First address of the per-bucket counts, following the old-port owner and key columns. -/
def counts := (owner step a origin).add ((Expr.lit 2).mul (LevelFields.slots step))
/-- Number of rank buckets, with one thick and one motif bucket for every directed bundle. -/
def bucketCount := (Expr.lit 2).mul (bundles step a)
/-- First address of the rectangle holding the appended old-port identifiers for the rank
buckets. -/
def ids := (counts step a origin).add (bucketCount step a)
/-- Total words in a rank rectangle, multiplying the number of thick and motif buckets by their
common capacity. -/
def rectangle := (bucketCount step a).mul (.lit (cap a))
/-- Start of the gathered-key rectangle, reused for absolute identifiers once the ranks have
been computed. -/
def gathered := (ids step a origin).add (rectangle step a)
/-- Start of the per-old-port rank column immediately following the gathered-key rectangle. -/
def ranks := (gathered step a origin).add (rectangle step a)
/-- First address of the sorted thick and motif width rectangles, after the rank column. -/
def sorted := (ranks step a origin).add (LevelFields.slots step)
/-- Words in one bundle-by-rank rectangle, for either the thick or the motif entries. -/
def blockSize := (bundles step a).mul (.lit (cap a))
/-- The expression for the CD absolute-ID rectangle head, one bundle-by-rank rectangle past the
gathered-key base. -/
def absoluteCD := (gathered step a origin).add (blockSize step a)
/-- First address of the thick and motif prefix-offset rectangles, following both sorted-width
rectangles. -/
def prefixStart := (sorted step a origin).add ((Expr.lit 2).mul (blockSize step a))
/-- First address of the per-bundle totals for the thick and motif prefix scans. -/
def totalStart := (prefixStart step a origin).add ((Expr.lit 2).mul (blockSize step a))
/-- First address of the AB piece-width rectangle, following the per-bucket totals. -/
def abStart := (totalStart step a origin).add (bucketCount step a)

/-- Collect the level dimensions, sorted widths, capacity and AB piece head needed by the
shrinking demand and term recipes. -/
def termInputs : ShrinkTermRecipe.Inputs :=
  ⟨LevelFields.vertices step,LevelFields.degree step,LevelFields.lanes step,LevelFields.residualLanes step,
    sorted step a origin,.lit (cap a),abStart step a origin⟩

variable (shape : DescriptorSpace.Shape)

/-- The original greedy labels, full base displacements and a fresh four-column
output. Only the preliminary use fixes the layout operand to zero. -/
def placementParams (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Fin 14 → Expr :=
  Fin.append (![LevelFields.residualLanes step,.lit (2^(Shrink.J a)),LevelFields.degree step,
    .lit (2^(Shrink.colors a)),.lit (Shrink.colors a - 1),.lit 0,
    origin,GreedyLevelPlan.offsetBase step a origin,LevelFields.incidence shape step 0,
    LevelFields.incidence shape step 2] : Fin 10 → Expr) (placementColumn step a origin)

/-- The classifier's eleven public operands, including level dimensions, old incidence,
preliminary placement columns and the owner and key destinations. -/
def classifyParams (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Fin 11 → Expr :=
  ![LevelFields.degree step,LevelFields.residualLanes step,.lit (2^(Shrink.J a)),.lit (2^(Shrink.colors a)),
    bundles step a,LevelFields.incidence shape step 3,placementColumn step a origin 1,placementColumn step a origin 0,
    placementColumn step a origin 2,owner step a origin,key step a origin]

/-- Public operands for appending the old slots to their owner buckets, including counts,
capacity and the ID rectangle. -/
def collectParams : Fin 6 → Expr :=
  ![LevelFields.slots step,owner step a origin,bucketCount step a,counts step a origin,.lit (cap a),ids step a origin]

/-- Public operands for gathering the classified keys by bundle and rank, including the
thick-entry count and both rectangle heads. -/
def gatherParams : Fin 7 → Expr :=
  ![.lit (thickCount a + cap a),.lit (thickCount a),bundles step a,.lit (cap a),
    ids step a origin,key step a origin,gathered step a origin]

/-- Public operands for finding each old port's rank from its owner, key, bucket count and the
gathered-key rectangle. -/
def rankParams : Fin 6 → Expr :=
  ![owner step a origin,key step a origin,gathered step a origin,.lit (cap a),counts step a origin,ranks step a origin]

/-- Public operands for scattering old incidence widths into the sorted rectangle at each
port's owner and rank. -/
def widthParams (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : Fin 5 → Expr :=
  ![owner step a origin,ranks step a origin,LevelFields.incidence shape step 5,.lit (cap a),sorted step a origin]

/-- Public operands for replacing gathered keys by absolute identifiers, using owner, rank,
key, degree and residual-lane data. -/
def absoluteParams : Fin 7 → Expr :=
  ![owner step a origin,ranks step a origin,key step a origin,.lit (cap a),gathered step a origin,
    LevelFields.degree step,LevelFields.residualLanes step]

/-- Select the width, start-offset and total columns for either the thick or the motif prefix
scan, together with its field count and row stride. -/
def prefixParams (motif : Bool) : Fin 5 → Expr :=
  let widths := sorted step a origin
  let starts := prefixStart step a origin
  let totals := totalStart step a origin
  let advance (x : Expr) := if motif then x.add (blockSize step a) else x
  ![.lit (if motif then cap a else thickCount a),.lit (cap a),advance widths,advance starts,
    if motif then totals.add (bundles step a) else totals]

/-- The AB piece worker's capacity, row stride, input total column and output heads for piece
widths and starts. -/
def abParams : Fin 5 → Expr :=
  ![.lit (cap a),.lit (cap a),totalStart step a origin,abStart step a origin,(abStart step a origin).add (blockSize step a)]

/-- Eleven chronological scans, each with its exact fixed instruction table,
return register, cursor bound and operand arity. -/
def visits (shape : DescriptorSpace.Shape) (step a : ℕ) (origin : Expr) : List Visit :=
  let fromZero {r k : ℕ} (code : List (PrimedStackRAM.Op r k)) (out : Fin r) (stop : Expr) (p : Fin k → Expr) :=
    ops code out (.lit 0) stop p
  let A := LevelFields.slots step
  [fromZero ShrinkRAM.visit 0 (LevelFields.sites step) (placementParams shape step a origin),
   fromZero SliceRAM.clearOps 0 (bucketCount step a) (fun _ ↦ counts step a origin),
   fromZero BundleRAM.visit 0 A (classifyParams shape step a origin),
   fromZero collectPreimage 3 A (collectParams step a origin),
   fromZero BundleGather.Fixed.visit 0 A (gatherParams step a origin),
   fromZero (PortRankRAM.visit (cap a)) 0 A (rankParams step a origin),
   fromZero BundleWidthScatter.visit 0 A (widthParams shape step a origin),
   fromZero BundlePrefixRAM.visit 0 ((bundles step a).mul (.lit (thickCount a))) (prefixParams step a origin false),
   fromZero BundlePrefixRAM.visit 0 (blockSize step a) (prefixParams step a origin true),
   fromZero ABWidths.visit 0 (blockSize step a) (abParams step a origin),
   fromZero MotifAbsolute.visit 0 A (absoluteParams step a origin)]

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsDemandRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing the selected roles of each old shrinking arc

The scan cursor uses the old physical outgoing-port order. The output record address
uses the old arc's absolute ID in the surviving-slot directory, which moves the tag
and port ahead of the mask and keeps the residual lane least significant. Read both
thickness bits, follow the thin C endpoint for A and B, and read the opposite
endpoint's chosen owner for D. All arcs have a CD indicator, including thick–thick
arcs that occupy unused addresses of the genuine slot range.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod select)
open scoped Fin.CommRing

variable {w : ℕ}

/-- Degree, residual/tag/mask radices, an unused offset, the actual outgoing,
thickness, owner, assigned and target columns, and the absolute arc-record base. -/
def visit : Ops :=
  [.stateWord 0,.publicWord 1 0,.publicWord 2 1,.publicWord 3 2,.publicWord 4 3,
    .constant 23 1,.binary .div 5 0 1,.binary .mod 6 0 1,
    .publicWord 13 5,.binary .add 13 13 0,.read 7 13,.binary .div 7 7 1,
    .publicWord 13 6,.binary .add 14 13 5,.read 8 14,.binary .add 14 13 7,.read 9 14,
    .binary .sub 10 7 5,.binary .mul 10 8 10,.binary .add 11 5 10,.binary .sub 12 7 10,
    .publicWord 13 8,.binary .add 13 13 11,.read 15 13,.binary .div 15 15 1,
    .publicWord 13 9,.binary .add 13 13 11,.read 16 13,
    .publicWord 13 7,.binary .add 13 13 12,.read 17 13,
    .binary .mul 18 8 9,.binary .sub 18 23 18,
    .binary .mod 19 5 2,.binary .div 5 5 2,.binary .mod 20 5 3,.binary .div 5 5 3,
    .binary .mod 21 5 1,.binary .div 5 5 1,.binary .mod 22 5 4,.binary .div 5 5 4,
    .binary .mul 5 5 3,.binary .add 5 5 20,.binary .mul 5 5 1,.binary .add 5 5 6,
    .binary .mul 5 5 4,.binary .add 5 5 22,.binary .mul 5 5 1,.binary .add 5 5 21,
    .binary .mul 5 5 2,.binary .add 5 5 19,.constant 22 2,.binary .add 22 22 22,.binary .mul 5 22 5,
    .publicWord 13 10,.binary .add 13 13 5,.write 13 15,
    .binary .add 13 13 23,.write 13 16,.binary .add 13 13 23,.write 13 17,
    .binary .add 13 13 23,.write 13 18,.binary .add 0 0 23]

end CompressorRecords.DemandRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two layout counters on the stored motif terms

The dense term row has its repetition count at offset one and its vector of payload
coordinates starting at offset two. One pass visits all motif rows for a fixed role
and layout. Its native worker computes the supply width, including the selector bits.
Eight such passes are preceded by a two-cell clear and followed by one comparison
that writes the common layout into its level's cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermScores

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Four probes: read the repetition count and payload, then read and write the counter. -/
def worker : List (Op 5 7) :=
  [.stateWord 0, .publicWord 1 1, .binary .mul 1 0 1, .publicWord 2 0, .binary .add 1 2 1,
    .constant 2 1, .binary .add 3 1 2, .read 3 3, .publicWord 4 3, .binary .mul 3 3 4,
    .constant 4 2, .binary .add 1 1 4, .publicWord 4 4, .binary .add 1 1 4, .read 4 1,
    .binary .add 3 4 3, .binary .mul 3 3 3, .publicWord 4 6, .binary .mul 3 4 3,
    .publicWord 1 2, .publicWord 4 5, .binary .add 1 1 4, .read 4 1, .binary .add 4 4 3,
    .write 1 4, .binary .add 0 0 2]

/-- A fixed call clears both scores, even when reusing a scratch area. -/
def clearCode : List (Op 3 1) :=
  [.publicWord 0 0, .constant 1 0, .write 0 1, .constant 2 1,
   .binary .add 0 0 2, .write 0 1]

/-- The comparison reads both accumulators and writes the chosen bit directly to the
designated level cell. The strict branch returns one. -/
def compareTemplate : Template 11 5 2 where
  literalWidth := 1
  entry := 0
  code pc := match pc.val with
    | 0 => .publicWord 0 0 1
    | 1 => .readExternal 1 0 2
    | 2 => .constant 2 1 3
    | 3 => .binary .add 0 0 2 4
    | 4 => .readExternal 3 0 5
    | 5 => .jumpLt 3 1 6 7
    | 6 => .constant 4 1 8
    | 7 => .constant 4 0 8
    | 8 => .publicWord 0 1 9
    | 9 => .writeExternal 0 4 10
    | _ => .returnState 4

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native term rows for the selected shrinking and refresh levels

Both kinds of level run a fixed demand/supply grid. The finite row family
below uses the original pass's choice at the actual motif or port block.
Consequently a successful scan writes the demand grid point, repetition
count and supply coordinates for that same branch. Its charged probes
depend on the number of motifs and fixed grid, while the local arithmetic
also depends on the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

open scoped Classical

namespace CompressorRecords.SelectedTerms

open Compression PairSimulation.LocalHistory MotifGrid MotifBlocks MotifSelector MotifConversion BurstRAM

/-- A single fixed grid, with the physical order of its demand and supply columns. -/
structure Grid (k : Type*) [_root_.Field k] where
  /-- Vertex set shared by the demand and supply graphs of this motif. -/
  J : Type
  /-- Index set for the motif's demand edges. -/
  D : Type
  /-- Index set for the motif's supply edges. -/
  E : Type
  [jFinite : Fintype J]
  [dFinite : Fintype D]
  [eFinite : Fintype E]
  /-- Source vertex of each demand edge. -/
  src : D → J
  /-- Target vertex of each demand edge. -/
  dst : D → J
  /-- Supply graph on the motif vertices with edges indexed by `E`. -/
  graph : Supply J E
  /-- Positive rational weight used to measure the demand on each demand edge. -/
  p : D → ℚ
  /-- Positive rational weight used to measure the payload on each supply edge. -/
  q : E → ℚ
  /-- Demand-to-supply energy comparison constant used to construct the strict grid. -/
  comparison : ℝ
  /-- Coefficient of the squared demand norm in the padded supply-energy bound. -/
  relaxed : ℝ
  /-- Fixed motif identities and width bounds for these edges, weights, and comparison
  constants. -/
  block : FixedBlock k src dst graph (realWidths p) (realWidths q) comparison relaxed
  pPos : ∀ i, 0 < p i
  qPos : ∀ i, 0 < q i
  /-- Physical order of the demand columns in each motif row. -/
  demandOrder : Order D
  /-- Physical order of the supply columns in each selected term record. -/
  supplyOrder : Order E

attribute [instance] Grid.jFinite Grid.dFinite Grid.eFinite

end CompressorRecords.SelectedTerms

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedScore
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layout scores from the selected term records

For each motif the row stores its common repetition count and the payload
width of each of its eight supply coordinates. Adding selector bits recovers
the widths entering the two competing layout energies. Reindexing the sum by
the physical motif scan order proves that a strict comparison of the two
integer totals selects exactly the compressor's common layout.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedScore

open Compression ShrinkMotif ShrinkEnergy MotifConversion BurstRAM PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- Enumerate the eight supply coordinates as a choice of layout side and one of its four
coordinates. -/
def supplyOrder : Order (Bool × Fin 4) := Order.prod ⟨2, finTwoEquiv⟩ (Order.fin 4)

end CompressorRecords.SelectedScore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native writes of the refreshed endpoint and width tables

Each visit takes a bundle (new site) number as its persistent cursor. The bundle
order is old base vertex, port, residual lane. At a fixed local slot, one call
writes the translated incoming identifier, the inverse link and the actual
width. The expander's two fixed columns are indexed by port and expander slot.
The selected supply widths are indexed by the full site and expander slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.NewSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

/-- The thirteen public words supplying dimensions, a local slot index, and the input and
output column heads. -/
abbrev Public (bits : ℕ) := Fin 13 → W bits

/-- Columns 10 and 11 map an outgoing identifier to its incoming identifier
and vice versa. Column 12 stores the width at the outgoing identifier. -/
structure Row (bits : ℕ) where
  /-- Packed outgoing slot identifier for this incidence row. -/
  src : W bits
  /-- Packed incoming slot identifier at the opposite end of this incidence row. -/
  dst : W bits
  /-- The word encoding the number of bits carried by the arc. -/
  width : W bits

/-- Read the dimensions, target/total arrays, fixed expander and selected supply
tables. Arithmetic is word arithmetic, including the cyclic padding rotation. -/
def row (kind : Kind) (p : Public bits) (m : Memory bits) (b : W bits) : Row bits :=
  let base := BinaryOp.div.eval b (p 3)
  let j := BinaryOp.mod.eval base (p 0)
  let vertex := BinaryOp.div.eval base (p 0)
  let lane := BinaryOp.mod.eval b (p 3)
  let site := fun t => (vertex * p 0 + t) * p 3 + lane
  match kind with
  | .external => ⟨b * p 2, m (p 5 + b).val * p 2, m (p 6 + b).val⟩
  | .expander =>
    let e := j * p 1 + p 4
    let t := m (p 7 + e).val
    let h := m (p 8 + e).val
    ⟨b * p 2 + (p 4 + 1), site t * p 2 + (h + 1), m (p 9 + (b * p 1 + p 4)).val⟩
  | .padding =>
    let k := p 1 + p 4 + 1
    ⟨b * p 2 + k, site (BinaryOp.mod.eval (j + 1) (p 0)) * p 2 + k, 0⟩

def prepare : Kind → List (Op 12 13)
  | .external =>
    [.stateWord 0, .publicWord 4 5, .binary .add 4 4 0, .read 2 4,
      .publicWord 4 6, .binary .add 4 4 0, .read 3 4, .publicWord 4 2,
      .binary .mul 1 0 4, .binary .mul 2 2 4]
  | .expander =>
    decode ++ [.publicWord 9 1, .publicWord 10 4, .binary .mul 11 5 9,
      .binary .add 11 11 10, .publicWord 3 7, .binary .add 3 3 11, .read 5 3,
      .publicWord 3 8, .binary .add 3 3 11, .read 11 3] ++ restore ++
    [.binary .mul 3 0 9, .binary .add 3 3 10, .publicWord 4 9, .binary .add 4 4 3,
      .read 3 4, .constant 6 1, .binary .add 10 10 6, .binary .add 11 11 6,
      .publicWord 4 2, .binary .mul 1 0 4, .binary .add 1 1 10,
      .binary .mul 2 2 4, .binary .add 2 2 11]
  | .padding =>
    decode ++ [.constant 9 1, .binary .add 5 5 9, .binary .mod 5 5 8] ++ restore ++
    [.publicWord 10 1, .publicWord 11 4, .binary .add 10 10 11, .binary .add 10 10 9,
      .publicWord 4 2, .binary .mul 1 0 4, .binary .add 1 1 10,
      .binary .mul 2 2 4, .binary .add 2 2 10, .constant 3 0]

/-- Fixed tables of instructions. Public words 0–4 give the port count,
expander degree, new degree, residual lane count and the local copy index.
Words 5–9 give bases of the external target, external total, expander target
port, expander reverse slot and selected supply width arrays. Words 10–12
locate the forward link, inverse link and width arrays. -/
def code (kind : Kind) : List (Op 12 13) :=
  prepare kind ++ [.publicWord 4 10, .binary .add 4 4 1, .write 4 2,
    .publicWord 4 11, .binary .add 4 4 2, .write 4 1,
    .publicWord 4 12, .binary .add 4 4 1, .write 4 3, .constant 4 1, .binary .add 0 0 4]

end CompressorRecords.PortRefresh.NewSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected layout, placement, role and child-directory visits

The two scores and chosen layout bit follow the strided term array.
Four placement columns and the absolute arc role rows follow. The
preimage collector appends old sites in their numeric order after clearing
a counter for each new site. The one-shot score stages return cursor one
after writing their result to its designated cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPlan

open BurstRAM BurstRAM.PrivateRAM Compression BlockPlanner PhaseRecipe PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs)

/-- One-shot visit that zeros both layout-score accumulators before the coordinate scans and
returns cursor one. -/
def clear : Visit := ops TermScores.clearCode 2 (.lit 0) (.lit 1) (fun _ ↦ scoreBase I)

/-- Seven operands for score coordinate `j` comprise the term base and stride, score base,
selector width, coordinate index, layout side and relative-mass weight. -/
noncomputable def axisBank (j : Fin 8) : Fin 7 → Expr :=
  let e := SelectedScore.supplyOrder.entries j
  ![I.termBase,.lit I.termStride,scoreBase I,.lit I.selectorBits,.lit j.val,.lit e.1.toNat,
    .lit (MotifAdmission.weight ShrinkMotif.relativeMass e.2)]

/-- Scan all motif term records for coordinate `j`, adding the weighted square of each supply
width to that coordinate’s layout score. -/
noncomputable def axis (j : Fin 8) : Visit :=
  ops TermScores.worker 0 (.lit 0) I.motifs (axisBank I j)

/-- The source comparison leaves one in register two on both outcomes. Its
published bit is still taken from register four. -/
def compareTable : Template 11 5 2 :=
  { TermScores.compareTemplate with code := fun pc ↦ if pc.val = 10 then .returnState 2
      else TermScores.compareTemplate.code pc }

/-- Compare the two scores once and store one in the layout cell exactly when the second score
is smaller. The visit returns cursor one on either outcome. -/
def compare : Visit :=
  ⟨⟨_,_,_,compareTable⟩,.lit 0,.lit 1,![scoreBase I,layoutCell I]⟩

/-- Scan the old sites with the chosen layout and write the owner, thick-site bit, assigned
bundle and bundle target for each site. -/
def placement : Visit := ops ShrinkRAM.visit 0 (.lit 0) I.oldSites (placementBank I)

/-- Visit every old arc slot and write its four-word demand-role record at the absolute arc
index using the selected placement. -/
def roles : Visit := ops DemandRAM.visit 0 (.lit 0) I.oldSlots (rolesBank I)

/-- Zero the child counter for each packed site before the preimage collector begins appending
old sites. -/
def clearChildren : Visit := ops SliceRAM.clearOps 0 (.lit 0) I.newSites (fun _ ↦ roleEnd I)

/-- Visit old sites in increasing index order, appending each index to its selected owner’s
child row and incrementing that owner’s count. -/
def children (a : ℕ) : Visit := ops collectPreimage 3 (.lit 0) I.oldSites (childBank I a)

/-- The fourteen visits that clear the scores, scan eight supply coordinates, choose the
layout, write placement and arc roles, then clear the child counts and collect preimages. -/
noncomputable def visits (a : ℕ) : List Visit :=
  [clear I] ++ List.ofFn (axis I) ++ [compare I,placement I,roles I,clearChildren I,children I a]

end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBlockInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the shrinking passes to the fixed block

A single persistent arena starts with the two greedy directories. The
ranked AB and CD inputs determine the fused motif worker's term addresses.
The stored terms determine the score, selected placement, arc roles and
child directory. All later slot visitors read the same common layout bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe BlockPlanner Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

/-- The input degree exponent of this shrinking substep in the block schedule. -/
abbrev a (i : Fin S.steps) := S.degreeExponent i.castSucc
/-- The degree exponent of the output level produced by this shrinking substep. -/
abbrev b (i : Fin S.steps) := S.degreeExponent i.succ

/-- Expression for the packed output site count, multiplying the base-vertex count by the tag
count and residual lane count. -/
def newSites := (LevelFields.vertices i.val).mul
  ((Expr.lit (2^(Shrink.J (a i)))).mul (LevelFields.residualLanes i.val))

/-- The fixed tag, degree, color and subdivision parameters used to build the ordered output
slots of this shrinking substep. -/
def slotTemplate : ShrinkSlotPlan.Template :=
  let d := 2^(a i)
  let c := Shrink.colors (a i)
  let d' := 2^(b i)
  ⟨2^(Shrink.J (a i)),d,c,subdivisions d c d',d'⟩

/-- The physical motif table has a grid index, a repetition count and eight
supply coordinates for the two layouts. -/
def termVisits (origin : Expr) : List Visit :=
  let I := ShrinkBundlePlan.termInputs i.val (a i) origin
  let count := ShrinkTermRecipe.count (a i) I
  let src := ShrinkDemandGather.pass
  let term := TermWorker.motifPass B.shrink finTwoEquiv 8
  [⟨src,.lit 0,count,ShrinkTermRecipe.gatherOperands (a i) I⟩,
   ⟨term,.lit 0,count,TermWorker.motifExprs B.shrink finTwoEquiv SelectedScore.supplyOrder.entries
      (ShrinkTermRecipe.termHeads (a i) 10 I)⟩]

/-- The level sizes, term-record addresses, selector width and placement operands needed to
score and materialize a selected shrinking term. -/
def selectedInputs (origin : Expr) : SelectedPlan.Inputs :=
  let I := ShrinkBundlePlan.termInputs i.val (a i) origin
  ⟨LevelFields.sites i.val,newSites i,LevelFields.slots i.val,ShrinkTermRecipe.count (a i) I,
    ShrinkTermRecipe.term (a i) I,10,B.shrink.selectorBits,ShrinkBundlePlan.placementParams F
      i.val (a i) origin,
    LevelFields.incidence F i.val 3⟩

/-- Role offsets, subdivision counts, cyclic successor and the append/sort
workspace occupy disjoint intervals of the slot arena. -/
def slotInputs (origin slotArena : Expr) : ShrinkSlotPlan.Inputs :=
  let chosen := selectedInputs B F i origin
  let cyclic := slotArena.add (.lit 8)
  let subdiv := cyclic.add (newSites i)
  ⟨LevelFields.vertices i.val,LevelFields.residualLanes i.val,SelectedPlan.roleBase chosen,
    slotArena,subdiv,cyclic,subdiv.add (.lit 4)⟩

/-- The deterministic header and greedy visits, followed by bundle preparation, term choice and
selected placement before the slice scans. -/
def beforeSlices (origin : Expr) : List Visit :=
  BlockHeaderPlan.substep F i.val (.shrink (a i) (b i)) ++
    GreedyLevelPlan.visits F i.val (a i) origin ++ ShrinkBundlePlan.visits F i.val (a i) origin ++
    termVisits B i origin ++ SelectedPlan.visits (selectedInputs B F i origin) (a i)

/-- Generate the ordered output-slot visits using this substep's template, selected layout bit,
slot arena and split index. -/
def slots (origin slotArena split : Expr) : List Visit :=
  ShrinkSlotPlan.visits (slotTemplate i) (slotInputs B F i origin slotArena)
    (SelectedPlan.layout (selectedInputs B F i origin)) split F i.val

end CompressorRecords.ShrinkBlockInputs

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingNative
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed native surviving-slice visit for one subdivision

Each of the four role passes has a constant public bank. Its ordinal gives
the dense motif number and subdivision index. Four reads obtain the absolute
arc number, the common layout, the repetition word and the selected payload.
The call writes the balanced width and both endpoint directories directly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingNative

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

def readLines : Lines :=
  [⟨0,.state⟩,⟨1,.publicWord 0⟩,⟨2,.binary .div 0 1⟩,⟨3,.binary .mod 0 1⟩,
   ⟨4,.literal 1⟩,⟨5,.literal 2⟩,⟨6,.binary .add 5 5⟩,⟨7,.publicWord 1⟩,
   ⟨8,.publicWord 4⟩,⟨8,.binary .add 8 2⟩,⟨8,.read 8⟩,
   ⟨9,.publicWord 5⟩,⟨9,.read 9⟩,
   ⟨10,.publicWord 3⟩,⟨10,.binary .mul 2 10⟩,⟨11,.publicWord 2⟩,⟨10,.binary .add 11 10⟩,
   ⟨11,.binary .add 10 4⟩,⟨11,.read 11⟩,
   ⟨12,.binary .mul 9 6⟩,⟨12,.binary .add 12 7⟩,⟨13,.binary .add 10 5⟩,
   ⟨13,.binary .add 13 12⟩,⟨13,.read 13⟩,⟨14,.publicWord 6⟩,
   ⟨14,.binary .mul 11 14⟩,⟨14,.binary .add 14 13⟩,
   ⟨15,.binary .mul 8 6⟩,⟨15,.binary .add 15 7⟩,⟨16,.publicWord 8⟩,
   ⟨15,.binary .mul 15 16⟩,⟨16,.publicWord 7⟩,⟨15,.binary .add 16 15⟩,
   ⟨16,.binary .mul 2 6⟩,⟨16,.binary .add 16 7⟩,⟨17,.publicWord 10⟩,
   ⟨16,.binary .mul 16 17⟩,⟨17,.publicWord 9⟩,⟨16,.binary .add 17 16⟩]

def valueLines : Lines :=
  [⟨17,.binary .div 14 1⟩,⟨18,.binary .mod 14 1⟩,⟨19,.binary .add 3 4⟩,
   ⟨19,.binary .div 18 19⟩,⟨19,.binary .div 19 19⟩,⟨20,.binary .add 17 19⟩,
   ⟨21,.binary .sub 3 18⟩,⟨21,.binary .mul 21 19⟩,⟨21,.binary .add 18 21⟩,
   ⟨22,.binary .mul 3 17⟩,⟨22,.binary .add 22 21⟩,
   ⟨23,.binary .div 17 17⟩,⟨24,.binary .sub 1 14⟩,⟨24,.binary .mul 24 23⟩,
   ⟨24,.binary .add 14 24⟩,⟨25,.binary .div 20 20⟩,⟨26,.literal 0⟩,⟨27,.literal 3⟩]

def addressLines : Lines :=
  [⟨29,.binary .add 16 4⟩,⟨30,.binary .add 15 3⟩,⟨31,.binary .add 29 4⟩,
   ⟨32,.binary .add 29 5⟩,⟨33,.binary .add 29 27⟩,⟨34,.binary .add 33 3⟩,
   ⟨35,.binary .add 33 1⟩,⟨36,.binary .add 29 6⟩,⟨37,.binary .add 36 1⟩,⟨37,.binary .add 37 3⟩,
   ⟨38,.binary .add 1 1⟩,⟨38,.binary .add 36 38⟩,⟨39,.binary .mul 27 3⟩,
   ⟨39,.binary .add 38 39⟩,⟨40,.binary .add 39 4⟩,⟨41,.binary .add 39 5⟩,
   ⟨42,.binary .mul 27 1⟩,⟨42,.binary .add 38 42⟩,⟨42,.binary .add 42 3⟩,
   ⟨43,.binary .mul 6 1⟩,⟨43,.binary .add 38 43⟩,⟨43,.binary .add 43 3⟩,⟨44,.binary .add 0 4⟩]

/-- Assignments that read the term, compute the balanced piece, and form the addresses of its
output fields. -/
def lines : Lines := readLines ++ valueLines ++ addressLines

/-- Registers containing the destination addresses of the thirteen scatter writes. -/
def destinations : Fin 13 → Fin 64 := ![16,30,29,31,32,34,35,37,39,40,41,42,43]
/-- Registers containing the values for the thirteen scatter writes. -/
def sources : Fin 13 → Fin 64 := ![14,20,14,14,24,25,26,22,22,26,20,3,3]
/-- Ordered address-register and value-register pairs consumed by the scatter worker. -/
def writes := List.ofFn fun f : Fin 13 => (destinations f,sources f)
/-- Native instruction sequence that evaluates the assignments and performs all thirteen
writes. -/
def ops := ScatterCall.ops lines writes
/-- Schedulable surviving-piece worker returning the next subdivision cursor from register 44. -/
def pass : Schedule.Pass := ⟨_,_,_,template ops 44⟩

/-- Schedule one role's surviving-piece pass with one call per motif and subdivision. -/
def visits (subdiv : Fin 4 → ℕ) (H : Heads) (t : Fin 4) : BlockPlanner.Visit :=
  let stride := ∑ r, subdiv r
  ⟨pass,.lit 0,H.motifs.mul (.lit (subdiv t)),
    ![.lit (subdiv t),.lit t.val,H.terms,H.termStride,H.absolute,H.layout,H.selectors,H.widthBase,
      .lit stride,H.intervalBase,.lit (5+7*stride)]⟩

/-- List the four surviving-piece visits in role order. -/
def phases (subdiv : Fin 4 → ℕ) (H : Heads) := List.ofFn (visits subdiv H)

end CompressorRecords.ShrinkSliceSweep.SurvivingNative

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical AB intersections and selected-role subdivisions of a block

The AB stage pairs the thick sorted fields with the new AB widths in the
same bundle. The four selected-role stages recover the absolute motif ID,
read its chosen supply coordinate and write both the split width and the
singleton intersection record. The subsequent slot pass reads those
physical split widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockSlices

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkSliceSweep
open ShrinkBlockInputs

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

/-- Address operands for intersecting the sorted old thick-wire intervals with the new AB
intervals in each bundle. -/
def abInputs (origin abArena : Expr) : ShrinkABSliceRecipe.Inputs :=
  let thick := ShrinkBundlePlan.prefixParams i.val (a i) origin false
  let fresh := ShrinkBundlePlan.abParams i.val (a i) origin
  ⟨ShrinkBundlePlan.bundles i.val (a i),thick 3,thick 2,thick 1,fresh 4,fresh 3,fresh 1,abArena⟩

/-- The AB interval-intersection scans for the given shrinking step and its fixed thick-wire
and bundle capacities. -/
def intersections (origin abArena : Expr) : List Visit :=
  ShrinkABSliceRecipe.visits (abInputs i origin abArena) (ShrinkBundlePlan.thickCount (a i))
    (ShrinkBundlePlan.cap (a i))

/-- Total subdivision count across the shrinking slot template. -/
def subdivisionSum := ∑ t, (slotTemplate i).subdivisions t

/-- Address of the surviving-interval array following the four width columns for each slot
subdivision. -/
def intervals (widthArena : Expr) : Expr :=
  widthArena.add (((Expr.lit 4).mul (LevelFields.slots i.val)).mul (.lit (subdivisionSum i)))

/-- The physical motif, term, layout, width and interval operands used to compute the surviving
subdivisions. -/
def survivingHeads (origin widthArena : Expr) : SurvivingNative.Heads :=
  let chosen := selectedInputs B F i origin
  ⟨chosen.motifs,chosen.termBase,.lit chosen.termStride,ShrinkBundlePlan.absoluteCD i.val
    (a i) origin,
    SelectedPlan.layoutCell chosen,.lit chosen.selectorBits,widthArena,intervals i widthArena⟩

/-- The native phases that read the selected terms and write the surviving subdivision widths
and intervals. -/
def surviving (origin widthArena : Expr) : List Visit :=
  SurvivingNative.phases (slotTemplate i).subdivisions (survivingHeads B F i origin widthArena)

/-- The shrinking slice visits in order, first AB intersections and then surviving-role
subdivisions. -/
def visits (origin abArena widthArena : Expr) : List Visit :=
  intersections i origin abArena ++ surviving B F i origin widthArena

end CompressorRecords.BlockSlices

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockDataHeads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cached physical addresses for a shrinking node reader

After the slot and subdivision visitors finish, the local evaluator needs
direct access to the packed AB and surviving arrays, the chosen arc roles,
and both incidence directories. Fourteen fixed header cells hold these
addresses. The next-level pointer also locates its DFS layer base.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockDataHeads

open BurstRAM PhaseRecipe BlockPlanner Compression ShrinkBlockInputs

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

/-- Offsets 40 through 53 in the old level header. -/
def values (origin abArena widthArena slotArena : Expr) : Fin 14 → Expr :=
  let step := i.val
  let a := ShrinkBlockInputs.a i
  let selected := selectedInputs B F i origin
  let slot := SlotLevel.Recipe.counts (slotTemplate i) (slotInputs B F i origin slotArena)
  let term := ShrinkBundlePlan.termInputs step a origin
  ![LevelFields.atLevel (step+1),slot.inverse,BlockSlices.intervals i widthArena,abArena,
    ShrinkBundlePlan.owner step a origin,ShrinkBundlePlan.ranks step a origin,ShrinkBundlePlan.ids
      step a origin,
    ShrinkTermRecipe.dense a term,ShrinkBundlePlan.sorted step a
      origin,ShrinkBundlePlan.prefixStart step a origin,
    ShrinkBundlePlan.abStart step a origin,(ShrinkBundlePlan.abParams step a origin)
      4,SelectedPlan.roleBase selected,slot.rows]

/-- Fourteen visits that publish the shrinking reader's physical addresses at header offsets 40
through 53. -/
def visits (origin abArena widthArena slotArena : Expr) : List Visit :=
  List.ofFn fun j : Fin 14 ↦ BlockPlanner.publish (LevelFields.address i.val (40+j.val))
    (values B F i origin abArena widthArena slotArena j)

end CompressorRecords.BlockDataHeads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological source kernels in external memory

The native descriptor recipe consists of heterogeneous kernels, with
each segment starting from the data memory produced by the preceding one.
Packets retain the source ordinal, actual input memory and report list
when the online dispatcher inserts its control calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM

/-- A sequence of heterogeneous native source kernels operating on one shared
memory. The join keeps their actual reports, including empty phase segments. -/
inductive SourceWalk {w : ℕ} {J : Type*} (source : J → Memory w → List (Report w) → Prop) :
    List J → Memory w → List (Report w) → Prop where
  | done (m) : SourceWalk source [] m []
  | next {j js m rs ts} (head : source j m rs) (tail : SourceWalk source js (after m (eventLog rs)) ts) :
      SourceWalk source (j::js) m (rs++ts)

theorem SourceWalk.after_append {w : ℕ} (m : Memory w) (xs ys : List (Report w)) :
    after m (eventLog (xs++ys)) = after (after m (eventLog xs)) (eventLog ys) := by
  simp only [eventLog,List.flatMap_append,after,List.foldl_append]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the DFS descriptor and prefix of a compressor substep

The planner emits three one-call rows. The first worker copies twelve
computed operands into the input graph header. The other two workers set
the next graph's DFS layer base and producing role. The native writer
reads its public operand bank before its first external store.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe RowRecipe DescriptorSpace BlockPlanner LevelFields
open scoped Fin.CommRing

/-- The selected shrink's collector and the DFS reader use the same count
and row intervals and the same maximum preimage cardinality. -/
def Fields.shrink (a : ℕ) (I : SelectedPlan.Inputs) : Fields :=
  ⟨I.newSites, SelectedPlan.placementColumn I 0, SelectedPlan.roleEnd I, SelectedPlan.childRows I,
    .lit (ShrinkPreimages.capacity a)⟩

variable {w : ℕ}

open SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

/-- A real selected substep determines the same producing-role word as the
traversal's layer list. -/
def producingRole {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    {a b l g : ℕ} {X : Compression.State a l} {p : Compression.StatePass R X b g} :
    PassOrigin B f hf p → BlockMetadata.Role
  | .shrink _ _ _ => .shrink
  | .refresh _ => .refresh

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExpanderROM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initializing the fixed expander incidence table

The fixed expander supplies one finite schedule row per outgoing port and
local slot. Each row carries the port and local slot of its reverse edge as
public words. A native call writes the two columns read by the degree-refresh
slot writer. These public values depend only on the expander.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ExpanderROM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots SpectralGeometry

variable {w D dH : ℕ}

/-- Public words are row ID, reverse port, reverse slot, port column base, and
slot column base. The call returns the successor row ID. -/
def put : List (Op 6 5) :=
  [.publicWord 0 0, .publicWord 1 3, .binary .add 1 1 0, .publicWord 2 1, .write 1 2,
   .publicWord 3 4, .binary .add 3 3 0, .publicWord 4 2, .write 3 4,
   .constant 5 1, .binary .add 0 0 5]

end CompressorRecords.PortRefresh.ExpanderROM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBaseOutput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the base slots at lane zero

In a lifted slot graph the target of an outgoing slot at lane zero contains the destination
base vertex, its incoming slot, and the displacement. Appendix E uses one scan of these
slots to emit both base incidence tables and the displacement table of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BaseOutput

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression IncidenceDirectory
open CursorRAM (encode)

variable {w a l : ℕ}
  (X : State a l)

/-- Native visit that reads an actual mate at lane zero and emits its base mate, inverse mate,
and displacement. -/
def visit : List (Op 8 6) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1,
   .binary .div 3 0 1, .binary .mod 4 0 1, .binary .mul 3 3 2, .binary .mul 3 3 1,
   .binary .add 3 3 4, .publicWord 5 2, .binary .add 5 5 3, .read 6 5,
   .binary .mod 4 6 1, .binary .div 3 6 1, .binary .mod 6 3 2, .binary .div 3 3 2,
   .binary .mul 3 3 1, .binary .add 3 3 4, .publicWord 5 3, .binary .add 5 5 0,
   .write 5 3, .publicWord 5 4, .binary .add 5 5 3, .write 5 0,
   .publicWord 5 5, .binary .add 5 5 0, .write 5 6, .constant 7 1, .binary .add 0 0 7]

end CompressorRecords.BaseOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense demand vectors for the degree-refresh term reader

For each ordered tie, one native pass visits the old base vertex and residual
lane of every block. The selected segment column supplies the outgoing or
incoming width at that tie's local half-slot. The resulting contiguous array
is the input used by the motif term verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DemandScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {w N t : ℕ}

/-- Public words are the residual lane count, port count, target port, source
port, tie count, tie index, selected width-column base and dense output base. -/
def visit : List (Op 9 8) :=
  [.stateWord 0, .publicWord 1 0, .binary .div 2 0 1, .binary .mod 3 0 1,
   .publicWord 4 1, .binary .mul 2 2 4, .publicWord 5 2, .binary .add 2 2 5,
   .binary .mul 2 2 1, .binary .add 2 2 3, .binary .mul 2 2 4,
   .publicWord 5 3, .binary .add 2 2 5, .publicWord 6 6, .binary .add 2 6 2, .read 7 2,
   .publicWord 4 4, .binary .mul 3 0 4, .publicWord 5 5, .binary .add 3 3 5,
   .publicWord 6 7, .binary .add 3 6 3, .write 3 7, .constant 8 1, .binary .add 0 0 8]

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshSupplyScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the chosen supply widths of every refresh block

A term record stores its grid row, repetition count, and integer payload widths in
port/expander-slot order. The internal arcs in the degree refresh have additional selector
fields, one per repetition. This pass reads the chosen term at the source's block and
writes the total width to the supply column in the site order used by the slot emitter.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.SupplyScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open scoped Fin.CommRing

variable {bits : ℕ}

/-- The cursor ranges over all site/expander-slot pairs in supply-table order. -/
def visit : List (Op 8 7) :=
  [.stateWord 0, .publicWord 1 0, .publicWord 2 1, .publicWord 3 2,
   .binary .div 4 0 3, .binary .mod 5 0 3, .binary .div 6 4 2, .binary .mod 4 4 2,
   .binary .mod 7 6 1, .binary .div 6 6 1, .binary .mul 6 6 2, .binary .add 6 6 4,
   .publicWord 4 4, .binary .mul 6 6 4, .publicWord 4 3, .binary .add 6 4 6,
   .constant 4 1, .binary .add 4 6 4, .read 4 4, .publicWord 2 5, .binary .mul 4 4 2,
   .binary .mul 7 7 3, .binary .add 7 7 5, .constant 2 2, .binary .add 7 7 2,
   .binary .add 7 6 7, .read 7 7, .binary .add 4 7 4, .publicWord 6 6,
   .binary .add 6 6 0, .write 6 4, .constant 7 1, .binary .add 0 0 7]

end CompressorRecords.PortRefresh.SupplyScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

/-- The eight scratch operands, consisting of the port count followed by the heads of seven
segment-sized columns. -/
def scratch (i : Fin 8) :=
  if i = 0 then Expr.lit s.ports else I.start.add ((Expr.lit (i.val-1)).mul (segments s I))

/-- The demand head and tie count followed by the term head and stride, supplied to the motif
worker. -/
def termHeads : Fin 4 → Expr := ![demandStart s I,.lit s.ties,termStart s I,.lit s.stride]

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

/-- Planner expression for the exclusive stop cursor of a stage, sized to the table it scans. -/
def Stage.stop : Stage s → Expr
  | .gather | .offsets => segments s I
  | .bundles | .slot _ => sites s I
  | .demand _ | .term => blocks I
  | .supply => (sites s I).mul (.lit s.dH)
  | .rom i => .lit (i.val+1)
  | .base => (I.vertices.mul (.lit s.ports)).mul (.lit s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

/-- The public operand expressions of a native stage, including its layout addresses and fixed
expander or tie indices. -/
def Stage.bank : (j : Stage s) → Fin (j.arity termPorts) → Expr
  | .gather => ![scratch s I 0,I.lanes,I.oldWidth,scratch s I 1]
  | .bundles => ![I.lanes,I.oldOut,scratch s I 2,scratch s I 3,scratch s I 4,I.oldShift,.lit 0,.lit 0]
  | .offsets => scratch s I
  | .demand k =>
    let e := tieOrder k
    ![I.lanes,.lit s.ports,.lit (tieTarget e).val,.lit (tieSource e).val,.lit s.ties,.lit k.val,
      if e.1 then scratch s I 1 else scratch s I 7,demandStart s I]
  | .term => termBank (termHeads s I)
  | .supply => ![.lit s.ports,I.lanes,.lit s.dH,termStart s I,.lit s.stride,.lit s.selectors,supplyStart s I]
  | .rom i =>
    let dst := E.reverse (finProdFinEquiv.symm i)
    ![.lit i.val,.lit dst.1.val,.lit dst.2.val,targetPort s I,reverseSlot s I]
  | .slot k => ![.lit s.ports,.lit s.dH,.lit s.degree,I.lanes,.lit (copy ((refreshSlots hd).symm k)),
    scratch s I 2,scratch s I 4,targetPort s I,reverseSlot s I,supplyStart s I,column s I 3,column s I 4,column s I 5]
  | .base => ![.lit s.degree,I.lanes,column s I 3,column s I 0,column s I 1,column s I 2]

/-- Actual native instruction table of this calendar occurrence. The ROM and
demand tables vary their public literals across occurrences. -/
def Stage.worker (term : Schedule.Pass) : Stage s → Schedule.Pass
  | .gather => opPass RefreshGather.gather 0
  | .bundles => opPass BundleDirectory.visit 0
  | .offsets => Schedule.refreshPass
  | .demand _ => opPass DemandScan.visit 0
  | .term => term
  | .supply => opPass SupplyScan.visit 0
  | .rom _ => opPass ExpanderROM.put 0
  | .slot k => opPass (NewSlots.code (kindOf ((refreshSlots hd).symm k))) 0
  | .base => opPass BaseOutput.visit 0

theorem Stage.worker_params (term : Schedule.Pass) (j : Stage s) :
    (j.worker hd term).params = j.arity term.params := by cases j <;> rfl

/-- Operand formulas indexed directly by the actual worker table's ports. -/
def Stage.workerBank (term : Schedule.Pass)
    (terms : (Fin 4 → Expr) → Fin term.params → Expr) (j : Stage s) :
    Fin (j.worker hd term).params → Expr :=
  fun i => j.bank I hd E tieOrder terms (Fin.cast (j.worker_params hd term) i)

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBlockPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree-refresh phase list of a fixed compressor block

All phases share the same runtime input and allocation formulas. The
finite graph fixes each ROM pair and each local expander slot in the
program text. Six final scans copy the verified output columns to the
published incidence heads for the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshBlockPlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe BlockPlanner DescriptorSpace LevelFields
open PortRefresh LevelRecipe

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Numbers the ties between refresh ports in the order used by the block's motif worker. -/
def order : Fin (shape B).ties ≃ Tie (shape B).ports := (Fintype.equivFin _).symm

/-- The motif worker pass for this template, using the block's tie ordering and one payload
entry per directed expander incidence. -/
abbrev term := TermWorker.motifPass B.refresh (order B) ((shape B).ports*(shape B).dH)

/-- Compiles a refresh stage to its worker visit with the corresponding cursor interval and
operand expressions. -/
def stage (I : LevelRecipe.Input) (j : LevelRecipe.Stage (shape B)) : Visit :=
  ⟨j.worker S.degree_bounds.2 (term B), j.initial, j.stop I,
    j.workerBank I S.degree_bounds.2 S.graph (order B) (term B)
      (TermWorker.motifExprs B.refresh (order B) finProdFinEquiv.symm)⟩

/-- Copies one incidence column from the refresh allocation to its assigned column at the next
descriptor level. -/
def copyColumn (F : DescriptorSpace.Shape) (step : ℕ) (I : LevelRecipe.Input) (c : Fin 6) : Visit :=
  BlockPlanner.copy (columnCount B I c) (column (shape B) I c) (incidence F (step+1) c)

/-- The native refresh worker visits in execution order followed by the six incidence-column
copies. -/
def visits (F : DescriptorSpace.Shape) (step : ℕ) (arena : Fin F.tables) : List Visit :=
  let I := input F step arena
  (LevelRecipe.order (shape B)).map (stage B I) ++ List.ofFn (copyColumn B F step I)

end CompressorRecords.RefreshBlockPlan

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native generation of the shrinking resident owner columns

A history cursor combines its motif number with either a party ordinal or an
absorbed edge type. The worker uses the sorted absolute-CD column and the
selected layout's A/B/D role words to write the owner at that cursor. It needs
two memory reads and one write.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ResidentOwners

open Compression Compression.ShrinkMotif BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w : ℕ}

/-- Native owner-scan instructions for a hidden field or party map. Decode the occurrence, read
its absolute CD identifier and role word, and write the packed owner. -/
def code (maps : Bool) : List (Op 20 4) :=
  [.stateWord 0,.constant 9 2,.binary .mul 10 9 9,
   .constant 3 (if maps then 3 else 2),.binary .mul 3 3 9,.binary .div 1 0 3,.binary .mod 2 0 3,
   .publicWord 8 2,
   .binary .mod 11 2 9,.binary .div 12 2 9,.binary .mod 12 12 9,.binary .div 13 2 10] ++
  roleOps maps ++
  [.publicWord 4 0,.binary .add 4 4 1,.read 5 4,.binary .mul 6 10 5,.publicWord 17 1,
   .binary .add 6 17 6,.binary .add 6 6 14,.read 7 6,.publicWord 18 3,.binary .add 18 18 0,
   .write 18 7,.constant 19 1,.binary .add 0 0 19]

/-- Register the resident owner scan as a scheduler pass that returns its advanced occurrence
cursor. -/
def worker (maps : Bool) : Schedule.Pass := ⟨_,_,_,template (code maps) 0⟩

/-- Schedule the owner scan from zero to the occurrence count with pointers to absolute CD
identifiers, role records and the owner output, plus the selected layout. -/
def visit (maps : Bool) (count absoluteCD roleBase layout ownerBase : Expr) : Visit :=
  ⟨worker maps,.lit 0,count,![absoluteCD,roleBase,layout,ownerBase]⟩

end CompressorRecords.ResidentOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentsPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native planner rows for the six-party resident directories

Build hidden and map owner columns, clear their counters, append the dense
ordinals, and publish the six absolute heads in level header cells 30–35.
The chosen layout is read from the score comparison's actual output cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe PrimedStackRAM ShrinkResidentLayout
open scoped Fin.CommRing

variable (I : SelectedPlan.Inputs) (first : Expr)

/-- The three visits for one resident kind write each ID’s packed owner using the chosen
layout, clear one counter per site, then append the IDs to their owners’ rows. -/
def phases (absoluteCD : Expr) (a : ℕ) (maps : Bool) : List Visit :=
  [ResidentOwners.visit maps (size I maps) absoluteCD (SelectedPlan.roleBase I) (SelectedPlan.layout I) (owner I first maps),
   ops SliceRAM.clearOps 0 (.lit 0) I.newSites (fun _ => counts I first maps),
   ops collectPreimage 3 (.lit 0) (size I maps) (bank I first a maps)]

/-- Six visits that write the resident directory bases to offsets 30 through 35 of the old
level header. -/
def publications (oldLevel : Expr) :=
  List.ofFn fun i : Fin 6 => publish (oldLevel.add (.lit (30+i.val))) (heads I first i)

/-- The complete resident schedule builds the hidden directory, builds the map directory, then
publishes their six bases in the old level header. -/
def visits (oldLevel absoluteCD : Expr) (a : ℕ) :=
  phases I first absoluteCD a false ++ phases I first absoluteCD a true ++ publications I first oldLevel

end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The online descriptor program for a fixed compression template

The initial four visits publish the cursor counts, construct its incidence
table and mark its role. One block contains the prescribed shrinking
substeps in increasing order and one degree refresh. Every phase computes
its operands from the live RAM. The script depends on the fixed compressor
template. The input size, iteration count and choices enter through RAM
and the branch tapes.

Table zero holds the greedy, rank, term and selected placement data of a
shrink, or the packed allocation of a refresh. Tables one through five
hold the AB intersections, surviving width and interval rows, sorted-slot
workspace, refresh preimages, and shrink resident tables, respectively.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockProgram

open BurstRAM PhaseRecipe BlockPlanner Compression DescriptorSpace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Every selected graph level uses the old graph's published columns and
writes the next graph's canonical incidence columns. -/
def shrink (i : Fin S.steps) : List Visit :=
  let F := geometry B
  let step := i.val
  let a := ShrinkBlockInputs.a i
  let origin := arena B step 0
  let chosen := ShrinkBlockInputs.selectedInputs B F i origin
  let absolute := ShrinkBundlePlan.absoluteCD step a origin
  ShrinkBlockInputs.beforeSlices B F i origin ++
    ShrinkResidentsPlan.visits chosen (arena B step 5) (LevelFields.atLevel step) absolute a ++
    BlockSlices.visits B F i origin (arena B step 1) (arena B step 2) ++
    ShrinkBlockInputs.slots B F i origin (arena B step 3) (arena B step 2) ++
    BlockMetadata.visits F step B.recordLimit (slotDegree S) .shrink (.shrink a chosen) ++
    termPointers step chosen.termBase (.lit chosen.termStride) (SelectedPlan.layout chosen)
      absolute ++
    BlockDataHeads.visits B F i origin (arena B step 1) (arena B step 2) (arena B step 3)

/-- The complete refresh visit sequence, including successor incidence copies, singleton
placement and the traversal metadata. -/
def refresh : List Visit :=
  let F := geometry B
  let step := S.steps
  let s := RefreshBlockPlan.shape B
  let p := RefreshBlockPlan.input F step (0 : Fin 6)
  let fields := BlockMetadata.Fields.refresh step (arena B step 4)
  BlockHeaderPlan.substep F step (.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent)
    ++
    RefreshBlockPlan.visits B F step (0 : Fin 6) ++ [refreshPlacement step (arena B step 4)] ++
    BlockMetadata.visits F step B.recordLimit (slotDegree S) .refresh fields ++
    termPointers step (PortRefresh.LevelRecipe.termStart s p) (.lit s.stride) (.lit 0) (.lit 0) ++
    [BlockPlanner.publish (LevelFields.address step 40) (LevelFields.atLevel (step+1))]

/-- The initial header and cursor visits followed by publication of the cursor role at level
zero. -/
def initial : List Visit :=
  BlockHeaderPlan.initial (geometry B) (S.degreeExponent 0) ++
    [BlockPlanner.publish (LevelFields.address 0 27) (.lit 0)]

/-- One compression block, consisting of the shrinking steps in schedule order followed by the
refresh. -/
def block : List Visit := (List.finRange S.steps).flatMap (shrink B) ++ refresh B

/-- The fixed script with its initial visits and its repeatable block of shrinking and refresh
visits. -/
def script : BlockPlanner.Script := ⟨S.steps+1,initial B,block B⟩

/-- The directory uses the program's actual arity. The capacity calculation
can reserve one complete block per state, and the physical run then takes
exactly the shorter chronological directory. -/
def allocationShape : Shape :=
  { (geometry B) with
    arity := Schedule.arity (script B).catalog
    initialRows := (initial B).length
    levelPasses := (block B).length }

/-- The physical descriptor layout for the given base, position capacity and block count, with
the directory sized to the actual visit count. -/
def layout (base positions blocks : ℕ) : Layout :=
  let L : Layout := ⟨allocationShape B,base,positions,1+(S.steps+1)*blocks⟩
  LevelFields.tightDirectory L ((initial B).length+blocks*(block B).length)

end CompressorRecords.BlockProgram

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveCountedStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A native counted stage with a public or memory-resident bound

The guard reads the last public word as either the capacity or its external address.
Below that capacity the original table runs. At or above it the stage accepts,
so the enclosing stage linker can hand control to the next table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveCountedStage

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

variable (T : Template p r k) (indirect : Bool) (pub : Fin k → Word w) (bound : Word w)

/-- The guard log records an actual external read precisely for an indirect limit. -/
def guardEvents (indirect : Bool) (operand : Word w) (m : Memory w) : List (Event w) :=
  [.tick, .tick, if indirect then .read operand (m operand.val) else .tick, .tick]

/-- Prepend the direct or indirect bound check's events to a worker report while retaining its
return state. -/
def prefixReport (indirect : Bool) (operand : Word w) (m : Memory w) (rep : Report w) : Report w :=
  ⟨guardEvents indirect operand m ++ rep.events, rep.result⟩

@[simp] theorem guardEvents_length (indirect : Bool) (operand : Word w) (m : Memory w) :
    (guardEvents indirect operand m).length = 4 := rfl

@[simp] theorem prefixReport_after (indirect : Bool) (operand : Word w) (m : Memory w)
    (rep : Report w) : after m (prefixReport indirect operand m rep).events = after m rep.events := by
  cases indirect <;> rfl

@[simp] theorem prefixReport_choices (indirect : Bool) (operand : Word w) (m : Memory w)
    (rep : Report w) : choiceBits (prefixReport indirect operand m rep).events = choiceBits rep.events := by
  cases indirect <;> rfl

@[simp] theorem prefixReport_result (indirect : Bool) (operand : Word w) (m : Memory w)
    (rep : Report w) : (prefixReport indirect operand m rep).result = rep.result := rfl

@[simp] theorem prefixReport_probes (indirect : Bool) (operand : Word w) (m : Memory w)
    (rep : Report w) : (prefixReport indirect operand m rep).probes =
      (if indirect then 1 else 0) + rep.probes := by
  cases indirect <;> simp [prefixReport, guardEvents, Report.probes, countProbes]

end LiveCountedStage

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineWorkerInversion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering a scheduled worker call on its actual choice stream

A successful active call executes the source pass on precisely the same
choice bits. Its report includes the observed frame reads, active guard and
stage link. The closing call has a unique empty choice string and transfers
back to the calendar. These statements allow arbitrary instruction caps.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- The trace itself determines the number of instructions required for
a successful call, including the final return instruction. -/
theorem Guessed.at_cap {P : Program w C} {f : ℕ} {c : C} {es : List (Event w)} {out : Option (Word w)}
    (h : Guessed P f c es out) {cap : ℕ} (hl : es.length < cap) : Guessed P cap c es out := by
  induction h generalizing cap with
  | done hs =>
    cases cap with | zero => simp at hl | succ _ => exact .done hs
  | step hs _ ih =>
    cases cap with | zero => simp at hl | succ _ => exact .step hs (ih (by simpa using hl))
  | branch hs _ ih =>
    cases cap with | zero => simp at hl | succ _ => exact .branch hs (ih (by simpa using hl))
  | read hs _ ih =>
    cases cap with | zero => simp at hl | succ _ => exact .read hs (ih (by simpa using hl))
  | write hs _ ih =>
    cases cap with | zero => simp at hl | succ _ => exact .write hs (ih (by simpa using hl))

theorem execute_at_cap {P : Program w C} {f cap : ℕ} {c : C} {m : Memory w} {bits : List Bool} {out : Report w}
    (h : execute P f c m bits = some out) (hl : out.events.length < cap) : execute P cap c m bits = some out := by
  obtain ⟨run,valid,tape⟩ := execute_spec h
  exact execute_iff.mpr ⟨run.at_cap hl,valid,tape⟩

end BurstRAM

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM

variable {d initial phases w : ℕ} {C : Catalog d} (plan : Config C initial phases)
local notation "q₀" => initial+phases
local notation "D₀" => N d q₀

/-- Recover a successful source stage at an arbitrary padded cap. Padding
only reconstructs the existing report and retains the original choice bits. -/
theorem recover_slot (ports : Ports w) (s : Fin D₀) (state : Word w) (m : Memory w) (bits : List Bool)
    (htag : m ports.tag.val = LiveStageLink.tagWord w s) (fits : D₀ ≤ 2^w) {cap : ℕ} {out : Report w}
    (physical : execute (program plan ports) cap ((program plan ports).start state) m bits = some out)
    (pad : ℕ) :
    let slot := slots plan s
    let P := (slot.table.instantiate w (ports.data ∘ slot.publicIndex)).program
    ∃ source, execute P (cap+pad) (P.start state) m bits = some source ∧ out = linked ports s source := by
  intro slot P
  have extra := execute_extend physical (pad+(LiveStageLink.dispatchEvents ports.tag s).length)
  rw [← Nat.add_assoc] at extra
  have exec := LiveStageLink.execute_linked (tables plan) (handoff d q₀) ports.data ports.tag s fits
    state (cap+pad) m htag bits
  simp only [program] at extra
  dsimp only at exec
  rw [exec] at extra
  obtain ⟨exit,hit,eq⟩ := Option.map_eq_some_iff.mp extra
  obtain ⟨source,hsource,hout⟩ := Option.bind_eq_some_iff.mp hit
  refine ⟨source,?_,?_⟩
  · rw [tables, LiveStageLink.execute_widen_start] at hsource
    exact hsource
  · dsimp only [LiveStageLink.boundedExit] at hout
    split at hout
    · exact eq.symm.trans (congrArg (LiveStageLink.prependLog (LiveStageLink.dispatchEvents ports.tag s))
        (Option.some.inj hout).symm)
    · contradiction

theorem worker_active_iff (ports : Ports w) (i : Fin d) (state : Word w) (m : Memory w) (bits : List Bool)
    (htag : m ports.tag.val = LiveStageLink.tagWord w i.succ) (fits : D₀ ≤ 2^w)
    (guard : state < stopWord ports.activeFrame m) (cap : ℕ) (out : Report w) :
    execute (program plan ports) cap ((program plan ports).start state) m bits = some out ↔
      let S := ((C i).table.instantiate w (parameters ports.activeFrame m)).program
      out.events.length < cap ∧ ∃ rep, execute S cap (S.start state) m bits = some rep ∧
        out = linked ports (workerIndex q₀ i) (workerReport (C i) ports.activeFrame m rep) := by
  dsimp only
  constructor
  · intro physical
    obtain ⟨wrapped,hw,hout⟩ := recover_slot plan ports (workerIndex q₀ i) state m bits htag fits physical
      (3+4*((C i).params+1))
    have hslot : slots plan (workerIndex q₀ i) = (⟨worker (C i),fun _ => 0⟩ : Slot) := by
      simp only [slots,workerIndex,Fin.addCases_left,Fin.cons_succ]
      rfl
    rw [hslot] at hw
    change execute (((worker (C i)).table.instantiate w (fun _ => ports.activeFrame)).program) _
      (((worker (C i)).table.instantiate w (fun _ => ports.activeFrame)).program.start state) m bits = _ at hw
    rw [← Nat.add_assoc,execute_worker _ _ _ _ _ guard, Option.map_eq_some_iff] at hw
    obtain ⟨rep,run,heq⟩ := hw
    exact ⟨(execute_spec physical).1.length_lt, rep, run, heq.symm ▸ hout⟩
  · rintro ⟨hl,rep,hr,rfl⟩
    have call := worker_active plan ports i state m bits htag fits guard (le_refl _) rep hr
    exact execute_at_cap call hl

theorem worker_stop_iff (ports : Ports w) (i : Fin d) (state : Word w) (m : Memory w) (bits : List Bool)
    (htag : m ports.tag.val = LiveStageLink.tagWord w i.succ) (fits : D₀ ≤ 2^w)
    (guard : stopWord ports.activeFrame m ≤ state) (cap : ℕ) (out : Report w) :
    execute (program plan ports) cap ((program plan ports).start state) m bits = some out ↔
      out.events.length < cap ∧ bits=[] ∧ out=stopReport C q₀ ports i m := by
  have closed := worker_stop plan ports i state m htag fits guard (le_refl _)
  constructor
  · intro physical
    exact ⟨(execute_spec physical).1.length_lt,execute_empty_forces_anyFuel closed physical⟩
  · rintro ⟨hl,rfl,rfl⟩
    exact execute_at_cap closed hl

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineWorkerSegment
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- The source pass preserves its public frame and returns a live cursor on
each active step. A caller may keep a stronger data-memory invariant and a
smaller source cap. No restriction is placed on the choice list. -/
def WorkerStep (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w) (bound : Word w)
    (cap f : ℕ) (inv : Word w → Memory w → Prop) : Prop :=
  let P := ((C i).table.instantiate w pub).program
  ∀ st m bits rep, Ready C i ports pub bound m → inv st m → st < bound →
    execute P cap (P.start st) m bits = some rep → rep.events.length < f ∧
      ∃ next, rep.result = some next ∧ Ready C i ports pub bound (after m rep.events) ∧
        inv next (after m rep.events)

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBranchSegments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

/-- A finite initial portion of a run of the fixed table. -/
structure Segment (P : BurstRAM.Program w Q) (cap : ℕ) (st : Option (Word w)) (m : Memory w) where
  /-- One choice tape for each successive native call in the segment. -/
  bits : List (List Bool)
  /-- Reports returned by those calls, in execution order. -/
  logs : List (Report w)
  run : runSegment P cap st m bits = some logs

namespace Segment

variable (s : Segment P cap st m)

/-- The cursor returned by the segment, computed from its initial state and reports. -/
def state := endState st s.logs
/-- External memory obtained by applying all events in the segment to its initial memory. -/
def memory := after m (eventLog s.logs)

/-- Concatenate consecutive runs, feeding the first segment's ending cursor and memory to the
second. -/
def append (t : Segment P cap s.state s.memory) : Segment P cap st m where
  bits := s.bits ++ t.bits
  logs := s.logs ++ t.logs
  run := by
    rw [PrimedSchedule.runSegment_append,s.run]
    change (runSegment P cap s.state s.memory t.bits).map _ = _
    rw [t.run]; rfl

@[simp] theorem append_state (t : Segment P cap s.state s.memory) : (s.append t).state = t.state :=
  endState_append _ _ _

@[simp] theorem append_memory (t : Segment P cap s.state s.memory) : (s.append t).memory = t.memory :=
  SourceWalk.after_append _ _ _

end Segment

/-- Distinct mathematical choices have incompatible prefixes on the physical
tape, and every accepting run starts with one of these prefixes. -/
structure Cut (P : BurstRAM.Program w Q) (cap : ℕ) (st : Option (Word w)) (m : Memory w) (I : Type*) where
  /-- The initial native segment associated with each possible branch index. -/
  part : I → Segment P cap st m
  separate : ∀ i j a b, (part i).bits ++ a = (part j).bits ++ b → i = j
  cover : ∀ bs rs, runSegment P cap st m bs = some rs → endState st rs = none →
    ∃ i tail, bs = (part i).bits ++ tail

end CompressorRecords.BranchSegments

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnlineWorkspace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The online descriptor scheduler on the pair program's native ABI

The outer program gives the pair workspace in public word two. Every
descriptor call snapshots six pointer words there, then runs the same online
calendar, planner, launch, or worker stage that the internal tag selected.
The snapshot preserves the persistent result and all branch choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineWorkspace

open BurstRAM BurstRAM.PrivateRAM Schedule
open scoped Fin.CommRing

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Online.Config C initial phases)

/-- Compile the online scheduler with a workspace-pointer snapshot at entry and expose it
through the pair program's eleven public words. Public word two supplies the workspace
base. -/
def table := LiveStageLink.widen (Frame.compile (Online.template plan)) (Function.Embedding.refl _)
  (fun _ : Fin 1 ↦ (2 : Fin 11))

/-- Instantiate the framed online scheduler with the actual eleven public words of the pair
program. -/
abbrev program (pub : Fin 11 → Word w) := ((table plan).instantiate w pub).program
/-- Addresses used by the online scheduler for this catalog, computed from its maximum operand
count and the workspace base in public word two. -/
abbrev ports (pub : Fin 11 → Word w) := Workspace.ports (arity C) (pub 2)

theorem execute_dispatch (pub : Fin 11 → Word w) (s : Word w) (m : Memory w)
    (bits : List Bool) (cap : ℕ) (h : Workspace.Installed (arity C) (pub 2) m) :
    execute (program plan pub) cap ((program plan pub).start s) m bits =
      (execute (Online.program plan (ports (C := C) pub)) (cap-24)
        ((Online.program plan (ports (C := C) pub)).start s) m bits).map (Workspace.report (pub 2) m) := by
  unfold program table
  rw [LiveStageLink.execute_widen_start]
  change execute (Frame.machine (Online.template plan) (pub 2)).program cap
    ((Frame.machine (Online.template plan) (pub 2)).program.start s) m bits = _
  rw [Frame.execute_cap, show (Frame.data (pub 2) m : Fin 6 → Word w) = _ from h]
  rfl

/-- Six external reads and eighteen private ticks precede each native linked
source report, including the reports that switch from a planner to a worker. -/
theorem execute_linked (pub : Fin 11 → Word w) (s : Word w) (m : Memory w) (bs : List Bool)
    (h : Workspace.Installed (arity C) (pub 2) m) (fuel : ℕ) (rep : Report w)
    (run : let S := Online.program plan (ports (C := C) pub)
      execute S fuel (S.start s) m bs = some rep) :
    let out := Workspace.report (pub 2) m rep
    execute (program plan pub) (fuel+24) ((program plan pub).start s) m bs = some out ∧
      out.events.length = 24+rep.events.length ∧ out.probes = 6+rep.probes ∧
      choiceBits out.events = choiceBits rep.events ∧ after m out.events = after m rep.events ∧
      out.result = rep.result := by
  refine ⟨?_, Workspace.report_effect _ _ _⟩
  dsimp only at run ⊢
  rw [execute_dispatch plan pub s m bs _ h, Nat.add_sub_cancel, run]
  rfl

/-- Prepend the workspace-pointer snapshot to each source report, reading the pointer bank in
the memory left by preceding reports. -/
def framed (base : Word w) : Memory w → List (Report w) → List (Report w)
  | _, [] => []
  | m, rep :: rest => Workspace.report base m rep :: framed base (after m rep.events) rest

/-- Only the pointer bank must be available at call boundaries. The active
frame, stage tag, ordinal and all level records may change across calls. -/
def Banks (g : ℕ) (base : Word w) : Memory w → List (Report w) → Prop
  | _, [] => True
  | m, rep :: rest => Workspace.Installed g base m ∧ Banks g base (after m rep.events) rest

theorem run_framed (pub : Fin 11 → Word w) (fuel : ℕ) (st : Option (Word w)) (m : Memory w)
    (bits : List (List Bool)) (rs : List (Report w))
    (hr : runSegment (Online.program plan (ports (C := C) pub)) fuel st m bits = some rs)
    (hb : Banks (arity C) (pub 2) m rs) :
    runSegment (program plan pub) (fuel+24) st m bits = some (framed (pub 2) m rs) := by
  induction bits generalizing st m rs with
  | nil =>
    have : rs = [] := (Option.some.inj hr).symm
    subst rs; rfl
  | cons b bits ih =>
    cases st with
    | none => contradiction
    | some s =>
      let S := Online.program plan (ports (C := C) pub)
      cases hc : execute S fuel (S.start s) m b with
      | none => simp [runSegment, ← show S = Online.program plan (ports (C := C) pub) by rfl, hc] at hr
      | some rep =>
        simp only [runSegment, ← show S = Online.program plan (ports (C := C) pub) by rfl, hc,
          Option.map_eq_some_iff] at hr
        obtain ⟨tail,ht,rfl⟩ := hr
        obtain ⟨he,_,_,_,hm,hs⟩ := execute_linked plan pub s m b hb.1 fuel rep hc
        rw [runSegment, he]
        simp only [hs,hm,ih _ _ _ ht hb.2,Option.map_some,framed]

theorem framed_effect (base : Word w) (m : Memory w) (rs : List (Report w)) (st : Option (Word w)) :
    endState st (framed base m rs) = endState st rs ∧
      after m (eventLog (framed base m rs)) = after m (eventLog rs) ∧
      RAMBuckets.cost Report.probes (framed base m rs) = 6*rs.length + RAMBuckets.cost Report.probes rs := by
  induction rs generalizing m st with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨_,hp,_,hm,hs⟩ := Workspace.report_effect base m x
    obtain ⟨h₁,h₂,h₃⟩ := ih (after m x.events) x.result
    refine ⟨?_,?_,?_⟩
    · simpa only [framed,endState,hs] using h₁
    · simp only [framed,eventLog,List.flatMap_cons,after,List.foldl_append]
      change after (after m (Workspace.report base m x).events) (eventLog (framed base (after m x.events) xs)) = _
      rw [hm]; exact h₂
    · simp only [framed,RAMBuckets.cost,hp,h₃,List.length_cons]
      omega

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceBankFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable {w : ℕ}

/-- Preservation at every call boundary, including intermediate worker calls. -/
def Stable (lo : ℕ) : Memory w → List (Report w) → Prop
  | _, [] => True
  | m, r::rs => (∀ x < lo, after m r.events x = m x) ∧ Stable lo (after m r.events) rs

end CompressorRecords.SourceBankFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native online packets for the three DFS metadata publications -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM DescriptorSpace PhaseRecipe BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step : ℕ) (role : Role) (fields : Fields)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock scr*t
local notation "st" => (levelStart L (first) : Word w)
local notation "head" => levelStart L (first+step)
local notation "nextHead" => levelStart L (first+(step+1))
local notation "vis" => visits (Layout.shape L) step B.recordLimit (slotDegree S) role fields

/-- All twelve descriptor fields, the next DFS row pointer and the role
are read from the actual post-memory. Writes outside these fourteen cells
are excluded on the complete chronological report stream. -/
structure Published (m : Memory w) (oldSites : ℕ) (rs : List (Report w)) : Prop where
  payload : ∀ j : Fin 12, after m (eventLog rs) (head+15+j.val) =
    (fieldExprs (L).shape step B.recordLimit (slotDegree S) fields j).eval pub st m
  successor : after m (eventLog rs) (nextHead+14) =
    m (head+14)+((B.recordLimit+2 : ℕ) : Word w)*(oldSites : Word w)
  tag : after m (eventLog rs) (nextHead+27) = (role.code : Word w)
  outside : ∀ x, (x < head+15 ∨ head+27 ≤ x) → x ≠ nextHead+14 → x ≠ nextHead+27 →
    after m (eventLog rs) x = m x
  reads : Reads (fun _ => False) (eventLog rs)
  writes : Writes (fun x => (head+15 ≤ x ∧ x<head+27) ∨ x=nextHead+14 ∨ x=nextHead+27) (eventLog rs)
  length : rs.length = 3
  charge : RAMBuckets.cost Report.probes rs = 17
  source : SourceWalk (Source pub st) vis m rs



end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

/-- Lift a verified sequence of calls with its full report log. -/
def framedSegment (s : Segment inner cap st m) (bank : Banks (arity C) (pub 2) m s.logs) :
    Segment outer (cap+24) st m :=
  ⟨s.bits, framed (pub 2) m s.logs, run_framed plan pub cap st m s.bits s.logs s.run bank⟩

@[simp] theorem framedSegment_state (s : Segment inner cap st m) (bank : Banks (arity C) (pub 2) m s.logs) :
    (framedSegment plan pub s bank).state = s.state := (framed_effect _ _ _ _).1

@[simp] theorem framedSegment_memory (s : Segment inner cap st m) (bank : Banks (arity C) (pub 2) m s.logs) :
    (framedSegment plan pub s bank).memory = s.memory := (framed_effect _ _ _ st).2.1

/-- A successful source call from a reachable active cursor preserves the
six pointers that the next physical call reads. -/
def WorkerBanks (i : Fin d) (data : Fin (C i).params → Word w) (bound : Word w)
    (cap : ℕ) (inv : Word w → Memory w → Prop) : Prop :=
  let P := ((C i).table.instantiate w data).program
  ∀ cursor mem bs rep, inv cursor mem → cursor < bound → installed mem →
    execute P cap (P.start cursor) mem bs = some rep → installed (after mem rep.events)

/-- A successful prefix either ends inside the worker with every visited
call preserving the low addresses, or contains an entire valid term row. -/
theorem workerPrefixCases (i : Fin d) (data : Fin (C i).params → Word w)
    (bound : Word w) (cap f : ℕ) (inv : Word w → Memory w → Prop)
    (step : Online.WorkerStep pt i data bound cap f inv) (bankStep : WorkerBanks pub i data bound cap inv)
    (lo : ℕ) (keep : let P := ((C i).table.instantiate w data).program
      ∀ st mem bs rep, inv st mem → st < bound → execute P cap (P.start st) mem bs = some rep →
        ∀ x < lo, after mem rep.events x = mem x)
    (fits : Online.N d q ≤ 2^w) (cursor : Word w) (mem : Memory w)
    (ready : Schedule.Ready C i pt data bound mem) (hinv : inv cursor mem) (bank : installed mem)
    (bits : List (List Bool)) (logs : List (Report w))
    (run : runSegment outer (cap+24) (some cursor) mem bits = some logs) :
    let P := ((C i).table.instantiate w data).program
    (SourceBankFrame.Stable lo mem logs ∧ (endState (some cursor) logs).isSome) ∨
      ∃ dataBits tail raw, bits = dataBits ++ [] :: tail ∧
      runSegment P f (some cursor) mem dataBits = some raw ∧ ValidTrace C i pt data bound cursor mem raw := by
  intro P
  induction bits generalizing cursor mem logs with
  | nil =>
    change some [] = some logs at run
    obtain rfl := Option.some.inj run
    exact Or.inl ⟨trivial,rfl⟩
  | cons b bs ih =>
    rw [runSegment, execute_dispatch plan pub cursor mem b _ bank, Nat.add_sub_cancel] at run
    cases first : execute inner cap ((inner).start cursor) mem b with
    | none => simp [first] at run
    | some actual =>
      simp only [first,Option.map_some,Option.map_eq_some_iff] at run
      obtain ⟨rest,suffix,rfl⟩ := run
      obtain ⟨_,_,_,hm,hs⟩ := Workspace.report_effect (pub 2) mem actual
      rw [hm,hs] at suffix
      by_cases live : cursor < bound
      · have guard : cursor < stopWord (pt).activeFrame mem := ready.2.1.symm ▸ live
        obtain ⟨_,rep,source,he⟩ := (Online.worker_active_iff plan pt i cursor mem b ready.1 fits guard cap actual).mp first
        rw [ready.2.2] at source
        obtain ⟨small,next,returned,ready',inv'⟩ := step cursor mem b rep ready hinv live source
        have bank' := bankStep cursor mem b rep hinv live bank source
        have eqn : actual = Online.activeReport C q pt i mem rep := he
        obtain ⟨res,memory,_⟩ := Online.active_effect (initial := initial) (phases := phases) (C := C) pt i mem rep returned
        rw [eqn,res,memory] at suffix
        rcases ih next (after mem rep.events) ready' inv' bank' rest suffix with ⟨stable,cont⟩ | ⟨db,tail,raw,hbits,hraw,hvalid⟩
        · left
          rw [SourceBankFrame.Stable,endState,hm,hs,eqn,res,memory]
          exact ⟨⟨keep cursor mem b rep hinv live source,stable⟩,cont⟩
        · right
          refine ⟨b::db,tail,rep::raw,congrArg (List.cons b) hbits,?_,⟨ready,live,next,returned,hvalid⟩⟩
          have short : execute P f (P.start cursor) mem b = some rep := execute_at_cap source small
          simp only [runSegment,short,returned,hraw,Option.map_some]
      · have closed : stopWord (pt).activeFrame mem ≤ cursor := ready.2.1.symm ▸ Nat.le_of_not_gt live
        obtain ⟨_,rfl,_⟩ := (Online.worker_stop_iff plan pt i cursor mem b ready.1 fits closed cap actual).mp first
        exact Or.inr ⟨[],bs,[],rfl,rfl,ready,Nat.le_of_not_gt live⟩

end CompressorRecords.OnlineWorkspace

end VPVNP
end Computability
end OAI
end


