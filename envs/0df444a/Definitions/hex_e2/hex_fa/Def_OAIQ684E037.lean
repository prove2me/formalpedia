-- Prove2me | Definitions.hex_e2.hex_fa.Def_OAIQ684E037
-- name    : OAIQ684E037
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:20.470898+00:00
-- url     : https://prove2.me/theorems/e2fa8dd7-f137-5c16-a019-4c29e65fab23
-- title:
--   Definitions bundle OAIQ684E037 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 59 declarations of OpenAI's Lean: 20 definitions, 3 inductive types or structures and 36 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.decodedLeaf`, `OAI.Computability.MultitapeWeakETH.NativeGrid.reader`, `OAI.Computability.MultitapeWeakETH.NativeGrid.shrinkQuery`, `OAI.Computability.VPVNP.CompressorRecords.ScorePackets.window`, `OAI.Computability.VPVNP.CompressorRecords.SelectedFinish.Built.selectedDirectory`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.window`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Selected`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Selected.beforeOutput`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.Selected.reports`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.index`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.startOrdinal`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.visit`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.window`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.Result`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkTermOnline.globalVisit`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkTermOnline.index`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkTermOnline.packet`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkTermOnline.packetList`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkTermOnline.partWindow`, `OAI.Computability.VPVNP.CompressorRecords.TermWorker.rowStart`, `OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.selectorStart`, `OAI.Computability.VPVNP.PairSimulation.TraversalRows.selectedShrinkDirectory`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryShrink`, `MultitapeWeakETH_Replay`, `MultitapeWeakETH_SparseLeafProgram`, `VPVNP_CompressorRecordsSelectedArena`, `VPVNP_CompressorRecordsSelectedFinish`, `VPVNP_CompressorRecordsSelectedPreimages`, `VPVNP_CompressorRecordsShrinkBranch`, `VPVNP_CompressorRecordsShrinkInput`, `VPVNP_CompressorShrinkBundleFrame`, `VPVNP_CompressorShrinkBundleOperandSupport`, `VPVNP_CompressorShrinkBundlePackets`, `VPVNP_CompressorShrinkBundlePrepared`, `VPVNP_CompressorShrinkHistoryDirectory`, `VPVNP_CompressorShrinkOutputHeaders`, `VPVNP_CompressorShrinkScheduledFinish`, `VPVNP_CompressorShrinkScheduledRetention`, `VPVNP_CompressorShrinkScheduledTail`, `VPVNP_CompressorShrinkScoreGroup`, `VPVNP_CompressorShrinkSelectedPlan`, `VPVNP_CompressorShrinkSelectedReadback`, `VPVNP_CompressorShrinkSelectedTailGroup`, `VPVNP_CompressorShrinkSlotPhysicalSpace`, `VPVNP_CompressorShrinkTablesPhysical`, `VPVNP_CompressorShrinkTermForward`, `VPVNP_CompressorShrinkTermGroup`, `VPVNP_CompressorShrinkTermOnline`, `VPVNP_CompressorSlotNetwork`, `VPVNP_CompressorSlotOrder`, `VPVNP_CompressorSourceLaunch`, `VPVNP_CompressorTermRowStart`, `VPVNP_PairShrinkRoleMapLabels`, `VPVNP_PairShrinkSurvivingColumn`, `VPVNP_PairShrinkSurvivingOperands`, `VPVNP_PairShrinkSurvivingPointers`, `VPVNP_PairShrinkSurvivingRect`, `VPVNP_PairShrinkSurvivingSelected`, `VPVNP_PairSimulationSelectorStart`.
--
--   **Imports.** It imports the bundles `OAIQ684E016` and `OAIQ684E036` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E021`, `OAIQ684E022`, `OAIQ684E023` and `OAIQ684E024`; the statements `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.tail_rate`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_frame`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_heads`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.advance`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.join`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.run` and `OAI.Computability.VPVNP.PairSimulation.ShrinkResidentHeaders.Words.of_tail`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_enumeration`, `OAI.Computability.MultitapeWeakETH.price_of_variable_weakETH`, `OAI.Computability.VPVNP.CompressorRecords.ChosenGeometry.build`, `OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.run`, `OAI.Computability.VPVNP.CompressorRecords.RefreshCore.build_split`, `OAI.Computability.VPVNP.CompressorRecords.RefreshEmit.after_core`, `OAI.Computability.VPVNP.CompressorRecords.RefreshPlacement.install_metadata`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.output`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.residents`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledShrink.tail_rate`, `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.build`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePackets.group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_frame`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkGeometryHeadBanks.beforeOutput_heads`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkHeaderGreedyPackets.group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.finish_after_sweep_at`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.scheduled_readbacks`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.withAB_physical`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.join`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledTail.run`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.core_access` and `OAI.Computability.VPVNP.PairSimulation.ShrinkResidentHeaders.Words.of_tail`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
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
import Mathlib.Algebra.Order.Archimedean.Basic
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
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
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
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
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
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic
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
import Definitions.hex_a1.hex_c9.Def_OAIQ684E016
import Definitions.hex_4a.hex_0e.Def_OAIQ684E036

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordering actual compressor arc records at each endpoint

In a single endpoint fiber the high-order relative key already distinguishes
all genuine arcs. Hence adding the absolute lane as a low-order address digit
preserves their order. The padding records come afterwards, in dummy-number
order at the unique dummy source for this fiber.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- The absolute-address comparison in one genuine endpoint fiber is exactly
the comparison of the two relative keys used by the base slot numbering. -/
theorem address_lt_iff_relative (layout : Bool) (pick : Fin 4 → PackedRole)
    {i j : Id P.Motif subdiv} (h : endpoint (P.survivingRole layout) pick i =
      endpoint (P.survivingRole layout) pick j) :
    arcAddress P subdiv vertices tags lanes pad (.inl i) < arcAddress P subdiv vertices tags lanes pad (.inl j) ↔
      relativeKey P subdiv vertices tags i < relativeKey P subdiv vertices tags j := by
  let addr (x : Id P.Motif subdiv) := (arcAddress P subdiv vertices tags lanes pad (.inl x)).val
  let key (x : Id P.Motif subdiv) := (relativeKey P subdiv vertices tags x).val
  have quotient (x : Id P.Motif subdiv) : addr x / nL = key x :=
    address_div_lane P subdiv vertices tags lanes pad x
  have monotone (x y : Id P.Motif subdiv) (ha : addr x ≤ addr y) : key x ≤ key y := by
    rw [← quotient, ← quotient]
    exact Nat.div_le_div_right ha
  constructor
  · intro ha
    refine lt_of_le_of_ne (monotone _ _ ha.le) ?_
    intro hk
    have hb : baseId P subdiv i = baseId P subdiv j := P.slotIdentifier_injective vertices tags subdiv hk
    let f := incidentBaseEquiv P subdiv layout pick (endpoint (P.survivingRole layout) pick j)
    have he : i = j := congrArg Subtype.val (f.injective
      (show f ⟨i, h⟩ = f ⟨j, rfl⟩ from Subtype.ext hb))
    exact (ne_of_lt ha) (congrArg (fun x ↦ arcAddress P subdiv vertices tags lanes pad (.inl x)) he)
  · intro hk
    exact lt_of_not_ge (fun ha ↦ (not_le_of_gt hk) (monotone _ _ ha))

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem addressRank_genuine (layout side : Bool) (i : Id P.Motif subdiv)
    (r : IncidentRow (endpoint (P.survivingRole layout) (endRole layout side))
      (endpoint (P.survivingRole layout) (endRole layout side) i)) :
    addressRank P subdiv vertices tags lanes layout side (pad := pad) (.inl i) =
      rowRank P subdiv vertices tags i r.ids := by
  classical
  let A := arcAddress P subdiv vertices tags lanes pad
  let ep := actualEnd P subdiv tags layout side (pad := pad)
  have empty : IsEmpty {x : Site V Tag L × Fin pad //
      ep (.inr x) = ep (.inl i) ∧ A (.inr x) < A (.inl i)} :=
    ⟨fun x ↦ (asymm x.2.2) (genuine_lt_dummy P subdiv vertices tags lanes i x.1)⟩
  change Fintype.card {j // ep j = ep (.inl i) ∧ A j < A (.inl i)} = _
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum,
    Fintype.card_eq_zero (α := {x : Site V Tag L × Fin pad //
      ep (.inr x) = ep (.inl i) ∧ A (.inr x) < A (.inl i)}), Nat.add_zero]
  rw [Fintype.card_subtype]
  change _ = r.ids.countP (fun j ↦ decide (relativeKey P subdiv vertices tags j < relativeKey P subdiv vertices tags i))
  rw [← r.nodup.card_eq_countP (P := fun j ↦ relativeKey P subdiv vertices tags j < relativeKey P subdiv vertices tags i)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, r.complete]
  exact and_congr_right fun h ↦ address_lt_iff_relative P subdiv vertices tags lanes layout (endRole layout side) h

variable [Module (ZMod 2) Tag]

/-- Address order in either endpoint fiber agrees with the full regularized
slot indexing, both on genuine arcs and on the dummy tail. -/
theorem addressRank_eq_slot (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout side : Bool) {d' : ℕ} (hd : survivingDegree d c subdiv ≤ d') (hJ : 1 < J)
    (i : ActualId P subdiv (d' - survivingDegree d c subdiv)) :
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    addressRank P subdiv vertices tags lanes layout side i =
      ((if side then I.incoming else I.outgoing) (paddedBaseId P subdiv i)).2.val := by
  intro order I
  rcases i with i | ⟨s,a⟩
  · let r (b : Bool) := allIncident (endpoint (P.survivingRole layout) (endRole layout b) (subdiv := subdiv))
      (endpoint (P.survivingRole layout) (endRole layout b) i)
    rw [addressRank_genuine P subdiv vertices tags lanes layout side i (r side)]
    have h := actualSlot_numbers P subdiv vertices tags hc hφ layout hd hJ i (r false) (r true)
    cases side
    · exact h.1
    · exact h.2
  · rw [addressRank_dummy P subdiv vertices tags lanes hc layout side s a]
    cases side <;> rfl

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking layout in the RAM slot directory

Both ends of an actual arc have adjacent field identifiers. The low bit is
zero for the outgoing end and one for the incoming end. The real owner array
uses the same convention on absolute sites. The native row and inverse scans
therefore leave two direct tables from which the next substep can query its
incoming site and slot using its outgoing site and slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable [Module (ZMod 2) Tag]

/-- Every rectangular RAM index contains the regularized graph's prescribed
slot at the specified absolute endpoint, with the orientation bit retained. -/
theorem rectangular_slot (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) {d' : ℕ} (hd : survivingDegree d c subdiv ≤ d') (hJ : 1 < J)
    (i : ActualId P subdiv (d' - survivingDegree d c subdiv)) (side : Fin 2) :
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := d' - survivingDegree d c subdiv)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    (sortedFields D d' hD (i,side)).val =
      ((if side=1 then I.incoming else I.outgoing) (paddedBaseId P subdiv i)).2.val + d'*(D.owner (i,side)).val := by
  intro order I D hD
  rw [sortedFields_val]
  congr 1
  rw [field_rank]
  simpa only [decide_eq_true_eq] using addressRank_eq_slot P subdiv vertices tags lanes hc hφ layout
    (decide (side=1)) hd hJ i

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedArena
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Consecutive score, placement and role arrays for a selected shrinking term

The two scores and the chosen layout follow the actual motif term rows.
Four old-position columns then contain the selected placement, and four
words per absolute old arc contain its demand-role record.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedArena

open Compression BurstRAM
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (termBase stride : Word w)

theorem column_value (fit : Fits X termBase stride) (t : Fin 4) :
    (placementWord X termBase stride t).val = placementBase X termBase stride+t.val*positions X := by
  have h := Nat.mul_le_mul_right (positions X) t.isLt.le
  obtain ⟨_,h₂,h₃⟩ := order X termBase stride
  change endAddr X termBase stride < 2^w at fit
  exact Nat.mod_eq_of_lt (by omega)

theorem output_column (p₀ : Fin 14 → Word w) (layout : Word w) (fit : Fits X termBase stride) (t : Fin 4) :
    ((shrinkWords X termBase stride p₀ layout) (t.natAdd 10)).val =
      placementBase X termBase stride+t.val*positions X := by
  have h : shrinkWords X termBase stride p₀ layout (t.natAdd 10) = placementWord X termBase stride t := by
    fin_cases t <;> rfl
  rw [h,column_value X termBase stride fit]

end CompressorRecords.SelectedArena

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

section Values

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (p₀ : Fin 14 → Word w)
  (T : IncidenceDirectory w) (term : Word w) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)

local notation "ev" => Expr.eval pub state m

variable (read : Reads I X p₀ T term pub state m)

include read in
theorem placement_column (c : Fin 4) :
    ev (placementColumn I c) = SelectedArena.placementWord X term (I.termStride : Word w) c := by
  simp only [placementColumn,placementBase,ev_add,ev_mul,ev_lit,score_head I X p₀ T term pub state
    m read,read.sites]
  change _ = ((SelectedArena.origin X term
    (I.termStride : Word w)+3+c.val*ShrinkPreimages.oldCount X : ℕ) : Word w)
  push_cast
  rfl

end Values
end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

theorem evaluated_launch (L : Layout) (hg : g₀=L.shape.arity) (hb : base.val=L.base) (fit : levelStart L 0 < 2^w)
    (m : Memory w) (j : Fin A.size) (fuel : ℕ) (bits : List (List Bool))
    (room : (m (P₀).ordinal.val).val < directoryRows L) (active : m (P₀).ordinal.val < m (P₀).rows.val) :
    (evaluated A base m j fuel bits).Launch P₀ m := by
  obtain ⟨ord,rows,tag,start,stop,params,ready,next,same⟩ := A.snapshot L base hg hb fit m j room active
  exact ⟨tag,ord,rows,start,stop,params,ready,next,same⟩

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input to term selection at a shrinking level

Starting from the old incidence directory, run the two greedy assignments, a
preliminary layout, arc classification and ranking, width sorting, and both
prefix constructions. The preliminary layout places thin sites at their bundle
source. The thick-wire and CD assignments computed before term selection
depend only on the two thickness flags, the old slot, and the assigned bundle.

The report lists in the execution begin with the memory produced by their
predecessors. All counters needed by the list pass are explicitly cleared.
The original directory, the greedy colors and offsets, and the preliminary
placement records remain readable alongside the sorted AB and CD inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM BundleKeys ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "sh" => placementBank X T start

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

theorem incidence : T.Represents X r.post := r.greedy.input.retain r.greedy.old r.below

/-- Both assignments can be read in any later memory preserving the shrinking input. -/
theorem directory_before {out : Memory w} (frame : ∀ addr < placementBase X start, out addr = r.post addr) :
    Shrink.Directory X.slots X.baseIndex
      (ShrinkRAM.column sh out 6) (ShrinkRAM.column sh out 7)
      (ShrinkRAM.column sh out 8) (ShrinkRAM.column sh out 9) := by
  obtain ⟨h₆,h₇,h₈,h₉⟩ := r.inputBounds
  have after (z : ℕ) (h : z < placementBase X start) : out z = r.greedy.post z :=
    (frame z h).trans (r.afterGreedy z h)
  have keep (c : Fin 14) (j k : ℕ) (hc : (sh c).val+k ≤ placementBase X start) (hj : j<k) :
      ShrinkRAM.column sh out c j = ShrinkRAM.column sh r.greedy.post c j :=
    congrArg Fin.val (after _ ((Nat.mod_le ..).trans_lt ((Nat.add_lt_add_left
      ((Nat.mod_le ..).trans_lt hj) _).trans_le hc)))
  have dir : Shrink.Directory X.slots X.baseIndex (ShrinkRAM.column sh r.greedy.post 6)
      (ShrinkRAM.column sh r.greedy.post 7) (ShrinkRAM.column sh r.greedy.post 8) (ShrinkRAM.column sh r.greedy.post 9) :=
    r.greedy.directory
  constructor
  · intro v; exact (keep 6 _ _ h₆ (X.baseIndex v).isLt).trans (dir.color_at v)
  · intro v; exact (keep 7 _ _ h₇ (X.baseIndex v).isLt).trans (dir.offset_at v)
  · intro v i
    have h := CursorRAM.packed_lt (X.baseIndex v).isLt i.isLt
    exact (keep 8 _ _ h₈ h).trans (dir.mate_at v i)
  · intro v i
    have h := CursorRAM.packed_lt (X.baseIndex v).isLt i.isLt
    exact (keep 9 _ _ h₉ h).trans (dir.shift_at v i)

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-pass native preimage directory following the selected role rows -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM PrimedStackRAM SelectedArena
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

theorem room_vals (room : stop X term stride ≤ 2^w) :
    Fits X term stride ∧ (counts X term stride).val=countStart X term stride ∧
      (rows X term stride).val=rowStart X term stride := by
  have pos : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
  change countStart X term stride+ShrinkPreimages.newCount X+ShrinkPreimages.oldCount X ≤ 2^w at room
  exact ⟨show countStart X term stride < 2^w by omega,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (show countStart X term stride+ShrinkPreimages.newCount X < 2^w by omega)⟩

theorem areas (p₀ : Fin 14 → Word w) (bit : Word w) (room : stop X term stride ≤ 2^w) :
    ShrinkPreimages.Areas X (shrinkWords X term stride p₀ bit) (counts X term stride) (rows X term stride) := by
  have fit := (room_vals X term stride room).1
  have col := output_column X term stride p₀ bit fit 0
  change ((shrinkWords X term stride p₀ bit) 10).val = placementBase X term stride+0*positions X at col
  apply ShrinkPreimages.Areas.packed (endAddr X term stride) _ room
  change ((shrinkWords X term stride p₀ bit) 10).val + positions X ≤ placementBase X term stride+4*positions X+_
  omega

end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three terminal DFS publication windows of a shrink

Starting at the actual memory after the slot construction, the metadata
writer emits its twelve old-header operands and two successor words. The
term and data writers then fill eighteen old-header words. Each report is
from the installed phase at its chronological ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression SourceOnline SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (i : Fin S.steps)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "oldHead" => levelStart L (first+i.val)
local notation "termVec" => BlockHeadStability.shrinkTerms B i
local notation "headVec" => PublishedHeads.dataValues B i
local notation "startOrdinal" => ShrinkForward.first B i t + ShrinkForward.visitsBefore B i 9
local notation "Packet₀" => SourceOnline.Packet prog w
local notation "metaW" => BlockGroups.shrink B i 9
local notation "termW" => BlockGroups.shrink B i 10
local notation "dataW" => BlockGroups.shrink B i 11

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)
local notation "meta" => BlockMetadata.Published B base positions blocks t i.val BlockMetadata.Role.shrink (BlockMetadata.shrinkFields B i) m (ShrinkPreimages.oldCount X)

/-- Exact post-images of the three groups, together with their fixed online
control positions. -/
structure Result (metadata ps : List Packet₀) : Prop where
  group : Group prog L base cap startOrdinal (directoryRows L) m ps
  phases : ps.map (fun p ↦ p.stage.phase) = (metaW).indices++(termW).indices++(dataW).indices
  baseFields : meta (metadata.flatMap SourceWalk.Packet.reports)
  published : PublishedHeads.Pair B base positions blocks t i.val cap (post m metadata) termVec headVec termW dataW
  image : post m ps = dataImage B base positions blocks t i (termImage B base positions blocks t i (post m metadata))
  tapes : ps.flatMap (fun p ↦ p.stage.choices) = List.replicate 21 []
  charge : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = 53

variable {B base positions blocks t cap i X m}

theorem Result.metaCell {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps) (x : ℕ)
    (outside : x < oldHead+36 ∨ oldHead+54 ≤ x) : post m ps x = post m ms x := by
  rw [r.image]
  have d := r.published.dataGroup.source.outside x (by unfold PublishedHeads.Outside; omega)
  exact d.trans (r.published.termGroup.source.outside x (by unfold PublishedHeads.Outside; omega))

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleOperandSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Header reads of the dense shrinking visits

All eleven workers compute their cursor bounds and public operands from
the old level's scalars, incidence heads and first table head.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM Compression BlockPlanner DescriptorSpace PhaseRecipe ShrinkBundlePlan
open scoped Fin.CommRing

variable {w : ℕ} {D : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w} {m : Memory w}

/-- In each dense stage the pitch and the first 61 cells of the active
header suffice for all planner reads. -/
theorem expr_reads {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
    (i : Fin S.steps) {w g first start : ℕ}
    {X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)}
    {T : IncidenceDirectory w} {L : Layout} {pub : Fin 5 → Word w} {s : Word w} {m : Memory w}
    (h : ShrinkHeaderReads.Header i X T start L first m) (entry : LevelFields.Entry L first pub s m)
    (D : ℕ → Prop) (pitch : D (pub 1 - 1).val)
    (cells : ∀ n ≤ 60, D (levelStart L (first + i.val) + n))
    (j : Scheduled.Stage) :
    HeaderOperands.Supported D pub s m (j.visit (BlockProgram.geometry B) i.val
      (ShrinkBlockInputs.a i) (BlockProgram.arena B i.val 0)) := by
  have field (n : ℕ) (hn : n ≤ 60) : (LevelFields.scalar i.val n).ReadsFrom D pub s m :=
    GreedyVisit.scalar_support D L first i.val n entry pitch (cells n hn)
      ((Nat.add_le_add_left hn _).trans_lt h.room)
  exact visit_reads (BlockProgram.geometry B) i.val (ShrinkBlockInputs.a i)
    (BlockProgram.arena B i.val 0) (field 0 (by decide)) (field 1 (by decide))
    (field 2 (by decide)) (field 3 (by decide))
    (fun c => field (54+c.val) (by have := c.isLt; omega)) (field 60 le_rfl) j

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSelectedFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected term and its complete preimage directory

The new arrays are allocated after the old-arc role table. Clearing the
counts and appending children therefore preserves the chosen term, layout,
placement and role records at their original addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedFinish

open Compression BurstRAM ShrinkMotif SelectedArena
open PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w) (p : SelectedStage.Passes w)

section DFS

open NetworkKernel MotifBlocks MotifGrid MotifConversion SurvivingSlots

variable {R : Type*} [CommRing R] {δ : ℝ} {b : ℕ}
variable (κ : (parameterData B.shrink).Entry → R) (hκ : (parameterData B.shrink).IsSolution κ)
variable (ready : Ready (2^a) (Shrink.colors a) (2^b) δ)

/-- The final chronological memory supplies the DFS row data for the actual
selected pass term and the site orders of its actual source and next states. -/
def Built.selectedDirectory {q : Passes w} (r : Built B X term stride selectors p₀ s mem p q)
    (room : stop X term stride ≤ 2^w) :
    PairSimulation.TraversalRows.Directory (ShrinkPreimages.selectedTerm X B.shrink κ hκ ready s)
      (siteOrder X) (siteOrder (X.shrinkNext B.shrink ready s)) (q.final (p.final mem)) (stop X term stride) := by
  let bit := (p.afterScores mem) (origin X term stride+2)
  have ar := areas X term stride p₀ bit room
  apply ShrinkPreimages.selectedDirectory X B.shrink κ hκ ready s ar _ r.raw.preimages
  rw [← ShrinkPreimages.oldCount_eq X]
  exact Nat.add_le_add_right (Nat.mod_le ..) _

end DFS
end CompressorRecords.SelectedFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected placement and child-directory operands from the published shrinking header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)
local notation "p₀" => ShrinkInput.placementBank X T start
local notation "term" => ShrinkInput.termHead (w := w) X start

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan (eval_sites)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBundlePlan (eval_slots)

theorem header_values (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w)
    {L : Layout} {first : ℕ} (h : ShrinkHeaderReads.Header i X T start L first mem)
    (entry : LevelFields.Entry L first pub st mem) (room : ShrinkInput.termEnd X start 10 < 2^w)
    (width : 10<2^w) (D : ℕ → Prop) (pitch : D (pub 1-1).val)
    (cells : ∀ n≤60, D (levelStart L (first+i.val)+n)) :
    SelectedPlan.Reads I X p₀ T term pub st mem ∧ Footprint I D pub st mem := by
  have rd := h.reads B entry
  obtain ⟨count,head⟩ := ScorePackets.term_values B i X T start pub st mem rd room
  obtain ⟨countR,headR⟩ := ScorePackets.term_support B i X T start pub st mem h entry D pitch cells
  have newValue : (newSites i).eval pub st mem = (ShrinkPreimages.newCount X : Word w) := by
    change (LevelFields.vertices i.val).eval pub st mem*(((2^(Shrink.J (a i)) : ℕ) : Word w)*
      (LevelFields.residualLanes i.val).eval pub st mem) = _
    rw [rd.vertices,rd.residual,← Nat.cast_mul,← Nat.cast_mul]
  refine ⟨⟨eval_sites X rd,newValue,eval_slots X rd,count,head,width,rd.incidence 3,
    congrFun (ShrinkBundlePlan.placement_bank X rd)⟩,?_⟩
  have field (n : ℕ) (hn : n≤60) : (LevelFields.scalar i.val n).ReadsFrom D pub st mem :=
    GreedyVisit.scalar_support D L first i.val n entry pitch (cells n hn) ((Nat.add_le_add_left hn _).trans_lt h.room)
  have place := ShrinkBundlePackets.expr_reads B i h entry D pitch cells .positions
  exact ⟨⟨field 0 (by decide),field 2 (by decide)⟩,⟨field 0 (by decide),trivial,field 3 (by decide)⟩,
    ⟨⟨field 0 (by decide),field 2 (by decide)⟩,field 1 (by decide)⟩,countR,headR,field 57 (by decide),place.params⟩

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPhysicalSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Word and incidence capacity for a physical shrinking slot workspace

The selected role columns occupy table zero. Table two holds the balanced
subdivisions and their interval records. Table three holds the slot workspace.
The available address range also bounds the lane, tag, subdivision and degree
words used by the slot workers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM Compression DescriptorSpace ShrinkBlockInputs ShrinkSlots SlotLevel
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (absolute_eq)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base positions blocks : ℕ) {L : Layout} (level : Fin L.levels)
local notation "tab" => BlockLevelFit.tableStart L level.val
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "sh" => levelShape (b := b i) X
local notation "h" => ShrinkOutput.heads sh role (tab 3)

theorem physical_space (physical : L = BlockProgram.layout B base positions blocks)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w) :
    Build.Space sh h (tab 2) w ∧ actualCount sh ≤ slotCapacity L ∧
      (ShrinkOutput.slotHeads (b := b i) X (term).val (step).val role (tab 2)).role ≤ tab 3 ∧
      ShrinkOutput.widthBase X (term).val (step).val role (tab 2) = tab 2 := by
  have ends := BlockLevelFit.shrink B base positions blocks level physical i X size fit
  have zeroBefore : tab 0 + tableWords L ≤ tab 2 := by unfold BlockLevelFit.tableStart; omega
  have twoBefore : tab 2 + tableWords L ≤ tab 3 := by unfold BlockLevelFit.tableStart; omega
  have retained : SelectedFinish.stop X term step ≤ tab 2 := ends.2.2.1.within.trans zeroBefore
  have widthEq := ShrinkOutput.width_at_eq i X term step (tab 2) retained
  have gap : ShrinkOutput.slotsBase X (tab 2) sh ≤ tab 3 :=
    ends.2.2.2.2.2.1.within.trans twoBefore
  have slotRoom : finish sh h < 2^w := ends.2.2.2.2.2.2.1.word
  have sumRoom : ShrinkOutput.slotsBase X (tab 2) sh < 2^w := ends.2.2.2.2.2.1.word
  have roleBound := (ShrinkOutput.old_bounds i X term step).2.1.trans retained
  have widthBound : tab 2 + (ShrinkOutput.absoluteCount X * 4) * (∑ t, (sh).subdivisions t) ≤
      ShrinkOutput.slotsBase X (tab 2) sh := Nat.le_add_right ..
  have absolutePos : 0 < ShrinkOutput.absoluteCount X := by
    rw [absolute_eq X]
    exact Nat.mul_pos X.positions_pos (Nat.two_pow_pos _)
  have profile : (∑ t, (sh).subdivisions t) < 2 ^ w :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos absolutePos (by decide : 0 < 4))).trans_lt
      ((Nat.le_add_left ..).trans_lt (widthBound.trans_lt sumRoom))
  have tagPos : 0 < (sh).tags := Nat.two_pow_pos _
  have lanePos : 0 < (sh).lanes := Nat.two_pow_pos _
  have basePos : 0 < (sh).bases := Fintype.card_pos
  have degPos : 0 < (sh).newDegree := Nat.two_pow_pos _
  have sitePos : 0 < sites sh := Nat.mul_pos basePos (Nat.mul_pos tagPos lanePos)
  have countRoom : actualCount sh < 2^w := (Nat.le_add_left ..).trans_lt slotRoom
  have siteRoom : sites sh < 2^w := (Nat.le_mul_of_pos_right _ degPos).trans_lt countRoom
  have tagsLanes : (sh).tags * (sh).lanes < 2^w := (Nat.le_mul_of_pos_left _ basePos).trans_lt siteRoom
  have degreeBound : 2^(b i) ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j)
      (Finset.mem_univ i.succ)).trans (le_max_right ..)
  refine ⟨⟨?_,widthBound.trans gap,le_rfl,le_rfl,le_rfl,slotRoom,
    (Nat.le_mul_of_pos_left _ tagPos).trans_lt tagsLanes,
    (Nat.le_mul_of_pos_right _ lanePos).trans_lt tagsLanes,profile,
    (Nat.le_mul_of_pos_left _ sitePos).trans_lt countRoom⟩,?_,?_,widthEq⟩
  · exact roleBound.trans ((Nat.le_add_right ..).trans twoBefore)
  · have capacity : slotCapacity L = positions * slotDegree S := physical ▸ rfl
    rw [capacity]
    exact Nat.mul_le_mul ((packed_le X).trans size) degreeBound
  · change ShrinkOutput.slotsBase X (ShrinkOutput.widthBase X (term).val (step).val role (tab 2)) sh ≤ _
    rw [widthEq]; exact gap

end CompressorRecords.ShrinkSlotCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reusing the gathered-key rectangle

After ranking, the sorted widths and their starts are above the gathered-key
rectangle. The old incidence, greedy assignments and preliminary placements
are below it. All these tables survive when the absolute motif directory
replaces the gathered keys.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression ShrinkRankSpace
open scoped Classical

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
local notation "Z" => plan X start
local notation "sh" => placementBank X T start
local notation "wb" => widthBase X start
local notation "thick" => thickBank X T start
local notation "cd" => cdBank X T start
local notation "ab" => piecesBank X T start

namespace Run

variable {m : Memory w} (r : Run X T start m)

theorem keepGeometry {out : Memory w} (room : stop X start < 2^w)
    (low : ∀ z < (Z).gathered, out z = r.post z) :
    T.Represents X out ∧ ShrinkRAM.PlacementColumns X.slots X.baseIndex sh false out ∧
      Shrink.Directory X.slots X.baseIndex
        (ShrinkRAM.column sh out 6) (ShrinkRAM.column sh out 7)
        (ShrinkRAM.column sh out 8) (ShrinkRAM.column sh out 9) := by
  obtain ⟨h₁,h₂,_,_⟩ := range_bounds X start
  have hg : rankBase X start ≤ (Z).gathered := by
    change rankBase X start ≤ rankBase X start+2*(Z).A+2*(Z).B+(Z).rectangleSize
    omega
  exact ⟨r.incidence.retain (fun c ↦ (r.greedy.old c).trans (h₁.trans (h₂.trans hg))) low,
    (r.placement room).retain (fun t ↦ (pre_starts X T start room t).trans hg) low,
    r.directory_before (fun z hz ↦ low z (hz.trans_le (h₂.trans hg)))⟩

theorem keepAbsoluteFrame {out : Memory w} (room : stop X start < 2^w)
    (frame : ∀ z, z < (Z).gathered ∨ (Z).ranks ≤ z → out z = r.post z) :
    Retained X T start out := by
  have h₄ := (range_bounds X start).2.2.2
  obtain ⟨inc,place,dir⟩ := r.keepGeometry room (fun z h ↦ frame z (.inl h))
  refine ⟨inc,place,dir,?_⟩
  let B := (Z).B
  let Q := (Z).Q
  let q := Shape.collectBank (plan X start) w
  let block := B*(q 4).val
  have hv := (Z).values T sh Fintype.card_pos (h₄.trans_lt room)
  have bs : block = B*Q := by change B*(q 4).val = _; rw [hv.stride]
  have limit : wb+6*block+2*B < 2^w := bs.symm ▸ room
  have rankBefore : (Z).ranks ≤ wb := Nat.le_add_right ..
  have hbase : wb % (2^w) = wb := Nat.mod_eq_of_lt (by omega)
  have t₂ : (thick 2).val = wb := by
    change (wb % (2^w)) % (2^w) = wb
    rw [hbase,hbase]
  have c₂ : (cd 2).val = wb+block := by
    change (wb % (2^w)+block) % (2^w) = wb+block
    rw [hbase,Nat.mod_eq_of_lt (by omega)]
  have t₃ : (thick 3).val = wb+2*block :=
    Nat.mod_eq_of_lt (show wb+2*block < 2^w by omega)
  have c₃ : (cd 3).val = wb+2*block+block :=
    Nat.mod_eq_of_lt (show wb+2*block+block < 2^w by omega)
  have a₃ : (ab 3).val = wb+2*block+2*block+2*B :=
    Nat.mod_eq_of_lt (show wb+2*block+2*block+2*B < 2^w by omega)
  have a₄ : (ab 4).val = wb+2*block+2*block+2*B+B*Q :=
    Nat.mod_eq_of_lt (show wb+2*block+2*block+2*B+B*Q < 2^w by omega)
  have keep (base i j : ℕ) (h : wb ≤ base) :
      (out (base+i+j)).val = (r.post (base+i+j)).val :=
    congrArg Fin.val (frame _ (.inr (by omega)))
  exact ⟨fun b i ↦ (keep _ _ _ t₂.ge).trans (r.stored.thickWidths b i),
    fun b i ↦ (keep _ _ _ (by omega : wb ≤ (cd 2).val)).trans (r.stored.cdWidths b i),
    fun b x ↦ (keep _ _ _ (by omega : wb ≤ (thick 3).val)).trans (r.stored.thickStarts b x),
    fun b x ↦ (keep _ _ _ (by omega : wb ≤ (cd 3).val)).trans (r.stored.cdStarts b x),
    ⟨fun b i ↦ (keep _ _ _ (by omega : wb ≤ (ab 3).val)).trans (r.stored.ab.widths b i),
     fun b i ↦ (keep _ _ _ (by omega : wb ≤ (ab 4).val)).trans (r.stored.ab.starts b i)⟩⟩

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordered shrinking branch through the selected geometry

Starting from an old represented wire graph and unused workspace, generate the
greedy geometry, sort and split the demand bundles, and transpose their old arc IDs.
The deterministic prefix is independent of the forthcoming term stream. At the
following worker the legal tapes are in bijection with the original shrinking
choices. On each such choice, use its output words to build the selected role and
preimage directories while retaining the dense absolute-ID table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
variable (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "dense" => ShrinkInput.demandHead (w := w) X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "oldPub" => ShrinkInput.placementBank X T start
local notation "absHead" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w

/-- Fixed chronological term and chosen-geometry runs for a specified shrinking choice. -/
structure Selected (m : Memory w) (p : Prefix X T start cap m) (s : SelectedScore.Selection B X) where
  /-- Reports of the term-selection calls for the specified motif choices. -/
  terms : List (Report w)
  /-- The native construction of the layout, role records, and child directory determined by
  those choices. -/
  geometry : ChosenGeometry.Construction w
  termRun : ShrinkTermSelection.Written B.shrink X dense term stride.val cap s p.beforeTerm terms
  postTerm : ChosenGeometry.Run B X term stride selectors oldPub T s p.beforeTerm terms geometry
  absoluteDirectory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absHead
    (geometry.final (after p.beforeTerm (eventLog terms)))
  lowerFrame : ∀ j, j<ShrinkInput.stop X start →
    geometry.final (after p.beforeTerm (eventLog terms)) j = after p.input.post (eventLog p.absolute) j

namespace Selected

variable {B X T start stride selectors cap} {m : Memory w} {p : Prefix X T start cap m}
variable {s : SelectedScore.Selection B X} (v : Selected B X T start stride selectors cap m p s)

/-- The memory supplied to the output sweep after the term rows and their chosen geometry have
been written. -/
def beforeOutput := v.geometry.final (after p.beforeTerm (eventLog v.terms))
/-- The selected branch's term reports followed by the reports of its geometry construction. -/
def reports := v.terms ++ v.geometry.reports

end Selected

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTablesPhysical
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocated tables for the AB, surviving-width and ordered-slot passes

At a live shrinking level the selected rows end in table zero. The interval
records and widths fit in the following two tables, and the native slot passes
end in table three. The calendar reads their starting addresses from the same
published header as the prefix. Scalar bounds hold uniformly on the selected
states once the input length reaches the word-capacity threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression BlockPlanner DescriptorSpace ShrinkBlockInputs Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks round : ℕ)

local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "blockStart" => (S.steps+1)*round
local notation "cur" => blockStart+i.val
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "width" => tableBase L cur (2 : Fin 6)
local notation "slots" => tableBase L cur (3 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "keepEnd" => SelectedFinish.stop X term step
local notation "sh" => ShrinkSlots.levelShape (b := b i) X
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "ns" => ShrinkBundlePlan.thickCount (a i)

set_option maxHeartbeats 1200000 in
/-- Specialize the compiled block endpoints to the three separately allocated tables. -/
theorem table_space (live : round < blocks) (sites : X.positions ≤ positions)
    (room : endAddress L < 2^w) : TableSpace B i X base positions blocks round := by
  have active : cur < (L).levels := by
    change (S.steps+1)*round+i.val < 1+(S.steps+1)*blocks
    have h := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at h
    have hi := i.isLt
    omega
  let level : Fin (L).levels := ⟨cur,active⟩
  have amount : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change _ ≤ positions*(L).shape.slots*(L).shape.fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul sites (BlockProgram.field_rates B base.val positions blocks).1
  obtain ⟨h₀,h₁,h₂,_,h₄,h₅,h₆⟩ := ShrinkLevelSpace.packed_ends S i X cut first width slots w
  have within (u : ℕ) := Nat.add_le_add_left amount u
  have end₀ := tableStop_lt L level (0 : Fin 6) amount room
  have end₃ := tableStop_lt L level (3 : Fin 6) amount room
  have firstAfter := tableEnd_le_tableBase L cur (show (0 : Fin 6) < 1 by decide)
  have secondAfter := tableEnd_le_tableBase L cur (show (1 : Fin 6) < 2 by decide)
  have thirdAfter := tableEnd_le_tableBase L cur (show (2 : Fin 6) < 3 by decide)
  have keep : keepEnd ≤ first := h₂.trans ((within cut).trans firstAfter)
  have abLast : first+(ShrinkInput.plan X cut).B*IndexedStarts.capacity ns nt ≤ width := h₄.trans ((within first).trans secondAfter)
  have exactBase := width_at_eq i X term step width (keep.trans ((Nat.le_add_right first _).trans abLast))
  have slotStart : slotsBase X (widthBase X (term).val (step).val role width) sh ≤ slots := by
    rw [exactBase]
    exact h₅.trans ((within width).trans thirdAfter)
  have slotRoom := h₆.trans_lt end₃
  exact ⟨h₁.trans_lt end₀,h₀.trans ((within cut).trans firstAfter),h₂.trans (within cut),
    keep,abLast,slotStart,slotRoom,(finish_mono sh role slotStart).trans_lt slotRoom⟩

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Readbacks after the shrinking slot packets and the canonical incidence copy

The six copy workers write at the next level. The current level retains the
old demand and selected terms in table zero, the two slice directories in
tables one and two, the ordered endpoint table in table three and both
resident directories in table five.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel SourceOnline
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) base
local notation "blockStart" => Script.levelsPerBlock prog*t
local notation "old" => blockStart+i.val
local notation "nxt" => blockStart+(i.val+1)
local notation "st" => (levelStart L blockStart : Word w)
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X (tab 0)) w
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "sh" => levelShape (b := b i) X
local notation "h" => heads sh role (tab 3)
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "dst" => packedIncidence L w nxt (actualCount sh)
local notation "pub" => Ports.data pt
local notation "P" => SourceOnline.Packet prog w

set_option maxHeartbeats 1200000 in
/-- Every cell outside the interval tables, the ordered-slot workspace and
the successor's six incidence columns agrees with the post-resident memory.
This includes all old scalar publications, selected placement, low controller
words and the entire successor header. -/
theorem scheduled_frame (I : ShrinkABSliceRecipe.Inputs) (ref m : Memory w) (cap : ℕ)
    (r : TablesRun w) (ps : List P) (live : t < blocks) (sites : X.positions ≤ positions)
    (room : endAddress L < 2^w)
    (run : CompleteTables B i X (S.shrink i) sel term step ids (tab 0) I pub st ref
      (tab 1) (tab 2) (tab 3) cap m r)
    (logs : ps.flatMap SourceWalk.Packet.reports = r.remainder.slots.all ++
      CopyIncidence.reports Y (directory sh h w) dst CopyIncidence.allColumns
        (after r.remainder.postWidths (eventLog r.remainder.slots.all))) :
    ∀ x, (x < tab 1 ∨ finish sh h ≤ x) →
      (x < incidenceStart L nxt ∨ incidenceStart L nxt+6*actualCount sh ≤ x) →
      post r.remainder.postWidths ps x = m x := by
  have nextLive : nxt < (L).levels := by
    change (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
    have upper := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at upper
    have hi := i.isLt
    omega
  let level : Fin (L).levels := ⟨old,by omega⟩
  let next : Fin (L).levels := ⟨nxt,nextLive⟩
  have space := table_space B i X base positions blocks t live sites room
  obtain ⟨_,count,_,_⟩ := ShrinkSlotCalendar.physical_space (w := w) B i X base.val positions blocks level rfl sites room
  have width : tab 2 ≤ widthBase X (term).val (step).val role (tab 2) :=
    retained_room X term (step).val role (tab 2)
  have slots : widthBase X (term).val (step).val role (tab 2) ≤ tab 3 :=
    (width_le_slots (b := b i) X term (step).val role (tab 2)).trans space.slotAfter
  have last : tab 3 ≤ finish sh h := by
    unfold finish widthHead inHead outHead inverseBaseHead stopAddress shiftsHead targetsHead inverseHead rowsHead heads
    dsimp only
    omega
  intro x outside copy
  have native := copy_frame B i X sel base positions blocks t next rfl r ps space.slotRoom room count logs x copy
  apply native.trans
  apply (run.remainder.construction.frame x (outside.imp
    (fun hx => hx.trans_le (((Nat.le_add_right _ _).trans space.widthAfter).trans width)) id)).trans
  exact run.abFrame x (outside.imp id (fun hx => space.widthAfter.trans (width.trans (slots.trans (last.trans hx)))))

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving supply operands in the shrinking kernel

Each surviving wire is gathered from the numbered half-wires of the output
state. At the target this uses the incoming slot of the translated actual
arc. The two endpoints may hold independent half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingOperands

open Compression Compression.PackingData Compression.SurvivingSlots Compression.ShrinkPayload
open LocalHistory NodeArguments

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g))
variable (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)
local notation "Y" => X.shrinkOutputState layout subdiv width I
variable (hpos : ∀ t, 0 < subdiv t) (m : X.packingData.Motif) (t : Fin 4)

open CompressorRecords CompressorRecords.SliceSchedule ShrinkSurvivingFrames
open scoped Fin.CommRing

/-- Executing the memory updates from the full row stores exactly the
surviving supply word, including its selector bits. -/
theorem nativeFill_eq {w : ℕ} (dir : Bool) (z : (Y).network.Half (site X layout m t dir))
    (dst : ℕ) (mem : Word w → Word w) :
    nativeFill X layout subdiv width I m t dir z dst mem =
      PrivateFields.storeBits dst (List.ofFn (operand X layout subdiv width I hpos m t dir z))
        mem := by
  unfold nativeFill
  simp only [slot_bits X layout subdiv width I hpos m t dir z]
  exact ShrinkSurvivingBuffer.fill_eq (width m t) (subdiv t) (hpos t) _ dst mem

open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_active)

section Selection

open MotifBlocks MotifGrid MotifConversion ShrinkMotif
open CompressorRecords.ShrinkSliceSweep

variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable {w : ℕ}

open Classical in
/-- Extract exactly the three preconditions of the reverse reader from the
selected global row sweep at the physical dense ordinal of a motif and role. -/
theorem selected_inputs (s : X.ShrinkSelection F) (term : Word w) (stride widthBase : ℕ)
    (mem : Memory w) :
    let T := selectedAllocation F X s term stride widthBase subdiv
    let sites := Shrink.packedIndex (a := a) (g := g) X.baseIndex
    let id := (ShrinkMotifOrder.stateNumber X m, t)
    let row := T.row id
    T.Fits → (∀ i, Image (T.row i)
      (selected X.packingData X.shrinkNumber sites T F X.packingWidth s i) mem) →
      Image row (X.packingData.termWidths F X.shrinkNumber X.packingWidth s m T.layout t) mem ∧
      row.count.val = subdiv t ∧ Workspace row.total row.dst row.bank 1 (subdiv t) := by
  intro T sites id row fit images
  have count : row.count.val = subdiv t := (T.row_vals fit id).2.2.2.2
  refine ⟨?_, count, count ▸ T.space fit id⟩
  simpa only [selected, id, ShrinkMotifOrder.stateNumber, Equiv.symm_apply_apply, sites]
    using images id

end Selection

end PairSimulation.ShrinkSurvivingOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingPointers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Runtime pointers for surviving supply slices

The motif ordinal addresses a dense table of original CD arc numbers.
Recover the old base and lane, insert the role and subdivision digits, and
read the appropriate endpoint in the inverse sorted-field table. Removing
the direction digit gives the next state's actual port number.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingPointers

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.ShrinkSliceSweep
open ShrinkSurvivingFrames
open scoped Fin.CommRing

variable {w : ℕ} (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)

variable {pub state mem}

variable (H : Inputs)

/-- Exact frame address in the retained row for a dynamic dense motif ordinal. -/
theorem frame_eval {n A : ℕ} (T : Allocation w n A) (fit : T.Fits) (i : Fin n) (t : Fin 4)
    (j : Fin (T.subdiv t)) (dense : H.dense.eval pub state mem = (i.val : Word w))
    (interval : H.intervalHead.eval pub state mem = (T.widthEnd : Word w)) :
    (H.frame T.subdiv t j).eval pub state mem =
      (head (T.row (i, t)) (T.subdiv t) j : Word w) := by
  have base := (T.row_vals fit (i, t)).2.2.1
  have key : (Allocation.denseKey (i, t)).val = i.val * 4 + t.val := by
    change t.val + 4 * i.val = _
    omega
  change H.intervalHead.eval pub state mem +
    (H.dense.eval pub state mem * (4 : Word w) + (t.val : Word w)) *
      ((5 + 7 * ∑ i, T.subdiv i : ℕ) : Word w) + ((5 + 2 * T.subdiv t + 3 * j.val : ℕ) : Word w) = _
  rw [interval, dense, head, SliceSchedule.frameHead, base, Allocation.recordStart, key]
  simp only [Allocation.recordStride, Allocation.stride, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end PairSimulation.ShrinkSurvivingPointers

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering a surviving endpoint into the six-party map buffer

The linked column computes three pointers per subdivision. The inverse sorted
table supplies the native field's port. The row table supplies the frame.
The full column reads one resident packet and writes one complete supply word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingColumn

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.ShrinkSliceSweep
open NodeArguments ShrinkSurvivingPointers _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands ShrinkSurvivingFrames
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingFrames (descriptor)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingFrames (head_fit)
open scoped Fin.CommRing

variable {a b g pad w : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool)
variable (subdiv : Fin 4 → ℕ) (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
local notation "Y" => X.shrinkOutputState layout subdiv width I
local notation "u" => site X layout m t dir
local notation "slt" => slot X layout subdiv width I m t dir
variable (z : (X.shrinkOutputState layout subdiv width I).network.Half (site X layout m t dir))
variable (A : Arena) (node dst : ℕ)
variable (bank : ShrinkSliceSweep.Row w)

local notation "rows" => row X layout subdiv width I m t dir z A node dst bank

/-- The actual stored packet meets every frame's private source precondition. -/
theorem reads {endAddr : ℕ} (priv : Word w → Word w)
    (fit : (Packet.mk node (packed (Y) (u) z)).Fits A w endAddr)
    (stored : (Packet.mk node (packed (Y) (u) z)).Stored A (DFS.scratch endAddr priv))
    (j : Fin (subdiv t)) : (rows j).reads priv := by
  intro i
  let k : Fin ((Y).halfWidth (u) dir (slt j)) :=
    ⟨i.val, by simpa only [row, List.length_ofFn] using i.isLt⟩
  simpa only [row, Nat.add_zero, List.getElem_ofFn] using
    packet_field (Y) (u) z A node priv fit stored dir (slt j) k

variable (H : Inputs) {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}
variable (hpos : ∀ t, 0 < subdiv t)

include hpos in
/-- Combine the actual port ordinal, packet directory and final three-word
interval image into the private worker's complete recorded row. -/
theorem recorded {n A₀ : ℕ} (T : Allocation w n A₀) (alloc : T.Fits) (idx : Fin n)
    (sameProfile : T.subdiv = subdiv) (atRow : T.row (idx, t) = bank)
    (inc : IncidenceDirectory w) (layer stride : ℕ)
    (half : H.half.Stored inc A layer stride pub state mem)
    (cols : inc.ActualColumns (Y) mem)
    (capacity : Fintype.card (Y).Base * 2 ^ g * 2 ^ b ≤ 2 ^ w) (degreeFit : 2 ^ b < 2 ^ w)
    (nodeAt : H.node.eval pub state mem = CursorRAM.encode w node)
    (destAt : H.destination.eval pub state mem = (dst : Word w))
    (dense : H.tables.dense.eval pub state mem = (idx.val : Word w))
    (interval : H.tables.intervalHead.eval pub state mem = (T.widthEnd : Word w))
    (image : ShrinkSliceSweep.Image bank (width m t) mem)
    (j : Fin (subdiv t))
    (portAt : (port (2 ^ b) (H.tables.rect subdiv t j dir)).eval pub state mem =
      IncidenceDirectory.actualPort (Y) ((u), slt j)) :
    (rows j).Recorded (H.setup (2 ^ b) subdiv t dir j) pub state mem := by
  subst subdiv
  subst bank
  let bank := T.row (idx, t)
  let q := T.subdiv t
  have count : bank.count.val = q := (T.row_vals alloc (idx, t)).2.2.2.2
  have room : SliceSchedule.Workspace bank.total bank.dst bank.bank 1 q :=
    count ▸ T.space alloc (idx, t)
  have src := ShrinkSurvivingAddress.field_eq X layout T.subdiv width I m t dir j
    H.half inc A half cols capacity degreeFit H.node _ node nodeAt portAt
  have len := row_length X layout T.subdiv width I m t dir z A node dst bank hpos j
  obtain ⟨hlen, hoff⟩ := descriptor image count j
  refine ⟨src, destAt, frame_eval H.tables T alloc idx t j dense interval,
    head_fit j room, hlen.trans len.symm, ?_⟩
  intro hp
  exact (hoff (len ▸ hp)).symm

/-- The concatenation of these precise native writes is one unsplit word. -/
theorem writes_operand (priv : Word w → Word w) :
    ResidentColumn.writes rows (List.finRange (subdiv t)) priv =
      PrivateFields.storeBits dst (List.ofFn (operand X layout subdiv width I hpos m t dir z))
        priv :=
  nativeFill_eq X layout subdiv width I hpos m t dir z dst priv


end PairSimulation.ShrinkSurvivingColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingRect
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverse slot-table lookup at a surviving subdivision

The inverse array published by the shrinking slot construction keeps the
orientation in the middle of each rectangular slot number. The site is the
absolute endpoint of the selected arc, including its remaining lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingRect

open BurstRAM Compression Compression.State Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.Slots CompressorRecords.SlotLevel
open CompressorRecords.SlotSchedule CompressorRecords.ShrinkSlots
open CompressorRecords.PortRefresh.ArgumentAddress _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
local notation "s" => levelShape (b := b) X
local notation "sub" => Shape.subdivisions (levelShape (b := b) X)
local notation "I" => X.shrinkStateIndex ready layout
local notation "Y" => X.shrinkOutputState layout sub width (I)
local notation "tags" => bitWordFinEquiv (packingTagBits (2 ^ a))
local notation "lanes" => bitWordFinEquiv g

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingRect.instDecidableEqBase
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))

/-- Read the inverse table at the physical candidate-field identifier.
The two fields of each genuine arc have consecutive identifiers. -/
theorem read_val (h : Heads) (mem : Memory w)
    (tables : Build.OrderedTables X ready layout h mem)
    (rectFit : owners s * (s).newDegree ≤ 2 ^ w) :
    let idx := arcAddress X.packingData sub X.baseIndex tags lanes (pad s) (.inl ⟨t, m, j⟩)
    let side : ℕ := if dir then 1 else 0
    (mem (inverseHead s h + (2 * idx.val + side))).val =
      siteOrdinal (Y) (site X layout m t dir) * 2 * 2 ^ b + side * 2 ^ b +
        (slot X layout sub width (I) m t dir j).val := by
  intro idx side
  let i : ActualId X.packingData sub (pad s) := .inl ⟨t, m, j⟩
  let e : Fin 2 := if dir then 1 else 0
  let D := slotDirectory X.packingData sub X.baseIndex tags lanes layout (pad := pad s)
  let hD := fun v ↦ (slotDirectory_degree X.packingData sub X.baseIndex tags lanes
    (two_le_packingColors a) layout v).trans (Nat.add_sub_of_le ready.degree_budget)
  let rank := (sortedFields D (2 ^ b) hD (i, e)).val
  have eSide : e.val = side := by cases dir <;> rfl
  have addr : (D.address (i, e)).val = 2 * idx.val + side := by
    change e.val + 2 * idx.val = _
    rw [eSide, Nat.add_comm]
  rw [← addr, tables.byField, Fin.val_ofNat, Nat.mod_eq_of_lt
    ((sortedFields D (2 ^ b) hD (i, e)).isLt.trans_le rectFit)]
  have sorted := rectangular_slot X.packingData sub X.baseIndex tags lanes (two_le_packingColors a)
    (orderedDyadicPacking_validTags X.slots X.baseIndex) layout ready.degree_budget
    (Nat.one_lt_two_pow (Nat.succ_pos _).ne') i e
  let z := paddedBaseId X.packingData sub i
  let pos := actualEnd X.packingData sub tags layout dir i
  have place : packedSiteEquiv pos = site X layout m t dir := by cases dir <;> rfl
  have which : ((if e = 1 then (I).incoming else (I).outgoing) z).2 =
      slot X layout sub width (I) m t dir j := by
    cases dir with
    | false => rfl
    | true =>
      change ((I).incoming z).2 = ((I).graph.base.target ((I).outgoing z)).2
      exact congrArg Prod.snd ((I).match_eq z).symm
  have owner : (D.owner (i, e)).val = side + 2 * siteOrdinal (Y) (site X layout m t dir) := by
    have test : decide (e = 1) = dir := by cases dir <;> rfl
    change e.val + 2 * (siteIndex X.baseIndex tags lanes
      (actualEnd X.packingData sub tags layout (decide (e = 1)) i)).val = _
    rw [test, site_index_eq X ready layout width, eSide, place]
  change rank = _
  change rank = ((if e = 1 then (I).incoming else (I).outgoing) z).2.val +
    2 ^ b * (D.owner (i, e)).val at sorted
  rw [sorted, which, owner]
  ring

end PairSimulation.ShrinkSurvivingRect

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingSelected
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Surviving slice pointers on the selected shrinking graph

The old header identifies the absolute CD array, the retained inverse slot
array and the dense interval banks. The next header supplies the incidence
and width columns of the private packet's state. Only the selected motif and
the private map-job addresses vary between visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingSelected

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData Compression.ShrinkEnergy
open Compression.ShrinkMotif
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.SlotLevel
open CompressorRecords.ShrinkSlots CompressorRecords.PortRefresh.ArgumentAddress
open CompressorRecords.ShrinkSliceSweep
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands ShrinkSurvivingPointers NodeArguments
open scoped Fin.CommRing

variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ) (layout : Bool)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
local notation "s" => levelShape (b := b) X
local notation "sub" => Shape.subdivisions (levelShape (b := b) X)
local notation "I" => X.shrinkStateIndex ready layout
local notation "Y" => X.shrinkOutputState layout sub width (I)
local notation "tags" => bitWordFinEquiv (packingTagBits (2 ^ a))
local notation "lanes" => bitWordFinEquiv g

variable (H : ShrinkSurvivingPointers.Inputs)
attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingSelected.instDecidableEqBase
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))
variable {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}

/-- The runtime endpoint expression reads a genuine record from the retained
tables and returns the exact state port on either side of the wire. -/
theorem port_eq (heads : Heads) (absolute : Word w)
    (hp : Published X H m heads absolute (b := b) (pub := pub) (state := state) (mem := mem))
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absolute mem)
    (tables : Build.OrderedTables X ready layout heads mem)
    (absFit : absolute.val + (ShrinkMotifOrder.stateNumber X m).val < 2 ^ w)
    (fit : finish s heads < 2 ^ w) (degreeFit : 2 ^ b < 2 ^ w) (twoFit : 2 < 2 ^ w) :
    (port (2 ^ b) (H.rect sub t j dir)).eval pub state mem =
      IncidenceDirectory.actualPort (Y)
        (site X layout m t dir, slot X layout sub width (I) m t dir j) := by
  let id := Slots.arcAddress X.packingData sub X.baseIndex tags lanes (pad s) (.inl ⟨t, m, j⟩)
  let inverse := SlotLevel.inverseHead s heads
  have abs := absolute_eval H X m absolute hp.dense hp.absoluteHead absFit directory
  have idx : (H.arc sub t j).eval pub state mem = (id.val : Word w) :=
    arc_eval H X.packingData sub X.baseIndex tags lanes m t j abs hp.laneCount hp.oldBases
  have limit : inverse + fields s ≤ finish s heads := by
    simp only [inverse, finish, widthHead, inHead, outHead, inverseBaseHead, stopAddress,
      shiftsHead, targetsHead]
    omega
  have cap : owners s * (s).newDegree ≤ 2 ^ w := by
    have r : owners s * (s).newDegree ≤ inverse := by
      change _ ≤ rowsHead s heads + (owners s + fields s) * (s).newDegree
      rw [Nat.add_mul]
      omega
    omega
  have idxLimit : 2 * id.val + dir.toNat < fields s := by
    let n := Slots.RecordCount (s).bases (s).tags (s).lanes (s).oldDegree
      (s).colors (pad s) sub
    change _ < n * 2
    have hi : id.val < n := id.isLt
    have hs : dir.toNat < 2 := by cases dir <;> decide
    omega
  have actual := rect_eval H sub t j dir inverse id.val hp.inverseHead idx (by omega)
  have read := ShrinkSurvivingRect.read_val X ready layout width m t dir j heads mem tables cap
  let v := siteOrdinal (Y) (site X layout m t dir)
  let k := slot X layout sub width (I) m t dir j
  have val : ((H.rect sub t j dir).eval pub state mem).val =
      (2 * v + dir.toNat) * 2 ^ b + k.val := by
    rw [actual]
    have side : dir.toNat = (if dir then 1 else 0) := by cases dir <;> rfl
    rw [side]
    change (mem (inverse + (2 * id.val + (if dir then 1 else 0)))).val = _
    rw [read]
    change v * 2 * 2 ^ b + _ * 2 ^ b + k.val = (2 * v + _) * 2 ^ b + k.val
    ring
  refine (port_eval (H.rect sub t j dir) (2 ^ b) v dir k degreeFit twoFit val).trans ?_
  rw [IncidenceDirectory.actualPort_number]
  exact congrArg (fun n : ℕ ↦ (n : Word w))
    (IncidenceDirectory.actualOrder_val (Y) (site X layout m t dir, k)).symm


section Column

open MotifBlocks MotifGrid MotifConversion Compression.ShrinkMotif

variable {K : Type*} [_root_.Field K] {factor : ℝ}
attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingSelected.instDecidableEqBase
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride widthBase : ℕ)
local notation "T" => selectedAllocation F X sel term stride widthBase sub
local notation "side" => Allocation.layout (T)
local notation "wid" =>
  fun m t ↦ X.packingData.termWidths F X.shrinkNumber X.packingWidth sel m side t
local notation "slots" => X.shrinkStateIndex ready side
local notation "output" => X.shrinkOutputState side sub (wid) slots
local notation "idx" => ShrinkMotifOrder.stateNumber X m
local notation "bank" => Allocation.row (T) (idx, t)

/-- The per-piece recorded native setup follows from the final level's
absolute-ID, inverse-slot, interval and incidence tables. -/
theorem recorded (K₀ : ShrinkSurvivingColumn.Inputs) (heads : Heads) (absolute : Word w)
    (inc : IncidenceDirectory w) (A : Arena) (node dst layer pitch : ℕ)
    (z : (output).network.Half (site X side m t dir))
    (published : Published X K₀.tables m heads absolute (b := b)
      (pub := pub) (state := state) (mem := mem))
    (directory : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absolute mem)
    (sorted : Build.OrderedTables X ready side heads mem)
    (absFit : absolute.val + (idx).val < 2 ^ w) (slotFit : finish s heads < 2 ^ w)
    (degreeFit : 2 ^ b < 2 ^ w) (twoFit : 2 < 2 ^ w)
    (allocation : (T).Fits)
    (images : ∀ i, Image ((T).row i)
      (selected X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) (T)
        F X.packingWidth sel i) mem)
    (half : K₀.half.Stored inc A layer pitch pub state mem)
    (columns : inc.ActualColumns (output) mem)
    (capacity : Fintype.card (output).Base * 2 ^ g * 2 ^ b ≤ 2 ^ w)
    (nodeWord : K₀.node.eval pub state mem = (node : Word w))
    (destination : K₀.destination.eval pub state mem = (dst : Word w))
    (interval : K₀.tables.intervalHead.eval pub state mem = ((T).widthEnd : Word w)) :
    (ShrinkSurvivingColumn.row X side sub (wid) slots m t dir z A node dst bank j).Recorded
      (K₀.setup (2 ^ b) sub t dir j) pub state mem := by
  have ord := port_eq X ready side (wid) K₀.tables m t dir j heads absolute published directory
    sorted absFit slotFit degreeFit twoFit
  have image := (selected_inputs X sub m t F sel term stride widthBase mem allocation images).1
  exact ShrinkSurvivingColumn.recorded X side sub (wid) slots m t dir z A node dst bank K₀
    ready.count_pos (T) allocation idx rfl rfl inc layer pitch half columns capacity degreeFit
    nodeWord destination published.dense interval image j ord

end Column

end PairSimulation.ShrinkSurvivingSelected

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking packets at their global block-program ordinals

The window starts after the three header visits and six greedy visits of
the selected shrinking substep. Each packet uses the corresponding worker
table, physical bank and number of empty choice tapes from the native run.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM BlockPlanner Compression ShrinkBundlePlan SourceOnline DescriptorSpace
open ShrinkBundlePlan.Scheduled (Stage)
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

theorem substep_split : ∃ suffix, BlockProgram.shrink B i = earlier B i ++ entries B i ++ suffix := by
  unfold BlockProgram.shrink ShrinkBlockInputs.beforeSlices earlier entries
  rw [ShrinkBundlePlan.Scheduled.order_visits]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

/-- Locate all dense bundle visits together in the fixed block, after the header and greedy
passes and before later shrinking work. -/
def window : Window (BlockProgram.script B) (entries B i) where
  before := BlockIndex.earlier B i ++ earlier B i
  after := (substep_split B i).choose ++ BlockIndex.later B i
  block := by
    have h := congrArg (fun xs ↦ BlockIndex.earlier B i ++ xs ++ BlockIndex.later B i) (substep_split B i).choose_spec
    exact (BlockIndex.split_block B i).trans (h.trans (by simp only [List.append_assoc]))

local notation "A" => BlockProgram.script B

/-- The global script index of the bundle stage at the given position in this substep's window. -/
def index (j : Fin stages.length) : Fin (A).size := (window B i).index (localIndex B i j)

theorem index_visit (j : Fin stages.length) : (A).visit (index B i j) =
    (stages[j.val]).visit (shape B) i.val (exponent i) (origin B i) := by
  simpa only [index,localIndex,entries,List.getElem_map,Fin.val_cast] using (window B i).visit (localIndex B i j)

variable {g w : ℕ} (X : State (exponent i) (packingLaneBits (exponent i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "worker" => Stage.visit (shape B) i.val (exponent i) (origin B i)

/-- Build the source packet for one bundle stage with its global worker index, physical operand
bank, cursor range and empty choice tapes. -/
def visit (j : Fin stages.length) : SourceOnline.Visit A w :=
  let s := stages[j.val]
  let v := worker s
  SourceOnline.Visit.ofWorker (index B i j) v.worker (congrArg BlockPlanner.Visit.worker (index_visit B i j))
    (v.worker.pcs-1) 0 (s.limit X start : Word w)
    (s.bank X T start ∘ Fin.cast (s.params (shape B) i.val (exponent i) (origin B i))) (List.replicate (s.limit X start) [])

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkHistoryDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The completed shrinking scan as a level of the actual DFS history

The selected pass, its term, and both site orders come from the compressor
execution. Later native calls can retain this directory by preserving its
three physical regions. They may change other cells, including the scheduler
header below the raw tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open BurstRAM CompressorRecords NetworkKernel LocalHistory Compression

variable {A : Type*} [CommRing A] {N : Network} {t : Term A N} {w limit : ℕ}
variable {old : Order N.Site} {next : Order t.output.Site} {m m' : Memory w}

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)
variable (i : Fin S.steps) {g : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
variable (term stride selectors : Word w) (p₀ : Fin 14 → Word w) (s : SelectedScore.Selection B X)
variable (mem : Memory w) (p : SelectedStage.Passes w) (q : SelectedFinish.Passes w)

/-- The selected shrinking pass's old-site placement directory in the final report memory,
bounded by the end of the selected allocation. -/
noncomputable def selectedShrinkDirectory (selector : List Bool)
    (built : SelectedFinish.Built B X term stride selectors p₀ s mem p q)
    (room : SelectedFinish.stop X term stride ≤ 2^w) :
    LevelDirectory (shrinkLevel B f hf i X s selector) (q.final (p.final mem)) (SelectedFinish.stop X term stride) :=
  built.selectedDirectory B X term stride selectors p₀ s mem p (f ∘ Sum.inl) ((B.solution_iff f).mp hf).1 (S.shrink i) room

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two shrinking term packets in the repeated online block

The gather occupies ordinal 20 of its shrinking substep, and the fused
term selector occupies ordinal 21. The stage occurrences retain the
original resetting instruction programs, physical operands, bit streams
and reports when placed into the global script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression Schedule DescriptorSpace ShrinkBlockInputs ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "A" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0

/-- Map the gather or selector through its two-visit window to its global script index. -/
def index (j : Stage) : Fin (A).size := (window B i).index (localIndex B i j)

theorem index_visit (j : Stage) : (A).visit (index B i j) = ShrinkTermPackets.visit B i O j := by
  cases j <;> exact (window B i).visit (localIndex B i _)

variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ)

/-- Install the chosen term worker at its global index with the physical operand bank,
motif-count stop and gather or selection tapes. -/
def globalVisit (j : Stage) : SourceOnline.Visit A w :=
  SourceOnline.Visit.ofWorker (index B i j) (ShrinkTermPackets.visit B i O j).worker
    (congrArg BlockPlanner.Visit.worker (index_visit B i j))
    fuel 0 (ShrinkTermInputs.motifCount X : Word w) (bank B i O X T start j) (choices (w := w) B i X s j)

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermRowStart
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical row invariant at a compressor term selector

The fixed term table reads a demand row and writes its selected supply
coordinates. For any successful choice tape it preserves all demand
inputs, writes outside the scheduler frame, returns the next ordinal,
and satisfies the row-specific clock. The script recipe supplies its
actual bank from the current RAM.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM TermRecordScan MotifGrid MotifBlocks MotifConversion MotifSelector Schedule OrdinalRun
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)

open DescriptorSpace BlockPlanner SourceOnline SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.SourceOnline (control_below)

/-- Construct the actual scheduler boundary certificate needed to invert a
term-selection row. The readable and writable term arenas begin after the
workspace directory. Only the public operand and width equations specific
to the physical motif remain at a use site. -/
noncomputable def rowStart {m M w cap fuel : ℕ} (A : Script) (outer : DescriptorSpace.Layout)
    (base : BurstRAM.Word w) (hg : arity A.catalog=outer.shape.arity) (hb : base.val=outer.base)
    (fit : levelStart outer 0 < 2^w) (mem : Memory w) (j : Fin A.size)
    (passEq : A.catalog j = motifPass B order n)
    (layout : TermRecordScan.Layout m d n w) (addr : Fin 4 → BurstRAM.Word w) (haddr : Addresses layout addr)
    (demand : Fin m → D → ℕ) (hD : ∀ i x, demand i x ≤ M)
    (width : frameFit B order supply hp hq+4*Nat.clog 2 (M+1) ≤ w)
    (clock : budget B d n w M ≤ fuel) (hstop : m < 2^w)
    (readable : ∀ i, levelStart outer 0 ≤ (layout.source i).val)
    (writable : ∀ i, levelStart outer 0 ≤ (layout.base i).val)
    (inputs : Inputs order layout demand mem)
    (stop : A.operand base mem j (A.visit j).stop = (m : BurstRAM.Word w))
    (args : ∀ i, A.operand base mem j ((A.visit j).params i) = catalogWords B order supply A.catalog j addr passEq i)
    (phase : (Online.calendar A.plan).phase (mem (Workspace.ports (arity A.catalog) base).ordinal.val).val = j.val)
    (room : (mem (Workspace.ports (arity A.catalog) base).ordinal.val).val < directoryRows outer)
    (active : mem (Workspace.ports (arity A.catalog) base).ordinal.val < mem (Workspace.ports (arity A.catalog) base).rows.val)
    (recipeCap : (A.plan.recipes j).2.code.length+1+2*(Online.N A.size A.size)+5 ≤ cap)
    (dataCap : fuel+3+4*((A.catalog j).params+1)+2*(Online.N A.size A.size)+5 ≤ cap) :
    Online.Run.RowStart A.plan (Workspace.ports (arity A.catalog) base) cap mem := by
  let ports := Workspace.ports (arity A.catalog) base
  let entry := Online.rowInput A.plan ports mem j
  let fresh := Directory.prepared A.catalog ports entry
  have launch := evaluated_launch A base outer hg hb fit mem j fuel [] room active
  have stored : Directory.words A.catalog ports j entry = catalogWords B order supply A.catalog j addr passEq :=
    launch.params.trans (funext args)
  have endWord : Directory.bound A.catalog ports entry = (m : BurstRAM.Word w) := launch.stop.trans stop
  have agree := OnlineFootprint.prepared A outer base hg hb fit mem j room
  have freshInput : Inputs order layout demand fresh := by
    intro i
    funext x
    obtain ⟨l,rfl⟩ := order.surjective x
    rw [DemandPreparation.demandAt_address order _ _ (layout.sourceFits i)]
    have hr := congrFun (inputs i) (order l)
    rw [DemandPreparation.demandAt_address order _ _ (layout.sourceFits i)] at hr
    exact (congrArg Fin.val (agree _ ((readable i).trans (Nat.le_add_right ..)))).symm.trans hr
  refine ⟨j,j,fuel,fun _ mem => Inputs order layout demand mem,phase,?_,?_,recipeCap,dataCap,?_,freshInput,?_⟩
  · change entry ports.ordinal.val < entry ports.rows.val
    rw [show entry ports.ordinal.val = mem ports.ordinal.val from launch.ordinal,
      show entry ports.rows.val = mem ports.rows.val from launch.rows]
    exact active
  · have hpos : 0 < budget B d n w M := by unfold budget; omega
    exact hpos.trans_le clock
  · change _root_.OAI.Computability.VPVNP.CompressorRecords.Schedule.Ready A.catalog j ports (Directory.words A.catalog ports j entry) (Directory.bound A.catalog ports entry) fresh
    rw [stored,endWord]
    have hr : _root_.OAI.Computability.VPVNP.CompressorRecords.Schedule.Ready A.catalog j ports (fun i => A.operand base mem j ((A.visit j).params i))
        (A.operand base mem j (A.visit j).stop) fresh := launch.ready
    exact ⟨hr.1,hr.2.1.trans stop,funext fun i => (congrFun hr.2.2 i).trans (args i)⟩
  · change Online.WorkerStep ports j (Directory.words A.catalog ports j entry) (Directory.bound A.catalog ports entry) cap fuel _
    rw [stored,endWord]
    exact workerStep B order supply hp hq A.catalog j ports passEq layout addr haddr demand hD width clock
      (by omega) hstop (fun i x hx => Or.inl ((control_below A outer base hg hb fit j x hx).trans_le (writable i)))

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorStart
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entering the selected motif table in the actual block script

The directory's start, exclusive bound, and instantiated worker table
are read back from the current physical recipe. The same boundary
supplies the native selector cut at the current RAM and clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords CompressorRecords.SelectedTerms NetworkKernel BurstRAM
open CompressorRecords.Schedule CompressorRecords.Schedule.Online DescriptorSpace BlockPlanner
open scoped Fin.CommRing

variable {k : Type*} [Field k] {S : BlockSchedule k} {B : S.Templates}
  {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
  {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n} {o : PassOrigin B f hf p}

/-- Build the selector boundary at the current calendar row from its evaluated recipe operands,
memory, and clock bounds, identifying the installed worker and its motif interval. -/
noncomputable def WorkerInput.selectorStart (I : WorkerInput o w) (script : Script) (outer : DescriptorSpace.Layout)
    (base : Word w) (hg : arity script.catalog = outer.shape.arity) (hb : base.val = outer.base)
    (fit : levelStart outer 0 < 2^w) (m : Memory w) {cap : ℕ} (j : Fin script.size)
    (code : script.catalog j = TermWorker.motifPass (grid o).block (grid o).demandOrder.entries (grid o).e)
    (width : SelectedTermWorker.fitConstant B + 4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (readable : ∀ i, levelStart outer 0 ≤ (I.layout.source i).val)
    (writable : ∀ i, levelStart outer 0 ≤ (I.layout.base i).val)
    (start : script.operand base m j (script.visit j).initial = 0)
    (stop : (script.operand base m j (script.visit j).stop).val = o.motifCount)
    (args : ∀ i, script.operand base m j ((script.visit j).params i) =
      TermWorker.catalogWords (grid o).block (grid o).demandOrder.entries (grid o).supplyOrder.entries script.catalog j I.addr code i)
    (phase : (calendar script.plan).phase (m (scriptPorts script base).ordinal.val).val = j.val)
    (room : (m (scriptPorts script base).ordinal.val).val < directoryRows outer)
    (active : m (scriptPorts script base).ordinal.val < m (scriptPorts script base).rows.val)
    (recipeCap : (script.plan.recipes j).2.code.length+1+2*N script.size script.size+5 ≤ cap)
    (dataCap : I.fuel+3+4*((script.catalog j).params+1)+2*N script.size script.size+5 ≤ cap)
    (fresh : Directory.prepared script.catalog (scriptPorts script base) (rowInput script.plan (scriptPorts script base) m j) = I.memory) :
    I.SelectorBoundary script base m cap j := by
  let G := grid o
  let port := Workspace.ports (arity script.catalog) base
  have countFit : o.motifCount < 2^w := stop ▸ (script.operand base m j (script.visit j).stop).isLt
  have stopWord : script.operand base m j (script.visit j).stop = (o.motifCount : Word w) :=
    Fin.ext (stop.trans (Nat.mod_eq_of_lt countFit).symm)
  have agree := OnlineFootprint.prepared script outer base hg hb fit m j room
  rw [fresh] at agree
  have boundaryInputs : TermRecordScan.Inputs G.demandOrder.entries I.layout (termRows o).demand m := by
    intro i
    funext x
    obtain ⟨l,rfl⟩ := G.demandOrder.entries.surjective x
    rw [DemandPreparation.demandAt_address G.demandOrder.entries _ _ (I.layout.sourceFits i)]
    have hr := congrFun (I.inputs i) (G.demandOrder.entries l)
    rw [DemandPreparation.demandAt_address G.demandOrder.entries _ _ (I.layout.sourceFits i)] at hr
    exact (congrArg Fin.val (agree _ ((readable i).trans (Nat.le_add_right ..)))).trans hr
  let entry := TermWorker.rowStart G.block G.demandOrder.entries G.supplyOrder.entries G.pPos G.qPos
    script outer base hg hb fit m j code I.layout I.addr I.addresses (termRows o).demand (termRows o).bounded
    ((Nat.add_le_add_right (SelectedTermWorker.frameFit_le o) _).trans width) I.clock countFit readable writable
    boundaryInputs stopWord args phase room active recipeCap dataCap
  have snap := SourceOnline.evaluated_launch script base outer hg hb fit m j I.fuel [] room active
  refine ⟨entry,rfl,rfl,rfl,?_,snap.start.trans start,(congrArg Fin.val snap.stop).trans stop,fresh⟩
  let r : Directory.Row script.size w := ⟨rowInput script.plan port m j,j,I.fuel,[],[]⟩
  exact I.installed_of_words (ports := port) r code (fun i => (congrFun snap.params i).trans (args i))

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar inputs for the final shrinking publication groups

The AB, surviving-width and slot visits preserve the controlling words and
both level headers. The final publishing calendar can therefore start from
the actual concatenation of Parts 5 through 8.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScheduledShrink

open BurstRAM Compression ShrinkBlockInputs DescriptorSpace SourceOnline BlockPlanner
open ShrinkOutput SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog*round
local notation "old" => first+i.val
local notation "next" => old+1
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "sh" => levelShape (b := b i) X
local notation "h" => ShrinkOutput.heads sh (SelectedArena.roleBase X term (10 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (tab 3)
local notation "I" => BlockSlices.abInputs i (BlockProgram.arena B i.val 0) (BlockProgram.arena B i.val 1)

variable {B i X sel base positions blocks round}
variable {cap : ℕ} {m : Memory w} {ps₅ ps₆ ps₇ ps₈ : List (SourceOnline.Packet (BlockProgram.script B) w)} {r : TablesRun w}
local notation "out" => post m (((ps₅++ps₆)++ps₇)++ps₈)
local notation "mid" => post m ps₅

/-- Outside the slice and slot arenas and the copied successor incidence,
the appended four-part packet memory agrees with the output of Part 5. -/
theorem Output.frame (run : Output B i X sel base positions blocks round cap m ps₅ ps₆ ps₇ ps₈ r)
    (live : round < blocks) (sites : X.positions ≤ positions) (room : endAddress L < 2^w)
    (x : ℕ) (tables : x < tab 1 ∨ finish sh h ≤ x)
    (copy : x < incidenceStart L next ∨ incidenceStart L next+6*actualCount sh ≤ x) : out x = mid x := by
  rw [post_append,run.postWidth]
  exact scheduled_frame B i X sel base positions blocks round I mid mid cap r ps₈ live sites room run.tables
    run.slotReports x tables copy

set_option maxHeartbeats 1200000 in
theorem Output.tail_inputs (run : Output B i X sel base positions blocks round cap m ps₅ ps₆ ps₇ ps₈ r)
    (live : round < blocks) (sites : X.positions ≤ positions) (room : endAddress L < 2^w) :
    TailInputs B i X base positions blocks round out := by
  have liveOld : old < (L).levels := by
    change (S.steps+1)*round+i.val < 1+(S.steps+1)*blocks
    have upper := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at upper
    have hi := i.isLt
    omega
  let level : Fin (L).levels := ⟨old,liveOld⟩
  have oldRoom := BlockLevelFit.shrink (w := w) B base.val positions blocks level rfl i X sites room
  have slotBefore : finish sh h ≤ levelStart L next := oldRoom.2.2.2.2.2.2.1.next
  have headerSize : levelHeaderWords L = 66 := rfl
  have cut : levelStart L old+66 ≤ tab 0 := by
    change levelStart L old+66 ≤ levelStart L old+66+6*slotCapacity L+0*tableWords L
    omega
  have order : tab 0 ≤ tab 1 :=
    (Nat.le_add_right _ _).trans (tableEnd_le_tableBase L old (show (0 : Fin 6) < 1 by decide))
  have nextStart : tab 1 ≤ incidenceStart L next :=
    (Nat.le_add_right _ _).trans ((tableEnd_le_nextLevel L old (1 : Fin 6)).trans (Nat.le_add_right _ _))
  have low (x : ℕ) (hx : x < tab 1) : out x = mid x :=
    run.frame live sites room x (.inl hx) (.inl (hx.trans_le nextStart))
  have oldHead (n : ℕ) (hn : n < levelHeaderWords L) : out (levelStart L old+n) = mid (levelStart L old+n) :=
    low _ ((Nat.add_lt_add_left (hn.trans_eq headerSize) _).trans_le (cut.trans order))
  have nextHead (n : ℕ) (hn : n < levelHeaderWords L) : out (levelStart L next+n) = mid (levelStart L next+n) :=
    run.frame live sites room _ (.inr (slotBefore.trans (Nat.le_add_right _ _))) (.inl (Nat.add_lt_add_left hn _))
  have cells := Window.lowCells (A := prog) L base (BlockProgram.layout_arity B ..).symm rfl
    ((levelStart_mono L (Nat.zero_le (L).levels)).trans_lt room)
  have floor := (levelStart_mono L (Nat.zero_le old)).trans ((Nat.le_add_right _ 66).trans (cut.trans order))
  have below : levelStart L old+60 < tab 0 := (Nat.add_lt_add_left (by decide : 60 < 66) _).trans_le cut
  exact ⟨run.residents.header.keep_below below (fun x hx => low x (hx.trans_le order)),
    run.residents.oldHeads.keep oldHead,run.residents.nextHeads.keep nextHead,
    (low _ (cells.1.trans_le floor)).trans run.residents.rows,
    (low _ (cells.2.trans_le floor)).trans run.residents.pitch⟩

end CompressorRecords.ScheduledShrink

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledFinish
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The output graph and final history records of a scheduled shrinking step

The selected geometry feeds the resident-directory builders, interval scans and
canonical slot copies. The three final publications then run in the memory
produced by those copies. Their endpoint is the exact last visit of the
shrinking substep, including all static rectangle subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledFinish

open BurstRAM Compression BlockPlanner DescriptorSpace SourceOnline
open ShrinkBlockInputs ShrinkOutput
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (base : Word w) (positions blocks round cap : ℕ)
local notation "prog" => BlockProgram.script B
local notation "space" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "P₀" => SourceOnline.Packet prog w
local notation "ord" => ShrinkForward.first B i round

/-- All six output and publication lists retain their actual native executions.
The metadata subgroup is a prefix of the three final publication groups. -/
structure Finish (input : Memory w) (a₅ a₆ a₇ a₈ ms tail : List P₀) (r : TablesRun w) : Prop where
  output : ScheduledShrink.Output B i X sel base positions blocks round cap input a₅ a₆ a₇ a₈ r
  published : ShrinkScheduledTail.Result B base positions blocks round cap i X
    (post input (((a₅++a₆)++a₇)++a₈)) ms tail
  group : Group prog space base cap (ord+36) (directoryRows space) input ((((a₅++a₆)++a₇)++a₈)++tail)
  length : 36 + ((((a₅++a₆)++a₇)++a₈)++tail).length = (BlockProgram.shrink B i).length

end CompressorRecords.ShrinkScheduledFinish

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The score packet group in the complete repeated block program

At the 22nd offset of each shrinking substep the actual ten visits clear both
accumulators, read the eight selected coordinates and publish the chosen bit.
The reports leave the same post-memory as the verified selected score run.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace SourceTransport PhaseRecipe Schedule
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "script₀" => BlockProgram.script B
local notation "O" => BlockProgram.arena B i.val 0
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

/-- Locates the ten score visits in the repeated block, directly after the term-record visits
and before placement uses the selected layout. -/
def window : Window script₀ (visits I) where
  before := (ShrinkTermOnline.window B i).before ++ termVisits B i O
  after := [SelectedPlan.placement I,SelectedPlan.roles I,SelectedPlan.clearChildren I,SelectedPlan.children I (a i)] ++
    (BlockProgram.shrink B i).drop (beforeSlices B (BlockProgram.geometry B) i O).length ++ BlockIndex.later B i
  block := by
    rw [(ShrinkTermOnline.window B i).block,visits_eq]
    simp only [ShrinkTermOnline.window,ShrinkTermOnline.remaining,SelectedPlan.visits,
      List.append_assoc,List.cons_append,List.nil_append]

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the four selected shrinking scans in the global block -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport ShrinkBlockInputs SelectedArena
open scoped Fin.CommRing Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "script₀" => BlockProgram.script B
local notation "I" => selectedInputs B (BlockProgram.geometry B) i (BlockProgram.arena B i.val 0)

/-- Locates the four placement, role, and child-directory visits immediately after the ten
scoring visits in the repeated shrink block. -/
def window : Window script₀ (tail I (a i)) where
  before := (BlockGroups.shrink B i 4).before ++
    ([SelectedPlan.clear I]++List.ofFn (SelectedPlan.axis I)++[SelectedPlan.compare I])
  after := (BlockGroups.shrink B i 4).after
  block := by
    let W : Window script₀ (SelectedPlan.visits I (a i)) := BlockGroups.shrink B i 4
    exact W.block.trans ((congrArg (fun ls => W.before ++ ls ++ W.after) (split (a:=a i) I)).trans (by simp only [List.append_assoc]; rfl))


open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedFinish (room_vals)

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the eleven dense shrinking visits in the repeated block

The level header and table-zero pointer are read in each packet's actual
input memory. The greedy pass and preceding dense workers preserve these
cells, the scheduler row count, and the pitch below the scratch allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBundlePackets

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (exponent i) (packingLaneBits (exponent i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (base : Word w) (positions blocks t : ℕ)
local notation "script₀" => BlockProgram.script B

/-- Chronological calendar ordinal of the first bundle packet in the indicated block repetition
and shrinking substep. -/
def startOrdinal := (script₀).initial.length+t*(script₀).block.length+(window B i).before.length

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermForward
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The certified term interval of the complete shrinking script

The raw reports of the actual gather and term verifier are retained as
two chronological packets. Both satisfy the online replay and clock
conditions. The selector's recipe reads the same published level header
after the gather writes its dense demand pairs.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs ShrinkInput ShrinkTermPackets
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ)
local notation "A" => BlockProgram.script B

/-- Combine a globally indexed term visit with its actual entry memory and the reports emitted
by its source run. -/
def packet (j : Stage) (raw : Memory w) (rs : List (Report w)) :
    SourceWalk.Packet (SourceOnline.Visit A w) w := ⟨globalVisit B i X T start s fuel j,raw,rs⟩

/-- The gather packet followed by the selector packet, starting the selector in the memory
produced by the gather reports. -/
def packetList (raw : Memory w) (gs ts : List (Report w)) :=
  [packet B i X T start s fuel .gather raw gs,packet B i X T start s fuel .select (after raw (eventLog gs)) ts]


end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Term selection in the chronological shrinking branch

The physical deterministic prefix preserves the level header through the
absolute-ID scatter. The two following packets use the same source logs
and selector tapes as the chosen branch, at the corresponding ordinals of
the tight directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkTermOnline

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkBlockInputs ShrinkTermPackets
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
variable (s : X.ShrinkSelection B.shrink) (fuel : ℕ) (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B

/-- The common third zero-based part in the twelve-group calendar. -/
abbrev partWindow : Window A (termVisits B i (BlockProgram.arena B i.val 0)) := BlockGroups.shrink B i 3

end CompressorRecords.ShrinkTermOnline

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Replay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic replay of the outer sum from binary branch tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords BurstRAM BranchSegments Algorithms.SubexponentialSAT
open scoped Classical
noncomputable section

variable {w : ℕ}
  {Q : Type}
  (P : BurstRAM.Program w Q)
  (fuel : ℕ)
  (st : Option (_root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (m : Memory w)

def reader : ChoiceReader (Paths P fuel st m) where
  encode p := pathCode p.val
  read b := do
    let (bs,t) ← ProgramEncoding.readRecords b
    let p ← admit P fuel st m bs
    return (p,t)
  read_iff b p t := by
    constructor
    · intro read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
      obtain ⟨⟨bs,rest⟩,hb,path,ad,eq⟩ := read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact (admit_iff P fuel st m bs path).mp ad ▸ ProgramEncoding.readRecords_sound hb
    · rintro rfl
      simp [pathCode, ProgramEncoding.readRecords_encodeList_append, (admit_iff P fuel st m p.val p).mpr rfl]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRoleMapLabels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Histogram exponents of a scheduled shrinking kernel

Every resident occurrence contributes its whole sequence of returned labels,
including repetitions. Counting these sequences in physical row order gives
the exponent of the corresponding entry in the common parameter alphabet.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkRole.MapWitness

open Compression Compression.PackingData Compression.ShrinkMotif NetworkKernel LocalHistory
open MotifGrid MotifBlocks MotifConversion CompressorRecords
open CompressorRecords.ShrinkSlots MapResidentRows
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness (names_eq)

variable {R : Type*} [CommRing R]

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
  (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
  (sel : X.ShrinkSelection B.shrink) (v : MapResidentRows.Site X)

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkRole.MapWitness.countsBase
variable (old : Placed (X.packingData.shrinkPlace (selectedLayout X B.shrink sel) ∘
    X.packingInputIso.site.symm) X.network.Half v)
  (parent : (X.shrinkNext B.shrink (S.shrink i) sel).network.Half v)

local notation "W" => B.shrinkPassWitnesses f hf i rfl X sel v old parent
local notation "side" => selectedLayout X B.shrink sel

set_option maxHeartbeats 2000000 in
-- Match the physical resident enumeration to the dependent witness product.
/-- The native label stream contributes the exact exponent, with all duplicate
labels from repeated base copies retained. -/
theorem emitted_count [DecidableEq (parameterData B.shrink).Entry]
    (x : (W).Choice) (label : (parameterData B.shrink).Entry) :
    (emitted B f hf i X sel v old parent x).count label = (W).exponents x (.inl label) := by
  rw [emitted, count_flatten, List.map_ofFn, List.sum_ofFn,
    exponent_count B f hf i X sel v old parent]
  exact Fintype.sum_equiv (rowEquiv X side v) _ _ (fun _ => rfl)

end PairSimulation.ShrinkRole.MapWitness

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running selected shrinking sites against chronological descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression BurstRAM CompressorRecords DescriptorSpace
open PairSimulation LocalHistory TraversalRows TraversalRoles NetworkKernel DyadicBudget ShrinkBlockInputs ShrinkMap ShrinkRole Filter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (hiddenQuery)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (hiddenQuery_poly)
open scoped Classical Fin.CommRing
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] Compression.PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] Compression.ShrinkEnergy.chosenLayout

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

def shrinkQuery (q : ShrinkQuery) := liftShrink (hiddenQuery B q.1,q.2)

theorem shrinkQuery_poly : Poly (shrinkQuery B) :=
  ((Easy.fst.poly.compose (hiddenQuery_poly B)).pair Easy.snd.poly).compose
    (show Poly liftShrink by unfold liftShrink; fun_prop)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseLeafProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the exact sparse count on a tape with an explicit search allowance -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Strip Staff Carry VPVNP Compression DyadicBudget TemplateArithmetic
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement Filter
open scoped Classical NumberField
noncomputable section

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

def decodedLeaf (A : ℕ) (run : Sweep → Rep) (read : Tally × Tally × Rep → Bits.Word)
    (q : CountQuery) : Bits.Word :=
  let v := q.1.1
  let n := q.1.2.1.length
  let L := (searchWidth (2*(4*stepSize B)) v).length
  let M := L*sites B (gridIndex B v)
  let w := A*(M+1)+n+2
  read (tally M,tally w,run (formulaSweep B v n w q.2.length q.1.2.2))

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


