-- Prove2me | Definitions.hex_cb.hex_9c.Def_OAIQ684E001
-- name    : OAIQ684E001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T16:24:18.8065+00:00
-- url     : https://prove2.me/theorems/cb9c67dc-4bae-58ab-a5f6-1dc2bdc6f584
-- title:
--   Definitions bundle OAIQ684E001 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1036 declarations of OpenAI's Lean: 536 definitions, 73 inductive types or structures, 15 instances and 412 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Carry.trek`, `OAI.Computability.IntegerMultiplication.Prog.options`, `OAI.Computability.IntegerMultiplication.SM.Action`, `OAI.Computability.IntegerMultiplication.SM.Action.first`, `OAI.Computability.IntegerMultiplication.SM.Action.perform`, `OAI.Computability.IntegerMultiplication.SM.Action.second`, `OAI.Computability.IntegerMultiplication.SM.Action.tag`, `OAI.Computability.IntegerMultiplication.SM.Config`, `OAI.Computability.IntegerMultiplication.SM.PC`, `OAI.Computability.IntegerMultiplication.SM.Rule`, `OAI.Computability.IntegerMultiplication.SM.advance`, `OAI.Computability.IntegerMultiplication.SM.display`, `OAI.Computability.IntegerMultiplication.SM.faithful`, `OAI.Computability.IntegerMultiplication.SM.origin`, `OAI.Computability.IntegerMultiplication.SM.perform`, `OAI.Computability.IntegerMultiplication.SM.toTM`, `OAI.Computability.IntegerMultiplication.SM.tops`, `OAI.Computability.MultitapeWeakETH.AgreesOn`, `OAI.Computability.MultitapeWeakETH.BitInterpreter.Control`, `OAI.Computability.MultitapeWeakETH.BitInterpreter.StateImage`, `OAI.Computability.MultitapeWeakETH.BlockHistory.previous`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.axis`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.column`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.mask`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.nextStage`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.prevStage`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.rows`, `OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence.vertices`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.Bank`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.Label`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.Snapshot`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.modify`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.ordinal`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.pack`, `OAI.Computability.MultitapeWeakETH.StackInterpreter.popBits`, `OAI.Computability.NearSquareRoot.Benes.Equation`, `OAI.Computability.NearSquareRoot.Benes.Key`, `OAI.Computability.NearSquareRoot.Benes.Labels`, `OAI.Computability.NearSquareRoot.Benes.RawTable`, `OAI.Computability.NearSquareRoot.Benes.amend` and 569 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `IntegerMultiplication_Carry_Accum`, `IntegerMultiplication_Prog_Compile`, `IntegerMultiplication_SM_Output`, `IntegerMultiplication_SM_Stack`, `MultitapeWeakETH_BitInterpreter`, `MultitapeWeakETH_Epoch`, `MultitapeWeakETH_Gluing`, `MultitapeWeakETH_IncidenceMemory`, `MultitapeWeakETH_InitialHeader`, `MultitapeWeakETH_InitialIncidence`, `MultitapeWeakETH_StackInterpreter`, `NearSquareRoot_CRTControlledBenes`, `NearSquareRoot_CRTControlledBenesCompiler`, `NearSquareRoot_CRTControlledBenesRaw`, `VPVNP_BitSlotIndex`, `VPVNP_BitSlotXor`, `VPVNP_CompressionSchedule`, `VPVNP_CompressionState`, `VPVNP_CompressionTemplates`, `VPVNP_CompressorBlockHeaderPlan`, `VPVNP_CompressorDescriptorHeads`, `VPVNP_CompressorDescriptorScalars`, `VPVNP_CompressorDescriptorSpace`, `VPVNP_CompressorFormulaRow`, `VPVNP_CompressorRecordGreedy`, `VPVNP_CompressorRecordsBlockPlanner`, `VPVNP_CompressorRecordsPhaseRecipe`, `VPVNP_CompressorRecordsRowRecipe`, `VPVNP_CompressorRecordsSchedule`, `VPVNP_ContractionClass`, `VPVNP_ContractionValue`, `VPVNP_DegreeRefresh`, `VPVNP_DegreeRefreshActualStep`, `VPVNP_DegreeRefreshCosts`, `VPVNP_DegreeRefreshKernel`, `VPVNP_DegreeRefreshMotif`, `VPVNP_DegreeRefreshSupply`, `VPVNP_DegreeRefreshTopology`, `VPVNP_FlatteningBlockRank`, `VPVNP_FlatteningKronecker`, `VPVNP_FlatteningWires`, `VPVNP_GraphConnectivity`, `VPVNP_GraphRounding`, `VPVNP_LayerWalk`, `VPVNP_LiveStageLink`, `VPVNP_LiveStageLinkRun`, `VPVNP_MotifAdmission`, `VPVNP_MotifBase`, `VPVNP_MotifBlocks`, `VPVNP_MotifConversion`, `VPVNP_MotifDemandPadding`, `VPVNP_MotifGrid`, `VPVNP_MotifIntegralWires`, `VPVNP_MotifLocalSelectors`, `VPVNP_MotifParameters`, `VPVNP_MotifPayload`, `VPVNP_MotifPayloadIdentity`, `VPVNP_MotifPowerExpansion`, `VPVNP_MotifSelector`, `VPVNP_MotifWidths`, `VPVNP_NetworkHalfIso`, `VPVNP_NetworkIso`, `VPVNP_NetworkKernel`, `VPVNP_Normalization`, `VPVNP_PackedShrinkStep`, `VPVNP_PackingLanes`, `VPVNP_PlacedTensor`, `VPVNP_PrimedCounterGuessWord`, `VPVNP_PrimedStackRAMCode`, `VPVNP_RAMExecution`, `VPVNP_RAMMemory`, `VPVNP_RAMPrivateLog`, `VPVNP_RAMProgram`, `VPVNP_RAMSerialization`, `VPVNP_RAMTapeAddressLogControl`, `VPVNP_RAMTapeAddressLogStore`, `VPVNP_RAMTapeDivision`, `VPVNP_RAMTapeDivisionCore`, `VPVNP_RAMTapeDivisionForward`, `VPVNP_RAMTapeDivisionInit`, `VPVNP_RAMTapeDivisionRestore`, `VPVNP_RAMTapeISAComparison`, `VPVNP_RAMTapeISADispatch`, `VPVNP_RAMTapeISAOperand`, `VPVNP_RAMTapeISAPorts`, `VPVNP_RAMTapeISAPrepare`, `VPVNP_RAMTapeISASemantics`, `VPVNP_RAMTapePrivateISABank`, `VPVNP_RAMTapePrivateISAKernels`, `VPVNP_RAMTapePrivateISALoad`, `VPVNP_RAMTapePrivateISAStore`, `VPVNP_RAMTapeStackLift`, `VPVNP_RAMTapeStacks`, `VPVNP_RAMTapeWord`, `VPVNP_RAMTapeWordComparison`, `VPVNP_RAMTapeWordDivision`, `VPVNP_RAMTapeWordISA`, `VPVNP_RAMTapeWordISAClear`, `VPVNP_RAMTapeWordISAStage`, `VPVNP_RAMTapeWordMul`, `VPVNP_RAMTapeWordMulValue`, `VPVNP_RAMTapeWordOperands`, `VPVNP_RAMTapeWordScan`, `VPVNP_RAMTapeWordShift`, `VPVNP_RAMTapeWordShiftBorrow`, `VPVNP_RAMTapeWordShiftControl`, `VPVNP_RAMTapeWordShiftMove`, `VPVNP_RAMTapeWordShiftValue`, `VPVNP_RAMTapeWordSimple`, `VPVNP_RAMTapeWordSlice`, `VPVNP_RAMUniform`, `VPVNP_RAMWordBits`, `VPVNP_RAMWordBounds`, `VPVNP_RegularArcGraph`, `VPVNP_RegularizedMotifs`, `VPVNP_ShrinkConversion`, `VPVNP_ShrinkEnergy`, `VPVNP_ShrinkLayout`, `VPVNP_ShrinkLocalMaps`, `VPVNP_ShrinkMotif`, `VPVNP_ShrinkMotifGraph`, `VPVNP_ShrinkPayload`, `VPVNP_ShrinkRoles`, `VPVNP_ShrinkStateInput`, `VPVNP_ShrinkStateOutput`, `VPVNP_ShrinkStatePass`, `VPVNP_ShrinkStep`, `VPVNP_ShrinkSupplyLocal`, `VPVNP_ShrinkSupplyReadout`, `VPVNP_SlotBitCounts`, `VPVNP_SlotBundleCount`, `VPVNP_SlotBundleNumbering`, `VPVNP_SlotDemandEnergy`, `VPVNP_SlotDemandKernel`, `VPVNP_SlotDemandLocal`, `VPVNP_SlotGraph`, `VPVNP_SlotGreedyScan`, `VPVNP_SlotIdentifierOrder`, `VPVNP_SlotIncidence`, `VPVNP_SlotOtherEnd`, `VPVNP_SlotPacking`, `VPVNP_SlotRegularization`, `VPVNP_SlotSeparation`, `VPVNP_SlotSubdivision`, `VPVNP_SlotTranslation`, `VPVNP_SpectralLocalizationCone`, `VPVNP_SpectralLocalizationRational`, `VPVNP_StarContraction`, `VPVNP_StarEmbedding`, `VPVNP_StarTensor`, `VPVNP_StructuredStacks`, `VPVNP_SubpartyEmbedding`, `VPVNP_SubpartyNormalization`, `VPVNP_SurvivingSlots`, `VPVNP_TensorDistributivity`, `VPVNP_TensorFlattening`, `VPVNP_TensorFlatteningPoint`, `VPVNP_TensorFlatteningSum`, `VPVNP_TensorRestriction`, `VPVNP_TensorRestrictionSemiring`, `VPVNP_TensorRestrictionSpectrum`, `VPVNP_TensorUnitLaws`, `VPVNP_WalkEnergy`, `VPVNP_WidthRounding`, `VPVNP_WireSpectrum`, `VPVNP_WireTensor`.
--
--   **Imports.** It imports the published bundle `Def_OAIIntMulTapeModel`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E003` and `OAIQ684E004`.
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
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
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
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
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
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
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
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel

section
-- module Solutions.OAIQ684.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_SM_Stack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace SM
variable {A Q I : Type}

structure Config (A Q I : Type) where
  pc : Q
  stack : I → List A

inductive Action (A : Type)
  | push (a : A)
  | pop
  | skip

namespace Action
variable (act : Action A)

def perform (s : List A) : List A :=
  match act with
  | push a => a::s
  | pop => s.tail
  | skip => s
end Action

abbrev Rule (A Q I : Type) :=
  Q → (I → Option A) → Option (Q × (I → Action A))

def tops (x : Config A Q I) : I → Option A := fun i => (x.stack i).head?

def perform (x : Config A Q I) (y : Q × (I → Action A)) : Config A Q I :=
  ⟨y.1, fun i => (y.2 i).perform (x.stack i)⟩

def advance (m : Rule A Q I) (x : Config A Q I) : Option (Config A Q I) :=
  (m x.pc (tops x)).map (perform x)

/-!
## Simulation on tapes

Represent a stack with symbols A by symbols Option A, with the top under the head
and the rest to the right, everywhere else blank. Arbitrary absolute position.
-/

open TM (Tape)

def display (s : List A) : ℤ → Option A
  | .ofNat n => s[n]?
  | .negSucc _ => none

def faithful (s : I → List A) (T : I → Tape (Option A)) : Prop :=
  ∀ i, (T i).view = display (s i)

@[simp]
theorem display_top (s : List A) : display s 0 = s.head? := by
  cases s <;> rfl

@[simp]
theorem display_empty : display ([] : List A) = fun _ => none := by
  funext i
  cases i <;> simp [display]

namespace Action
variable (act : Action A)

def first (top : Option A) : Option A × TM.Move :=
  match act with
  | push _ => (top, .left)
  | pop =>
    match top with
    | none => (none, .stay)
    | some _ => (none, .right)
  | skip => (top, .stay)

def second (top : Option A) : Option A × TM.Move :=
  match act with
  | push a => (some a, .stay)
  | _ => (top, .stay)

end Action

/-- At the intermediate PC retain the tuple with the destination PC and all actions. -/
abbrev PC (A Q I : Type) := Sum Q (Q × (I → Action A))

def toTM (m : Rule A Q I) : TM.Rule (Option A) (PC A Q I) I
  | .inl pc, top => (m pc top).map
      fun y => (.inr y, fun i => (y.2 i).first (top i))
  | .inr y, top => some (.inl y.1, fun i => (y.2 i).second (top i))

end SM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Carry_Accum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
variable {A X Y:Type}
def trek (f : A × X × Y → X) (v : List Y × A × X) :=
  v.1.foldl (fun x y=> f (v.2.1,x,y)) v.2.2

end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_SM_Output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Simulation with a fresh, absolutely addressed output tape. This allows us to combine
algorithms entirely in the stack model. -/

namespace SM
variable {A Q I : Type}

namespace Action
def tag : Action A → Option (Option A)
  | .skip => none
  | .pop => some none
  | .push a => some (some a)

instance instFinite [Finite A] : Finite (Action A) := Finite.of_injective tag (by
  intro a b
  cases a <;> cases b <;> simp [tag])
end Action

open TM (Tape)

variable [DecidableEq I] {k : I} {m : TM.Rule (Option A) Q I}


def origin (q : Q) (i : I) (s : List A) : Config A Q I :=
  ⟨q, fun j => if j=i then s else []⟩

end SM

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Prog_Compile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Prog

variable {A : Type} [Fintype A]

noncomputable def options : List (Option A) := Finset.univ.toList

@[simp]
theorem mem_options (o : Option A) : o ∈ options := by simp [options]

end Prog

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMExecution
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

/-- A width-`w` RAM word, represented by a natural number strictly below `2^w`. -/
abbrev Word (w : ℕ) := Fin (2 ^ w)
/-- External RAM storing a width-`w` word at each natural-number address. -/
abbrev Memory (w : ℕ) := ℕ → Word w

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMProgram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary programs for the burst RAM

A fixed finite instruction table and finite public constants specify the private
word computation of a call in Lemma 10.1. Register operands and instruction
destinations are bounded indices into the fixed machine. Private and external
addresses are full words. Private memory and registers start at zero on each
call, while the persistent input is separately available to its instructions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

open VPVNP.BurstRAM

/-- Arithmetic uses reduction modulo the word modulus. Division and remainder
use Lean's natural-number conventions on a zero divisor. Shifts by at least
the word width have value zero. -/
inductive BinaryOp where
  | add | sub | mul | div | mod | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
  deriving DecidableEq

variable {w p r k : ℕ}

/-- Evaluate a binary arithmetic or bitwise opcode on width-w words. Arithmetic results are
word-sized, and a shift by at least the word width yields zero. -/
def BinaryOp.eval : BinaryOp → Word w → Word w → Word w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => Fin.ofNat _ (x.val / y.val)
  | .mod, x, y => Fin.ofNat _ (x.val % y.val)
  | .bitAnd, x, y => Fin.ofNat _ (x.val &&& y.val)
  | .bitOr, x, y => Fin.ofNat _ (x.val ||| y.val)
  | .bitXor, x, y => Fin.ofNat _ (x.val ^^^ y.val)
  | .shiftLeft, x, y => if y.val < w then Fin.ofNat _ (x.val <<< y.val) else 0
  | .shiftRight, x, y => if y.val < w then Fin.ofNat _ (x.val >>> y.val) else 0

/-- Each instruction has constant arity. The conditional tests and branch
choices designate two program counters; every other continuing instruction
designates one. -/
inductive Instr (w p r k : ℕ) where
  | constant (dst : Fin r) (value : Word w) (next : Fin p)
  | publicWord (dst : Fin r) (index : Fin k) (next : Fin p)
  | stateWord (dst : Fin r) (next : Fin p)
  | copy (dst src : Fin r) (next : Fin p)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r) (next : Fin p)
  | loadPrivate (dst addr : Fin r) (next : Fin p)
  | storePrivate (addr src : Fin r) (next : Fin p)
  | jumpEq (lhs rhs : Fin r) (yes no : Fin p)
  | jumpLt (lhs rhs : Fin r) (yes no : Fin p)
  | choose (yes no : Fin p)
  | readExternal (dst addr : Fin r) (next : Fin p)
  | writeExternal (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq

/-- Finite instruction table for a burst RAM call, with an entry counter and an indexed table
of public operand words. -/
structure Machine (w p r k : ℕ) where
  /-- Program counter at which every fresh call starts. -/
  entry : Fin p
  /-- Instruction fetched at each of the machine’s finite program counters. -/
  code : Fin p → Instr w p r k
  /-- Public operand words addressed by the machine’s public-word load instructions. -/
  publicData : Fin k → Word w

/-- Private RAM state within one call, consisting of its program counter, persistent input
word, registers, and addressable private memory. -/
structure Config (w p r : ℕ) where
  /-- Program counter used to fetch the next instruction. -/
  pc : Fin p
  /-- Incoming persistent state word available to state-word loads during the call. -/
  persistent : Word w
  /-- Private word stored in each of the call’s registers. -/
  reg : Fin r → Word w
  /-- Private word memory indexed by a word address and initialized to zero at call entry. -/
  privateMem : Word w → Word w

/-- Write a value to the destination register and advance to the given program counter. -/
def Config.put (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) : Config w p r :=
  { c with pc := next, reg := Function.update c.reg dst v }

/-- Write a word at a private-memory address and advance to the given program counter. -/
def Config.store (c : Config w p r) (next : Fin p) (addr v : Word w) : Config w p r :=
  { c with pc := next, privateMem := Function.update c.privateMem addr v }

@[simp] theorem Config.put_same (c : Config w p r) (next : Fin p) (dst : Fin r) (v : Word w) :
    (c.put next dst v).reg dst = v := by simp [Config.put]

@[simp] theorem Config.store_same (c : Config w p r) (next : Fin p) (a v : Word w) :
    (c.store next a v).privateMem a = v := by simp [Config.store]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMPrivateLog
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear-scan private memory

A fresh call has an empty list of writes. Storing a word conses an address and
value, while loading scans from the head and defaults to zero. A write to a
previously used address therefore supersedes its older entries. Each scan
compares full words without ever iterating up to a supplied address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C D : Type*}

namespace PrivateRAM

variable {p r k : ℕ}

/-- A newest-first list of private address-value writes. Looking up the first matching address
recovers its latest word. -/
abbrev WriteLog (w : ℕ) := List (Word w × Word w)

/-- A scan returns the newest value and a charge for testing the list, reading
the address, comparing it, and either advancing or copying the value. -/
def WriteLog.scan : WriteLog w → Word w → Word w × ℕ
  | [], _ => (0, 1)
  | (key, v) :: rest, a =>
    if a = key then (v, 4)
    else let t := scan rest a; (t.1, 4 + t.2)

/-- The total memory function represented by the log. -/
def WriteLog.memory (log : WriteLog w) (a : Word w) : Word w := (WriteLog.scan log a).1

@[simp] theorem WriteLog.memory_nil : WriteLog.memory ([] : WriteLog w) = fun _ => 0 := rfl

end PrivateRAM
end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeStacks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary bit-stack instructions

A stack step changes at most one bit. All unbounded data belong to the stacks.
The named control can inspect a popped bit, including the empty-stack case.
Binary choices preserve their two branch slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- One finite-control instruction acting on a named stack bank. -/
inductive StackOp (K Q : Type*) where
  | push (k : K) (b : Bool) (next : Q)
  | pop (k : K) (next : Option Bool → Q)
  | goto (next : Q)
  | choose (low high : Q)
  | halt (accept : Bool)

/-- Instruction table for the bit-stack machine. -/
abbrev StackCode (K Q : Type*) := Q → StackOp K Q
/-- A bit list for each named stack, with its top at the head. -/
abbrev Stacks (K : Type*) := K → List Bool

variable {K Q : Type*} [DecidableEq K]

/-- A single deterministic, continuing instruction. The stored pop
continuation branches on its actual symbol. -/
inductive StackStep (code : StackCode K Q) : Q → Stacks K → Q → Stacks K → Prop
  | push {q s k b q'} (h : code q = .push k b q') :
      StackStep code q s q' (Function.update s k (b :: s k))
  | pop {q s k f} (h : code q = .pop k f) :
      StackStep code q s (f (s k).head?) (Function.update s k (s k).tail)
  | goto {q s q'} (h : code q = .goto q') : StackStep code q s q' s

/-- A deterministic sequence of exactly the given number of stack instructions. -/
inductive StackRuns (code : StackCode K Q) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q s) : StackRuns code 0 q s q s
  | cons {q s q' s' t u n} :
      StackStep code q s q' s' → StackRuns code n q' s' t u →
      StackRuns code (n + 1) q s t u

theorem StackRuns.trans {code : StackCode K Q} {a b q s q' s' t u}
    (h₁ : StackRuns code a q s q' s') (h₂ : StackRuns code b q' s' t u) :
    StackRuns code (a + b) q s t u := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using StackRuns.cons hs (ih h₂)

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMMemory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory checks in the distributed RAM transcript

In Lemma 10.1, the guessed values of external reads are checked using only the
previous record in address-sorted order. Initialization records are writes.
The chronological semantics below leaves memory unchanged on a read, and
checks the guessed value against the actual current memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

/-- Memory transcript operation, distinguished as a header initialization, an external read or
an external write. -/
inductive Kind where
  | init | read | write
  deriving DecidableEq

/-- Nonempty five-word records. Padding is represented by `none`. -/
structure Record (Word : Type*) where
  /-- Operation that produced this record, used to give header initialization priority over
  later probes. -/
  kind : Kind
  /-- External address to which this initialization or probe refers. -/
  address : ℕ
  /-- Word installed by an initialization or write, or the value claimed by a read. -/
  value : Word
  /-- Cumulative cost at the start of the issuing call. Initialization records use their own
  address in this timestamp field. -/
  startCost : ℕ
  /-- Probe index within its issuing call, used with the start cost to order probes
  chronologically. -/
  ordinal : ℕ
  deriving DecidableEq

end RAMMemory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMWordBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word bounds for burst RAM records

The address of a probe is already a word. Its starting cost and ordinal are
bounded by the total cost of the calls, including the one unit charged per
call. Initialization at site `a` uses `a` for both address and timestamp.
These bounds hold throughout every permutation of the padded input blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- All three natural-valued fields of an occupied record fit in words. -/
def RecordFitsWord (r : Record (Word w)) : Prop :=
  r.address < 2 ^ w ∧ r.startCost < 2 ^ w ∧ r.ordinal < 2 ^ w

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMSerialization
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary messages of the RAM transcript

Lemma 10.1 sends an eight-word successor message and a block of `4H`
five-word records at each cross-site sorting layer. Each word occupies exactly
`w` bits in little-endian order. The parsers below decode fixed-size fields and
check the input against the canonical encoding. This rejects unknown tags,
nonzero padding, and nonzero state fields for halted calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMMemory

/-- Least significant bit first. -/
def wordBits (w : ℕ) : Word w ≃ (Fin w → Bool) :=
  finFunctionFinEquiv.symm.trans ((Equiv.refl _).arrowCongr finTwoEquiv)

variable {w k : ℕ}

/-- Natural-valued records from the trace, with their word range enforced
for all three counter/address fields. -/
structure WordRecord (w : ℕ) where
  /-- Whether this serialized record describes initialization, an external read, or an external
  write. -/
  kind : Kind
  /-- External word address of the recorded initialization or probe. -/
  address : Word w
  /-- Word initialized, returned by a read, or supplied to a write. -/
  value : Word w
  /-- Word-sized start-cost field used with the ordinal to order probes from the same address. -/
  startCost : Word w
  /-- Word-sized ordinal giving a probe’s position among the external accesses in its call. -/
  ordinal : Word w
  deriving DecidableEq

/-- Widen the address, start cost, and ordinal to natural numbers to obtain the memory record
used by the ordering and read checks. -/
def WordRecord.record (r : WordRecord w) : Record (Word w) :=
  ⟨r.kind, r.address.val, r.value, r.startCost.val, r.ordinal.val⟩

/-- Convert a memory record to word fields using bounds on its address, start cost, and
ordinal. -/
def WordRecord.ofRecord (r : Record (Word w))
    (h : RecordFitsWord r) : WordRecord w :=
  ⟨r.kind, ⟨r.address, h.1⟩, r.value, ⟨r.startCost, h.2.1⟩, ⟨r.ordinal, h.2.2⟩⟩

@[simp] theorem WordRecord.ofRecord_record (r : Record (Word w)) (h) :
    (WordRecord.ofRecord r h).record = r := rfl

end RAMSerialization

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMWordBits
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading one RAM word from a bit stream

The private choices for a reported RAM call contain fixed-width read answers.
They use the same least-significant-bit-first encoding as the shared messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ}

/-- The `w` consecutive bits of a word, in increasing order of significance. -/
def wordBits (a : Word w) : List Bool := List.ofFn (RAMSerialization.wordBits w a)

@[simp] theorem length_wordBits (a : Word w) : (wordBits a).length = w :=
  List.length_ofFn

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogControl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite bit-stack control for a private RAM write log

Parallel streams store the newest-first addresses, values, and one occupancy
bit per entry. The query stack itself sets the word width. Even width zero
therefore permits distinct entries. Bits visited during lookup are saved and
restored before return.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- Stack labels for a private write-log lookup, including the address, result, three log
streams, and five restoration stacks. -/
inductive Port where
  | query | out | keys | values | occupied | keySave | valueSave | querySave | countSave | resultSave
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

/-- Contents of the lookup stacks, with parallel streams for addresses, written values, and
entry marks. -/
structure Bank where
  /-- Bits of the query address. Its length determines how many bits to read per log word. -/
  q : List Bool
  /-- Output stack onto which the lookup restores the selected value. -/
  o : List Bool
  /-- Address words of the private write log in newest-first order. -/
  ks : List Bool
  /-- Written values in the same entry order as the address stream. -/
  vs : List Bool
  /-- One occupancy mark per log entry, including entries with zero-width words. -/
  marks : List Bool
  /-- Address bits saved in reverse order during the lookup. -/
  sk : List Bool
  /-- Written-value bits saved for restoration after the scan. -/
  sv : List Bool
  /-- Query bits temporarily removed while comparing an address. -/
  sq : List Bool
  /-- Occupancy marks removed from entries already visited. -/
  sm : List Bool
  /-- Bits of the selected value staged for transfer to the output. -/
  so : List Bool

/-- Select the bit stack of a lookup bank by its port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .query => s.q
  | .out => s.o
  | .keys => s.ks
  | .values => s.vs
  | .occupied => s.marks
  | .keySave => s.sk
  | .valueSave => s.sv
  | .querySave => s.sq
  | .countSave => s.sm
  | .resultSave => s.so

/-- Replace the bit stack at one lookup port. -/
def Bank.set (s : Bank) (p : Port) (x : List Bool) : Bank :=
  match p with
  | .query => {s with q := x}
  | .out => {s with o := x}
  | .keys => {s with ks := x}
  | .values => {s with vs := x}
  | .occupied => {s with marks := x}
  | .keySave => {s with sk := x}
  | .valueSave => {s with sv := x}
  | .querySave => {s with sq := x}
  | .countSave => {s with sm := x}
  | .resultSave => {s with so := x}

@[simp] theorem Bank.update_stacks (s : Bank) (p : Port) (x : List Bool) :
    Function.update s.stacks p x = (s.set p x).stacks := by
  funext k
  cases p <;> cases k <;> rfl

variable {w : ℕ}

/-- Store every key in increasing order of bit significance. -/
def keys (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.1

/-- Concatenate the bit encodings of the written values in log order. -/
def values (log : WriteLog w) : List Bool := log.flatMap fun e => wordBits e.2

/-- The common rewind loop specializes to each saved stream. -/
inductive Rewind where
  | query | keys | values | marks | result
  deriving DecidableEq

instance instFintypeRewind : Fintype Rewind := derive_fintype% _

/-- Finite lookup control for comparing keys, selecting a value or zero, and restoring the
scanned stacks. -/
inductive State where
  | record | saveMark
  | key (eq : Bool) | saveQ (eq b : Bool) | getK (eq b : Bool) | saveK (eq bit : Bool)
  | value (hit : Bool) | putQ (hit b : Bool) | getV (hit : Bool) | saveV (hit bit : Bool)
  | copyV (bit : Bool)
  | zero | saveZeroQ (bit : Bool) | emitZero
  | rewind (phase : Rewind) | put (phase : Rewind) (bit : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Scratch port holding the reversed bits for the current restoration pass. -/
def Rewind.src : Rewind → Port
  | .query => .querySave | .keys => .keySave | .values => .valueSave
  | .marks => .countSave | .result => .resultSave

/-- Port that receives the bits restored in the current pass. -/
def Rewind.dst : Rewind → Port
  | .query => .query | .keys => .keys | .values => .values
  | .marks => .occupied | .result => .out

/-- Advance through restoration of the query, keys, values, occupancy marks, and result, then
finish. -/
def Rewind.next : Rewind → State
  | .query => .rewind .keys | .keys => .rewind .values | .values => .rewind .marks
  | .marks => .rewind .result | .result => .done

/-- A load stops at the first matching full word. The key and value scans
both have width determined by the query, independently of its numeric value. -/
def loadCode : StackCode Port State
  | .record => .pop .occupied fun | none => .zero | some true => .saveMark | some false => .reject
  | .saveMark => .push .countSave true (.key true)
  | .key eq => .pop .query fun | none => .value eq | some b => .saveQ eq b
  | .saveQ eq b => .push .querySave b (.getK eq b)
  | .getK eq b => .pop .keys fun | none => .reject | some d => .saveK (eq && (b == d)) d
  | .saveK eq d => .push .keySave d (.key eq)
  | .value hit => .pop .querySave fun
    | none => if hit then .rewind .keys else .record
    | some b => .putQ hit b
  | .putQ hit b => .push .query b (.getV hit)
  | .getV hit => .pop .values fun | none => .reject | some v => .saveV hit v
  | .saveV hit v => .push .valueSave v (if hit then .copyV v else .value false)
  | .copyV v => .push .resultSave v (.value true)
  | .zero => .pop .query fun | none => .rewind .query | some b => .saveZeroQ b
  | .saveZeroQ b => .push .querySave b .emitZero
  | .emitZero => .push .resultSave false .zero
  | .rewind phase => .pop phase.src fun | none => phase.next | some b => .put phase b
  | .put phase b => .push phase.dst b (.rewind phase)
  | .done => .halt true
  | .reject => .halt false

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeStackLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing a stack routine in a larger machine

Stack labels may be renamed into any disjoint set of ports. Control labels
may name states of the caller. Deterministic executions can be installed even
when a terminal state of the subroutine is used as a continuation by the caller.
Only the installed stacks can change during such an execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

/-- Relabel the stack and control references of an instruction, preserving its operation and
its halt verdict. -/
@[simp] def StackOp.rename (ports : K → L) (labels : Q → R) : StackOp K Q → StackOp L R
  | .push k b q => .push (ports k) b (labels q)
  | .pop k f => .pop (ports k) (labels ∘ f)
  | .goto q => .goto (labels q)
  | .choose a b => .choose (labels a) (labels b)
  | .halt b => .halt b

/-- A source `halt` can be a return boundary for the linked machine. -/
@[simp] def StackOp.returns : StackOp K Q → Bool
  | .halt _ => true
  | _ => false

/-- Replace the stacks at installed ports and retain the ambient values at all
other labels. The injection hypothesis is used in the restriction theorems. -/
noncomputable def installStacks (ports : K → L) (base : Stacks L) (small : Stacks K) : Stacks L :=
  fun l => open Classical in if h : ∃ k, ports k = l then small h.choose else base l

@[simp] theorem installStacks_at {ports : K → L} (hp : Function.Injective ports)
    (base : Stacks L) (small : Stacks K) (k : K) :
    installStacks ports base small (ports k) = small k := by
  unfold installStacks
  split
  · rename_i h
    rw [hp h.choose_spec]
  · rename_i h
    exact (h ⟨k, rfl⟩).elim

end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StructuredStacks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Structured finite-control programs for bit stacks

The local validator in §10 performs nested scans, branches and calls. Each routine
has one normal return and may also halt with acceptance or rejection. Linking a
return to the next instruction introduces no extra machine step. All constructions
on finite controls use only finite sums and individual new labels.

The continuation semantics counts accepting paths with a fixed remaining step budget.
It permits exact accounting through a call even when the callee makes binary choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A control label is local to this routine. `none` in an instruction's continuation
returns to the caller, while a halt ends the entire execution. -/
structure Routine (K Q : Type*) where
  /-- The local control label at which an invocation of the routine begins. -/
  entry : Q
  /-- The stack instruction at each local control label, using an absent successor to return to
  the caller. -/
  code : Q → StackOp K (Option Q)

namespace Routine

variable {K Q R M : Type*}

/-- Install a routine's control into its caller, redirecting normal returns. -/
def install (r : Routine K Q) (label : Q → R) (resume : Option R) (q : Q) :
    StackOp K (Option R) :=
  (r.code q).rename id (Option.elim · resume (some ∘ label))

/-- Returns normally in one instruction, preserving the stack bank. -/
def ret : Routine K Unit := ⟨(), fun _ => .goto none⟩

/-- Run both routines, returning normally only when the second does. -/
def followedBy (a : Routine K Q) (b : Routine K R) : Routine K (Q ⊕ R) :=
  ⟨.inl a.entry, Sum.elim (a.install Sum.inl (some (.inr b.entry))) (b.install Sum.inr none)⟩

end Routine
end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPorts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack bank and returning routines for fixed RAM instruction tables

The program counter is in finite control. Registers, the persistent word and
public words have distinct stack labels. The three stored private-log streams
share the address-log convention. Work ports 14 and 15 serve as scratch for
operand copies, independently of the arithmetic and address-log routines.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- A finite control packaged with its entry, so separately typed opcode
routines can form a single fixed program by sequencing. -/
structure FiniteRoutine (K : Type) where
  /-- Finite control-state type of the returning stack routine. -/
  State : Type
  [finiteState : Fintype State]
  /-- Stack routine on the specified ports and finite control states. -/
  body : Routine K State

attribute [instance] FiniteRoutine.finiteState

namespace FiniteRoutine

variable {K L Q : Type}

/-- Package a returning stack routine with its finite control-state type. -/
def ofRoutine [Fintype Q] (r : Routine K Q) : FiniteRoutine K := ⟨Q, r⟩

/-- Sequence two finite routines so the return from the first enters the second. -/
def followedBy (a b : FiniteRoutine K) : FiniteRoutine K := ofRoutine (a.body.followedBy b.body)

/-- The finite routine that immediately returns. -/
def ret : FiniteRoutine K := ofRoutine Routine.ret

/-- Redirect the normal halts of a finite subprogram into the caller. Rejection
remains a rejecting halt. No extra step is charged for a normal return. -/
def ofStackCode [Fintype Q] (src : StackCode K Q) (ports : K → L) (entry : Q)
    (normal : Q → Bool) : FiniteRoutine L := ofRoutine {
  entry := entry
  code := fun q => if normal q then .goto none else
    (src q).rename ports (fun j => if normal j then none else some j) }

end FiniteRoutine

namespace ISA

open BurstRAM PrivateRAM

/-- Architectural, public, persistent, scratch, and private write-log stack labels for a fixed
instruction table. -/
inductive Port (r k : ℕ) where
  | reg (i : Fin r) | pub (i : Fin k) | persistent | work (i : Fin 16) | logPort (i : AddressLog.Port)
  deriving DecidableEq, Fintype

variable {r k w p : ℕ}

/-- Encode a private write log by its keys, values, and occupancy marks, with the other log
ports empty. -/
def logStacks (log : WriteLog w) : Stacks AddressLog.Port
  | .keys => AddressLog.keys log
  | .values => AddressLog.values log
  | .occupied => List.replicate log.length true
  | _ => []

/-- Between instructions, every work stack and address-log scratch stack is
empty. The architectural bank is independent of the program-counter label. -/
def bank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    Stacks (Port r k)
  | .reg i => wordBits (reg i)
  | .pub i => wordBits (pub i)
  | .persistent => wordBits persistent
  | .work _ => []
  | .logPort i => logStacks log i

end ISA
end RAMTape

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Little-endian bit scans for the word RAM

A word occupies one stack cell per bit. The elementary binary transducers
scan two equal-length stacks from low to high, remembering one carry or
borrow bit in their finite control. The final carry or borrow certifies the
arithmetic even when the result wraps around.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Unsigned value of a little-endian list of bits, with the empty list representing zero. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: xs => b.toNat + 2 * value xs

theorem value_lt (xs : List Bool) : value xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    cases b <;> simp only [value, Bool.toNat_true, Bool.toNat_false, List.length_cons, pow_succ] <;> omega

theorem value_ofFn (w : ℕ) (d : Fin w → Bool) :
    value (List.ofFn d) = ∑ i, (d i).toNat * 2 ^ i.val := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    rw [List.ofFn_succ, value, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← Nat.mul_assoc,
      ← Finset.sum_mul]
    rw [Nat.mul_comm]

theorem value_wordBits {w : ℕ} (a : BurstRAM.Word w) : value (BurstRAM.wordBits a) = a.val := by
  let d := RAMSerialization.wordBits w a
  have he : ((RAMSerialization.wordBits w).symm d).val =
      ∑ i, (finTwoEquiv.symm (d i)).val * 2 ^ i.val := finFunctionFinEquiv_apply _
  have hd (i : Fin w) : (finTwoEquiv.symm (d i)).val = (d i).toNat := by cases d i <;> rfl
  rw [show (RAMSerialization.wordBits w).symm d = a from Equiv.symm_apply_apply _ _] at he
  simpa only [BurstRAM.wordBits, value_ofFn, hd] using he.symm

theorem eq_of_length_value {xs ys : List Bool} (hlen : xs.length = ys.length)
    (hval : value xs = value ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons b xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons d ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases b <;> cases d <;> simp only [value, Bool.toNat_true, Bool.toNat_false] at hval <;>
        first | exact congrArg (_ :: ·) (ih hlen (by omega)) | omega

/-- A synchronous transducer. When the inputs are equally long it reads one
bit from each stack per emitted bit and leaves its final control state. -/
def scan (step : Bool → Bool → Bool → Bool × Bool) : Bool → List Bool → List Bool → List Bool × Bool
  | c, b :: bs, d :: ds =>
    let (out, next) := step c b d
    let (rest, final) := scan step next bs ds
    (out :: rest, final)
  | c, _, _ => ([], c)

theorem length_scan (step : Bool → Bool → Bool → Bool × Bool) (c : Bool) (x y : List Bool)
    (hlen : x.length = y.length) : (scan step c x y).1.length = x.length := by
  induction x generalizing c y with
  | nil => rfl
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds => simp [scan, ih _ _ (Nat.succ.inj hlen)]

/-- Compute the sum bit and outgoing carry for two operand bits and an incoming carry. -/
def addBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (b && d) || (c && (b ^^ d)))

/-- Compute the difference bit and outgoing borrow for two operand bits and an incoming borrow. -/
def subBit (c b d : Bool) : Bool × Bool :=
  ((b ^^ d) ^^ c, (!b && d) || (c && !(b ^^ d)))

/-- Scan paired little-endian bits with a carry and return the sum bits and final carry when
either input ends. -/
abbrev addScan := scan addBit
/-- Scan paired little-endian bits with a borrow and return the difference bits and final
borrow when either input ends. -/
abbrev subScan := scan subBit

theorem length_addScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (addScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem length_subScan {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    (subScan c x y).1.length = x.length := length_scan _ _ _ _ hlen

theorem addScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (addScan c x y).1 + 2 ^ x.length * (addScan c x y).2.toNat =
      value x + value y + c.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [addScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (addBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (addBit c b d).1.toNat + 2 * (addBit c b d).2.toNat =
          b.toNat + d.toNat + c.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [addScan] at h
      simp only [addScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

theorem subScan_spec {c : Bool} {x y : List Bool} (hlen : x.length = y.length) :
    value (subScan c x y).1 + value y + c.toNat =
      value x + 2 ^ x.length * (subScan c x y).2.toNat := by
  induction x generalizing c y with
  | nil => cases y <;> simp_all [subScan, scan, value]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have h := ih (c := (subBit c b d).2) (Nat.succ.inj hlen)
      have hlow : (subBit c b d).1.toNat + d.toNat + c.toNat =
          b.toNat + 2 * (subBit c b d).2.toNat := by cases c <;> cases b <;> cases d <;> decide
      simp only [subScan] at h
      simp only [subScan, scan, value, List.length_cons, pow_succ, Nat.mul_right_comm _ 2 _]
      omega

/-- Parallel Boolean operations use the same scan with a single dummy state. -/
abbrev logicScan (op : Bool → Bool → Bool) := scan (fun _ b d => (op b d, false)) false

theorem logicScan_spec {op : Bool → Bool → Bool} (hzero : op false false = false)
    {x y : List Bool} (hlen : x.length = y.length) :
    value (logicScan op x y).1 = Nat.bitwise op (value x) (value y) := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [value, logicScan, scan]
  | cons b bs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ds =>
      have hbit (e : Bool) (n : ℕ) : Nat.bit e n = e.toNat + 2 * n := by
        cases e <;> simp [Nat.bit, Nat.add_comm]
      simp only [logicScan, scan, value]
      rw [← hbit b, ← hbit d, Nat.bitwise_bit hzero, hbit, ← ih (Nat.succ.inj hlen)]

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordScan
attribute [-simp] _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite stack controls for binary word scans

The first pass pops matching bits of the operands, applies the one-bit
transition, and pushes each result onto a temporary stack. The second pass
reverses that stack onto the output. The same fixed table works at every word
width. Its final control remembers the carry, borrow, or other Boolean flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape

/-- The two operand stacks, reversed temporary result and final output stack for a binary word
scan. -/
inductive ScanPort where
  | left | right | tmp | out
  deriving DecidableEq

instance instFintypeScanPort : Fintype ScanPort := derive_fintype% _

/-- Control for reading paired operand bits, carrying the Boolean flag, emitting a temporary
result and reversing it onto the output. -/
inductive ScanState where
  | left (flag : Bool)
  | right (flag bit : Bool)
  | emit (out flag : Bool)
  | restore (flag : Bool)
  | put (flag bit : Bool)
  | done (flag : Bool)
  | reject
  deriving DecidableEq, Fintype

/-- Run the one-bit operation on corresponding bits and return the result in word order with
the final flag in control. -/
def scanCode (step : Bool → Bool → Bool → Bool × Bool) : StackCode ScanPort ScanState
  | .left c => .pop .left (fun | none => .restore c | some b => .right c b)
  | .right c b => .pop .right (fun | none => .reject | some d => .emit (step c b d).1 (step c b d).2)
  | .emit bit c => .push .tmp bit (.left c)
  | .restore c => .pop .tmp (fun | none => .done c | some b => .put c b)
  | .put c bit => .push .out bit (.restore c)
  | .done _ => .halt true
  | .reject => .halt false

/-- Install the supplied bit lists on the left, right, temporary and output ports of the scan. -/
def scanStacks (x y tmp out : List Bool) : Stacks ScanPort
  | .left => x
  | .right => y
  | .tmp => tmp
  | .out => out

theorem write_left (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .left l = scanStacks l y t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_right (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .right l = scanStacks x l t o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_tmp (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .tmp l = scanStacks x y l o := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem write_out (x y t o l : List Bool) :
    Function.update (scanStacks x y t o) .out l = scanStacks x y t l := by
  funext k; cases k <;> simp [Function.update, scanStacks]

theorem scan_first (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y t o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (3 * x.length + 1) (.left c) (scanStacks x y t o)
      (.restore (scan step c x y).2) (scanStacks [] [] ((scan step c x y).1.reverse ++ t) o) := by
  induction x generalizing c y t with
  | nil =>
    have hy : y = [] := List.length_eq_zero_iff.mp hlen.symm
    subst y
    have hp : StackStep (scanCode step) (.left c) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t o) := by
      simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks [] [] t o)
        (show scanCode step (.left c) = _ from rfl))
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    cases y with
    | nil => simp at hlen
    | cons d ys =>
      have hleft : StackStep (scanCode step) (.left c) (scanStacks (b :: xs) (d :: ys) t o)
          (.right c b) (scanStacks xs (d :: ys) t o) := by
        simpa [write_left, scanStacks] using (StackStep.pop (s := scanStacks (b :: xs) (d :: ys) t o)
          (show scanCode step (.left c) = _ from rfl))
      have hright : StackStep (scanCode step) (.right c b) (scanStacks xs (d :: ys) t o)
          (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o) := by
        simpa [write_right, scanStacks] using (StackStep.pop (s := scanStacks xs (d :: ys) t o)
          (show scanCode step (.right c b) = _ from rfl))
      have hemit : StackStep (scanCode step) (.emit (step c b d).1 (step c b d).2) (scanStacks xs ys t o)
          (.left (step c b d).2) (scanStacks xs ys ((step c b d).1 :: t) o) := by
        simpa [write_tmp, scanStacks] using (StackStep.push (s := scanStacks xs ys t o)
          (show scanCode step (.emit (step c b d).1 (step c b d).2) = _ from rfl))
      simpa only [scan, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
        List.length_cons, Nat.mul_succ, Nat.add_assoc] using
          StackRuns.cons hleft (.cons hright (.cons hemit (ih _ _ _ (Nat.succ.inj hlen))))

theorem scan_restore (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (t o : List Bool) :
    StackRuns (scanCode step) (2 * t.length + 1) (.restore c) (scanStacks [] [] t o)
      (.done c) (scanStacks [] [] [] (t.reverse ++ o)) := by
  induction t generalizing o with
  | nil =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] [] o)
        (.done c) (scanStacks [] [] [] o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] [] o)
        (show scanCode step (.restore c) = _ from rfl))
    exact .cons hpop (.nil ..)
  | cons b t ih =>
    have hpop : StackStep (scanCode step) (.restore c) (scanStacks [] [] (b :: t) o)
        (.put c b) (scanStacks [] [] t o) := by
      simpa [write_tmp, scanStacks] using (StackStep.pop (s := scanStacks [] [] (b :: t) o)
        (show scanCode step (.restore c) = _ from rfl))
    have hpush : StackStep (scanCode step) (.put c b) (scanStacks [] [] t o)
        (.restore c) (scanStacks [] [] t (b :: o)) := by
      simpa [write_out, scanStacks] using (StackStep.push (s := scanStacks [] [] t o)
        (show scanCode step (.put c b) = _ from rfl))
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.length_cons, Nat.mul_succ, Nat.add_assoc] using StackRuns.cons hpop (.cons hpush (ih _))

/-- Both inputs are consumed. The output stack receives the little-endian
result. The scratch stack is empty and the final flag is retained. -/
theorem scanRuns (step : Bool → Bool → Bool → Bool × Bool) (c : Bool)
    (x y o : List Bool) (hlen : x.length = y.length) :
    StackRuns (scanCode step) (5 * x.length + 2) (.left c) (scanStacks x y [] o)
      (.done (scan step c x y).2) (scanStacks [] [] [] ((scan step c x y).1 ++ o)) := by
  have hf := scan_first step c x y [] o hlen
  simp only [List.append_nil] at hf
  have hr := scan_restore step (scan step c x y).2 (scan step c x y).1.reverse o
  simp only [List.reverse_reverse, List.length_reverse, length_scan step c x y hlen] at hr
  convert hf.trans hr using 1
  all_goals try with_reducible_and_instances rfl
  omega

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordOperands
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loading register, public-word and fixed-literal operands

A finite-state scan copies one bit per source cell, restoring the original
word and overwriting the destination. Its finite output transition may copy
the input bits unchanged, or ignore them and emit the low bits of a fixed
literal. In the latter case the source supplies only the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Operand

open RAMTape BurstRAM

/-- Control for clearing the destination, scanning a source word with a finite bit
transformation, and restoring the source. -/
inductive State (A : Type*)
  | clear (a : A) | read (a : A) | save (b out : Bool) (a : A) | emit (out : Bool) (a : A)
  | restore (a : A) | takeOut (b : Bool) (a : A) | putSrc (b out : Bool) (a : A)
  | putOut (out : Bool) (a : A) | done (a : A) | reject
  deriving DecidableEq, Fintype

variable {A : Type*}

/-- Load an operand word using the given bit transition, overwrite the destination and restore
the source in its original order. -/
def code (step : A → Bool → Bool × A) : StackCode ScanPort (State A)
  | .clear a => .pop .out fun b => b.elim (.read a) fun _ => .clear a
  | .read a => .pop .left fun b => b.elim (.restore a) fun x => .save x (step a x).1 (step a x).2
  | .save b out a => .push .right b (.emit out a)
  | .emit out a => .push .tmp out (.read a)
  | .restore a => .pop .right fun b => b.elim (.done a) fun x => .takeOut x a
  | .takeOut b a => .pop .tmp fun d => d.elim .reject fun x => .putSrc b x a
  | .putSrc b out a => .push .left b (.putOut out a)
  | .putOut out a => .push .out out (.restore a)
  | .done _ => .halt true
  | .reject => .halt false

/-- Load any saved word from a register, the persistent input, or public data. -/
def copyBit (_ : Unit) (b : Bool) : Bool × Unit := (b, ())

/-- A fixed literal is compiled into a finite family of control states for
its successively halved values. Word width affects only the input stack. -/
def literalBit (k : ℕ) (a : Fin (k + 1)) (_ : Bool) : Bool × Fin (k + 1) :=
  (decide (a.val % 2 = 1), ⟨a.val / 2, (Nat.div_le_self _ _).trans_lt a.isLt⟩)

end TapeWord.Operand

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAOperand
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Architectural operand staging and scratch cleanup

Copies may read architectural, public, or temporary stacks. Two reserved
work stacks hold the reversed source and output during a copy. A same-register
copy is a separate no-op in the instruction dispatcher. Other instructions
stage their inputs before writing a destination that aliases an input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM

variable {r k w : ℕ}

/-- Route a copying scan to the source, destination, and the two reserved work stacks. -/
def copyPorts (src dst : Port r k) : ScanPort → Port r k
  | .left => src
  | .right => .work 14
  | .tmp => .work 15
  | .out => dst

def operandReturn {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

/-- Copy a word from the source port to the destination with the finite operand scan. -/
def loadOperand (src dst : Port r k) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code Operand.copyBit) (copyPorts src dst) (.clear ()) operandReturn

/-- Clear a stack by popping until the first empty test. -/
def clearPort (i : Port r k) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := ()
  code := fun _ => .pop i fun b => b.map fun _ => () }

/-- Load a fixed natural literal into the destination register using the persistent word to
determine the bit width. -/
def loadLiteral (n : ℕ) (dst : Fin r) : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode (Operand.code (Operand.literalBit n)) (copyPorts .persistent (.reg dst))
    (.clear (Fin.last n)) operandReturn

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordSimple
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic and logical RAM opcodes in the finite scan control

Addition and subtraction discard the final overflow bit. Parallel Boolean
operations use a dummy flag. The same subtraction run retains the unsigned
comparison result in its final state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- RAM operations computable by scanning pairs of corresponding bits with a single Boolean
carry or borrow. -/
inductive ScanOp where
  | add | sub | bitAnd | bitOr | bitXor
  deriving DecidableEq

/-- Identify the bit-scan operation with the corresponding binary RAM opcode. -/
def ScanOp.opcode : ScanOp → BinaryOp
  | .add => .add
  | .sub => .sub
  | .bitAnd => .bitAnd
  | .bitOr => .bitOr
  | .bitXor => .bitXor

/-- Compute one output bit and the next carry or borrow. Bitwise logical operations compute the
output without a carry. -/
def ScanOp.step : ScanOp → Bool → Bool → Bool → Bool × Bool
  | .add => addBit
  | .sub => subBit
  | .bitAnd => fun _ a b => (a && b, false)
  | .bitOr => fun _ a b => (a || b, false)
  | .bitXor => fun _ a b => (a ^^ b, false)

theorem addScan_wordBits {w : ℕ} (a b : Word w) :
    (addScan false (wordBits a) (wordBits b)).1 = wordBits (a + b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_addScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := addScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (addScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_add, ← hv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem subScan_wordBits {w : ℕ} (a b : Word w) :
    (subScan false (wordBits a) (wordBits b)).1 = wordBits (a - b) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_subScan (c := false) hlen
  simp only [length_wordBits] at hr
  have hv := subScan_spec (c := false) hlen
  simp only [length_wordBits, value_wordBits, Bool.toNat_false, Nat.add_zero] at hv
  have hlo := value_lt (subScan false (wordBits a) (wordBits b)).1
  rw [hr] at hlo
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_sub]
  have hb := b.isLt
  cases h : (subScan false (wordBits a) (wordBits b)).2
  · simp only [h, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 + 2^w := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hlo]
  · simp only [h, Bool.toNat_true, Nat.mul_one] at hv
    have he : 2^w - b.val + a.val = value (subScan false (wordBits a) (wordBits b)).1 := by omega
    rw [he, Nat.mod_eq_of_lt hlo]

theorem logic_wordBits {w : ℕ} (op : Bool → Bool → Bool) (hzero : op false false = false)
    (a b : Word w) : (logicScan op (wordBits a) (wordBits b)).1 =
      wordBits (Fin.ofNat (2^w) (Nat.bitwise op a.val b.val)) := by
  have hlen : (wordBits a).length = (wordBits b).length := by simp
  have hr := length_scan (fun _ x y => (op x y, false)) false _ _ hlen
  have hs := logicScan_spec hzero hlen
  have hlo := value_lt (logicScan op (wordBits a) (wordBits b)).1
  change (logicScan op (wordBits a) (wordBits b)).1.length = _ at hr
  rw [hr, length_wordBits] at hlo
  simp only [value_wordBits] at hs
  apply eq_of_length_value (by simpa using hr)
  rw [value_wordBits, Fin.val_ofNat, ← hs, Nat.mod_eq_of_lt hlo]

theorem ScanOp.result_wordBits {w : ℕ} (op : ScanOp) (a b : Word w) :
    (scan op.step false (wordBits a) (wordBits b)).1 = wordBits (op.opcode.eval a b) := by
  cases op with
  | add => exact addScan_wordBits ..
  | sub => exact subScan_wordBits ..
  | bitAnd => exact logic_wordBits (· && ·) rfl a b
  | bitOr => exact logic_wordBits (· || ·) rfl a b
  | bitXor => exact logic_wordBits (· ^^ ·) rfl a b

/-- Literal bit-stack executions of all five linear-time binary opcodes. -/
theorem ScanOp.word_run {w : ℕ} (op : ScanOp) (a b : Word w) :
    StackRuns (scanCode op.step) (5 * w + 2) (.left false) (scanStacks (wordBits a) (wordBits b) [] [])
      (.done (scan op.step false (wordBits a) (wordBits b)).2)
      (scanStacks [] [] [] (wordBits (op.opcode.eval a b))) := by
  simpa only [length_wordBits, op.result_wordBits, List.append_nil] using
    scanRuns op.step false (wordBits a) (wordBits b) [] (by simp)

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conditional jumps on staged RAM words

The equality scan remembers whether all pairs of bits have agreed so far.
For an unsigned less-than test, the subtraction scan's final borrow gives
the answer. The machine clears the emitted word before returning, keeping
the branch bit in finite control. The two staged inputs may contain copies
of the same register.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Comparison

open RAMTape BurstRAM

/-- Equality and unsigned less-than operations used by word-RAM conditional branches. -/
inductive Op where
  | eq | lt
  deriving DecidableEq

/-- Initialize the equality flag to true or the subtraction borrow to false. -/
def Op.initial : Op → Bool
  | .eq => true
  | .lt => false

/-- Update the equality flag and emit zero, or perform a subtraction bit step to update the
less-than borrow. -/
def Op.step : Op → Bool → Bool → Bool → Bool × Bool
  | .eq => fun c x y => (false, c && (x == y))
  | .lt => subBit

/-- Control states for executing the comparison bit scan and returning its branch decision. -/
inductive State where
  | scan (q : ScanState) | done (branch : Bool)
  deriving DecidableEq, Fintype

/-- Install the word scan, using its terminal flag while draining the output. -/
def code (op : Op) : StackCode ScanPort State
  | .scan (.done f) => .pop .out fun b => b.elim (.done f) fun _ => .scan (.done f)
  | .scan q => (scanCode op.step q).rename id State.scan
  | .done _ => .halt true

end TapeWord.Comparison

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register comparisons for the conditional-jump dispatcher

The two operands are copied into independent work stacks before the scan,
even if both names refer to the same register. The scan returns one Boolean
at work port zero and empties the rest of its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

def comparisonPorts : ScanPort → Port r k
  | .left => .work 0
  | .right => .work 1
  | .tmp => .work 2
  | .out => .work 3

def testRoutine (op : Comparison.Op) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := Comparison.State.scan (.left op.initial)
  code := fun
    | .done bit => .push (.work 0) bit none
    | q@(.scan _) => (Comparison.code op q).rename comparisonPorts some }

/-- Stage both operands, run the comparison, and return with one decision bit. -/
def compareRegs (op : Comparison.Op) (x y : Fin r) : FiniteRoutine (Port r k) :=
  ((loadOperand (.reg x) (.work 0)).followedBy (loadOperand (.reg y) (.work 1))).followedBy
    (testRoutine op)

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A single burst instruction table at different word widths

The public parameters and the machine word width depend on the input length.
The instruction destinations, operand registers, and literal constants of a
fixed program do not. A table in the finite literal format can be instantiated
at every width. Increasing the width past the literal width preserves each
constant's natural value.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

variable {p r k v w : ℕ}

/-- Resize just the immediate constants of an instruction. No opcode, register,
public-data location, jump target, or branch order is changed. -/
def Instr.resize (w : ℕ) : Instr v p r k → Instr w p r k
  | .constant dst value next => .constant dst (Fin.ofNat _ value.val) next
  | .publicWord dst i next => .publicWord dst i next
  | .stateWord dst next => .stateWord dst next
  | .copy dst src next => .copy dst src next
  | .binary op dst x y next => .binary op dst x y next
  | .loadPrivate dst a next => .loadPrivate dst a next
  | .storePrivate a src next => .storePrivate a src next
  | .jumpEq x y yes no => .jumpEq x y yes no
  | .jumpLt x y yes no => .jumpLt x y yes no
  | .choose yes no => .choose yes no
  | .readExternal dst a next => .readExternal dst a next
  | .writeExternal a src next => .writeExternal a src next
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

/-- The finite, length-independent part of a call program. -/
structure Template (p r k : ℕ) where
  /-- Bit width in which the fixed instruction table stores its literal constants. -/
  literalWidth : ℕ
  /-- First instruction address of this table, shared by all word-width instantiations. -/
  entry : Fin p
  /-- Instruction stored at each bounded program counter, with constants encoded at the
  template's literal width. -/
  code : Fin p → Instr literalWidth p r k

/-- Resize the table's literal constants to the runtime word width and install the supplied
public operands. -/
def Template.instantiate (t : Template p r k) (w : ℕ) (pub : Fin k → Word w) : Machine w p r k where
  entry := t.entry
  code i := (t.code i).resize w
  publicData := pub

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISASemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction dispatch and its typed exits

A local instruction updates the register or private-log bank before reporting
the next program counter. Binary choices and external reads and writes are
returned to the call controller. This separates their charging and bit choices
from the deterministic work of fetching and interpreting the instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

/-- Typed instruction exit carrying the next counter, a choice, an external access, a returned
state, or a halt decision. -/
inductive Callback (p r : ℕ) where
  | next (pc : Fin p)
  | choose (yes no : Fin p)
  | read (dst addr : Fin r) (next : Fin p)
  | write (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq, Fintype

variable {v w p r k : ℕ}

/-- Determine an instruction’s typed exit, using the supplied test bit to select the target of
a conditional jump. -/
def exitFor (i : Instr v p r k) (test : Bool) : Callback p r :=
  match i with
  | .constant _ _ j | .publicWord _ _ j | .stateWord _ j | .copy _ _ j | .binary _ _ _ _ j
  | .loadPrivate _ _ j | .storePrivate _ _ j => .next j
  | .jumpEq _ _ yes no | .jumpLt _ _ yes no => .next (if test then yes else no)
  | .choose yes no => .choose yes no
  | .readExternal dst addr j => .read dst addr j
  | .writeExternal addr src j => .write addr src j
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeAddressLogStore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prepending a private RAM write

The forward pass transfers the address and value to two scratch stacks. The
return pass restores the input words and pushes a copy of each bit onto the
corresponding log stream, low bit first in the completed log. A final marker
records the entry, including when both words have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AddressLog

open BurstRAM BurstRAM.PrivateRAM

/-- States for saving the new address and value, restoring their input stacks, and prepending
the write to the log. -/
inductive StoreState where
  | readKey | readValue (k : Bool) | saveKey (k v : Bool) | saveValue (v : Bool)
  | restore | popValue (k : Bool) | restoreKey (k v : Bool) | restoreValue (k v : Bool)
  | pushKey (k v : Bool) | pushValue (v : Bool) | mark | done | reject
  deriving DecidableEq, Fintype

/-- Stack instructions that prepend the address and value to the log and push an occupancy
mark, including for zero-width words. -/
def storeCode : StackCode Port StoreState
  | .readKey => .pop .query fun | none => .restore | some k => .readValue k
  | .readValue k => .pop .out fun | none => .reject | some v => .saveKey k v
  | .saveKey k v => .push .keySave k (.saveValue v)
  | .saveValue v => .push .valueSave v .readKey
  | .restore => .pop .keySave fun | none => .mark | some k => .popValue k
  | .popValue k => .pop .valueSave fun | none => .reject | some v => .restoreKey k v
  | .restoreKey k v => .push .query k (.restoreValue k v)
  | .restoreValue k v => .push .out v (.pushKey k v)
  | .pushKey k v => .push .keys k (.pushValue v)
  | .pushValue v => .push .values v .restore
  | .mark => .push .occupied true .done
  | .done => .halt true
  | .reject => .halt false

end RAMTape.AddressLog

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISABank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Staging registers on the private-log ports

The private load and store routines share two staging words. All remaining
architectural ports retain their values while the log kernel is running.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- A bank in which the query and output log ports are occupied. -/
def stagedBank (pub : Fin k → Word w) (persistent : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) (query out : List Bool) : Stacks (Port r k)
  | .logPort .query => query
  | .logPort .out => out
  | port => bank pub persistent reg log port

@[simp] theorem stagedBank_empty (pub : Fin k → Word w) (s : Word w) (reg : Fin r → Word w)
    (log : WriteLog w) : stagedBank pub s reg log [] [] = bank pub s reg log := by
  funext j
  cases j with
  | logPort j => cases j <;> rfl
  | _ => rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISAKernels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private load and store kernels in the RAM instruction bank

The log's ten native ports are installed in the architectural bank. A normal
completion returns directly to the caller with the two operand ports staged.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Scan the private log for a staged address. -/
def logLoad : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.loadCode Port.logPort .record (fun q => decide (q = .done))

/-- Add the staged address and value to the head of the private log. -/
def logStore : FiniteRoutine (Port r k) :=
  FiniteRoutine.ofStackCode AddressLog.storeCode Port.logPort .readKey (fun q => decide (q = .done))

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISALoad
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lowering the private-load opcode to finite stack control

The first copy stages the complete address before the destination register is
overwritten. This also implements loads whose address and destination are the
same register. The write log is restored by its kernel and the two staging
ports are emptied before returning to the instruction dispatcher.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {r k w p : ℕ}

/-- Stage the address before overwriting the destination, look it up in the private write log,
copy the result to the destination, and clear both staging stacks. -/
def loadPrivate (dst addr : Fin r) : FiniteRoutine (Port r k) :=
  (((loadOperand (.reg addr) (.logPort .query)).followedBy logLoad).followedBy
    (loadOperand (.logPort .out) (.reg dst))).followedBy
      ((clearPort (.logPort .query)).followedBy (clearPort (.logPort .out)))

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapePrivateISAStore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A private store on the architectural stack bank

The instruction copies the address and the value from the architectural
registers, prepends their bits to the private log, and clears the two staging
ports. Since each operand copy restores its source, one register may supply
both operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {w r k : ℕ}

/-- Execute the private store with its two source registers fixed by the
instruction table. -/
def storePrivate (addr src : Fin r) : FiniteRoutine (Port r k) :=
  (loadOperand (.reg addr) (.logPort .query)).followedBy <|
    (loadOperand (.reg src) (.logPort .out)).followedBy <|
      logStore.followedBy <|
        (clearPort (.logPort .query)).followedBy (clearPort (.logPort .out))

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordSlice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low and high parts of a little-endian word
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

theorem value_append (xs ys : List Bool) :
    value (xs ++ ys) = value xs + 2 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, List.length_cons, pow_succ, ih]
    ring

@[simp] theorem value_zeros (n : ℕ) : value (List.replicate n false) = 0 := by
  induction n <;> simp [List.replicate_succ, value, *]

theorem value_take_mod (xs : List Bool) (n : ℕ) :
    value (xs.take n) = value xs % (2 ^ n) := by
  by_cases hn : n ≤ xs.length
  · have hlen : (xs.take n).length = n := by simp [List.length_take, hn]
    rw [← List.take_append_drop n xs, value_append, List.take_left' hlen, hlen,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simpa [hlen] using value_lt (xs.take n))]
  · have htake : xs.take n = xs := List.take_of_length_le (by omega)
    rw [htake, Nat.mod_eq_of_lt ((value_lt xs).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem value_take_of_lt {xs : List Bool} {n : ℕ} (h : value xs < 2 ^ n) :
    value (xs.take n) = value xs := by rw [value_take_mod, Nat.mod_eq_of_lt h]

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordDivision
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restoring binary division on a word tape

Process the dividend from its most significant bit to its least significant
bit. At each iteration one subtract-with-borrow scan of width `w+1`
determines the quotient bit. The next remainder is the low `w` bits of the
difference or of the restored candidate. Zero divisor follows the natural
word convention of the RAM instruction table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Return the quotient bit and new remainder. The high zero on the divisor
allows the left-shifted candidate to use its carry bit. -/
def divideStep (d : List Bool) (b : Bool) (r : List Bool) : Bool × List Bool :=
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  if trial.2 then (false, candidate.take d.length) else (true, trial.1.take d.length)

theorem divideStep_spec {d r : List Bool} (b : Bool)
    (hlen : r.length = d.length) (hr : value r < value d) :
    let t := divideStep d b r
    t.2.length = d.length ∧ value t.2 < value d ∧
      value d * t.1.toNat + value t.2 = b.toNat + 2 * value r := by
  let x := b :: r
  let y := d ++ [false]
  let trial := subScan false x y
  have hxy : x.length = y.length := by simp [x, y, hlen]
  have ht : trial.1.length = d.length + 1 := by simpa [trial, x, hlen] using length_subScan hxy
  have he := subScan_spec (c := false) hxy
  change value trial.1 + value y + false.toNat = value x + 2 ^ x.length * trial.2.toNat at he
  have hy : value y = value d := by simp [y, value_append, value]
  have hx : value x = b.toNat + 2 * value r := rfl
  have hbl : b.toNat ≤ 1 := by cases b <;> decide
  have htrial := value_lt trial.1
  have hd := value_lt d
  rw [ht] at htrial
  rw [hy, show x.length = d.length + 1 by simp [x, hlen]] at he
  dsimp only
  cases hb : trial.2 with
  | false =>
    simp only [hb, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at he
    have hv : value trial.1 < value d := by omega
    have hout : divideStep d b r = (true, trial.1.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [ht], hv, by simp only [Bool.toNat_true, Nat.mul_one]; omega⟩
  | true =>
    simp only [hb, Bool.toNat_false, Nat.add_zero, Bool.toNat_true, Nat.mul_one] at he
    have hv : value x < value d := by omega
    have hout : divideStep d b r = (false, x.take d.length) := by
      unfold divideStep
      change (if trial.2 then _ else _ : Bool × List Bool) = _
      simp [hb]; rfl
    rw [hout]
    have hlen' : d.length ≤ x.length := by simp [x, hlen]
    rw [value_take_of_lt (hv.trans hd)]
    exact ⟨by simp [hlen'], hv, by simp [hx]⟩

/-- The recursive result on the tail is the result on the already consumed
higher-order prefix. Quotient bits are consed in little-endian order. -/
def dividePass (d : List Bool) : List Bool → List Bool × List Bool
  | [] => ([], List.replicate d.length false)
  | b :: xs =>
    let old := dividePass d xs
    let next := divideStep d b old.2
    (next.1 :: old.1, next.2)

theorem dividePass_spec (d xs : List Bool) (hd : 0 < value d) :
    let t := dividePass d xs
    t.1.length = xs.length ∧ t.2.length = d.length ∧ value t.2 < value d ∧
      value d * value t.1 + value t.2 = value xs := by
  induction xs with
  | nil => simp [dividePass, value, hd]
  | cons b xs ih =>
    obtain ⟨hq, hr, hlt, he⟩ := ih
    obtain ⟨hlen, hlt', hstep⟩ := divideStep_spec b hr hlt
    simp only [dividePass, List.length_cons, hq, hlen, hlt', value, true_and, Nat.mul_add]
    rw [← he]
    simp only [Nat.mul_add, Nat.mul_left_comm (value d) 2]
    omega

theorem anyBit_iff (xs : List Bool) : xs.any id = true ↔ 0 < value xs := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih => cases b <;> simp [value, ih]

/-- Both outputs have the width of the input words. For division by zero the
quotient is all zeros and the remainder is the original dividend. -/
def divideWords (x d : List Bool) : List Bool × List Bool :=
  if d.any id then dividePass d x else (List.replicate x.length false, x)

theorem divideWords_spec (x d : List Bool) (hlen : x.length = d.length) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = x.length ∧
      value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  unfold divideWords
  split
  · rename_i h
    have hd := (anyBit_iff d).mp h
    obtain ⟨hq, hr, hlt, he⟩ := dividePass_spec d x hd
    refine ⟨hq, hr.trans hlen.symm, ?_, ?_⟩
    · rw [← he, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · rename_i h
    have hd : value d = 0 := by have := (anyBit_iff d).not.mp h; omega
    simp [hd]

open BurstRAM PrivateRAM in
/-- The output bit stacks are the words returned by the RAM's division and
remainder opcodes, including at zero width. -/
theorem divideWords_wordBits {w : ℕ} (x d : Word w) :
    divideWords (wordBits x) (wordBits d) =
      (wordBits (BinaryOp.div.eval x d), wordBits (BinaryOp.mod.eval x d)) := by
  obtain ⟨hq, hr, hdiv, hmod⟩ := divideWords_spec (wordBits x) (wordBits d) (by simp)
  simp only [value_wordBits] at hdiv hmod
  have hd : x.val / d.val < 2 ^ w := (Nat.div_le_self ..).trans_lt x.isLt
  have hm : x.val % d.val < 2 ^ w := (Nat.mod_le ..).trans_lt x.isLt
  apply Prod.ext
  · apply eq_of_length_value (by simpa using hq)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hd] using hdiv
  · apply eq_of_length_value (by simpa using hr)
    simpa [value_wordBits, BinaryOp.eval, Fin.ofNat, Nat.mod_eq_of_lt hm] using hmod

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeDivisionCore
attribute [-simp] _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed stack control for restoring division

The control reverses the dividend to expose its most significant bit, tests
the divisor for zero, and initializes a zero remainder of the same width. A
forward scan saves the divisor, candidate bits and trial difference on three
scratch stacks. The restore scan puts the divisor back and uses the final
borrow to choose the new remainder.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

/-- Ports for the dividend, its reversed feed, divisor, quotient, remainder, and three
trial-subtraction stacks. -/
inductive Port where
  | input | feed | divisor | remainder | quotient | saved | original | difference
  deriving DecidableEq

instance instFintypePort : Fintype Port := derive_fintype% _

/-- Control of restoring division, including dividend reversal, zero-divisor handling, trial
subtraction, and quotient-bit emission. -/
inductive State where
  | reverseInput | saveInput (b : Bool)
  | init (nonzero : Bool) | saveInit (d nonzero : Bool) | initZero (nonzero : Bool)
  | restoreInit (nonzero : Bool) | putInit (d nonzero : Bool)
  | clearRemainder | zeroLoop | zeroQuot (b : Bool) | zeroRem (b : Bool)
  | outer
  | forward (borrow prev : Bool) | readR (borrow prev d : Bool)
  | saveD (d orig result borrow prev : Bool) | saveOrig (orig result borrow prev : Bool)
  | saveDiff (result borrow prev : Bool)
  | restore (borrow : Bool) | putD (d borrow : Bool)
  | readOrig (borrow : Bool) | readDiff (orig borrow : Bool)
  | putR (b borrow : Bool) | digit (borrow : Bool)
  | done | reject
  deriving DecidableEq, Fintype

/-- Perform binary restoring division from the most significant dividend bit. For a zero
divisor emit a zero quotient and return the dividend as the remainder. -/
def code : StackCode Port State
  | .reverseInput => .pop .input (fun | none => .init false | some b => .saveInput b)
  | .saveInput b => .push .feed b .reverseInput
  | .init nonzero => .pop .divisor
      (fun | none => .restoreInit nonzero | some d => .saveInit d (nonzero || d))
  | .saveInit d nonzero => .push .saved d (.initZero nonzero)
  | .initZero nonzero => .push .remainder false (.init nonzero)
  | .restoreInit nonzero => .pop .saved
      (fun | none => if nonzero then .outer else .clearRemainder | some d => .putInit d nonzero)
  | .putInit d nonzero => .push .divisor d (.restoreInit nonzero)
  | .clearRemainder => .pop .remainder (fun | none => .zeroLoop | some _ => .clearRemainder)
  | .zeroLoop => .pop .feed (fun | none => .done | some b => .zeroQuot b)
  | .zeroQuot b => .push .quotient false (.zeroRem b)
  | .zeroRem b => .push .remainder b .zeroLoop
  | .outer => .pop .feed (fun | none => .done | some b => .forward false b)
  | .forward borrow prev => .pop .divisor
      (fun | none => .restore (subBit borrow prev false).2 | some d => .readR borrow prev d)
  | .readR borrow prev d => .pop .remainder (fun
      | none => .reject
      | some r =>
        let t := subBit borrow prev d
        .saveD d prev t.1 t.2 r)
  | .saveD d orig result borrow prev => .push .saved d (.saveOrig orig result borrow prev)
  | .saveOrig orig result borrow prev => .push .original orig (.saveDiff result borrow prev)
  | .saveDiff result borrow prev => .push .difference result (.forward borrow prev)
  | .restore borrow => .pop .saved (fun | none => .digit borrow | some d => .putD d borrow)
  | .putD d borrow => .push .divisor d (.readOrig borrow)
  | .readOrig borrow => .pop .original (fun | none => .reject | some b => .readDiff b borrow)
  | .readDiff orig borrow => .pop .difference (fun
      | none => .reject
      | some diff => .putR (if borrow then orig else diff) borrow)
  | .putR b borrow => .push .remainder b (.restore borrow)
  | .digit borrow => .push .quotient (!borrow) .outer
  | .done => .halt true
  | .reject => .halt false

/-- Bit stacks for restoring division, including the trial remainder and difference used to
resolve each quotient digit. -/
structure Data where
  /-- Dividend bits before reversal into most-significant-first order. -/
  input : List Bool
  /-- Remaining dividend bits in the order in which division consumes them. -/
  feed : List Bool
  /-- Divisor word restored after every trial subtraction. -/
  divisor : List Bool
  /-- Current partial remainder of the division. -/
  remainder : List Bool
  /-- Quotient digits accumulated as the dividend bits are consumed. -/
  quotient : List Bool
  /-- Divisor bits held temporarily during initialization or trial subtraction. -/
  saved : List Bool
  /-- Candidate remainder bits saved before subtraction for the borrow case. -/
  original : List Bool
  /-- Trial-difference bits saved for the case in which subtraction succeeds. -/
  difference : List Bool

/-- Read the division bank by its stack port. -/
def Data.stacks (s : Data) : Stacks Port
  | .input => s.input
  | .feed => s.feed
  | .divisor => s.divisor
  | .remainder => s.remainder
  | .quotient => s.quotient
  | .saved => s.saved
  | .original => s.original
  | .difference => s.difference

/-- Replace one of the eight division stacks. -/
def Data.set (s : Data) : Port → List Bool → Data
  | .input, x => {s with input := x}
  | .feed, x => {s with feed := x}
  | .divisor, x => {s with divisor := x}
  | .remainder, x => {s with remainder := x}
  | .quotient, x => {s with quotient := x}
  | .saved, x => {s with saved := x}
  | .original, x => {s with original := x}
  | .difference, x => {s with difference := x}

theorem Data.set_stacks (s : Data) (i : Port) (xs : List Bool) :
    (s.set i xs).stacks = Function.update s.stacks i xs := by
  funext j
  cases i <;> cases j <;> rfl

/-- One deterministic transition, written using concrete record projections
to simplify the verified word-level macros. -/
def tick (q : State) (s : Data) : Option (State × Data) :=
  match code q with
  | .pop k f => some (f (s.stacks k).head?, s.set k (s.stacks k).tail)
  | .push k b next => some (next, s.set k (b :: s.stacks k))
  | .goto next => some (next, s)
  | .choose _ _ | .halt _ => none

/-- An execution of the division control between two states and banks in exactly the given
number of stack steps. -/
abbrev Run (n : ℕ) (q : State) (s : Data) (q' : State) (t : Data) :=
  StackRuns code n q s.stacks q' t.stacks

theorem stepOfTick {q q' : State} {s t : Data} (h : tick q s = some (q', t)) :
    StackStep code q s.stacks q' t.stacks := by
  unfold tick at h
  cases hc : code q with
  | push k b next =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .push hc
  | pop k f =>
    rw [hc] at h
    cases h
    rw [Data.set_stacks]
    exact .pop hc
  | goto next => rw [hc] at h; cases h; exact .goto hc
  | choose | halt => simp [hc] at h

theorem prepend {q q' t : State} {s s' u : Data} {n : ℕ}
    (h : tick q s = some (q', s')) (tail : Run n q' s' t u) : Run (n + 1) q s t u :=
  .cons (stepOfTick h) tail

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeDivisionForward
attribute [-simp] _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Forward scan of a restoring division step

The control holds the next shifted candidate bit in `prev`. For each low
position it saves the divisor, candidate and difference bits. At the high
position it subtracts the zero extension of the divisor to obtain the final
borrow. Only the low positions occupy the three scratch stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

theorem forwardBit (feed q d r saved orig diff : List Bool) (c prev a b : Bool) :
    Run 5 (.forward c prev) ⟨[], feed, a :: d, b :: r, q, saved, orig, diff⟩
      (.forward (subBit c prev a).2 b)
      ⟨[], feed, d, r, q, a :: saved, prev :: orig, (subBit c prev a).1 :: diff⟩ := by
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  apply prepend (by rfl)
  exact .nil ..

theorem forwardAux (feed q d r saved orig diff : List Bool)
    (c prev : Bool) (hlen : r.length = d.length) :
    let candidate := prev :: r
    let trial := subScan c candidate (d ++ [false])
    Run (5 * d.length + 1) (.forward c prev) ⟨[], feed, d, r, q, saved, orig, diff⟩
      (.restore trial.2)
      ⟨[], feed, [], [], q, d.reverse ++ saved, (candidate.take d.length).reverse ++ orig,
        (trial.1.take d.length).reverse ++ diff⟩ := by
  induction d generalizing r c prev saved orig diff with
  | nil =>
    have hr : r = [] := List.length_eq_zero_iff.mp hlen
    subst r
    apply prepend (by rfl)
    exact .nil ..
  | cons a d ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      have tail := ih r (a :: saved) (prev :: orig) ((subBit c prev a).1 :: diff)
        (subBit c prev a).2 b (Nat.succ.inj hlen)
      have run := (forwardBit feed q d r saved orig diff c prev a b).trans tail
      dsimp only at run ⊢
      simpa only [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm,
        Nat.add_comm, List.cons_append, subScan, scan, List.take_succ_cons, List.reverse_cons,
        List.append_assoc, List.nil_append] using run

/-- A full forward pass saves the three reversed low words and branches on
the same final borrow as subtraction of the zero-extended divisor. -/
theorem forwardRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let cand := b :: r
    let tr := subScan false cand (d ++ [false])
    Run (5 * d.length + 1) (.forward false b) ⟨[], feed, d, r, q, [], [], []⟩
      (.restore tr.2)
      ⟨[], feed, [], [], q, d.reverse, (cand.take d.length).reverse, (tr.1.take d.length).reverse⟩ := by
  simpa only [List.append_nil] using forwardAux feed q d r [] [] [] false b hlen

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeDivisionInit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Initialization and division by zero on bit stacks

Reversing the input exposes the dividend in most-significant-bit order.
While saving the divisor the machine records whether any bit is set and
allocates a zero remainder cell for each divisor bit. Restoring the saved
divisor then branches on the computed nonzero flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

theorem reverseInputRun (x feed d : List Bool) :
    Run (2 * x.length + 1) .reverseInput ⟨x, feed, d, [], [], [], [], []⟩
      (.init false) ⟨[], x.reverse ++ feed, d, [], [], [], [], []⟩ := by
  induction x generalizing feed with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * xs.length + 2 + 1 = (2 * xs.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: feed)

theorem saveInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (3 * d.length + 1) (.init flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (.restoreInit (flag || d.any id))
      ⟨[], feed, [], List.replicate d.length false ++ rem, [], d.reverse ++ saved, [], []⟩ := by
  induction d generalizing flag rem saved with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.any_nil,
      Bool.or_false, List.replicate_zero, List.nil_append, List.reverse_nil]
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * ds.length + 3 + 1 = ((3 * ds.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.any_cons, Bool.or_assoc, List.append_assoc, List.replicate_succ']
      using ih (flag || b) (false :: rem) (b :: saved)

theorem restoreInitRun (flag : Bool) (feed d rem saved : List Bool) :
    Run (2 * saved.length + 1) (.restoreInit flag) ⟨[], feed, d, rem, [], saved, [], []⟩
      (if flag then .outer else .clearRemainder) ⟨[], feed, saved.reverse ++ d, rem, [], [], [], []⟩ := by
  induction saved generalizing d with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b ds ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 2 * ds.length + 2 + 1 = (2 * ds.length + 1 + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc] using ih (b :: d)

/-- The initial scans detect a zero divisor at every width, including zero.
They consume the dividend stack, restore the divisor, and prepare a zero
remainder of exactly the divisor's width. -/
theorem initRun (x d : List Bool) :
    Run (2 * x.length + 5 * d.length + 3) .reverseInput ⟨x, [], d, [], [], [], [], []⟩
      (if d.any id then .outer else .clearRemainder)
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩ := by
  have h₁ := reverseInputRun x [] d
  have h₂ := saveInitRun false x.reverse d [] []
  have h₃ := restoreInitRun (d.any id) x.reverse [] (List.replicate d.length false) d.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, Bool.false_or] at h₁ h₂ h₃
  convert (h₁.trans h₂).trans h₃ using 1
  all_goals try with_reducible_and_instances rfl
  omega

theorem clearRemainderRun (feed d rem : List Bool) :
    Run (rem.length + 1) .clearRemainder ⟨[], feed, d, rem, [], [], [], []⟩
      .zeroLoop ⟨[], feed, d, [], [], [], [], []⟩ := by
  induction rem with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b rs ih =>
    apply prepend (by rfl)
    exact ih

theorem zeroLoopRun (feed d rem quot : List Bool) :
    Run (3 * feed.length + 1) .zeroLoop ⟨[], feed, d, rem, quot, [], [], []⟩
      .done ⟨[], [], d, feed.reverse ++ rem, List.replicate feed.length false ++ quot, [], [], []⟩ := by
  induction feed generalizing rem quot with
  | nil =>
    apply prepend (by rfl)
    exact .nil ..
  | cons b bs ih =>
    rw [List.length_cons, Nat.mul_succ,
      show 3 * bs.length + 3 + 1 = ((3 * bs.length + 1 + 1) + 1) + 1 by omega]
    apply prepend (by rfl)
    apply prepend (by rfl)
    apply prepend (by rfl)
    simpa [Data.set, Data.stacks, List.append_assoc, List.replicate_succ'] using ih (b :: rem) (false :: quot)

/-- After zero-divisor detection the machine returns an all-zero quotient
and the original dividend as remainder, both at the dividend's width. -/
theorem zeroRun (x d : List Bool) :
    Run (d.length + 3 * x.length + 2) .clearRemainder
      ⟨[], x.reverse, d, List.replicate d.length false, [], [], [], []⟩
      .done ⟨[], [], d, x, List.replicate x.length false, [], [], []⟩ := by
  have h₁ := clearRemainderRun x.reverse d (List.replicate d.length false)
  have h₂ := zeroLoopRun x.reverse d [] []
  simp only [List.length_replicate, List.length_reverse, List.reverse_reverse,
    List.append_nil] at h₁ h₂
  convert h₁.trans h₂ using 1
  all_goals try with_reducible_and_instances rfl
  omega

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeDivisionRestore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restore scan for binary division

Each iteration restores one divisor bit and consumes the corresponding bits
of both possible remainders. The borrow from the forward scan determines
which bit is written. Reversing the three scratch stacks in this way puts
the resulting words back in least-significant-bit-first order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

theorem restoreAux (feed q ds os ts d r : List Bool) (borrow : Bool)
    (ho : os.length = ds.length) (ht : ts.length = ds.length) :
    Run (5 * ds.length + 1) (.restore borrow) ⟨[], feed, d, r, q, ds, os, ts⟩
      (.digit borrow) ⟨[], feed, ds.reverse ++ d,
        (if borrow then os else ts).reverse ++ r, q, [], [], []⟩ := by
  induction ds generalizing os ts d r with
  | nil =>
    have hos : os = [] := List.length_eq_zero_iff.mp ho
    have hts : ts = [] := List.length_eq_zero_iff.mp ht
    subst os ts
    simp only [ite_self, List.reverse_nil, List.nil_append]
    exact prepend rfl (.nil ..)
  | cons b bs ih =>
    cases os with
    | nil => simp at ho
    | cons a as =>
      cases ts with
      | nil => simp at ht
      | cons c cs =>
        have tail := ih as cs (b :: d) ((if borrow then a else c) :: r)
          (Nat.succ.inj ho) (Nat.succ.inj ht)
        have selected : (if borrow then a :: as else c :: cs) =
            (if borrow then a else c) :: (if borrow then as else cs) := by cases borrow <;> rfl
        simp only [selected, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.length_cons, Nat.mul_succ]
        exact prepend rfl (prepend rfl (prepend rfl (prepend rfl (prepend rfl tail))))

/-- Restore the divisor and select the low word of the old or trial
remainder. The final empty pop transfers control to the quotient digit. -/
theorem restoreRun (feed q d original diff : List Bool) (borrow : Bool)
    (h₁ : original.length = d.length) (h₂ : diff.length = d.length) :
    Run (5 * d.length + 1) (.restore borrow)
      ⟨[], feed, [], [], q, d.reverse, original.reverse, diff.reverse⟩
      (.digit borrow) ⟨[], feed, d, if borrow then original else diff, q, [], [], []⟩ := by
  have h := restoreAux feed q d.reverse original.reverse diff.reverse [] [] borrow
    (by simpa using h₁) (by simpa using h₂)
  cases borrow <;> simpa using h

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeDivision
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restoring division in quadratic bit-stack time

This fixed finite control computes both outputs of the word RAM's unsigned
division and remainder instructions. It preserves the divisor and leaves all
temporary stacks empty. The separate zero-divisor path also works at zero
width. Every input has exactly one accepting path with the stated clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.DivisionStack

open RAMTape

theorem divideStep_length (d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    (divideStep d b r).2.length = d.length := by
  have hx : (b :: r).length = (d ++ [false]).length := by simp [hlen]
  unfold divideStep
  dsimp only
  split <;> simp [length_subScan hx, hlen]

/-- One complete quotient-digit loop, including the shift, subtraction and
the restoration of the divisor and selected remainder. -/
theorem digitRun (feed q d r : List Bool) (b : Bool) (hlen : r.length = d.length) :
    let t := divideStep d b r
    Run (10 * d.length + 4) .outer ⟨[], b :: feed, d, r, q, [], [], []⟩
      .outer ⟨[], feed, d, t.2, t.1 :: q, [], [], []⟩ := by
  let candidate := b :: r
  let trial := subScan false candidate (d ++ [false])
  let orig := candidate.take d.length
  let diff := trial.1.take d.length
  let selected := if trial.2 then orig else diff
  have hx : candidate.length = (d ++ [false]).length := by simp [candidate, hlen]
  have ho : orig.length = d.length := by simp [orig, candidate, hlen]
  have ht : diff.length = d.length := by simp [diff, trial, length_subScan hx, candidate, hlen]
  have hstep : divideStep d b r = (!trial.2, selected) := by
    unfold divideStep
    change (if trial.2 then (false, orig) else (true, diff)) = _
    dsimp only [selected]
    cases trial.2 <;> rfl
  have hfinish : Run 1 (.digit trial.2) ⟨[],feed,d,selected,q,[],[],[]⟩
      .outer ⟨[],feed,d,selected,(!trial.2)::q,[],[],[]⟩ :=
    prepend rfl (.nil ..)
  have hbody := ((forwardRun feed q d r b hlen).trans
    (restoreRun feed q d orig diff trial.2 ho ht)).trans hfinish
  dsimp only
  rw [hstep, show 10 * d.length + 4 = ((5*d.length + 1) + (5*d.length + 1) + 1) + 1 by omega]
  exact prepend rfl hbody

def divideFeed (d : List Bool) : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], q, r => (q, r)
  | b :: feed, q, r =>
    let t := divideStep d b r
    divideFeed d feed (t.1 :: q) t.2

theorem divideFeed_reverse (d x feed : List Bool) :
    divideFeed d (x.reverse ++ feed) [] (List.replicate d.length false) =
      divideFeed d feed (dividePass d x).1 (dividePass d x).2 := by
  induction x generalizing feed with
  | nil => rfl
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append, dividePass, divideFeed]
      using ih (b :: feed)

theorem outerRun (feed q d r : List Bool) (hlen : r.length = d.length) :
    let out := divideFeed d feed q r
    Run (feed.length * (10*d.length+4) + 1) .outer ⟨[],feed,d,r,q,[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  induction feed generalizing q r with
  | nil =>
    simp only [divideFeed, List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact prepend rfl (.nil ..)
  | cons b feed ih =>
    let t := divideStep d b r
    have hr := ih (t.1 :: q) t.2 (divideStep_length d r b hlen)
    have h := (digitRun feed q d r b hlen).trans hr
    simpa only [t, divideFeed, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using h

/-- Exact running time of the restoring word macro. -/
def ticks (x d : List Bool) : ℕ :=
  2 * x.length + 5 * d.length + 3 +
    if d.any id then x.length * (10 * d.length + 4) + 1 else d.length + 3 * x.length + 2

theorem divideRun (x d : List Bool) :
    let out := divideWords x d
    Run (ticks x d) .reverseInput ⟨x,[],d,[],[],[],[],[]⟩
      .done ⟨[],[],d,out.2,out.1,[],[],[]⟩ := by
  have hi := initRun x d
  cases hz : d.any id with
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hi
    simpa only [divideWords, ticks, hz, Bool.false_eq_true, ↓reduceIte] using
      hi.trans (zeroRun x d)
  | true =>
    simp only [hz, ↓reduceIte] at hi
    have ho := outerRun x.reverse [] d
      (List.replicate d.length false) (by simp)
    have he := divideFeed_reverse d x []
    simp only [List.append_nil, divideFeed] at he
    simp only [he, List.length_reverse] at ho
    simpa only [divideWords, ticks, hz, ↓reduceIte] using hi.trans ho

theorem ticks_le {x d : List Bool} (hlen : x.length = d.length) :
    ticks x d ≤ 12 * (x.length + 1)^2 := by
  unfold ticks
  rw [← hlen]
  split <;> ring_nf <;> omega

open BurstRAM PrivateRAM in
/-- Both RAM opcode results in little-endian bit-stack format. The same fixed
program table applies to every word width. -/
theorem divideWordRun {w : ℕ} (x d : Word w) :
    Run (ticks (wordBits x) (wordBits d)) .reverseInput
      ⟨wordBits x,[],wordBits d,[],[],[],[],[]⟩ .done
      ⟨[],[],wordBits d,wordBits (BinaryOp.mod.eval x d),wordBits (BinaryOp.div.eval x d),[],[],[]⟩ := by
  simpa only [divideWords_wordBits] using divideRun (wordBits x) (wordBits d)

end TapeWord.DivisionStack

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordMulValue
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.TapeWord.value_zeros
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplication on fixed-width bit tapes

In each round the multiplier supplies its next low bit. A single synchronous
scan of the other two words shifts the multiplicand and adds its selected
bits to the accumulator. Discarding the last shifted bit and the last carry
implements the word RAM's multiplication modulo its word size.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

/-- Emit the previous multiplicand bit and the current accumulator sum bit.
The finite control retains the shifted-out bit and the adder carry. -/
def mulScan (use : Bool) : Bool → Bool → List Bool → List Bool → List Bool × List Bool
  | carry, prev, b :: xs, d :: ds =>
    let sum := addBit carry (use && b) d
    let out := mulScan use sum.2 b xs ds
    (prev :: out.1, sum.1 :: out.2)
  | _, _, _, _ => ([], [])

/-- Start one shift-and-add scan with zero incoming shift bit and carry. -/
def mulRound (use : Bool) (x acc : List Bool) : List Bool × List Bool :=
  mulScan use false false x acc

/-- Consume the multiplier from low to high, retaining the two output words
between rounds. -/
def mulFold : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | use :: bits, x, acc =>
    let out := mulRound use x acc
    mulFold bits out.1 out.2

theorem length_mulScan (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    (mulScan use carry prev x acc).1.length = x.length ∧
      (mulScan use carry prev x acc).2.length = x.length := by
  induction x generalizing carry prev acc with
  | nil => cases acc <;> simp [mulScan]
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      obtain ⟨hx, ha⟩ := ih (addBit carry (use && b) d).2 b (Nat.succ.inj hlen)
      simp [mulScan, hx, ha]

theorem length_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulRound use x acc).1.length = x.length ∧ (mulRound use x acc).2.length = x.length :=
  length_mulScan use false false hlen

theorem length_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    (mulFold bits x acc).length = x.length := by
  induction bits generalizing x acc with
  | nil => exact hlen
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    exact (ih (ha.trans hx.symm)).trans hx

/-- Each finite scan discards whole multiples of the word modulus. -/
theorem mulScan_overflow (use carry prev : Bool) {x acc : List Bool}
    (hlen : acc.length = x.length) :
    ∃ shiftOverflow addOverflow : ℕ,
      2 * value x + prev.toNat =
        value (mulScan use carry prev x acc).1 + 2 ^ x.length * shiftOverflow ∧
      value acc + use.toNat * value x + carry.toNat =
        value (mulScan use carry prev x acc).2 + 2 ^ x.length * addOverflow := by
  induction x generalizing acc carry prev with
  | nil =>
    cases acc with
    | nil => exact ⟨prev.toNat, carry.toNat, by simp [mulScan, value]⟩
    | cons => simp at hlen
  | cons b xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons d ds =>
      let sum := addBit carry (use && b) d
      obtain ⟨shiftOverflow, addOverflow, hx, ha⟩ := ih sum.2 b (Nat.succ.inj hlen)
      have hbit : d.toNat + use.toNat * b.toNat + carry.toNat =
          sum.1.toNat + 2 * sum.2.toNat := by
        cases use <;> cases b <;> cases d <;> cases carry <;> decide
      refine ⟨shiftOverflow, addOverflow, ?_, ?_⟩
      · change 2 * (b.toNat + 2 * value xs) + prev.toNat =
          prev.toNat + 2 * value (mulScan use sum.2 b xs ds).1 +
            2 ^ (xs.length + 1) * shiftOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 shiftOverflow]
        omega
      · change (d.toNat + 2 * value ds) + use.toNat * (b.toNat + 2 * value xs) +
          carry.toNat = sum.1.toNat + 2 * value (mulScan use sum.2 b xs ds).2 +
            2 ^ (xs.length + 1) * addOverflow
        rw [pow_succ, Nat.mul_right_comm _ 2 addOverflow, Nat.mul_add,
          ← Nat.mul_assoc use.toNat 2, Nat.mul_right_comm use.toNat 2]
        omega

theorem value_mulRound (use : Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulRound use x acc).1 = (2 * value x) % 2 ^ x.length ∧
      value (mulRound use x acc).2 = (value acc + use.toNat * value x) % 2 ^ x.length := by
  obtain ⟨sx, sa, hx, ha⟩ := mulScan_overflow use false false hlen
  simp only [Bool.toNat_false, Nat.add_zero] at hx ha
  obtain ⟨hxl, hal⟩ := length_mulRound use hlen
  have bx := value_lt (mulRound use x acc).1
  have ba := value_lt (mulRound use x acc).2
  rw [hxl] at bx
  rw [hal] at ba
  unfold mulRound at bx ba
  rw [hx, ha, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt bx, Nat.mod_eq_of_lt ba]
  exact ⟨rfl, rfl⟩

/-- The full shift-and-add computation, including an arbitrary initial
accumulator, is the low word of the mathematical product plus that accumulator. -/
theorem value_mulFold (bits : List Bool) {x acc : List Bool} (hlen : acc.length = x.length) :
    value (mulFold bits x acc) = (value acc + value x * value bits) % 2 ^ x.length := by
  induction bits generalizing x acc with
  | nil =>
    have hb := value_lt acc
    rw [hlen] at hb
    simp [mulFold, value, Nat.mod_eq_of_lt hb]
  | cons b bits ih =>
    obtain ⟨hx, ha⟩ := length_mulRound b hlen
    obtain ⟨hvx, hva⟩ := value_mulRound b hlen
    rw [mulFold, ih (ha.trans hx.symm), hx, hvx, hva, value]
    have h := (Nat.mod_modEq (value acc + b.toNat * value x) (2 ^ x.length)).add
      ((Nat.mod_modEq (2 * value x) (2 ^ x.length)).mul_right (value bits))
    calc
      _ = (value acc + b.toNat * value x + (2 * value x) * value bits) % 2 ^ x.length := h
      _ = _ := by congr 1; ring

theorem value_replicate_false (w : ℕ) : value (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, value, ih]

/-- Starting with a zero tape produces the canonical bit string of the
word product, including when the word multiplication wraps around. -/
theorem mulFold_wordBits {w : ℕ} (a b : BurstRAM.Word w) :
    mulFold (BurstRAM.wordBits b) (BurstRAM.wordBits a) (List.replicate w false) =
      BurstRAM.wordBits (a * b) := by
  have hlen : (List.replicate w false).length = (BurstRAM.wordBits a).length := by simp
  apply eq_of_length_value
  · simp [length_mulFold _ hlen]
  · rw [value_mulFold _ hlen, value_replicate_false, Nat.zero_add, value_wordBits,
      value_wordBits, value_wordBits, BurstRAM.length_wordBits]
    rfl

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordMul
attribute [-simp] _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed bit-stack control for word multiplication

The multiplier is read from least to most significant bit. Each round
simultaneously shifts the multiplicand and conditionally adds it into the
accumulator, discarding overflow at the width of the input stacks. Two
scratch stacks restore both words to least-significant-bit-first order.
The number of control states and stacks is independent of the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Mul

open RAMTape

/-- Bit stacks for the multiplier, multiplicand, running accumulator and temporary shifted and
summed words. -/
inductive Reg
  | multiplier | multiplicand | accumulator | shifted | sum
  deriving DecidableEq

instance instFintypeReg : Fintype Reg :=
  ⟨{.multiplier, .multiplicand, .accumulator, .shifted, .sum},
    fun k => by cases k <;> simp⟩

/-- Control states for initialization and for the shift-and-add rounds that consume successive
multiplier bits. -/
inductive State
  | init | saveInit (bit : Bool) | zeroInit | restoreInit | pushInit (bit : Bool)
  | loop | scanX (use carry previous : Bool) | scanAcc (use carry previous x : Bool)
  | saveX (use next previous x out : Bool) | saveSum (use next x out : Bool)
  | reverseX | reverseSum (x : Bool) | putX (x a : Bool) | putSum (a : Bool)
  | discard | done | fail
  deriving DecidableEq, Fintype

/-- The only data in finite control are the handful of bits between pop and
push instructions. Inputs are copied into these stacks by the caller. -/
def code : StackCode Reg State
  | .init => .pop .multiplicand fun b => b.elim .restoreInit .saveInit
  | .saveInit b => .push .shifted b .zeroInit
  | .zeroInit => .push .accumulator false .init
  | .restoreInit => .pop .shifted fun b => b.elim .loop .pushInit
  | .pushInit b => .push .multiplicand b .restoreInit
  | .loop => .pop .multiplier fun b => b.elim .discard (fun use => .scanX use false false)
  | .scanX use carry previous =>
    .pop .multiplicand fun b => b.elim .reverseX (.scanAcc use carry previous)
  | .scanAcc use carry previous b => .pop .accumulator fun d =>
    d.elim .fail fun bit =>
      let step := addBit carry (use && b) bit
      .saveX use step.2 previous b step.1
  | .saveX use next previous b out => .push .shifted previous (.saveSum use next b out)
  | .saveSum use next b out => .push .sum out (.scanX use next b)
  | .reverseX => .pop .shifted fun b => b.elim .loop .reverseSum
  | .reverseSum b => .pop .sum fun a => a.elim .fail (.putX b)
  | .putX b a => .push .multiplicand b (.putSum a)
  | .putSum a => .push .accumulator a .reverseX
  | .discard => .pop .multiplicand fun b => b.elim .done (fun _ => .discard)
  | .done => .halt true
  | .fail => .halt false

/-- Install the five bit lists as the current multiplication operands, accumulator and
temporary words. -/
def store (bits x acc xr ar : List Bool) : Stacks Reg
  | .multiplier => bits
  | .multiplicand => x
  | .accumulator => acc
  | .shifted => xr
  | .sum => ar

theorem update_store (bits x acc xr ar word : List Bool) (k : Reg) :
    Function.update (store bits x acc xr ar) k word = match k with
      | .multiplier => store word x acc xr ar
      | .multiplicand => store bits word acc xr ar
      | .accumulator => store bits x word xr ar
      | .shifted => store bits x acc word ar
      | .sum => store bits x acc xr word := by
  funext i
  cases k <;> cases i <;> simp [store]

-- The instruction choice must reduce to a literal push or pop.

theorem scan_run (use carry prev : Bool) (bits x acc xr ar : List Bool)
    (hlen : acc.length = x.length) :
    StackRuns code (4 * x.length + 1) (.scanX use carry prev) (store bits x acc xr ar)
      .reverseX (store bits [] [] ((mulScan use carry prev x acc).1.reverse ++ xr)
        ((mulScan use carry prev x acc).2.reverse ++ ar)) := by
  induction x generalizing carry prev acc xr ar with
  | nil =>
    have he : acc = [] := List.length_eq_zero_iff.mp hlen
    subst acc
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact .nil ..
  | cons b x ih =>
    cases acc with
    | nil => simp at hlen
    | cons d acc =>
      have ht := ih (addBit carry (use && b) d).2 b acc (prev :: xr)
        ((addBit carry (use && b) d).1 :: ar) (Nat.succ.inj hlen)
      simp only [List.length_cons, Nat.mul_succ, mulScan, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact ht

theorem reverse_run (bits x acc xr ar : List Bool) (hlen : ar.length = xr.length) :
    StackRuns code (4 * xr.length + 1) .reverseX (store bits x acc xr ar)
      .loop (store bits (xr.reverse ++ x) (ar.reverse ++ acc) [] []) := by
  induction xr generalizing x acc ar with
  | nil =>
    have he : ar = [] := List.length_eq_zero_iff.mp hlen
    subst ar
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact .nil ..
  | cons b xr ih =>
    cases ar with
    | nil => simp at hlen
    | cons d ar =>
      simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
      exact ih (b :: x) (d :: acc) ar (Nat.succ.inj hlen)

theorem discard_run (x acc : List Bool) :
    StackRuns code (x.length + 1) .discard (store [] x acc [] []) .done (store [] [] acc [] []) := by
  induction x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b x ih => simp only [List.length_cons]; ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact ih

/-- Consume the multiplier and compute a multiply-add, with wraparound. -/
theorem loop_run (bits x acc : List Bool) (hlen : acc.length = x.length) :
    StackRuns code (bits.length * (8 * x.length + 3) + (x.length + 2))
      .loop (store bits x acc [] []) .done (store [] [] (mulFold bits x acc) [] []) := by
  induction bits generalizing x acc with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, mulFold]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact discard_run x acc
  | cons use bits ih =>
    let p := mulRound use x acc
    obtain ⟨hx, ha⟩ := length_mulRound use hlen
    have scan := scan_run use false false bits x acc [] [] hlen
    have rev := reverse_run bits [] [] p.1.reverse p.2.reverse (by simp [p, hx, ha])
    have h1 : StackRuns code (4 * x.length + 1) (.scanX use false false)
        (store bits x acc [] []) .reverseX (store bits [] [] p.1.reverse p.2.reverse) := by
      simpa [p, mulRound] using scan
    have h2 : StackRuns code (4 * x.length + 1) .reverseX
        (store bits [] [] p.1.reverse p.2.reverse) .loop (store bits p.1 p.2 [] []) := by
      simpa [p, hx] using rev
    have h3 := ih p.1 p.2 (ha.trans hx.symm)
    rw [show p.1.length = x.length from hx] at h3
    have htotal : (use :: bits).length * (8 * x.length + 3) + (x.length + 2) =
        ((4 * x.length + 1) + (4 * x.length + 1) +
        (bits.length * (8 * x.length + 3) + (x.length + 2))) + 1 := by
      simp only [List.length_cons]
      ring
    rw [htotal]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact (h1.trans h2).trans h3

theorem init_run (bits x acc xr : List Bool) :
    StackRuns code (3 * x.length + 1) .init (store bits x acc xr [])
      .restoreInit (store bits [] (List.replicate x.length false ++ acc) (x.reverse ++ xr) []) := by
  induction x generalizing acc xr with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.replicate_succ']
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (false :: acc) (b :: xr)

theorem init_restore (bits x acc xr : List Bool) :
    StackRuns code (2 * xr.length + 1) .restoreInit (store bits x acc xr [])
      .loop (store bits (xr.reverse ++ x) acc [] []) := by
  induction xr generalizing x with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xr ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: x)

/-- Start with two words and empty work stacks. The accumulator is initialized
to a zero word of the multiplicand's width. All four other stacks are empty at
exit. For equal widths `w` the time is `8*w² + 9*w + 4`. -/
theorem multiply_run (bits x : List Bool) :
    StackRuns code (bits.length * (8 * x.length + 3) + (6 * x.length + 4))
      .init (store bits x [] [] []) .done
      (store [] [] (mulFold bits x (List.replicate x.length false)) [] []) := by
  let acc := List.replicate x.length false
  have h1 := init_run bits x [] []
  have h2 := init_restore bits [] acc x.reverse
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
  have h3 := loop_run bits x acc (by simp [acc])
  convert (h1.trans h2).trans h3 using 1
  all_goals try with_reducible_and_instances rfl
  ring

/-- The multiplication opcode, at every word width, is implemented by this
single finite control. Each input and output uses the RAM word bit encoding. -/
theorem multiply_word_run {w : ℕ} (a b : BurstRAM.Word w) :
    StackRuns code (8 * w ^ 2 + 9 * w + 4) .init
      (store (BurstRAM.wordBits b) (BurstRAM.wordBits a) [] [] []) .done
      (store [] [] (BurstRAM.wordBits (BurstRAM.PrivateRAM.BinaryOp.mul.eval a b)) [] []) := by
  have h := multiply_run (BurstRAM.wordBits b) (BurstRAM.wordBits a)
  simp only [BurstRAM.length_wordBits, mulFold_wordBits] at h
  rw [show 8 * w ^ 2 + 9 * w + 4 = w * (8 * w + 3) + (6 * w + 4) by ring]
  exact h

end TapeWord.Mul

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordShiftControl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite control for a bounded variable shift

The loop removes a bit from the data and tries to subtract one from the shift
amount. Each successful subtraction fills a vacated slot with zero. If the
amount is zero, the machine puts the current bit back and copies the remaining
data to the output. If the data runs out, it discards the unused amount.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

/-- Stacks for the remaining shift amount, data word, reversed temporary data, output and
scratch bits. -/
inductive Reg
  | amount | data | temp | output | scratch
  deriving DecidableEq

instance instFintypeReg : Fintype Reg :=
  ⟨{.amount, .data, .temp, .output, .scratch}, fun k => by cases k <;> simp⟩

/-- Control for the bounded shift loop, decrementing the amount, inserting zeros, and reversing
data when implementing a left shift. -/
inductive State
  | start | prepare | putPrepare (b : Bool)
  | loop | borrow (b : Bool) | borrowFalse (b : Bool) | borrowOne
  | restore | putTrue | clear (b : Bool) | zero (b : Bool) | consume | discard
  | reverseData | putTemp (b : Bool) | restoreData | putOut (b : Bool)
  | finish | reverseOut | putFinal (b : Bool) | done
  deriving DecidableEq, Fintype

/-- Fixed control that discards at most one data bit per successful decrement and preserves the
word width by filling vacated positions with zeros. -/
def code (left : Bool) : StackCode Reg State
  | .start => .goto (if left then .prepare else .loop)
  | .prepare => .pop .temp fun b => b.elim .loop .putPrepare
  | .putPrepare b => .push .data b .prepare
  | .loop => .pop .data fun b => b.elim .discard .borrow
  | .borrow b => .pop .amount fun a => a.elim (.clear b) fun v =>
      if v then .borrowOne else .borrowFalse b
  | .borrowFalse b => .push .scratch true (.borrow b)
  | .borrowOne => .push .amount false .restore
  | .restore => .pop .scratch fun t => t.elim .consume (fun _ => .putTrue)
  | .putTrue => .push .amount true .restore
  | .clear b => .pop .scratch fun t => t.elim (.zero b) (fun _ => .clear b)
  | .zero b => .push .data b .reverseData
  | .consume => .push .output false .loop
  | .discard => .pop .amount fun a => a.elim .finish (fun _ => .discard)
  | .reverseData => .pop .data fun b => b.elim .restoreData .putTemp
  | .putTemp b => .push .temp b .reverseData
  | .restoreData => .pop .temp fun b => b.elim .finish .putOut
  | .putOut b => .push .output b .restoreData
  | .finish => .goto (if left then .reverseOut else .done)
  | .reverseOut => .pop .output fun b => b.elim .done .putFinal
  | .putFinal b => .push .temp b .reverseOut
  | .done => .halt true

/-- Place the five supplied lists on the shift amount, data, temporary, output and scratch
ports. -/
def store (amount data temp output scratch : List Bool) : Stacks Reg
  | .amount => amount
  | .data => data
  | .temp => temp
  | .output => output
  | .scratch => scratch

theorem update_store (a d t o s bits : List Bool) (k : Reg) :
    Function.update (store a d t o s) k bits = match k with
      | .amount => store bits d t o s
      | .data => store a bits t o s
      | .temp => store a d bits o s
      | .output => store a d t bits s
      | .scratch => store a d t o bits := by
  funext i
  cases k <;> cases i <;> simp [store]

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordShiftBorrow
attribute [-simp] _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at _root_.OAI.Computability.VPVNP.TapeWord.value_zeros
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subtracting one from the binary shift amount

A leading zero in the little-endian amount creates a pending one on the
scratch stack. At the first set bit, the machine clears it and restores
the pending ones. Reaching the end signals zero and clears the scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

theorem clear_run (left b : Bool) (d t o s : List Bool) :
    StackRuns (code left) (s.length + 1) (.clear b) (store [] d t o s)
      (.zero b) (store [] d t o []) := by
  induction s with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true]); exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
    exact ih

theorem restore_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * s.length + 1) .restore (store a d t o s)
      .consume (store (List.replicate s.length true ++ a) d t o []) := by
  induction s generalizing a with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true]); exact .nil ..
  | cons x s ih =>
    simp only [List.length_cons, Nat.mul_succ, List.replicate_succ', List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
    exact ih (true :: a)

theorem borrow_pending (left b : Bool) (a d t o s : List Bool) :
    ∃ k ≤ 4 * a.length + 2 * s.length + 3,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o s) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o s) .consume
          (store (List.replicate s.length true ++ a') d t o []) := by
  induction a generalizing s with
  | nil =>
    refine ⟨s.length + 1 + 1, by simp only [List.length_nil]; omega, ?_⟩
    simp only [value, ite_true, if_true]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
    exact clear_run left b d t o s
  | cons x a ih =>
    cases x with
    | true =>
      refine ⟨2 * s.length + 1 + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
      have hn : value (true :: a) ≠ 0 := by simp [value]
      simp only [hn, ↓reduceIte]
      refine ⟨false :: a, rfl, by simp [value], ?_⟩
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
      ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
      exact restore_run left (false :: a) d t o s
    | false =>
      obtain ⟨k, hk, run⟩ := ih (true :: s)
      refine ⟨k + 1 + 1, by simp only [List.length_cons] at *; omega, ?_⟩
      by_cases hz : value a = 0
      · have hz' : value (false :: a) = 0 := by simp [value, hz]
        simp only [hz', ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
        exact run
      · have hn : value (false :: a) ≠ 0 := by simp [value, hz]
        simp only [hn, ↓reduceIte]
        simp only [hz, ↓reduceIte] at run
        obtain ⟨a', hlen, hval, hr⟩ := run
        refine ⟨true :: a', by simp [hlen], ?_, ?_⟩
        · simp only [value, Bool.toNat_true, Bool.toNat_false]
          omega
        · ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
          ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store, Bool.false_eq_true, ite_false, if_false, ite_true, if_true])
          simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
          List.singleton_append] using hr

/-- A positive binary shift amount decreases by one with its width preserved.
For a zero amount, the zero branch is reached with both amount and scratch empty. -/
theorem borrow_run (left b : Bool) (a d t o : List Bool) :
    ∃ k ≤ 5 * (a.length + 1) + 5,
      if value a = 0 then
        StackRuns (code left) k (.borrow b) (store a d t o []) (.zero b) (store [] d t o [])
      else ∃ a', a'.length = a.length ∧ value a' = value a - 1 ∧
        StackRuns (code left) k (.borrow b) (store a d t o []) .consume (store a' d t o []) := by
  obtain ⟨k, hk, run⟩ := borrow_pending left b a d t o []
  exact ⟨k, by simp only [List.length_nil] at hk; omega, by simpa using run⟩

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordShiftMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stack transfers in the variable-shift machine

Each transfer pops the source and pushes its bits onto the destination.
The final empty-stack test accounts for one step beyond the two steps per
bit. Discarding the remaining shift amount needs only the pops.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape

theorem prepare_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .prepare (store a d t o s)
      .loop (store a (t.reverse ++ d) [] o s) := by
  induction t generalizing d with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: d)

theorem reverseData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * d.length + 1) .reverseData (store a d t o s)
      .restoreData (store a [] (d.reverse ++ t) o s) := by
  induction d generalizing t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: t)

theorem restoreData_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * t.length + 1) .restoreData (store a d t o s)
      .finish (store a d [] (t.reverse ++ o) s) := by
  induction t generalizing o with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: o)

theorem reverseOut_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (2 * o.length + 1) .reverseOut (store a d t o s)
      .done (store a d (o.reverse ++ t) [] s) := by
  induction o generalizing t with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b xs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih (b :: t)

theorem discard_run (left : Bool) (a d t o s : List Bool) :
    StackRuns (code left) (a.length + 1) .discard (store a d t o s)
      .finish (store [] d t o s) := by
  induction a with
  | nil => ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store]); exact .nil ..
  | cons b a ih =>
    simp only [List.length_cons]
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    exact ih

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordShiftValue
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Logical shifts on fixed-width bit tapes

A right shift drops the low bits and fills the high end with zeros. For a
left shift the tape is reversed before and after the same operation. The
number of zeros is capped at the width, so an overshift clears the tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open BurstRAM

/-- Drop and fill in the orientation determined by the shift direction. -/
def result (left : Bool) (x : List Bool) (n : ℕ) : List Bool :=
  let z := if left then x.reverse else x
  let y := z.drop n ++ List.replicate (min n z.length) false
  if left then y.reverse else y

@[simp] theorem length_result (left : Bool) (x : List Bool) (n : ℕ) :
    (result left x n).length = x.length := by
  cases left <;> simp [result] <;> omega

theorem value_drop {xs : List Bool} {n : ℕ} (hn : n ≤ xs.length) :
    value (xs.drop n) = value xs / 2 ^ n := by
  have hlen : (xs.take n).length = n := by simp [hn]
  have hlow : value (xs.take n) < 2 ^ n := by simpa only [hlen] using value_lt (xs.take n)
  have h := congrArg value (List.take_append_drop n xs)
  rw [value_append, hlen] at h
  rw [← h, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- The bit-string shift computes the RAM shift for every width and amount. -/
theorem result_wordBits {w : ℕ} (left : Bool) (x y : Word w) :
    result left (wordBits x) y.val =
      wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else .shiftRight).eval x y) := by
  apply eq_of_length_value
  · simp
  rw [value_wordBits]
  by_cases hn : y.val < w
  · have hlen : y.val ≤ (wordBits x).length := by simpa using hn.le
    cases left with
    | false =>
      have hsmall : x.val / 2 ^ y.val < 2 ^ w :=
        (Nat.div_le_self _ _).trans_lt x.isLt
      simp [result, value_append, value_drop hlen, value_wordBits, PrivateRAM.BinaryOp.eval,
        hn, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsmall]
    | true =>
      have hpow : 2 ^ w = 2 ^ y.val * 2 ^ (w - y.val) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      simp [result, List.drop_reverse, value_append, value_take_mod, value_wordBits, hn.le,
        PrivateRAM.BinaryOp.eval, hn, Nat.shiftLeft_eq, Nat.mul_comm x.val, hpow,
        Nat.mul_mod_mul_left]
  · have hdrop : (wordBits x).length ≤ y.val := by simpa using Nat.le_of_not_gt hn
    have hrev : (wordBits x).reverse.length ≤ y.val := by simpa using hdrop
    cases left <;> simp [result, List.drop_of_length_le hdrop, List.drop_of_length_le hrev,
      PrivateRAM.BinaryOp.eval, hn]

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordShift
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.StackOp.rename _root_.OAI.Computability.VPVNP.RAMTape.StackOp.returns _root_.OAI.Computability.VPVNP.RAMTape.installStacks_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-stack programs for variable word shifts

The decrement loop processes at most the width of the data word, including
when the shift amount represents an exponentially larger natural number.
Reversing the data before and after the loop implements a left shift. Both
variants leave a little-endian word and empty all their scratch stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord.Shift

open RAMTape BurstRAM

/-- The entry port depends on the operation, so a left shift can first reverse
its input onto the data stack. -/
def input (left : Bool) (amount data : List Bool) : Stacks Reg :=
  if left then store amount [] data [] [] else store amount data [] [] []

/-- Returned stack layout for a variable shift. Left shifts place the final word on the
temporary port, and right shifts place it on the output port. -/
def output (left : Bool) (bits : List Bool) : Stacks Reg :=
  if left then store [] [] bits [] [] else store [] [] [] bits []

/-- The data prefix is dropped one bit at a time. The padding is limited by
the number of bits actually removed. -/
theorem loop_run (left : Bool) (a d o : List Bool) :
    ∃ k ≤ (d.length + 1) * (5 * (a.length + 1) + 12) + 4 * d.length + 3,
      StackRuns (code left) k .loop (store a d [] o []) .finish
        (store [] [] [] (d.drop (value a) ++ (List.replicate (min (value a) d.length) false ++ o)) []) := by
  induction d generalizing a o with
  | nil =>
    refine ⟨(a.length + 1) + 1, by simp; omega, ?_⟩
    ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
    simpa using discard_run left a [] [] o []
  | cons b d ih =>
    obtain ⟨kb, hkb, run⟩ := borrow_run left b a d [] o
    by_cases hz : value a = 0
    · simp only [hz, ↓reduceIte] at run
      have hr := reverseData_run left [] (b :: d) [] o []
      have ht := restoreData_run left [] [] (b :: d).reverse o []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hr ht
      let m := 2 * (b :: d).length + 1
      have hcopy : StackRuns (code left) ((m + m) + 1) (.zero b) (store [] d [] o [])
          .finish (store [] [] [] ((b :: d) ++ o) []) := by
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact hr.trans ht
      refine ⟨(kb + ((m + m) + 1)) + 1, ?_, ?_⟩
      · simp only [m, List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · simp only [hz, Nat.zero_min, List.replicate_zero, List.nil_append, List.drop_zero]
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact run.trans hcopy
    · simp only [hz, ↓reduceIte] at run
      obtain ⟨a', hlen, hval, hrun⟩ := run
      obtain ⟨kt, hkt, htail⟩ := ih a' (false :: o)
      rw [hlen] at hkt
      have hc : StackRuns (code left) (kt + 1) .consume (store a' d [] o []) .finish
          (store [] [] [] (d.drop (value a') ++
            (List.replicate (min (value a') d.length) false ++ false :: o)) []) := by
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact htail
      refine ⟨(kb + (kt + 1)) + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [Nat.succ_mul (d.length + 1)]
        omega
      · have he : value a = value a' + 1 := by omega
        simp only [he, List.drop_succ_cons, List.length_cons, Nat.succ_min_succ,
          List.replicate_succ', List.append_assoc, List.singleton_append]
        ((first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_) <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none, update_store])
        exact hrun.trans hc

theorem start_run (left : Bool) (a x : List Bool) :
    ∃ k ≤ 2 * x.length + 2, StackRuns (code left) k .start (input left a x) .loop
      (store a (if left then x.reverse else x) [] [] []) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * x.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [input] using prepare_run true a [] x [] []

theorem finish_run (left : Bool) (y : List Bool) :
    ∃ k ≤ 2 * y.length + 2, StackRuns (code left) k .finish (store [] [] [] y []) .done
      (output left (if left then y.reverse else y)) := by
  cases left with
  | false =>
    exact ⟨1, by omega, .cons (.goto rfl) (.nil ..)⟩
  | true =>
    refine ⟨(2 * y.length + 1) + 1, by omega, .cons (.goto rfl) ?_⟩
    simpa [output] using reverseOut_run true [] [] [] y []

/-- Both variable-shift opcodes have a width-independent control and five
stacks. The instruction bound is quadratic in the width, for every amount. -/
theorem shift_run {w : ℕ} (left : Bool) (x y : Word w) :
    ∃ k ≤ 40 * (w + 1) ^ 2, StackRuns (code left) k .start (input left (wordBits y) (wordBits x))
      .done (output left (wordBits ((if left then PrivateRAM.BinaryOp.shiftLeft else
        PrivateRAM.BinaryOp.shiftRight).eval x y))) := by
  let z := if left then (wordBits x).reverse else wordBits x
  let u := z.drop y.val ++ List.replicate (min y.val z.length) false
  have hz : z.length = w := by cases left <;> simp [z]
  have hu : u.length = w := by
    simp only [u, List.length_append, List.length_drop, List.length_replicate, hz]
    omega
  obtain ⟨ka, ha, hstart⟩ := start_run left (wordBits y) (wordBits x)
  obtain ⟨kb, hb, hcore⟩ := loop_run left (wordBits y) z []
  obtain ⟨kc, hc, hend⟩ := finish_run left u
  rw [length_wordBits] at ha
  rw [hz, length_wordBits] at hb
  rw [hu] at hc
  refine ⟨ka + kb + kc, by nlinarith, ?_⟩
  have core : StackRuns (code left) kb .loop (store (wordBits y) z [] [] []) .finish
      (store [] [] [] u []) := by simpa only [value_wordBits, List.append_nil, u] using hcore
  rw [← result_wordBits]
  simpa only [result, value_wordBits] using (hstart.trans core).trans hend

end TapeWord.Shift

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISA
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite stack routines for every binary word instruction

Every routine uses two distinct operand ports and an explicit result port.
Other local stacks start empty. At a successful return every local stack
contains at most one word's worth of bits, so the caller can reclaim all
scratch space in linear time. The port embeddings leave four of sixteen
workspace slots available for operand staging.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Place the two operand bit strings on their ports and initialize_ scratch
ports to empty stacks. -/
def operandStacks {K : Type*} [DecidableEq K] (lhs rhs : K) (x y : List Bool) : Stacks K :=
  fun i => if i = lhs then x else if i = rhs then y else []

/-- The finite control table of a binary word routine and its call contract. -/
structure Kernel (op : BinaryOp) where
  /-- Finite type of local bit stacks used by the selected binary word kernel. -/
  K : Type
  /-- Finite control states of the binary word kernel, fixed independently of the operand
  width. -/
  Q : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  [decQ : DecidableEq Q]
  [finQ : Fintype Q]
  /-- Inject each kernel stack into one of the twelve reserved arithmetic stack positions. -/
  index : K → Fin 12
  index_injective : Function.Injective index
  /-- Local stack initially holding the first operand's little-endian bits. -/
  lhs : K
  /-- Distinct local stack initially holding the second operand's little-endian bits. -/
  rhs : K
  /-- Stack containing the fixed-width opcode result at an accepting return. -/
  out : K
  lhs_ne_rhs : lhs ≠ rhs
  /-- Initial control state for invoking the kernel on its two operand stacks. -/
  entry : Q
  /-- Bit-stack instructions implementing the selected binary operation at every word width. -/
  code : StackCode K Q
  run : ∀ {w : ℕ} (x y : Word w), ∃ (steps : ℕ) (exit : Q) (final : Stacks K),
    steps ≤ 40 * (w + 1)^2 ∧
    StackRuns code steps entry (operandStacks lhs rhs (wordBits x) (wordBits y)) exit final ∧
    code exit = .halt true ∧ final out = wordBits (op.eval x y) ∧ ∀ i, (final i).length ≤ w

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

/-- A successful subroutine halt serves as the caller's return boundary. -/
def Kernel.accepts {op : BinaryOp} (k : Kernel op) (q : k.Q) : Bool :=
  match k.code q with
  | .halt true => true
  | _ => false

def scanIndex : ScanPort → Fin 12
  | .left => 0
  | .right => 1
  | .tmp => 2
  | .out => 3

def scanKernel (op : ScanOp) : Kernel op.opcode where
  K := ScanPort
  Q := ScanState
  index := scanIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [scanIndex]
  lhs := .left
  rhs := .right
  out := .out
  lhs_ne_rhs := by decide
  entry := .left false
  code := scanCode op.step
  run := by
    intro w x y
    refine ⟨5 * w + 2, .done (scan op.step false (wordBits x) (wordBits y)).2,
      scanStacks [] [] [] (wordBits (op.opcode.eval x y)), ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert op.word_run x y using 1
      all_goals try with_reducible_and_instances rfl
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [scanStacks]

def mulIndex : Mul.Reg → Fin 12
  | .multiplicand => 0
  | .multiplier => 1
  | .accumulator => 2
  | .shifted => 3
  | .sum => 4

def mulKernel : Kernel .mul where
  K := Mul.Reg
  Q := Mul.State
  index := mulIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [mulIndex]
  lhs := .multiplicand
  rhs := .multiplier
  out := .accumulator
  lhs_ne_rhs := by decide
  entry := .init
  code := Mul.code
  run := by
    intro w x y
    refine ⟨8 * w ^ 2 + 9 * w + 4, .done,
      Mul.store [] [] (wordBits (BinaryOp.mul.eval x y)) [] [], ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert Mul.multiply_word_run x y using 1
      all_goals try with_reducible_and_instances rfl
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [Mul.store]

def divisionIndex : DivisionStack.Port → Fin 12
  | .input => 0
  | .feed => 1
  | .divisor => 2
  | .remainder => 3
  | .quotient => 4
  | .saved => 5
  | .original => 6
  | .difference => 7

def divisionKernel (quot : Bool) : Kernel (if quot then .div else .mod) where
  K := DivisionStack.Port
  Q := DivisionStack.State
  index := divisionIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [divisionIndex]
  lhs := .input
  rhs := .divisor
  out := if quot then .quotient else .remainder
  lhs_ne_rhs := by decide
  entry := .reverseInput
  code := DivisionStack.code
  run := by
    intro w x y
    let final : DivisionStack.Data := ⟨[], [], wordBits y, wordBits (BinaryOp.mod.eval x y),
      wordBits (BinaryOp.div.eval x y), [], [], []⟩
    refine ⟨DivisionStack.ticks (wordBits x) (wordBits y), .done, final.stacks,
      ?_, ?_, rfl, ?_, ?_⟩
    · have h := DivisionStack.ticks_le (x := wordBits x) (d := wordBits y) (by simp)
      rw [length_wordBits] at h
      omega
    · convert DivisionStack.divideWordRun x y using 1
      all_goals try with_reducible_and_instances rfl
      funext i; cases i <;> rfl
    · cases quot <;> rfl
    · intro i; cases i <;> simp [final, DivisionStack.Data.stacks]

def shiftIndex : Shift.Reg → Fin 12
  | .amount => 0
  | .data => 1
  | .temp => 2
  | .output => 3
  | .scratch => 4

def shiftKernel (left : Bool) : Kernel (if left then .shiftLeft else .shiftRight) where
  K := Shift.Reg
  Q := Shift.State
  index := shiftIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [shiftIndex]
  lhs := if left then .temp else .data
  rhs := .amount
  out := if left then .temp else .output
  lhs_ne_rhs := by cases left <;> decide
  entry := .start
  code := Shift.code left
  run := by
    intro w x y
    obtain ⟨steps, bound, run⟩ := Shift.shift_run left x y
    refine ⟨steps, .done, Shift.output left (wordBits ((if left then BinaryOp.shiftLeft else
      BinaryOp.shiftRight).eval x y)), bound, ?_, rfl, ?_, ?_⟩
    · convert run using 1
      all_goals try with_reducible_and_instances rfl
      funext i
      cases left <;> cases i <;> rfl
    · cases left <;> rfl
    · intro i
      cases left <;> cases i <;> simp [Shift.output, Shift.store]

/-- Select the fixed finite bit-stack implementation of a word RAM opcode. -/
def wordKernel : (op : BinaryOp) → Kernel op
  | .add => scanKernel .add
  | .sub => scanKernel .sub
  | .bitAnd => scanKernel .bitAnd
  | .bitOr => scanKernel .bitOr
  | .bitXor => scanKernel .bitXor
  | .mul => mulKernel
  | .div => divisionKernel true
  | .mod => divisionKernel false
  | .shiftLeft => shiftKernel true
  | .shiftRight => shiftKernel false

end TapeWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISAClear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clearing a finite set of work stacks

An opcode may retain intermediate words at its return boundary. The caller
clears those stacks before the next instruction, using one pop per bit and
one empty-stack test per selected stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

variable {r k : ℕ}

/-- Clear each listed port by popping its bits until the stack is empty, then return. -/
def clearList : List (Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | k :: ks => (clearPort k).followedBy (clearList ks)

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeWordISAStage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Register-level execution of the binary word instructions

The dispatcher stages both operands in separate stacks before executing the
arithmetic kernel. This supports every alias among the two input registers and
the destination. The result is written back, and the finite bank of temporary
stacks is cleared before the instruction returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

/-- Map a local arithmetic stack to its reserved work port in the simulated instruction
machine. -/
def kernelPort (routine : Kernel op) (i : routine.K) : Port r k :=
  .work ((routine.index i).castLE (by decide))

/-- Execute the binary opcode's fixed stack program on the designated arithmetic work ports. -/
def arithmeticKernel (op : BinaryOp) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  .ofStackCode routine.code (kernelPort routine) routine.entry routine.accepts

/-- All sixteen scratch ports cleared before control returns from the simulated instruction. -/
def workPorts (r k : ℕ) : List (Port r k) := List.ofFn (Port.work : Fin 16 → Port r k)

/-- A finite routine whose entry and control depend only on the opcode and
three register indices. Word width affects only the stack contents. -/
def binary (op : BinaryOp) (dst lhs rhs : Fin r) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  let stageL := loadOperand (.reg lhs) (kernelPort routine routine.lhs)
  let stageR := loadOperand (.reg rhs) (kernelPort routine routine.rhs)
  let result := loadOperand (kernelPort routine routine.out) (.reg dst)
  ((((stageL.followedBy stageR).followedBy (arithmeticKernel op)).followedBy result).followedBy
    (clearList (workPorts r k)))

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISAPrepare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling the deterministic work of every RAM instruction

Each fixed instruction selects one finite stack routine. Register operands are
copied before overwriting a destination. Conditional branches leave one test
bit. Operations handled by the outer call controller return immediately.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

variable {v w p r k : ℕ}

/-- Compile the deterministic portion of an instruction, staging operands and leaving a
comparison bit for a conditional jump. -/
def prepare : Instr v p r k → FiniteRoutine (Port r k)
  | .constant dst val _ => loadLiteral val.val dst
  | .publicWord dst j _ => loadOperand (.pub j) (.reg dst)
  | .stateWord dst _ => loadOperand .persistent (.reg dst)
  | .copy dst src _ => if src = dst then FiniteRoutine.ret else loadOperand (.reg src) (.reg dst)
  | .binary op dst x y _ => binary op dst x y
  | .loadPrivate dst addr _ => loadPrivate dst addr
  | .storePrivate addr src _ => storePrivate addr src
  | .jumpEq x y _ _ => compareRegs .eq x y
  | .jumpLt x y _ _ => compareRegs .lt x y
  | _ => FiniteRoutine.ret

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMTapeISADispatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One finite stack control for a fixed RAM instruction table

The control for a template contains entry and exit states for every program
counter and the finite states of its operand routines. Its states and code
are fixed before choosing a word width, public data, or a private execution.
The typed boundary states allow the caller to implement external accesses,
binary choices, the per-instruction clock and return propagation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM

variable {v w p r k : ℕ}

/-- Dispatcher states for program-counter entry, execution of its preparation routine,
instruction exit, and typed callback. -/
abbrev State (T : Template p r k) :=
  Fin p ⊕ ((i : Fin p) × (prepare (T.code i)).State) ⊕ Fin p ⊕ Callback p r

/-- Enter the fixed table at the given program counter. -/
def entry (T : Template p r k) (pc : Fin p) : State T := .inl pc

/-- Embed a typed instruction exit in the dispatcher state space. -/
def callback (T : Template p r k) (cb : Callback p r) : State T := .inr (.inr (.inr cb))

def localState (T : Template p r k) (i : Fin p) (q : (prepare (T.code i)).State) : State T :=
  .inr (.inl ⟨i, q⟩)

def finishState (T : Template p r k) (i : Fin p) : State T := .inr (.inr (.inl i))

/-- Identify precisely the outer-controller callback boundaries. -/
def resume? (T : Template p r k) : State T → Option (Callback p r)
  | .inr (.inr (.inr cb)) => some cb
  | _ => none

@[simp] theorem resume_callback (T : Template p r k) (cb : Callback p r) :
    resume? T (callback T cb) = some cb := rfl

@[simp] theorem resume_entry (T : Template p r k) (i : Fin p) : resume? T (entry T i) = none := rfl

def finishOp (T : Template p r k) (i : Instr v p r k) : StackOp (Port r k) (State T) :=
  match i with
  | .jumpEq .. | .jumpLt .. => .pop (.work 0) fun flag => callback T (exitFor i (flag.getD false))
  | _ => .goto (callback T (exitFor i false))

/-- The complete deterministic dispatch table, with callbacks initially
represented by halts. Linking replaces their behavior in the caller. -/
def code (T : Template p r k) : StackCode (Port r k) (State T)
  | .inl i => .goto (localState T i (prepare (T.code i)).body.entry)
  | .inr (.inl ⟨i, q⟩) => ((prepare (T.code i)).body.code q).rename id
      (fun next => next.elim (finishState T i) (localState T i))
  | .inr (.inr (.inl i)) => finishOp T (T.code i)
  | .inr (.inr (.inr _)) => .halt true

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StackInterpreter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time bounded execution of finite bit-stack tables

A unary clock lets the outer tape program call the existing RAM instruction
dispatcher. Halts are absorbing, so the caller may supply a uniform upper bound.
-/

namespace OAI.Computability.MultitapeWeakETH.StackInterpreter

open VPVNP.RAMTape
noncomputable section

@[ext] structure Label (Q : Type) where
  val : Q

variable {Q K X Y : Type}

def ordinal (K : Type) [Fintype K] := Fintype.equivFin K

abbrev Bank := List (List Bool)
abbrev Snapshot (Q : Type) := Label Q × Bank

/-- The port enumeration depends only on the fixed table. -/
def pack [Fintype K] (s : Stacks K) : Bank := List.ofFn (s ∘ (ordinal K).symm)

def modify [Fintype K] (k : K) (f : List Bool → List Bool) (s : Bank) := s.modify (ordinal K k).val f

def popBits (bits : List Bool) := bits.tail

end
end OAI.Computability.MultitapeWeakETH.StackInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_BitInterpreter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calling bounded disjoint-sparsification routines on tree-encoded stacks -/

namespace OAI.Computability.MultitapeWeakETH.BitInterpreter

open StackInterpreter
open scoped Classical
noncomputable section

variable {r s l : ℕ}

abbrev Control (r l : ℕ) := Option (Fin l) × (Fin r → Bool)

abbrev StateImage (r : ℕ) := Label (Fin r → Bool) × Bank

end
end OAI.Computability.MultitapeWeakETH.BitInterpreter
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Epoch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Locality of a witness for an epoch

An epoch can be replayed on any tapes with the specified contents on its
participating blocks. The other absolute cells keep their original symbols.
-/

namespace OAI.Computability.MultitapeWeakETH

open IntegerMultiplication

variable {A Q I : Type}

structure AgreesOn (cells : I → Set ℤ) (a b : TM.Config A Q I) : Prop where
  state : a.pc = b.pc
  heads : ∀ i, (a.tape i).pos = (b.tape i).pos
  contents : ∀ i z, z ∈ cells i → (a.tape i).absolute z = (b.tape i).absolute z

end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_Gluing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing a tape block between consecutive uses in a fixed trace -/

namespace OAI.Computability.MultitapeWeakETH

namespace BlockHistory

variable {I B Q : Type*} (uses : ℕ → I → Prop) [∀ t i, Decidable (uses t i)]

/-- Index of the last epoch that supplied the block before the given time. -/
def previous : ℕ → I → Option ℕ
  | 0, _ => none
  | t+1, i => if uses t i then some t else previous t i

end BlockHistory
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.VPVNP_RegularArcGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop-free regular multigraphs represented by paired arcs

Theorem 5.1 counts the oriented arcs of a multigraph, with equal
multiplicities in both directions. Each vertex has one arc per port.
Reversal pairs the arcs at opposite ends of each undirected edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

/-- A loop-free undirected multigraph with exactly `b` outgoing arcs at each vertex. -/
structure RegularArcGraph (V : Type*) (b : ℕ) where
  /-- Involutive permutation pairing each outgoing port with the oppositely oriented port of
  the same undirected edge. -/
  reverse : Equiv.Perm (V × Fin b)
  involutive : Function.Involutive reverse
  ends_ne : ∀ p, (reverse p).1 ≠ p.1

namespace RegularArcGraph

variable {V : Type*} {b : ℕ} (G : RegularArcGraph V b)

/-- Number of arcs going from `u` to `v`. -/
def multiplicity [DecidableEq V] (u v : V) : ℕ :=
  (Finset.univ.filter (fun k : Fin b ↦ (G.reverse (u, k)).1 = v)).card

/-- Positive multiplicity is equivalent to the existence of a port leading to the vertex. -/
theorem multiplicity_pos_iff [DecidableEq V] (u v : V) :
    0 < G.multiplicity u v ↔ ∃ k : Fin b, (G.reverse (u, k)).1 = v := by
  simp [multiplicity, Finset.card_pos, Finset.Nonempty]

/-- Loop-freeness gives zero diagonal in the multiplicity matrix. -/
@[simp] theorem multiplicity_self [DecidableEq V] (u : V) : G.multiplicity u u = 0 := by
  apply Nat.eq_zero_of_not_pos
  rw [G.multiplicity_pos_iff]
  exact fun ⟨k, hk⟩ ↦ G.ends_ne (u, k) hk

/-- Reversal gives a bijection between the arcs of the two orientations. -/
theorem multiplicity_symmetric [DecidableEq V] (u v : V) :
    G.multiplicity u v = G.multiplicity v u := by
  have back (x y : V) (k : Fin b) (h : (G.reverse (x, k)).1 = y) :
      G.reverse (y, (G.reverse (x, k)).2) = (x, k) := by
    subst y
    exact G.involutive (x, k)
  apply Finset.card_nbij' (fun k ↦ (G.reverse (u, k)).2) (fun l ↦ (G.reverse (v, l)).2)
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst
      (back u v k (Finset.mem_filter.mp hk).2)⟩
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst
      (back v u k (Finset.mem_filter.mp hk).2)⟩
  · intro k hk
    exact congrArg Prod.snd (back u v k (Finset.mem_filter.mp hk).2)
  · intro k hk
    exact congrArg Prod.snd (back v u k (Finset.mem_filter.mp hk).2)

end RegularArcGraph

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multipartite tensors and local restrictions

Finite coefficient arrays implement the restriction preorder of Section 2 of
*VP and VNP differ over every field*. Each party has its own finite basis. A
local restriction independently applies one matrix at each party. The ordinary
sum of arrays in the same bases differs from the direct sum, which uses separate
local coordinate blocks at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

/-- A scalar for every simultaneous choice of one basis index at each party. -/
abbrev Array (k : Type u) {J : Type v} (B : J → Type w) := ((j : J) → B j) → k

/-- A tensor given by its entries in a finite basis at each party. -/
structure Tensor (k : Type u) (J : Type v) where
  /-- The basis-index type for the tensor factor at each party. -/
  Basis : J → Type w
  finiteBasis : ∀ j, Fintype (Basis j)
  /-- The coefficients of the tensor in the specified product basis. -/
  coeff : Array k Basis

attribute [instance] Tensor.finiteBasis

variable {k : Type u} {J : Type v}

/-- Apply a linear map at each party, contracting its old index against the
corresponding column of the matrix. -/
noncomputable def applyLocal [Fintype J] [CommSemiring k] {B : J → Type*} {C : J → Type*}
    [∀ j, Fintype (B j)] (L : ∀ j, C j → B j → k) (T : Array k B) : Array k C := by
  classical exact fun c ↦ ∑ b, (∏ j, L j (c j) (b j)) * T b

/-- The tensor restriction preorder, oriented from supply to demand. -/
def Restricts [Fintype J] [CommSemiring k] (Y : Tensor.{u,v,w} k J) (X : Tensor.{u,v,w'} k J) : Prop :=
  ∃ L : ∀ j, X.Basis j → Y.Basis j → k, applyLocal L Y.coeff = X.coeff

/-- Product with parallel factors regrouped at each party. -/
def tensorProduct [Mul k] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j × U.Basis j
  finiteBasis _ := inferInstance
  coeff p := T.coeff (fun j ↦ (p j).1) * U.coeff (fun j ↦ (p j).2)

/-- The simple unit tensor with singleton bases. -/
def unit [One k] : Tensor.{u,v,w} k J where
  Basis _ := PUnit
  finiteBasis _ := inferInstance
  coeff _ := 1

/-- The all-parties equality tensor. -/
noncomputable def diagonal [Zero k] [One k] (I : Type w) [Fintype I] : Tensor k J where
  Basis _ := I
  finiteBasis _ := inferInstance
  coeff x := by classical exact if ∃ i, ∀ j, x j = i then 1 else 0

/-- The direct sum includes the first array in the left block and the second
array in the right block. The coefficient vanishes on every mixed block. -/
noncomputable def directSum [Fintype J] [CommSemiring k]
    (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) : Tensor k J where
  Basis j := T.Basis j ⊕ U.Basis j
  finiteBasis _ := inferInstance
  coeff := by
    classical
    exact applyLocal (fun _ i b ↦ if i = Sum.inl b then 1 else 0) T.coeff +
      applyLocal (fun _ i b ↦ if i = Sum.inr b then 1 else 0) U.coeff

/-- A wire has one endpoint index at `a`, one at `b`, and trivial factors at
other parties. The proof-indexed functions keep both local factors even when
the two endpoints coincide. -/
noncomputable def wire [Zero k] [One k] (a b : J) (I : Type w) [Fintype I] : Tensor k J where
  Basis j := (j = a → I) × (j = b → I)
  finiteBasis j := by classical exact inferInstance
  coeff x := by classical exact if (x a).1 rfl = (x b).2 rfl then 1 else 0

section Restrictions

variable [Fintype J] [CommSemiring k]

/-- Selecting one old coordinate at each party pulls back the coefficient array. -/
theorem applyLocal_pullback {B C : J → Type*} [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] (f : ∀ j, C j → B j) (T : Array k B) :
    applyLocal (fun j c b ↦ if f j c = b then 1 else 0) T =
      fun c ↦ T (fun j ↦ f j (c j)) := by
  classical
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

theorem applyLocal_id {B : J → Type*} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    (T : Array k B) :
    applyLocal (fun _ c b ↦ if c = b then 1 else 0) T = T :=
  applyLocal_pullback (fun _ ↦ id) T

/-- Composing two local restrictions multiplies the matrices at each party. -/
theorem applyLocal_comp {A B C : J → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
    (M : ∀ j, C j → B j → k) (L : ∀ j, B j → A j → k) (T : Array k A) :
    applyLocal M (applyLocal L T) =
      applyLocal (fun j c a ↦ ∑ b, M j c b * L j b a) T := by
  classical
  funext c
  simp only [applyLocal, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem Restricts.refl (T : Tensor k J) : Restricts T T := by
  classical
  exact ⟨_, applyLocal_id T.coeff⟩

theorem Restricts.trans {T U V : Tensor k J} (hTU : Restricts T U) (hUV : Restricts U V) :
    Restricts T V := by
  obtain ⟨L, hL⟩ := hTU
  obtain ⟨M, hM⟩ := hUV
  exact ⟨_, (applyLocal_comp M L T.coeff).symm.trans (by rw [hL, hM])⟩

/-- Relabeling the finite bases at every party gives mutual local restrictions. -/
theorem restricts_of_reindex {T U : Tensor k J} (e : ∀ j, U.Basis j ≃ T.Basis j)
    (h : ∀ c, U.coeff c = T.coeff (fun j ↦ e j (c j))) :
    Restricts T U ∧ Restricts U T := by
  classical
  constructor
  · exact ⟨_, (applyLocal_pullback (fun j ↦ e j) T.coeff).trans (funext h).symm⟩
  · refine ⟨_, (applyLocal_pullback (fun j ↦ (e j).symm) U.coeff).trans ?_⟩
    funext b
    simp [h]

end Restrictions

section Products

variable [Fintype J] [CommSemiring k]

/-- Independent restrictions of two tensors combine after the parallel local
factors are regrouped, by taking their Kronecker products at each party. -/
theorem Restricts.tensorProduct {T T' U U' : Tensor k J} (hT : Restricts T T')
    (hU : Restricts U U') : Restricts (tensorProduct T U) (tensorProduct T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  refine ⟨fun j p q ↦ L j p.1 q.1 * M j p.2 q.2, ?_⟩
  funext c
  let f (b : ∀ j, T.Basis j) := (∏ j, L j (c j).1 (b j)) * T.coeff b
  let g (b : ∀ j, U.Basis j) := (∏ j, M j (c j).2 (b j)) * U.coeff b
  change (∑ b : ∀ j, T.Basis j × U.Basis j,
    (∏ j, L j (c j).1 (b j).1 * M j (c j).2 (b j).2) *
      (T.coeff (fun j ↦ (b j).1) * U.coeff (fun j ↦ (b j).2))) =
    T'.coeff (fun j ↦ (c j).1) * U'.coeff (fun j ↦ (c j).2)
  rw [← hL, ← hM]
  change _ = (∑ b, f b) * ∑ b, g b
  calc
    _ = ∑ p : (∀ j, T.Basis j) × (∀ j, U.Basis j), f p.1 * g p.2 := by
      apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow J T.Basis U.Basis)
      intro b
      rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
      rfl
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

end Products

section DirectSum
variable [Fintype J] [CommSemiring k]

/-- Coefficients on the first block of the direct sum. -/
theorem directSum_coeff_inl [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inl (x j)) = T.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- Coefficients on the second block of the direct sum. -/
theorem directSum_coeff_inr [Nonempty J] (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → U.Basis j) :
    (directSum T U).coeff (fun j ↦ Sum.inr (x j)) = U.coeff x := by
  classical
  simp [directSum, applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

/-- An entry using the left block at one party and the right block at another is zero. -/
theorem directSum_coeff_mixed (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J)
    (x : (j : J) → T.Basis j ⊕ U.Basis j) {a b : J} {i : T.Basis a} {l : U.Basis b}
    (ha : x a = Sum.inl i) (hb : x b = Sum.inr l) :
    (directSum T U).coeff x = 0 := by
  classical
  have hleft (y : (j : J) → T.Basis j) : ¬ ∀ j, x j = Sum.inl (y j) := by
    intro h
    simpa [hb] using h b
  have hright (y : (j : J) → U.Basis j) : ¬ ∀ j, x j = Sum.inr (y j) := by
    intro h
    simpa [ha] using h a
  simp [directSum, applyLocal, Fintype.prod_boole, hleft, hright]

/-- A local map on a direct sum acts separately on the two blocks, after which
the resulting arrays are added in the ordinary sense. -/
theorem applyLocal_directSum {C : J → Type*} (T : Tensor.{u,v,w} k J)
    (U : Tensor.{u,v,w'} k J) (L : ∀ j, C j → (T.Basis j ⊕ U.Basis j) → k) :
    applyLocal L (directSum T U).coeff =
      applyLocal (fun j c b ↦ L j c (.inl b)) T.coeff +
      applyLocal (fun j c b ↦ L j c (.inr b)) U.coeff := by
  classical
  funext c
  simp only [directSum, applyLocal, Pi.add_apply, Fintype.prod_boole, ite_mul,
    one_mul, zero_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  congr 1 <;> rw [Finset.sum_comm] <;> apply Finset.sum_congr rfl <;> intro x hx <;>
    simp [← funext_iff]

end DirectSum

/-- Local restrictions on the two summands act independently on the corresponding
blocks at each party. -/
theorem directSum_restricts [Fintype J] [CommSemiring k]
    {T : Tensor k J} {U : Tensor k J} {T' : Tensor k J} {U' : Tensor k J} (hT : Restricts T T') (hU : Restricts U U') :
    Restricts (directSum T U) (directSum T' U') := by
  classical
  obtain ⟨L, hL⟩ := hT
  obtain ⟨M, hM⟩ := hU
  let K (j : J) (c : T'.Basis j ⊕ U'.Basis j) (b : T.Basis j ⊕ U.Basis j) : k :=
    match c, b with
    | .inl x, .inl y => L j x y
    | .inr x, .inr y => M j x y
    | _, _ => 0
  refine ⟨K, (applyLocal_directSum (C := fun j ↦ T'.Basis j ⊕ U'.Basis j) T U K).trans ?_⟩
  simp only [directSum, ← hL, ← hM, applyLocal_comp]
  congr 1
  · apply congrArg (fun m ↦ applyLocal m T.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]
  · apply congrArg (fun m ↦ applyLocal m U.coeff)
    funext j c b
    cases c <;> simp [K, ite_mul]

section Summand
variable [Fintype J] [CommSemiring k] [Nonempty J]

/-- Projection onto the first coordinate block restricts a direct sum to its first summand. -/
theorem directSum_restricts_left (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (directSum T U) T := by
  classical
  let L (j : J) (c : T.Basis j) : T.Basis j ⊕ U.Basis j → k :=
    Sum.elim (fun b ↦ if c = b then 1 else 0) (fun _ ↦ 0)
  refine ⟨L, (applyLocal_directSum (C := T.Basis) T U L).trans ?_⟩
  change applyLocal (fun j (c x : T.Basis j) ↦ if c = x then 1 else 0) T.coeff +
      applyLocal (fun _ _ _ ↦ 0) U.coeff = T.coeff
  funext c
  simp [applyLocal, Fintype.prod_boole, ← funext_iff, ite_mul]

end Summand

/-- The tensor enforcing equality of the indices at both ends of every edge.
The local basis lists its incoming and outgoing endpoint indices separately. -/
noncomputable def wireNetwork [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] : Tensor k J where
  Basis j := ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)
  finiteBasis _ := by classical exact inferInstance
  coeff x := by classical exact ∏ e, if (x (a e)).1 e rfl = (x (b e)).2 e rfl then 1 else 0

/-- Encode a global assignment of indices to edges as the local half-wire
assignments at a party. This is the point on the diagonal of the wire tensor. -/
def edgeAssignment {E : Type*} (a b : E → J) {I : E → Type w} (x : (e : E) → I e) (j : J) :
    ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e) :=
  ⟨fun e _ ↦ x e, fun e _ ↦ x e⟩

def endpointEquiv {E : Type*} (a b : E → J) (I : E → Type w) :
    (((e : E) → I e) × ((e : E) → I e)) ≃
      ((j : J) → ((e : E) → j = a e → I e) × ((e : E) → j = b e → I e)) where
  toFun xy _ := ⟨fun e _ ↦ xy.1 e, fun e _ ↦ xy.2 e⟩
  invFun x := ⟨fun e ↦ (x (a e)).1 e rfl, fun e ↦ (x (b e)).2 e rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext j
    apply Prod.ext
    · funext e h
      subst j
      rfl
    · funext e h
      subst j
      rfl

open scoped Classical in
/-- Contraction of the equality network leaves exactly one sum per edge,
including when there are parallel edges or repeated parties. -/
theorem applyLocal_wireNetwork [Fintype J] [CommSemiring k] {E : Type*} [Fintype E]
    (a b : E → J) (I : E → Type w) [∀ e, Fintype (I e)] {C : J → Type*}
    (L : ∀ j, C j → (wireNetwork (k := k) a b I).Basis j → k) (c : (j : J) → C j) :
    applyLocal L (wireNetwork a b I).coeff c =
      ∑ x : (e : E) → I e, ∏ j, L j (c j) (edgeAssignment a b x j) := by
  classical
  unfold applyLocal
  let f := fun z : (j : J) → (wireNetwork (k := k) a b I).Basis j ↦
    (∏ j, L j (c j) (z j)) * (wireNetwork (k := k) a b I).coeff z
  change (∑ z, f z) = _
  calc
    _ = ∑ xy, f (endpointEquiv a b I xy) := ((endpointEquiv a b I).sum_comp f).symm
    _ = _ := ?_
  dsimp only [f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  simp [wireNetwork, endpointEquiv, Fintype.prod_boole, ← funext_iff, mul_ite, edgeAssignment]

end WireTensor

namespace WireTensor

variable {k : Type u} {J : Type v} [Fintype J] [Nonempty J]

/-- A nonzero coefficient gives a restriction to the unit tensor. Each party
selects its coordinate, and one party divides by the selected coefficient. -/
theorem restricts_unit_of_ne_zero [Field k] (T : Tensor.{u,v,w} k J) (hT : T.coeff ≠ 0) :
    Restricts T (unit.{u,v,0} (k := k) (J := J)) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, T.coeff p ≠ 0 :=
    Classical.not_forall.mp (fun h ↦ hT (funext h))
  let a : J := Classical.choice inferInstance
  let L (j : J) (_ : PUnit) (i : T.Basis j) : k :=
    if i = p j then (if j = a then (T.coeff p)⁻¹ else 1) else 0
  refine ⟨L, ?_⟩
  funext c
  change (∑ b : (j : J) → T.Basis j, (∏ j, L j (c j) (b j)) * T.coeff b) = 1
  rw [Finset.sum_eq_single p]
  · simpa [L, Finset.prod_ite_eq'] using inv_mul_cancel₀ hp
  · intro b _ hbp
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ p j := Classical.not_forall.mp (fun h ↦ hbp (funext h))
    have hprod : (∏ j, L j (c j) (b j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj])
    rw [hprod, zero_mul]
  · simp

/-- The diagonal indexed by all tuples of basis coordinates restricts to
the tensor, giving the product of the local dimensions as a rank bound.
One party contributes the selected coefficient, and all parties check their
component of the tuple. -/
theorem diagonal_restricts_of_card [CommSemiring k] (T : Tensor.{u,v,w} k J) :
    Restricts (diagonal (Fin (∏ j, Fintype.card (T.Basis j)))) T := by
  classical
  let I := Fin (∏ j, Fintype.card (T.Basis j))
  let e : ((j : J) → T.Basis j) ≃ I := Fintype.equivFinOfCardEq Fintype.card_pi
  let a : J := Classical.choice inferInstance
  let L (j : J) (i : T.Basis j) (s : I) : k :=
    if i = e.symm s j then (if j = a then T.coeff (e.symm s) else 1) else 0
  refine ⟨L, ?_⟩
  funext p
  simp only [applyLocal, diagonal]
  rw [Finset.sum_eq_single (fun _ ↦ e p)]
  · simp [L, Finset.prod_ite_eq']
  · intro x _ hx
    split_ifs with hdiag
    · obtain ⟨s, hs⟩ := hdiag
      obtain ⟨j, hj⟩ : ∃ j, p j ≠ e.symm s j := by
        apply Classical.not_forall.mp
        intro he
        have hep : e p = s := by rw [funext he, e.apply_symm_apply]
        exact hx (funext (fun i ↦ (hs i).trans hep.symm))
      have hprod : (∏ j, L j (p j) (x j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hs j, hj])
      rw [hprod, zero_mul]
    · simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end WireTensor

namespace WireTensor

theorem nonpos_of_nat_mul_bounded {x C : ℝ} (h : ∀ m : ℕ, (m : ℝ) * x ≤ C) :
    x ≤ 0 := by
  by_contra! hx
  obtain ⟨m, hm⟩ := exists_nat_gt (C / x)
  exact (not_lt_of_ge (h m)) ((div_lt_iff₀ hx).mp hm)

/-- In Section 2.1, the monotonicity and multiplicativity of the value on
integer-dimensional wires force the power law. For each power of `q`, compare
the adjacent powers of two and then apply the same comparison to their images. -/
theorem monotone_dimension_power_law (f : ℕ →* ℝ) (hf : Monotone f) {q : ℕ} (hq : 0 < q) :
    f q = (q : ℝ) ^ (Real.log (f 2) / Real.log 2) := by
  have hf_one (i : ℕ) (hi : 0 < i) : 1 ≤ f i := by
    simpa using hf (show 1 ≤ i from hi)
  have hf_pos (i : ℕ) (hi : 0 < i) : 0 < f i := zero_lt_one.trans_le (hf_one i hi)
  have hb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 ≤ Real.log (f 2) := Real.log_nonneg (hf_one _ (by decide))
  have hlog {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : Real.log i ≤ Real.log j :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij)
  have hbounds (m : ℕ) :
      (m : ℝ) * (Real.log (f q) * Real.log 2 - Real.log q * Real.log (f 2)) ≤
          Real.log (f 2) * Real.log 2 ∧
      (m : ℝ) * (Real.log q * Real.log (f 2) - Real.log (f q) * Real.log 2) ≤
          Real.log (f 2) * Real.log 2 := by
    let r := Nat.log 2 (q ^ m)
    have hlo : 2 ^ r ≤ q ^ m := Nat.pow_log_le_self 2 (pow_ne_zero _ hq.ne')
    have hhi : q ^ m ≤ 2 ^ r.succ := (Nat.lt_pow_succ_log_self (by decide) _).le
    have hlo_log := hlog (by positivity) hlo
    have hhi_log := hlog (pow_pos hq _) hhi
    have hlo_image := Real.log_le_log (hf_pos _ (by positivity)) (hf hlo)
    have hhi_image := Real.log_le_log (hf_pos _ (pow_pos hq _)) (hf hhi)
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_succ] at hlo_log hhi_log
    simp only [map_pow, Real.log_pow, Nat.cast_succ] at hlo_image hhi_image
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hhi_image hb.le,
        mul_le_mul_of_nonneg_right hlo_log hd]
    · linarith only [mul_le_mul_of_nonneg_right hlo_image hb.le,
        mul_le_mul_of_nonneg_right hhi_log hd]
  have hcross : Real.log (f q) * Real.log 2 = Real.log q * Real.log (f 2) :=
    le_antisymm (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).1))
      (sub_nonpos.mp (nonpos_of_nat_mul_bounded fun m ↦ (hbounds m).2))
  rw [Real.rpow_def_of_pos (by exact_mod_cast hq), ← Real.exp_log (hf_pos q hq)]
  congr 1
  calc
    Real.log (f q) = (Real.log q * Real.log (f 2)) / Real.log 2 :=
      (eq_div_iff hb.ne').mpr hcross
    _ = _ := by ring


section WireArithmetic

variable {k : Type u} {J : Type v}

section Wires

variable [Fintype J] [CommSemiring k]

/-- Swapping the endpoints of a wire permutes the local bases. -/
theorem wire_swap (a b : J) (I : Type*) [Fintype I] :
    Restricts (wire (k := k) a b I) (wire b a I) ∧
      Restricts (wire (k := k) b a I) (wire a b I) := by
  classical
  apply restricts_of_reindex (fun _ ↦ Equiv.prodComm _ _)
  intro z
  change (if (z b).1 rfl = (z a).2 rfl then (1 : k) else 0) =
    if (z a).2 rfl = (z b).1 rfl then 1 else 0
  rw [@eq_comm _ ((z b).1 rfl) ((z a).2 rfl)]

/-- A wire on a smaller index set is obtained by coordinate selection at its endpoints. -/
theorem wire_restricts_of_embedding (a b : J) {I K : Type*} [Fintype I] [Fintype K]
    (e : I ↪ K) : Restricts (wire (k := k) a b K) (wire a b I) := by
  classical
  let f (j : J) (z : (j = a → I) × (j = b → I)) :
      (j = a → K) × (j = b → K) := (e ∘ z.1, e ∘ z.2)
  refine ⟨_, (applyLocal_pullback f (wire (k := k) a b K).coeff).trans ?_⟩
  funext z
  simp [wire, f]

theorem wire_restricts_of_le (a b : J) {m n : ℕ} (h : m ≤ n) :
    Restricts (wire (k := k) a b (Fin n)) (wire a b (Fin m)) :=
  wire_restricts_of_embedding a b (Fin.castLEEmb h)

/-- The two coordinate components of an ordered pair give the two parallel wires. -/
theorem wire_tensorProduct (a b : J) (I K : Type*) [Fintype I] [Fintype K] :
    Restricts (wire (k := k) a b (I × K)) (tensorProduct (wire a b I) (wire a b K)) ∧
      Restricts (tensorProduct (wire (k := k) a b I) (wire a b K)) (wire a b (I × K)) := by
  classical
  let e (j : J) :
      ((j = a → I) × (j = b → I)) × ((j = a → K) × (j = b → K)) ≃
        ((j = a → I × K) × (j = b → I × K)) :=
    { toFun := fun z ↦ (fun h ↦ (z.1.1 h, z.2.1 h), fun h ↦ (z.1.2 h, z.2.2 h))
      invFun := fun z ↦ ((fun h ↦ (z.1 h).1, fun h ↦ (z.2 h).1),
                         (fun h ↦ (z.1 h).2, fun h ↦ (z.2 h).2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  apply restricts_of_reindex e
  intro z
  have he : (e a (z a)).1 rfl = (e b (z b)).2 rfl ↔
      (z a).1.1 rfl = (z b).1.2 rfl ∧ (z a).2.1 rfl = (z b).2.2 rfl :=
    Prod.mk.injEq _ _ _ _ |>.to_iff
  simp only [wire, tensorProduct]
  split_ifs <;> simp_all <;> contradiction

end Wires

section UnitWires

variable [Fintype J] [CommSemiring k]

/-- A one-dimensional wire is the simple unit, including when its endpoints coincide. -/
theorem wire_one (a b : J) :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a b (Fin 1)) ∧
      Restricts (wire (k := k) a b (Fin 1)) unit.{u,v,0} := by
  classical
  let (j : J) : Unique ((j = a → Fin 1) × (j = b → Fin 1)) :=
    uniqueOfSubsingleton (fun _ ↦ 0, fun _ ↦ 0)
  apply restricts_of_reindex (fun j ↦ Equiv.equivPUnit ((j = a → Fin 1) × (j = b → Fin 1)))
  intro z
  simp [wire, unit, Subsingleton.elim ((z a).1 rfl) ((z b).2 rfl)]

/-- A loop carries both endpoint indices at a single party, so its Kronecker
delta can be created by a linear map from that party's one-dimensional leg. -/
theorem unit_restricts_loop (a : J) (I : Type*) [Fintype I] :
    Restricts (unit.{u,v,0} (k := k) (J := J)) (wire a a I) := by
  classical
  let L (j : J) (z : (j = a → I) × (j = a → I)) (_ : PUnit) : k :=
    if ∀ h, z.1 h = z.2 h then 1 else 0
  refine ⟨L, ?_⟩
  funext z
  have he : (∀ j, ∀ h : j = a, (z j).1 h = (z j).2 h) ↔ (z a).1 rfl = (z a).2 rfl :=
    ⟨fun h ↦ h a rfl, fun h _ eq ↦ by subst eq; exact h⟩
  change (∑ x : J → PUnit, (∏ j, L j (z j) (x j)) * 1) = _
  rw [Fintype.sum_unique]
  simp [wire, L, Fintype.prod_boole, he]

end UnitWires

/-- Contracting the common endpoint of two wires produces the wire between
their outside endpoints. This works even when some of the three parties coincide. -/
theorem restricts_wire_triangle [Fintype J] [CommSemiring k] (a b c : J)
    (I : Type w) [Fintype I] :
    Restricts (tensorProduct (wire (k := k) a b I) (wire b c I)) (wire a c I) := by
  classical
  let ok (j : J) (z : (wire (k := k) a c I).Basis j)
      (y : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) : Prop :=
    (∀ h : j = a, z.1 h = y.1.1 h) ∧ (∀ h : j = b, y.1.2 h = y.2.1 h) ∧
      (∀ h : j = c, z.2 h = y.2.2 h)
  refine ⟨fun j z y ↦ if ok j z y then 1 else 0, ?_⟩
  funext z
  let y₀ (j : J) : (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j :=
    ((fun _ ↦ (z a).1 rfl, fun _ ↦ (z a).1 rfl),
     (fun _ ↦ (z c).2 rfl, fun _ ↦ (z c).2 rfl))
  have hok : (∀ j, ok j (z j) (y₀ j)) ↔ (z a).1 rfl = (z c).2 rfl := by
    refine ⟨fun h ↦ (h b).2.1 rfl, fun h j ↦ ⟨?_, ?_, ?_⟩⟩
    · rintro rfl
      rfl
    · rintro rfl
      exact h
    · rintro rfl
      rfl
  have uniqueY (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j)
      (h : ∀ j, ok j (z j) (y j))
      (hl : (y a).1.1 rfl = (y b).1.2 rfl) (hr : (y b).2.1 rfl = (y c).2.2 rfl) :
      y = y₀ := by
    funext j
    apply Prod.ext
    · apply Prod.ext
      · funext hj
        subst j
        exact ((h a).1 rfl).symm
      · funext hj
        subst j
        exact hl.symm.trans ((h a).1 rfl).symm
    · apply Prod.ext
      · funext hj
        subst j
        exact hr.trans ((h c).2.2 rfl).symm
      · funext hj
        subst j
        exact ((h c).2.2 rfl).symm
  have product (y : ∀ j, (tensorProduct (wire (k := k) a b I) (wire b c I)).Basis j) :
      (∏ j, if ok j (z j) (y j) then (1 : k) else 0) =
        if ∀ j, ok j (z j) (y j) then 1 else 0 := Fintype.prod_boole (p := fun j ↦ ok j (z j) (y j))
  rw [applyLocal, Finset.sum_eq_single y₀]
  · rw [product, if_congr hok (rfl : (1 : k) = 1) (rfl : (0 : k) = 0)]
    simp [tensorProduct, wire, y₀]
  · intro y _ hy
    rw [product]
    simp only [tensorProduct, wire]
    split_ifs with h hl hr <;> simp only [zero_mul, mul_zero, one_mul]
    exact (hy (uniqueY y h hl hr)).elim
  · simp

end WireArithmetic

end WireTensor


universe z

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WireSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points on finite multipartite tensors

A spectral point of Section 2 of *VP and VNP differ over every field* is a
nonnegative, normalized, additive and multiplicative function that is monotone
under local linear restriction. This presentation uses coefficient arrays and
derives invariance under mutual restrictions from monotonicity.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor

/-- A spectral point on finite multipartite tensors over `k`. -/
structure SpectralPoint (k : Type u) (J : Type v) [Field k] [Fintype J] where
  /-- The nonnegative real value assigned to each tensor by this point of the asymptotic
  spectrum. -/
  value : Tensor.{u,v,0} k J → ℝ≥0
  monotone {Y X} : Restricts Y X → value X ≤ value Y
  value_unit : value unit = 1
  value_zero (T) : T.coeff = 0 → value T = 0
  value_directSum (T U) : value (directSum T U) = value T + value U
  value_tensorProduct (T U) : value (tensorProduct T U) = value T * value U

section Diagonals

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

/-- A bijection of labels gives mutual restrictions between the diagonals. -/
theorem diagonal_reindex_mutual {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    Restricts (diagonal (k := k) (J := J) I) (diagonal K) ∧
      Restricts (diagonal (k := k) (J := J) K) (diagonal I) := by
  apply restricts_of_reindex (fun _ ↦ e.symm)
  intro x
  change J → K at x
  have h : (∃ i : K, ∀ j, x j = i) ↔ (∃ i : I, ∀ j, e.symm (x j) = i) := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, fun j ↦ congrArg e.symm (hi j)⟩
    · rintro ⟨i, hi⟩
      exact ⟨e i, fun j ↦ (e.apply_symm_apply (x j)).symm.trans (congrArg e (hi j))⟩
  simp only [diagonal]
  split_ifs <;> tauto

theorem diagonal_sum_coeff [Nonempty J] {I K : Type} [Fintype I] [Fintype K]
    (x : J → I ⊕ K) :
    (directSum (diagonal I) (diagonal K)).coeff x = (diagonal (k := k) (I ⊕ K)).coeff x := by
  classical
  by_cases h : ∃ i, ∀ j, x j = i
  · obtain ⟨i | i, hi⟩ := h
    · have hx : x = fun _ ↦ Sum.inl i := funext hi
      rw [hx]
      exact (directSum_coeff_inl (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
    · have hx : x = fun _ ↦ Sum.inr i := funext hi
      rw [hx]
      exact (directSum_coeff_inr (diagonal I) (diagonal K) (fun _ ↦ i)).trans (by simp [diagonal])
  · simp only [directSum, Pi.add_apply, applyLocal, diagonal, Fintype.prod_boole, h, ↓reduceIte]
    calc
      _ = (0 : k) + 0 := by
        apply congrArg₂ (· + ·)
        all_goals
          apply Finset.sum_eq_zero
          intro y _
          split_ifs with hy ha
          · obtain ⟨a, ha⟩ := ha
            exact False.elim (h ⟨_, fun j ↦ by rw [hy j, ha j]⟩)
          all_goals simp
      _ = _ := by simp

/-- The diagonal on a disjoint union and the direct sum of the diagonals have
the same coefficients in the sum basis. -/
theorem diagonal_sum_mutual [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    Restricts (diagonal (k := k) (J := J) (I ⊕ K)) (directSum (diagonal I) (diagonal K)) ∧
      Restricts (directSum (diagonal (k := k) (J := J) I) (diagonal K)) (diagonal (I ⊕ K)) :=
  restricts_of_reindex (fun _ ↦ Equiv.refl _) diagonal_sum_coeff

/-- A one-dimensional diagonal is mutually restrictable with the unit. -/
theorem diagonal_unit_mutual :
    Restricts (diagonal (k := k) (J := J) (Fin 1)) unit.{u,v,0} ∧
      Restricts (unit.{u,v,0} (k := k) (J := J)) (diagonal (Fin 1)) := by
  apply restricts_of_reindex (fun _ ↦ Equiv.ofUnique PUnit (Fin 1))
  intro x
  have h : ∃ i : Fin 1, ∀ j : J, Equiv.ofUnique PUnit (Fin 1) (x j) = i :=
    ⟨0, fun _ ↦ Subsingleton.elim _ _⟩
  simp only [unit, diagonal]
  split_ifs <;> tauto

end Diagonals

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Mutual restrictions give equal spectral values. -/
theorem value_eq_of_mutual {T U : Tensor.{u,v,0} k J} (h : Restricts T U ∧ Restricts U T) :
    F.value T = F.value U := le_antisymm (F.monotone h.2) (F.monotone h.1)

/-- Changing the finite index set of a diagonal by a bijection preserves its value. -/
theorem value_diagonal_congr {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (diagonal I) = F.value (diagonal K) :=
  F.value_eq_of_mutual (diagonal_reindex_mutual e)

/-- The diagonal indexed by a disjoint union is the direct sum of its two diagonals. -/
theorem value_diagonal_sum [Nonempty J] (I K : Type) [Fintype I] [Fintype K] :
    F.value (diagonal (I ⊕ K)) = F.value (diagonal I) + F.value (diagonal K) :=
  (F.value_eq_of_mutual (diagonal_sum_mutual I K)).trans (F.value_directSum _ _)

theorem value_diagonal_one : F.value (diagonal (Fin 1)) = 1 :=
  (F.value_eq_of_mutual diagonal_unit_mutual).trans F.value_unit

/-- Every spectral point has value `n` on the `n`-dimensional all-parties diagonal. -/
theorem value_diagonal_fin [Nonempty J] (n : ℕ) : F.value (diagonal (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    apply F.value_zero
    funext x
    simp [diagonal]
  | succ n ih =>
    calc
      F.value (diagonal (Fin (n + 1))) = F.value (diagonal (Fin n ⊕ Fin 1)) :=
        (F.value_diagonal_congr finSumFinEquiv).symm
      _ = F.value (diagonal (Fin n)) + F.value (diagonal (Fin 1)) := F.value_diagonal_sum _ _
      _ = _ := by rw [ih, F.value_diagonal_one, Nat.cast_succ]

/-- The coordinate rank bound controls the spectral value of every tensor. -/
theorem value_le_basis_product [Nonempty J] (T : Tensor.{u,v,0} k J) :
    F.value T ≤ (∏ j, Fintype.card (T.Basis j) : ℕ) :=
  (F.monotone (diagonal_restricts_of_card T)).trans_eq (F.value_diagonal_fin _)

end SpectralPoint


variable {k : Type u} {J : Type v} [Field k] [Fintype J]

namespace SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Equal wire index cardinalities give equal spectral values. -/
theorem value_wire_equiv (a b : J) {I K : Type} [Fintype I] [Fintype K] (e : I ≃ K) :
    F.value (wire a b I) = F.value (wire a b K) :=
  F.value_eq_of_mutual ⟨wire_restricts_of_embedding _ _ e.symm.toEmbedding,
    wire_restricts_of_embedding _ _ e.toEmbedding⟩

/-- The spectral value of a wire as a multiplicative function of its dimension. -/
noncomputable def wireDimension (a b : J) : ℕ →* ℝ where
  toFun q := F.value (wire a b (Fin q))
  map_one' := by
    exact_mod_cast (F.value_eq_of_mutual (wire_one a b)).symm.trans F.value_unit
  map_mul' m n := by
    have h := F.value_wire_equiv a b (finProdFinEquiv (m := m) (n := n))
    rw [F.value_eq_of_mutual (wire_tensorProduct a b (Fin m) (Fin n)),
      F.value_tensorProduct] at h
    exact_mod_cast h.symm

theorem wireDimension_monotone (a b : J) : Monotone (F.wireDimension a b) :=
  fun _ _ h ↦ NNReal.coe_le_coe.mpr (F.monotone (wire_restricts_of_le a b h))

theorem one_le_wireDimension (a b : J) {q : ℕ} (hq : 0 < q) : 1 ≤ F.wireDimension a b q := by
  simpa using F.wireDimension_monotone a b (show 1 ≤ q from hq)

/-- Base-two logarithm of the two-dimensional wire value, as in Section 2.1. -/
noncomputable def wireDistance (a b : J) : ℝ :=
  Real.log (F.wireDimension a b 2) / Real.log 2

theorem wireDistance_self (a : J) : F.wireDistance a a = 0 := by
  have hle := (F.monotone (unit_restricts_loop a (Fin 2))).trans_eq F.value_unit
  have heq := le_antisymm (show F.wireDimension a a 2 ≤ 1 by exact_mod_cast hle)
    (F.one_le_wireDimension a a (by decide))
  simp [wireDistance, heq]

theorem wireDistance_comm (a b : J) : F.wireDistance a b = F.wireDistance b a := by
  exact congrArg (fun x : ℝ≥0 ↦ Real.log x / Real.log 2)
    (F.value_eq_of_mutual (wire_swap a b (Fin 2)))

theorem wireDistance_triangle (a b c : J) :
    F.wireDistance a c ≤ F.wireDistance a b + F.wireDistance b c := by
  have h := F.monotone (restricts_wire_triangle a b c (Fin 2))
  rw [F.value_tensorProduct] at h
  have hval : F.wireDimension a c 2 ≤ F.wireDimension a b 2 * F.wireDimension b c 2 := by
    exact_mod_cast h
  have hp (i j : J) : 0 < F.wireDimension i j 2 := zero_lt_one.trans_le
    (F.one_le_wireDimension i j (by decide))
  have hlog := Real.log_le_log (hp a c) hval
  rw [Real.log_mul (hp a b).ne' (hp b c).ne'] at hlog
  simpa only [wireDistance, ← add_div] using
    div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- The wire pseudometric induced by a spectral point on the party set. -/
@[instance_reducible] noncomputable def wirePseudoMetric : PseudoMetricSpace J where
  dist := F.wireDistance
  dist_self := F.wireDistance_self
  dist_comm := F.wireDistance_comm
  dist_triangle := F.wireDistance_triangle

end SpectralPoint

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a center to a tensor

In the star construction of Theorem 2.4, the added party holds one end of
every wire. Its product basis is indexed by the full tuple of leaf indices.
A covector at the center can therefore specify the entries of an arbitrary
old-party tensor independently.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- Extend an old tuple of indices by an index for the additional party. -/
def withCenter {B : Option J → Type w} (c : B none) (x : (j : J) → B (some j)) :
    (t : Option J) → B t
  | none => c
  | some j => x j

/-- Embed an old tensor by using a one-dimensional factor at the center. -/
def embedOld (T : Tensor.{u,v,w} k J) : Tensor.{u,v,w} k (Option J) where
  Basis
    | none => PUnit
    | some j => T.Basis j
  finiteBasis
    | none => inferInstance
    | some j => T.finiteBasis j
  coeff x := T.coeff (fun j ↦ x (some j))

/-- Evaluate a covector on the center leg while keeping all the old legs. -/
def contractCenter [CommSemiring k] (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Tensor.{u,v,w} k J where
  Basis j := T.Basis (some j)
  finiteBasis j := T.finiteBasis (some j)
  coeff x := ∑ c, ξ c * T.coeff (withCenter c x)

/-- A tensor power with its copies indexed by `Fin n` and their local legs
grouped at each party. -/
def tensorPowerFin [CommMonoid k] (n : ℕ) (T : Tensor.{u,v,w} k J) :
    Tensor.{u,v,w} k J where
  Basis j := Fin n → T.Basis j
  finiteBasis j := inferInstanceAs (Fintype (Fin n → T.Basis j))
  coeff x := ∏ a, T.coeff (fun j ↦ x j a)


end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PlacedTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Moving local tensor factors to a common party set

Under the placement of roles at parties used in Lemma 2.3 of *VP and VNP differ
over every field*, independent linear maps on the original roles still act
locally. At a party that carries several roles their matrix entries multiply.
Regrouping tensor products, the unit tensor and zero arrays also commute with
placement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v w
variable {k : Type u} {J : Type v} {R : Type} [Fintype R] [Fintype J]

/-- A global assignment of the placed indices is the same as an assignment of
the original indices, including when several roles share a party. -/
def placedAssignmentEquiv (p : R → J) (B : R → Type w) :
    ((r : R) → B r) ≃ ((j : J) → (r : R) → j = p r → B r) where
  toFun x _ r _ := x r
  invFun y r := y (p r) r rfl
  left_inv _ := rfl
  right_inv y := by
    funext j r h
    subst j
    rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placed local kernels of a wire network

Equation (7.1) of *VP and VNP differ over every field* sums over motif choices
and then over one shared assignment per edge of the chosen output network.
A choice determines the topology, the widths, and the placement of whole old
vertex factors. Contracting the expansion against arbitrary factors only
requires independent old half-wire indices inside each new site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open WireTensor

/-- An indexed wire network. The payload alphabet can vary from edge to edge. -/
structure Network where
  /-- Finite type of sites where the network's half-wire payloads are assigned. -/
  Site : Type
  siteFintype : Fintype Site
  /-- Finite type of individual directed wires whose endpoint payloads are equated by the
  network tensor. -/
  Edge : Type
  edgeFintype : Fintype Edge
  /-- Source site of a directed wire, where its outgoing half-wire payload is assigned. -/
  src : Edge → Site
  /-- Destination site of a directed wire, where its incoming half-wire payload is assigned. -/
  dst : Edge → Site
  /-- Finite alphabet of possible payloads shared by the two ends of each wire. -/
  Payload : Edge → Type
  payloadFintype : ∀ e, Fintype (Payload e)

attribute [instance] Network.siteFintype Network.edgeFintype Network.payloadFintype

/-- Independent assignments to all incoming and outgoing half-wires at a site. -/
abbrev Network.Half (N : Network) (v : N.Site) :=
  ((e : N.Edge) → v = N.src e → N.Payload e) × ((e : N.Edge) → v = N.dst e → N.Payload e)

variable {k : Type*} [CommSemiring k]

/-- The equality of the two half-wire indices on each edge. -/
noncomputable abbrev Network.tensor (N : Network) (k : Type*) [CommSemiring k] :=
  wireNetwork (k := k) N.src N.dst N.Payload

/-- Product of wire equality indicators on a global half-wire assignment. -/
noncomputable def Network.coeff (N : Network) (a : ∀ u, N.Half u) : k :=
  (N.tensor k).coeff a

/-- Local old indices assigned to a single new site by the placement. -/
abbrev Placed {U V : Type} (p : U → V) (B : U → Type) (v : V) :=
  (u : U) → v = p u → B u

/-- One admitted term of a substep. Its network and placement can depend on
the entire list of selected motif terms. -/
structure Term (k : Type*) (old : Network) where
  /-- New network used in this summand of the compression step. -/
  output : Network
  /-- Assigns each old site to the new site that receives its half-wire data. -/
  place : old.Site → output.Site
  /-- Local coefficient at a new site, depending on the old half-wire data placed there and on
  the new half-wire assignment. -/
  kernel : ∀ v, Placed place old.Half v → output.Half v → k

open scoped Classical in
/-- Wire expansion in one term, read as a local map on the output wire tensor. -/
noncomputable def Term.value {N : Network} (t : Term k N) (a : ∀ u, N.Half u) : k :=
  applyLocal t.kernel (t.output.tensor k).coeff (placedAssignmentEquiv t.place N.Half a)

open scoped Classical in
/-- Each term of (7.1) uses exactly one sum per new edge, including parallel
edges. Both ends of the edge use the same payload. -/
theorem Term.value_eq_edgeSum {N : Network} (t : Term k N) (a : ∀ u, N.Half u) :
    t.value a = ∑ z : (e : t.output.Edge) → t.output.Payload e,
      ∏ v, t.kernel v (fun u _ ↦ a u) (edgeAssignment t.output.src t.output.dst z v) :=
  applyLocal_wireNetwork t.output.src t.output.dst t.output.Payload t.kernel
    (placedAssignmentEquiv t.place N.Half a)

/-- A substep specifies its finite term list and the coefficient identity. -/
structure Step (k : Type*) [CommSemiring k] (old : Network) where
  /-- Finite index type of terms in the exact expansion of the old network's coefficient. -/
  Choice : Type
  choiceFintype : Fintype Choice
  /-- Output network, placement and local kernels chosen by a term index. -/
  term : Choice → Term k old
  exact_eq : ∀ a, old.coeff a = ∑ i, (term i).value a

attribute [instance] Step.choiceFintype

/-- A layout before contraction of wires whose two endpoints land at the
same output site. Each of these wires has one payload, owned by that site. -/
structure Layout (k : Type*) (old : Network) where
  /-- Network of exposed wires remaining after internal labels are summed. -/
  output : Network
  /-- Assigns each old site to the output site at which its data enter the local coefficient. -/
  place : old.Site → output.Site
  /-- Finite type of absorbed wires or other internal summation indices. -/
  Internal : Type
  internalFintype : Fintype Internal
  /-- Finite alphabet summed over at each internal index. -/
  Label : Internal → Type
  labelFintype : ∀ e, Fintype (Label e)
  /-- Output site responsible for summing the label at each internal index. -/
  owner : Internal → output.Site
  /-- Local coefficient before summation, depending on the old data placed at the site, its
  internal labels and its exposed half-wires. -/
  entry : ∀ v, Placed place old.Half v → Placed owner Label v → output.Half v → k

attribute [instance] Layout.internalFintype Layout.labelFintype

open scoped Classical in
/-- Summing each absorbed edge once, inside the kernel at its owner. -/
noncomputable def Layout.term {N : Network} (L : Layout k N) : Term k N where
  output := L.output
  place := L.place
  kernel v a z := ∑ h : Placed L.owner L.Label v, L.entry v a h z

open scoped Classical in
/-- Local sums over internal wires are equal to one global assignment to the
internal wires. The shared edge indices of the output are summed separately. -/
theorem Layout.term_value {N : Network} (L : Layout k N) (a : ∀ u, N.Half u) :
    L.term.value a = ∑ z : (e : L.output.Edge) → L.output.Payload e,
      ∑ h : (e : L.Internal) → L.Label e,
        ∏ v, L.entry v (fun u _ ↦ a u) (fun e _ ↦ h e)
          (edgeAssignment L.output.src L.output.dst z v) := by
  rw [Term.value_eq_edgeSum]
  apply Finset.sum_congr rfl
  intro z _
  change (∏ v, ∑ h : Placed L.owner L.Label v,
    L.entry v (fun u _ ↦ a u) h (edgeAssignment L.output.src L.output.dst z v)) = _
  rw [Fintype.prod_sum]
  symm
  exact Fintype.sum_equiv (placedAssignmentEquiv L.owner L.Label) _ _ (fun _ ↦ rfl)

open scoped Classical in
/-- Assemble exact motif expansions into a step of (7.1). The hypotheses
describe the original demand factorization, the individual motif identities,
and the two properties of the selected layout: its payload bijection and
the regrouping of its map entries. The layout may depend on the whole list
of selectors. -/
noncomputable def Step.ofMotifProduct {N : Network} {M : Type} [Fintype M]
    (C : M → Type) [∀ m, Fintype (C m)] (X : (m : M) → C m → Type)
    [∀ m i, Fintype (X m i)]
    (demand : M → ((u : N.Site) → N.Half u) → k)
    (contribution : (m : M) → (i : C m) → X m i → ((u : N.Site) → N.Half u) → k)
    (old_eq : ∀ a, N.coeff a = ∏ m, demand m a)
    (motif_eq : ∀ m a, demand m a = ∑ i, ∑ x, contribution m i x a)
    (L : ((m : M) → C m) → Layout k N)
    (split : ∀ s, ((m : M) → X m (s m)) ≃
      ((e : (L s).output.Edge) → (L s).output.Payload e) × ((e : (L s).Internal) → (L s).Label e))
    (group : ∀ s x a, (∏ m, contribution m (s m) (x m) a) =
      ∏ v, (L s).entry v (fun u _ ↦ a u) (fun e _ ↦ (split s x).2 e)
        (edgeAssignment (L s).output.src (L s).output.dst (split s x).1 v)) : Step k N where
  Choice := (m : M) → C m
  choiceFintype := inferInstance
  term s := (L s).term
  exact_eq a := by
    simp only [old_eq, motif_eq, Fintype.prod_sum, Layout.term_value]
    apply Finset.sum_congr rfl
    intro s _
    let f (z : ((e : (L s).output.Edge) → (L s).output.Payload e) ×
        ((e : (L s).Internal) → (L s).Label e)) :=
      ∏ v, (L s).entry v (fun u _ ↦ a u) (fun e _ ↦ z.2 e)
        (edgeAssignment (L s).output.src (L s).output.dst z.1 v)
    exact (Fintype.sum_equiv (split s) _ f (fun x ↦ group s x a)).trans
      (Fintype.sum_prod_type f)

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Beneš routing for controlled local address permutations

The network uses a fixed sequence of target positions for each block width. At a switch
only the target changes, by XOR with a function of the remaining bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes
open Finset

/-- Each edge prescribes the XOR of the colors at its endpoints. -/
structure Equation (V : Type*) where
  left : V
  right : V
  parity : Bool

section Compile
variable {V : Type*} [DecidableEq V]

/-- The table stores a component name and relative color for each port. -/
abbrev Labels (V : Type*) := List (V × (V × Bool))

def label (t : Labels V) (v : V) : V × Bool := (t.lookup v).getD (v,false)

def amend (x y : V × Bool) (parity : Bool) (v : V × Bool) : V × Bool :=
  if v.1 = y.1 then (x.1, v.2 ^^ (x.2 ^^ y.2 ^^ parity)) else v

/-- Two sequential reads obtain the endpoint labels. One pass renames one component,
flipping all its relative colors when the two previous choices of orientation disagree. -/
def joinLabels (e : Equation V) (t : Labels V) : Labels V :=
  let u := label t e.left
  let v := label t e.right
  t.map fun row => (row.1, amend u v e.parity row.2)

def compileEquations (eqs : List (Equation V)) (t : Labels V) : Labels V :=
  eqs.foldl (fun s e => joinLabels e s) t

@[simp] theorem compile_length (eqs : List (Equation V)) (t : Labels V) :
    (compileEquations eqs t).length = t.length := by
  induction eqs generalizing t with
  | nil => rfl
  | cons e tl ih =>
    change (compileEquations tl (joinLabels e t)).length = _
    simpa [joinLabels] using ih (joinLabels e t)

def initialLabels (ports : List V) : Labels V := ports.map fun v => (v,v,false)

end Compile

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Word-table operations for one Beneš node -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

abbrev RawTable := List (List Bool × List Bool)

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.NearSquareRoot_CRTControlledBenesCompiler
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniformly charged preparation of the Beneš switch tables

A switch is located by a depth, the bits above it and the remaining bits below it.
Descend along those upper bits, recomputing only the requested child subtable. Subtables
never grow. This bounds the complete traversal by one polynomial with fixed exponent,
independently of depth. Enumerating all addresses and depths then gives all switch
decisions in both halves of the network.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes

abbrev Key := List Bool

end Benes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WalkEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Barycentric smoothing of a finite walk

Section 5.3 of *VP and VNP differ over every field* bounds the squared-distance
Poincaré constant of the Cesàro average of powers of a lazy walk. All energies
here multiply the paper's averages by the number of vertices. This common
factor cancels in the Poincaré inequality.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]

/-- Sum of squared lengths over the directed edges with the given weights. -/
noncomputable def walkEnergy (A : Matrix ι ι ℝ) (x : ι → X) : ℝ :=
  ∑ i, ∑ j, A i j * dist (x j) (x i) ^ 2

/-- Poincaré inequality in the normalization obtained by multiplying the paper's
variance and edge energy by the order of the graph. -/
def HasPoincareBound (X : Type*) [PseudoMetricSpace X] (A : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  ∀ x : ι → X, (∑ i, ∑ j, dist (x i) (x j) ^ 2) / Fintype.card ι ≤ γ * walkEnergy A x

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_GraphRounding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rounding a symmetric stochastic matrix to a regular multigraph

At the end of Section 5.2 of *VP and VNP differ over every field*, arc
multiplicities are rounded up from half the desired degree times each
transition probability. The missing arcs are loops. The normalized walk
of the resulting multigraph preserves at least half of every edge energy.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

/-- The transition matrix associated to a regular graph's integral arc counts. -/
noncomputable def normalizeArcs (M : Matrix ι ι ℕ) (h : ℕ) : Matrix ι ι ℝ :=
  fun i j ↦ (M i j : ℝ) / h

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefresh
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the degree-restoring step

Section 7.3 of *VP and VNP differ over every field* concatenates all the old
wires over one base arc and replaces the segment ties in each block of ports
by a term of a fixed expander motif. There are two internal ties per ordered
pair of distinct ports. The external widths cost at most `d₀ L`; across all
blocks the internal demands cost at most `2 L`. The comparison constant
`2 γ d₀ / dH` for the metric motif is independent of the order of the block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

open SpectralGeometry

variable {B : Type*} [Fintype B] {D dH : ℕ}

/-- The two copies distinguish the incoming and outgoing ties between ports. -/
abbrev Tie (D : ℕ) := Bool × {q : Fin D × Fin D // q.1 ≠ q.2}

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Indexed directed regular wire graphs

In Section 7 of *VP and VNP differ over every field* each vertex has `d`
outgoing and `d` incoming slots. A permutation sends each outgoing slot to
the unique incoming slot of its arc. The two numberings are independent.
An arc translates its source lane by its own displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A directed multigraph with separate incoming and outgoing slot numberings. -/
structure SlotGraph (V : Type*) (d : ℕ) where
  /-- The permutation matching each outgoing base slot to the incoming base slot at the other
  end of its directed arc. -/
  target : Equiv.Perm (V × Fin d)
  ends_ne : ∀ p, (target p).1 ≠ p.1

/-- A base slot graph equipped with its lane displacements. -/
structure LiftedSlots (V : Type*) (d : ℕ) (L : Type*) where
  /-- The directed slot graph whose arcs are lifted over the lane group. -/
  base : SlotGraph V d
  /-- The lane increment assigned to each outgoing base slot, added to the source lane to
  obtain the target lane. -/
  displacement : V × Fin d → L

namespace LiftedSlots

variable {V L : Type*} {d : ℕ} [AddCommGroup L] (G : LiftedSlots V d L)

/-- Match each actual outgoing slot to its actual incoming slot. The inverse
recovers the source base arc and subtracts its displacement. -/
def actualTarget : Equiv.Perm ((V × Fin d) × L) where
  toFun p := (G.base.target p.1, p.2 + G.displacement p.1)
  invFun q := (G.base.target.symm q.1, q.2 - G.displacement (G.base.target.symm q.1))
  left_inv := by rintro ⟨p, g⟩; simp
  right_inv := by rintro ⟨q, g⟩; simp

@[simp] theorem actualTarget_apply (p : V × Fin d) (g : L) :
    G.actualTarget (p, g) = (G.base.target p, g + G.displacement p) := rfl

@[simp] theorem actualTarget_symm_apply (q : V × Fin d) (g : L) :
    G.actualTarget.symm (q, g) =
      (G.base.target.symm q, g - G.displacement (G.base.target.symm q)) := rfl

/-- Forget the lane structure, retaining the full directed regular graph. -/
def actualGraph : SlotGraph (V × L) d where
  target :=
    let e := Equiv.prodAssoc V L (Fin d) |>.trans
      ((Equiv.refl V).prodCongr (Equiv.prodComm L (Fin d))) |>.trans
      (Equiv.prodAssoc V (Fin d) L).symm
    e.trans (G.actualTarget.trans e.symm)
  ends_ne := by
    rintro ⟨⟨x, g⟩, i⟩ h
    exact G.base.ends_ne (x,i) (congrArg (fun z : V × L => z.1) h)

@[simp] theorem actualGraph_target (x : V) (g : L) (i : Fin d) :
    G.actualGraph.target ((x,g),i) =
      (((G.base.target (x,i)).1, g + G.displacement (x,i)), (G.base.target (x,i)).2) := rfl

@[simp] theorem actualGraph_target_symm (y : V) (g : L) (i : Fin d) :
    G.actualGraph.target.symm ((y,g),i) =
      (((G.base.target.symm (y,i)).1, g - G.displacement (G.base.target.symm (y,i))),
        (G.base.target.symm (y,i)).2) := rfl

end LiftedSlots

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshTopology
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The regular topology after a degree refresh

Section 7.3 of *VP and VNP differ over every field* promotes the port
coordinate to a base label. Each port has a single external arc, one
internal arc per expander slot, and cyclic padding arcs. The external arc
retains the old shift of the remaining lane. Internal and padding arcs
stay within a block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V H L : Type*} {D dH d₀ : ℕ}

/-- Relabeling the port component of the old lane leaves a bijection of positions. -/
def refreshPositions (port : H ≃ Fin D) : V × (H × L) ≃ (V × Fin D) × L :=
  ((Equiv.refl V).prodCongr (port.prodCongr (Equiv.refl L))).trans (Equiv.prodAssoc _ _ _).symm

@[simp] theorem refreshPositions_apply (port : H ≃ Fin D) (v : V) (j : H) (g : L) :
    refreshPositions port (v,j,g) = ((v,port j),g) := rfl

/-- Group old outgoing slots by their source block and slot, keeping the old
port as the last index within each bundle. The same indexing applies to
incoming slots. -/
def bundleCoordinates (port : H ≃ Fin D) :
    ((V × Fin D) × (H × L)) ≃ ((V × L) × Fin D) × Fin D where
  toFun p := (((p.1.1, p.2.2), p.1.2), port p.2.1)
  invFun p := ((p.1.1.1, p.1.2), (port.symm p.2, p.1.1.2))
  left_inv _ := by simp
  right_inv _ := by simp

/-- A source block and slot determine the destination block and incoming slot. -/
def bundleTarget [AddCommGroup L] (G : LiftedSlots V D (H × L)) :
    Equiv.Perm ((V × L) × Fin D) :=
  (LiftedSlots.mk G.base (fun p => (G.displacement p).2)).actualGraph.target

@[simp] theorem bundleTarget_apply [AddCommGroup L] (G : LiftedSlots V D (H × L))
    (x : V) (g : L) (i : Fin D) :
    bundleTarget G ((x,g),i) =
      (((G.base.target (x,i)).1, g + (G.displacement (x,i)).2), (G.base.target (x,i)).2) := rfl

/-- The port component of the displacement bijects each source bundle's
ordered segments with the old ports at the destination. -/
def bundlePort [AddCommGroup H] (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D)
    (b : (V × L) × Fin D) : Equiv.Perm (Fin D) :=
  port.symm.trans ((Equiv.addRight (G.displacement (b.1.1,b.2)).1).trans port)

@[simp] theorem bundlePort_apply [AddCommGroup H] (G : LiftedSlots V D (H × L))
    (port : H ≃ Fin D) (b : (V × L) × Fin D) (j : Fin D) :
    bundlePort G port b j = port (port.symm j + (G.displacement (b.1.1,b.2)).1) := rfl

/-- Express the original matching in bundle coordinates. The destination
block and slot are independent of the source segment, which is relabeled by
the port translation of the old arc. -/
theorem actualTarget_bundleCoordinates [AddCommGroup H] [AddCommGroup L]
    (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (b : (V × L) × Fin D) (j : Fin D) :
    bundleCoordinates port (G.actualTarget ((bundleCoordinates port).symm (b,j))) =
      (bundleTarget G b, bundlePort G port b j) := rfl

/-- A slot is external, internal, or a copy of the cyclic padding arc. -/
abbrev RefreshSlot (dH d₀ : ℕ) := Fin 1 ⊕ (Fin dH ⊕ Fin (d₀ - (dH + 1)))

/-- Number the three classes of slots in their stated order. -/
def refreshSlots (hd : dH + 1 ≤ d₀) : RefreshSlot dH d₀ ≃ Fin d₀ :=
  ((Equiv.refl (Fin 1)).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

def refreshTarget (G : SlotGraph V D) (P : SlotGraph (Fin D) dH) :
    Equiv.Perm ((V × Fin D) × RefreshSlot dH d₀) where
  toFun
    | (p, .inl k) => (G.target p, .inl k)
    | ((v,j), .inr (.inl k)) => ((v,(P.target (j,k)).1), .inr (.inl (P.target (j,k)).2))
    | ((v,j), .inr (.inr k)) => ((v,finRotate D j), .inr (.inr k))
  invFun
    | (p, .inl k) => (G.target.symm p, .inl k)
    | ((v,j), .inr (.inl k)) =>
      ((v,(P.target.symm (j,k)).1), .inr (.inl (P.target.symm (j,k)).2))
    | ((v,j), .inr (.inr k)) => ((v,(finRotate D).symm j), .inr (.inr k))
  left_inv p := by
    rcases p with ⟨⟨v,j⟩, k | k | k⟩ <;> simp [-finRotate_apply, -finRotate_symm_apply]
  right_inv p := by
    rcases p with ⟨⟨v,j⟩, k | k | k⟩ <;> simp [-finRotate_apply, -finRotate_symm_apply]

theorem rotate_ne_self (hD : 1 < D) (j : Fin D) : finRotate D j ≠ j := by
  have : NeZero D := ⟨by omega⟩
  rw [finRotate_apply]
  intro h
  have hz : (1 : Fin D) = 0 := add_left_cancel (a := j) (show j + 1 = j + 0 by simpa using h)
  have := congrArg Fin.val hz
  simp [Nat.mod_eq_of_lt hD] at this

/-- The new base slot graph has degree exactly `d₀` in both directions
and each arc joins distinct base vertices. -/
def refreshBase (G : SlotGraph V D) (P : SlotGraph (Fin D) dH) (hD : 1 < D)
    (hd : dH + 1 ≤ d₀) : SlotGraph (V × Fin D) d₀ where
  target :=
    let e := (Equiv.refl (V × Fin D)).prodCongr (refreshSlots hd)
    e.symm.trans ((refreshTarget G P).trans e)
  ends_ne := by
    rintro ⟨⟨v,j⟩, i⟩
    obtain ⟨k | k | k, rfl⟩ := (refreshSlots hd).surjective i
    · simpa [refreshTarget] using fun he : G.target (v,j) = (v,j) =>
        G.ends_ne (v,j) (congrArg Prod.fst he)
    · simpa [refreshTarget] using P.ends_ne (j,k)
    · simpa [refreshTarget] using rotate_ne_self hD j

/-- The sole external wire preserves the old shift on the remaining lane.
All internal wires and cyclic padding wires have zero displacement. -/
def degreeRefresh [Zero L] (G : LiftedSlots V D (H × L)) (P : SlotGraph (Fin D) dH)
    (hD : 1 < D) (hd : dH + 1 ≤ d₀) : LiftedSlots (V × Fin D) d₀ L where
  base := refreshBase G.base P hD hd
  displacement := fun p => match (refreshSlots hd).symm p.2 with
    | .inl _ => (G.displacement p.1).2
    | .inr _ => 0

variable [AddCommGroup L] (G : LiftedSlots V D (H × L)) (P : SlotGraph (Fin D) dH)
  (hD : 1 < D) (hd : dH + 1 ≤ d₀)

-- Apply the three slot-specific simp rules before the generic `LiftedSlots.actualGraph_target`.
/-- The old outgoing slot is the source port of the bundled external wire;
the old incoming slot is its destination port. -/
@[simp high] theorem degreeRefresh_external (p : V × Fin D) (g : L) :
    (degreeRefresh G P hD hd).actualGraph.target ((p,g), refreshSlots hd (.inl 0)) =
      ((G.base.target p, g + (G.displacement p).2), refreshSlots hd (.inl 0)) := by
  simp [LiftedSlots.actualGraph_target, degreeRefresh, refreshBase, refreshTarget]

/-- Expander slots connect ports of the same block with the expander's
specified outgoing and incoming slot numbers. -/
@[simp high] theorem degreeRefresh_internal (v : V) (j : Fin D) (g : L) (k : Fin dH) :
    (degreeRefresh G P hD hd).actualGraph.target
      (((v,j),g), refreshSlots hd (.inr (.inl k))) =
      (((v,(P.target (j,k)).1),g), refreshSlots hd (.inr (.inl (P.target (j,k)).2))) := by
  simp [LiftedSlots.actualGraph_target, degreeRefresh, refreshBase, refreshTarget]

/-- Each padding slot is a separate copy of the edge to the cyclic successor. -/
@[simp high] theorem degreeRefresh_padding (v : V) (j : Fin D) (g : L) (k : Fin (d₀ - (dH + 1))) :
    (degreeRefresh G P hD hd).actualGraph.target
      (((v,j),g), refreshSlots hd (.inr (.inr k))) =
      (((v,finRotate D j),g), refreshSlots hd (.inr (.inr k))) := by
  simp [LiftedSlots.actualGraph_target, degreeRefresh, refreshBase, refreshTarget]

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact external-wire contraction in the degree refresh

Section 7.3 of *VP and VNP differ over every field* consumes one port index
per lane and concatenates all port payloads on each old base arc in source
port order. At each block, outgoing and incoming half-wires are tied to their
segments of the appropriate external wires. Summing the external payloads
restores the old network coefficient for every assignment of its half-wires.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

/-- A block and slot index the external bundle. The final coordinate gives an old source port. -/
abbrev Arc (B : Type*) (d : ℕ) := (B × Fin d) × Fin d

/-- A payload of a given bit width. -/
abbrev Word (width : ℕ) := Fin width → Bool

variable {B H L V : Type*} {d : ℕ}

/-- Reindex the old matching by its block, slot and source port. -/
def oldPortMatching [AddCommGroup H] [AddCommGroup L] (G : LiftedSlots V d (H × L))
    (label : H ≃ Fin d) : Equiv.Perm (Arc (V × L) d) :=
  (bundleCoordinates label).symm.trans (G.actualTarget.trans (bundleCoordinates label))

@[simp] theorem oldPortMatching_apply [AddCommGroup H] [AddCommGroup L]
    (G : LiftedSlots V d (H × L)) (label : H ≃ Fin d) (s : (V × L) × Fin d) (j : Fin d) :
    oldPortMatching G label (s,j) = (bundleTarget G s, bundlePort G label s j) :=
  actualTarget_bundleCoordinates G label s j

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshMotif
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The internal demand tensor of a degree refresh

In Section 7.3 of *VP and VNP differ over every field*, the nonlocal segment
ties in one block form two copies of the directed complete graph on the
ports, with its loops removed. The omitted ties are diagonal checks performed
locally. The remaining ties are evaluated on the binary wire basis used in
Theorem 6.1. An ordinary sum identity for this motif thus substitutes directly
into the external-wire contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open WireTensor DegreeRefresh

variable {B R : Type*} {d : ℕ}

/-- Each demand edge starts at the port bearing the old half-wire. -/
def tieSource (e : Tie d) : Fin d := e.2.val.1

/-- Its other endpoint is the slot port bearing the external segment. -/
def tieTarget (e : Tie d) : Fin d := e.2.val.2

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkIso
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabelling a placed wire-network expansion

Bijections on sites, edges and individual payload alphabets preserve each
wire equality. Transporting both the input and a choice-dependent output
therefore preserves the exact identity for a substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

/-- A relabelling of sites and edges, with a bijection on the alphabet of each wire. -/
structure Network.Iso (N M : Network) where
  /-- Bijection carrying sites of the original network to sites of the relabelled network. -/
  site : N.Site ≃ M.Site
  /-- Bijection carrying individual wires to the relabelled wires, including parallel wires. -/
  edge : N.Edge ≃ M.Edge
  src : ∀ e, site (N.src e) = M.src (edge e)
  dst : ∀ e, site (N.dst e) = M.dst (edge e)
  /-- For each original wire, a bijection from its payload alphabet to the alphabet of its
  image wire. -/
  payload : ∀ e, N.Payload e ≃ M.Payload (edge e)


namespace Network.Iso

variable {N M : Network}

/-- Pull a half-wire assignment at an image site back to its original site. -/
def pullHalf (f : N.Iso M) (u : N.Site) (a : M.Half (f.site u)) : N.Half u :=
  ⟨fun e h ↦ (f.payload e).symm (a.1 (f.edge e) ((congrArg f.site h).trans (f.src e))),
   fun e h ↦ (f.payload e).symm (a.2 (f.edge e) ((congrArg f.site h).trans (f.dst e)))⟩

/-- Pull every site's independent half-wire assignment back along the isomorphism. -/
def pull (f : N.Iso M) (a : ∀ u, M.Half u) (u : N.Site) : N.Half u :=
  f.pullHalf u (a (f.site u))

theorem src_at {v : M.Site} {e : M.Edge} (a : ∀ u, M.Half u) (h : v = M.src e) :
    (a v).1 e h = (a (M.src e)).1 e rfl := by cases h; rfl

theorem dst_at {v : M.Site} {e : M.Edge} (a : ∀ u, M.Half u) (h : v = M.dst e) :
    (a v).2 e h = (a (M.dst e)).2 e rfl := by cases h; rfl

/-- The network equality tensor is invariant under the relabelling. -/
theorem coeff_pull {k : Type*} [CommSemiring k] (f : N.Iso M) (a : ∀ u, M.Half u) :
    N.coeff (k := k) (f.pull a) = M.coeff a := by
  classical
  unfold Network.coeff Network.tensor WireTensor.wireNetwork
  apply Fintype.prod_equiv f.edge
  intro e
  simp only [pull, pullHalf, src_at a, dst_at a, Equiv.apply_eq_iff_eq]

end Network.Iso

variable {N M : Network} {k : Type*}

/-- Transport the placements and local kernels of one term along input and output
network isomorphisms. -/
noncomputable def Term.reindex (t : Term k N) (input : N.Iso M) {P : Network}
    (output : t.output.Iso P) : Term k M where
  output := P
  place u := output.site (t.place (input.site.symm u))
  kernel := Equiv.piCongrLeft _ output.site fun v a z ↦
    t.kernel v (fun u h ↦ input.pullHalf u (a (input.site u) (by simpa using congrArg output.site h)))
      (output.pullHalf v z)

/-- Transport preserves a term's value on the corresponding half-wire assignment. -/
theorem Term.value_reindex [CommSemiring k] (t : Term k N) (input : N.Iso M)
    {P : Network} (output : t.output.Iso P) (a : ∀ u, M.Half u) :
    (t.reindex input output).value a = t.value (input.pull a) := by
  classical
  rw [Term.value_eq_edgeSum, Term.value_eq_edgeSum]
  symm
  let labels := output.edge.piCongr output.payload
  apply Fintype.sum_equiv labels
  intro z
  apply Fintype.prod_equiv output.site
  intro v
  simp only [reindex, Equiv.piCongrLeft_apply_apply, Network.Iso.pull,
    Network.Iso.pullHalf, WireTensor.edgeAssignment, labels, Equiv.piCongr_apply_apply,
    Equiv.symm_apply_apply]

/-- Transport an exact step along an input network isomorphism and one output
network isomorphism for each choice. -/
noncomputable def Step.reindex [CommSemiring k] (s : Step k N) (input : N.Iso M)
    {out : s.Choice → Network} (output : ∀ i, (s.term i).output.Iso (out i)) : Step k M where
  Choice := s.Choice
  choiceFintype := s.choiceFintype
  term i := (s.term i).reindex input (output i)
  exact_eq a := by
    rw [← input.coeff_pull a, s.exact_eq]
    simp only [Term.value_reindex]

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshActualStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The degree refresh on the actual lifted slots

The blockwise contraction uses source-port order within each bundle. The
isomorphisms below restore the original and refreshed slot coordinates,
including their lane translations, without identifying parallel arcs. The
actual widths are those charged to equation (7.3).
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

open NetworkKernel

variable {V H L : Type} {D dH d₀ : ℕ}

/-- The word network on a lifted graph. Its edges are actual outgoing slots,
and widths are indexed by a base arc and source lane. -/
noncomputable def actualWireGraph {U K : Type} [Fintype U] [Fintype K] [AddCommGroup K]
    {d : ℕ} (G : LiftedSlots U d K) (w : (U × Fin d) × K → ℕ) : Network where
  Site := U × K
  siteFintype := inferInstance
  Edge := (U × K) × Fin d
  edgeFintype := inferInstance
  src := Prod.fst
  dst e := (G.actualGraph.target e).1
  Payload e := Word (w ((e.1.1,e.2),e.1.2))
  payloadFintype _ := inferInstance

open WireTensor

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotPacking
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positions, bundles and placements for the shrinking step

Appendix C of *VP and VNP differ over every field* splits a lane into color
bits, an outgoing-slot label, a tag and an unconsumed lane. A wire whose
endpoints are both thick goes into the bundle indexed by its base arc, source
tag and remaining lane. Every other wire supplies exactly one CD demand. Its
C endpoint is thin, with ties settled by the original direction of the arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- A word of the given length with entries in the additive group of integers modulo two. -/
abbrev BitWord (c : ℕ) := Fin c → ZMod 2
/-- A packed site specified by a base vertex, a tag, and the unconsumed lane coordinate. -/
abbrev Site (V Tag L : Type*) := V × (Tag × L)
/-- An old position specified by its packed site, color-bit word, and lane coordinate used to
label a slot. -/
abbrev Position (V H Tag L : Type*) (c : ℕ) := Site V Tag L × (BitWord c × H)
/-- An old arc address consisting of a site, an incident slot number, and the color and
slot-label coordinates of its lane. -/
abbrev Arc (V H Tag L : Type*) (d c : ℕ) := (Site V Tag L × Fin d) × (BitWord c × H)

/-- Input to Appendix C after selecting the proper coloring and tag offsets.
The bijection `slotLabel` lets the lane use a binary vector group even when
the graph's outgoing slots are labeled by `Fin d`. -/
structure PackingData (V H Tag L : Type*) (d c : ℕ) where
  /-- The directed regular base graph matching outgoing and incoming slots for the shrinking
  step. -/
  slots : SlotGraph V d
  /-- The proper coloring of the base vertices used to select the bit that determines whether a
  position is thick. -/
  color : V → Fin c
  proper : ∀ p, color p.1 ≠ color (slots.target p).1
  /-- Bijection from the slot-label coordinate of a lane to the index of one of the outgoing
  slots. -/
  slotLabel : H ≃ Fin d
  /-- Tag increment at each base vertex used when assigning a thin position to its outgoing
  bundle. -/
  offset : V → Tag
  /-- Change in the color-bit word along each base arc, added to the source word when lifting
  the arc. -/
  bitShift : V × Fin d → BitWord c
  /-- Additive displacement of the slot-label coordinate along each base arc. -/
  slotShift : V × Fin d → H
  /-- Displacement of the tag and unconsumed lane coordinates along a base arc of the lifted
  site graph. -/
  siteShift : V × Fin d → Tag × L

variable {V H Tag L : Type*} {d c : ℕ}

/-- Forget the slot of an outgoing (or, dually, incoming) endpoint. -/
def sourcePosition (a : Arc V H Tag L d c) : Position V H Tag L c := (a.1.1, a.2)

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Once the color bits and slot label are suppressed, bundles themselves
form a regular lift with only tag and remaining-lane coordinates. -/
def siteGraph : SlotGraph (Site V Tag L) d := (LiftedSlots.mk P.slots P.siteShift).actualGraph

/-- Each old arc's permutation of the complete coordinate tuple. -/
def actual : Equiv.Perm (Arc V H Tag L d c) :=
  (LiftedSlots.mk P.siteGraph (fun p ↦
    (P.bitShift (p.1.1,p.2), P.slotShift (p.1.1,p.2)))).actualTarget

@[simp] theorem actual_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual (p,w,h) = (P.siteGraph.target p,w + P.bitShift (p.1.1,p.2),
      h + P.slotShift (p.1.1,p.2)) := rfl

@[simp] theorem actual_symm_apply (p : Site V Tag L × Fin d) (w : BitWord c) (h : H) :
    P.actual.symm (p,w,h) = (P.siteGraph.target.symm p,
      w - P.bitShift (P.slots.target.symm (p.1.1,p.2)),
      h - P.slotShift (P.slots.target.symm (p.1.1,p.2))) := rfl

/-- Test the bit belonging to the position's base color. -/
def thick (x : Position V H Tag L c) : Prop := x.2.1 (P.color x.1.1) = 1

instance instDecidableThick (x : Position V H Tag L c) : Decidable (P.thick x) := by unfold thick; infer_instance

/-- The bundle assignment offsets the tag while preserving the unconsumed lane. -/
def offsetSite : Equiv.Perm (Site V Tag L) where
  toFun x := (x.1, x.2.1 + P.offset x.1, x.2.2)
  invFun x := (x.1, x.2.1 - P.offset x.1, x.2.2)
  left_inv := by rintro ⟨x,t,g⟩; simp
  right_inv := by rintro ⟨x,t,g⟩; simp

/-- Each thin position is assigned to its own outgoing slot at the offset tag. -/
def assignedBundle (x : Position V H Tag L c) : Site V Tag L × Fin d :=
  (P.offsetSite x.1, P.slotLabel x.2.2)

/-- The demand motifs are indexed by all actual wires outside thick–thick bundles. -/
abbrev Motif := {a : Arc V H Tag L d c //
  ¬ (P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a)))}

/-- On a thin–thin wire `C` is the outgoing endpoint. -/
def C (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition (P.actual m.val) else sourcePosition m.val

/-- The old endpoint opposite `C`. -/
def D (m : P.Motif) : Position V H Tag L c :=
  if P.thick (sourcePosition m.val) then sourcePosition m.val else sourcePosition (P.actual m.val)

/-- In both possible directions the designated C endpoint is thin. -/
theorem not_thick_C (m : P.Motif) : ¬ P.thick (P.C m) := by
  unfold C
  split_ifs with h
  · exact fun ht ↦ m.property ⟨h,ht⟩
  · exact h

/-- The single bundle which receives this CD demand. -/
def bundle (m : P.Motif) : Site V Tag L × Fin d := P.assignedBundle (P.C m)

/-- The source site of the bundle assigned to a demand motif, serving as its A site. -/
def roleA (m : P.Motif) : Site V Tag L := (P.bundle m).1

/-- The target site of the bundle assigned to a demand motif, serving as its B site. -/
def roleB (m : P.Motif) : Site V Tag L := (P.siteGraph.target (P.bundle m)).1

/-- `false` puts every thin position at the source of its assigned bundle,
`true` puts it at the destination. Every thick position stays at its packed site. -/
def placement (layout : Bool) (x : Position V H Tag L c) : Site V Tag L :=
  if P.thick x then x.1 else if layout then (P.siteGraph.target (P.assignedBundle x)).1
    else (P.assignedBundle x).1

/-- A `D` map moves with the whole old factor at that position. -/
def roleD (layout : Bool) (m : P.Motif) : Site V Tag L := P.placement layout (P.D m)

@[simp] theorem placement_C_source (m : P.Motif) : P.placement false (P.C m) = P.roleA m := by
  simp [placement, P.not_thick_C, roleA, bundle]

@[simp] theorem placement_C_target (m : P.Motif) : P.placement true (P.C m) = P.roleB m := by
  simp [placement, P.not_thick_C, roleB, bundle]

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_BitSlotIndex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary numbering of wire slots and tags

The shrinking step in Appendix C of *VP and VNP differ over every field*
uses a fixed coordinate block to label a power-of-two set of slots. The
first coordinate is the most significant bit. Encoding and decoding recurse
on the tail, so the same numbering works for both slot and tag blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Read a binary coordinate block in decreasing order of place value. -/
def bitWordFinEquiv : (n : ℕ) → BitWord n ≃ Fin (2 ^ n)
  | 0 => ⟨fun _ ↦ 0, fun _ i ↦ i.elim0, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _⟩
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)).symm.trans
      (((Equiv.refl (Fin 2)).prodCongr (bitWordFinEquiv n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotBitCounts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Independence of the color bits in Appendix C

A position in Lemma C.1 of *VP and VNP differ over every field* has one bit
per base color and a separate outgoing-slot coordinate. Fixing the endpoint
types of a translated arc fixes precisely two distinct color bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SlotPacking

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Restricting a function away from its prescribed coordinates forgets exactly
the values that are forced. -/
def freeBits (s : Finset I) (v : I → ZMod 2) :
    {u : I → ZMod 2 // ∀ i ∈ s, u i = v i} ≃ (↥sᶜ → ZMod 2) where
  toFun u i := u.1 i
  invFun f := ⟨fun i ↦ if hi : i ∈ s then v i else f ⟨i, Finset.mem_compl.mpr hi⟩,
    fun i hi ↦ by simp [hi]⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi, u.property i hi]
    · simp [hi]
  right_inv f := by
    funext i
    simp [Finset.mem_compl.mp i.property]

/-- Exact number of bit vectors with prescribed values on any subset of colors. -/
theorem card_prescribedBits (s : Finset I) (v : I → ZMod 2) :
    Fintype.card {u : I → ZMod 2 // ∀ i ∈ s, u i = v i} = 2 ^ (Fintype.card I - s.card) := by
  rw [Fintype.card_congr (freeBits s v), Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    ZMod.card]

/-- One endpoint test cuts the color vectors in half. -/
theorem card_oneBit (i : I) (a : ZMod 2) :
    Fintype.card {u : I → ZMod 2 // u i = a} = 2 ^ (Fintype.card I - 1) := by
  simpa using card_prescribedBits ({i} : Finset I) (fun _ ↦ a)

/-- Prescribing the two endpoint types fixes two independent color bits. -/
theorem card_twoBits {i j : I} (hne : i ≠ j) (a b : ZMod 2) :
    Fintype.card {u : I → ZMod 2 // u i = a ∧ u j = b} = 2 ^ (Fintype.card I - 2) := by
  simpa [hne, Ne.symm hne] using
    card_prescribedBits ({i, j} : Finset I) (fun k ↦ if k = i then a else b)

/-- An arc translation may displace either endpoint test. -/
theorem card_translatedBits {i j : I} (hne : i ≠ j) (δ₁ δ₂ a b : ZMod 2) :
    Fintype.card {u : I → ZMod 2 // u i + δ₁ = a ∧ u j + δ₂ = b} =
      2 ^ (Fintype.card I - 2) := by
  simpa only [eq_sub_iff_add_eq] using card_twoBits hne (a - δ₁) (b - δ₂)

end SlotPacking

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotIncidence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directed incidences at the thin endpoint

Appendix C assigns each non-thick–thick wire to the bundle of its thin
endpoint C. The original direction breaks ties on thin–thin wires. Incoming
wires can be enumerated at their target through the inverse slot permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Partition the actual CD wires by their old direction relative to C.
The predicate may inspect either old position. This allows the same
enumeration to count demands by bundle or by the new position of D. -/
def cdIncidenceEquiv (p : Position V H Tag L c → Position V H Tag L c → Prop) :
    {m : P.Motif // p (P.C m) (P.D m)} ≃
    {a : Arc V H Tag L d c // ¬ P.thick (sourcePosition a) ∧
      p (sourcePosition a) (sourcePosition (P.actual a))} ⊕
    {a : Arc V H Tag L d c // P.thick (sourcePosition (P.actual.symm a)) ∧
      ¬ P.thick (sourcePosition a) ∧ p (sourcePosition a) (sourcePosition (P.actual.symm a))} where
  toFun m :=
    if hs : P.thick (sourcePosition m.1.1) then
      Sum.inr ⟨P.actual m.1.1, by
        simp only [Equiv.symm_apply_apply]
        exact ⟨hs, fun ht ↦ m.1.2 ⟨hs, ht⟩, by simpa [C, D, hs] using m.2⟩⟩
    else Sum.inl ⟨m.1.1, hs, by simpa [C, D, hs] using m.2⟩
  invFun
    | .inl a => ⟨⟨a.1, fun h ↦ a.2.1 h.1⟩, by simpa [C, D, a.2.1] using a.2.2⟩
    | .inr a => ⟨⟨P.actual.symm a.1, fun h ↦ a.2.2.1 (by simpa using h.2)⟩, by
        simpa [C, D, a.2.1] using a.2.2.2⟩
  left_inv m := by
    by_cases hs : P.thick (sourcePosition m.1.1) <;> simp [hs]
  right_inv a := by
    rcases a with a | a
    · simp [a.2.1]
    · simp [a.2.1]

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotBundleCount
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact number of demands per packed bundle

For a fixed bundle, Appendix C counts outgoing thin-endpoint demands in the
original outgoing numbering and incoming demands from thick endpoints in the
original incoming numbering. The tag offset and lane slot are fixed in both
enumerations, leaving only the old arc slot and its color bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup Tag]
variable (P : PackingData V H Tag L d c)

/-- Actual arc at an endpoint with prescribed bundle assignment. The old
incident slot is independent of the assignment's outgoing-slot coordinate. -/
def arcAtBundle (b : Site V Tag L × Fin d) (i : Fin d) (w : BitWord c) :
    Arc V H Tag L d c := ((P.offsetSite.symm b.1, i), w, P.slotLabel.symm b.2)

@[simp] theorem assigned_atBundle (b : Site V Tag L × Fin d) (i : Fin d) (w : BitWord c) :
    P.assignedBundle (sourcePosition (P.arcAtBundle b i w)) = b := by
  simp [arcAtBundle, sourcePosition, assignedBundle]

theorem arcAtBundle_recover {a : Arc V H Tag L d c} {b : Site V Tag L × Fin d}
    (h : P.assignedBundle (sourcePosition a) = b) : P.arcAtBundle b a.1.2 a.2.1 = a := by
  subst b
  simp [arcAtBundle, assignedBundle, sourcePosition]

/-- A fixed assignment has one fiber for each incident slot, with the bit word
as its only free parameter. -/
def assignedArcEquiv (b : Site V Tag L × Fin d) (p : Arc V H Tag L d c → Prop) :
    {a : Arc V H Tag L d c // p a ∧ P.assignedBundle (sourcePosition a) = b} ≃
      Σ i : Fin d, {w : BitWord c // p (P.arcAtBundle b i w)} where
  toFun a := ⟨a.1.1.2, a.1.2.1, by rw [P.arcAtBundle_recover a.2.2]; exact a.2.1⟩
  invFun a := ⟨P.arcAtBundle b a.1 a.2.1, a.2.2, P.assigned_atBundle ..⟩
  left_inv a := Subtype.ext (P.arcAtBundle_recover a.2.2)
  right_inv _ := rfl

theorem bit_ne_one_p0 (a : ZMod 2) : a ≠ 1 ↔ a = 0 := by
  exact (by decide : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0) a

theorem c_arithmetic {c : ℕ} (hc : 2 ≤ c) (d : ℕ) :
    d * 2 ^ (c - 1) + d * 2 ^ (c - 2) = 3 * (2 ^ c * d) / 4 ∧
      2 ^ (c - 2) * d = 2 ^ c * d / 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hc
  simp only [Nat.add_sub_cancel_left]
  have h : 2 + n - 1 = n + 1 := by omega
  rw [h, pow_succ, pow_add]
  have h₁ : d * (2 ^ n * 2) + d * 2 ^ n = 3 * (2 ^ n * d) := by ring
  have h₂ : 2 ^ 2 * 2 ^ n * d = 4 * (2 ^ n * d) := by ring
  rw [h₁, h₂]
  omega

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

theorem card_outgoingC (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // ¬ P.thick (sourcePosition a) ∧
      P.assignedBundle (sourcePosition a) = b} = d * 2 ^ (c - 1) := by
  classical
  rw [Fintype.card_congr (P.assignedArcEquiv b (fun a ↦ ¬ P.thick (sourcePosition a))),
    Fintype.card_sigma]
  have hc (i : Fin d) : Fintype.card {w : BitWord c //
      ¬ P.thick (sourcePosition (P.arcAtBundle b i w))} = 2 ^ (c - 1) := by
    change Fintype.card {w : BitWord c // w (P.color b.1.1) ≠ 1} = _
    simpa only [bit_ne_one_p0, Fintype.card_fin] using SlotPacking.card_oneBit (P.color b.1.1) 0
  simp [hc]

variable [AddCommGroup H] [AddCommGroup L]

theorem card_incomingC (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // P.thick (sourcePosition (P.actual.symm a)) ∧
      ¬ P.thick (sourcePosition a) ∧ P.assignedBundle (sourcePosition a) = b} =
      d * 2 ^ (c - 2) := by
  classical
  let p := fun a : Arc V H Tag L d c ↦ P.thick (sourcePosition (P.actual.symm a)) ∧
    ¬ P.thick (sourcePosition a)
  have e := Equiv.subtypeEquivRight (p := fun a : Arc V H Tag L d c ↦
      P.thick (sourcePosition (P.actual.symm a)) ∧ ¬ P.thick (sourcePosition a) ∧
      P.assignedBundle (sourcePosition a) = b)
    (q := fun a ↦ p a ∧ P.assignedBundle (sourcePosition a) = b) (fun _ ↦ and_assoc.symm)
  rw [Fintype.card_congr (e.trans (P.assignedArcEquiv b p)), Fintype.card_sigma]
  have hc (i : Fin d) : Fintype.card {w : BitWord c // p (P.arcAtBundle b i w)} = 2 ^ (c - 2) := by
    let old := P.slots.target.symm (b.1.1, i)
    have hne : P.color old.1 ≠ P.color b.1.1 := by simpa [old] using P.proper old
    change Fintype.card {w : BitWord c //
      w (P.color old.1) - P.bitShift old (P.color old.1) = 1 ∧ w (P.color b.1.1) ≠ 1} = _
    simpa only [sub_eq_add_neg, add_zero, bit_ne_one_p0, Fintype.card_fin] using
      SlotPacking.card_translatedBits hne (- P.bitShift old (P.color old.1)) 0 1 0
  simp [hc]

/-- Every packed bundle receives exactly Q old wires as CD demands. -/
theorem card_motifs_bundle (hc : 2 ≤ c) (b : Site V Tag L × Fin d) :
    Fintype.card {m : P.Motif // P.bundle m = b} = 3 * (2 ^ c * d) / 4 := by
  unfold bundle
  rw [Fintype.card_congr (P.cdIncidenceEquiv (fun x _ ↦ P.assignedBundle x = b)),
    Fintype.card_sum, P.card_outgoingC, P.card_incomingC]
  exact (c_arithmetic hc d).1

/-- Original base-color bit at a numbered endpoint. -/
def arcBit (a : Arc V H Tag L d c) : ZMod 2 := a.2.1 (P.color a.1.1.1)

/-- For any two endpoint types, a fixed base arc and source site carry K/4
wires of those types, including the bundle's thick–thick wires. -/
theorem card_bundle_types (hc : 2 ≤ c) (b : Site V Tag L × Fin d) (s t : ZMod 2) :
    Fintype.card {a : Arc V H Tag L d c // a.1 = b ∧ P.arcBit a = s ∧ P.arcBit (P.actual a) = t} =
      2 ^ c * d / 4 := by
  let p := fun u : BitWord c ↦ u (P.color b.1.1) = s ∧
    u (P.color (P.slots.target (b.1.1,b.2)).1) +
      P.bitShift (b.1.1,b.2) (P.color (P.slots.target (b.1.1,b.2)).1) = t
  let e : {a : Arc V H Tag L d c // a.1 = b ∧ P.arcBit a = s ∧ P.arcBit (P.actual a) = t} ≃
      {u : BitWord c // p u} × H := {
    toFun := fun a ↦ (⟨a.1.2.1, by
      rcases a with ⟨⟨b',u,h⟩, hbase, hs, ht⟩
      change b' = b at hbase
      subst b'
      exact ⟨hs,ht⟩⟩, a.1.2.2)
    invFun := fun a ↦ ⟨(b, a.1.1, a.2), rfl, a.1.2.1, a.1.2.2⟩
    left_inv := fun a ↦ Subtype.ext (Prod.ext a.2.1.symm rfl)
    right_inv := fun _ ↦ rfl }
  have hp : Fintype.card {u : BitWord c // p u} = 2 ^ (c - 2) := by
    simpa only [p, add_zero, Fintype.card_fin] using SlotPacking.card_translatedBits
      (P.proper (b.1.1,b.2)) 0 (P.bitShift (b.1.1,b.2) (P.color (P.slots.target (b.1.1,b.2)).1)) s t
  have hh : Fintype.card H = d := (Fintype.card_congr P.slotLabel).trans (Fintype.card_fin d)
  rw [Fintype.card_congr e, Fintype.card_prod, hp, hh]
  exact (c_arithmetic hc d).2

/-- Count motifs at an endpoint by splitting that endpoint into its ports.
The permutation is the identity for A and the site arc matching for B. -/
def rolePortEquiv (e : Equiv.Perm (Site V Tag L × Fin d)) (s : Site V Tag L) :
    {m : P.Motif // (e (P.bundle m)).1 = s} ≃
      Σ i : Fin d, {m : P.Motif // P.bundle m = e.symm (s, i)} where
  toFun m := ⟨(e (P.bundle m.1)).2, m.1, e.injective (by
    rw [e.apply_symm_apply]
    exact Prod.ext m.2 rfl)⟩
  invFun a := ⟨a.2.1, by rw [a.2.2, e.apply_symm_apply]⟩
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨i,m,hm⟩
    apply Sigma.ext
    · simp [hm]
    · exact (Subtype.heq_iff_coe_eq (by simp [hm])).mpr rfl

theorem rolePort_count (hc : 2 ≤ c) (e : Equiv.Perm (Site V Tag L × Fin d))
    (s : Site V Tag L) :
    Fintype.card {m : P.Motif // (e (P.bundle m)).1 = s} = d * (3 * (2 ^ c * d) / 4) := by
  rw [Fintype.card_congr (P.rolePortEquiv e s), Fintype.card_sigma]
  simp [P.card_motifs_bundle hc]

/-- Exactly dQ incidences of A occur at each packed site. -/
theorem card_roleA (hc : 2 ≤ c) (s : Site V Tag L) :
    Fintype.card {m : P.Motif // P.roleA m = s} = d * (3 * (2 ^ c * d) / 4) :=
  P.rolePort_count hc (Equiv.refl _) s

/-- Exactly dQ incidences of B occur at each packed site, including parallel arcs. -/
theorem card_roleB (hc : 2 ≤ c) (s : Site V Tag L) :
    Fintype.card {m : P.Motif // P.roleB m = s} = d * (3 * (2 ^ c * d) / 4) :=
  P.rolePort_count hc P.siteGraph.target s

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotOtherEnd
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placements of the D endpoint

At any site in either layout, D can arise at the thick end of a mixed wire
in either direction, or at the destination of an old thin–thin wire. Each
of these three cases contributes `d*K/4` incidences. In the last case the
bundle used to place D is its own bundle, which can differ from C's.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Send a thin endpoint's assigned bundle to its chosen side, retaining
that side's local slot number. -/
def layoutPorts (layout : Bool) : Equiv.Perm (Site V Tag L × Fin d) :=
  if layout then P.siteGraph.target else Equiv.refl _

abbrev srcThick (a : Arc V H Tag L d c) := P.thick (sourcePosition a)

def bySlot {A S : Type*} (port : A → S × Fin d) (p : A → Prop) (s : S) :
    {a : A // p a ∧ (port a).1 = s} ≃ Σ i : Fin d, {a : A // p a ∧ port a = (s,i)} where
  toFun a := ⟨(port a.1).2, a.1, a.2.1, Prod.ext a.2.2 rfl⟩
  invFun z := ⟨z.2.1, z.2.2.1, congrArg Prod.fst z.2.2.2⟩
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨i, a, ha, he⟩ := z
    have hi : (port a).2 = i := congrArg Prod.snd he
    subst i
    rfl

theorem count_bySlot {A S : Type*} [Fintype A] (port : A → S × Fin d) (p : A → Prop)
    [DecidablePred p] [DecidableEq S]
    (s : S) (k : ℕ) (h : ∀ b, Fintype.card {a : A // p a ∧ port a = b} = k) :
    Fintype.card {a : A // p a ∧ (port a).1 = s} = d * k := by
  rw [Fintype.card_congr (bySlot port p s), Fintype.card_sigma]
  simp [h]

theorem bit_ne_one_p1 (v : ZMod 2) : v ≠ 1 ↔ v = 0 :=
  (by decide : ∀ v : ZMod 2, v ≠ 1 ↔ v = 0) v

variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable [Fintype V] [Fintype Tag] [Fintype H] [Fintype L]

theorem count_mixedOut (hc : 2 ≤ c) (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // (P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧
      a.1 = b} = 2 ^ c * d / 4 := by
  have e := Equiv.subtypeEquivRight (p := fun a : Arc V H Tag L d c ↦
      (P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧ a.1 = b)
    (q := fun a ↦ a.1 = b ∧ P.arcBit a = 1 ∧ P.arcBit (P.actual a) = 0)
    (fun a ↦ by change (_ ∧ P.arcBit (P.actual a) ≠ 1) ∧ _ ↔ _; rw [bit_ne_one_p1]; tauto)
  exact (Fintype.card_congr e).trans (P.card_bundle_types hc b 1 0)

theorem count_mixedIn (hc : 2 ≤ c) (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // (¬ P.srcThick a ∧ P.srcThick (P.actual a)) ∧
      (P.actual a).1 = b} = 2 ^ c * d / 4 := by
  have e := Equiv.subtypeEquivRight (p := fun a : Arc V H Tag L d c ↦
      (¬ P.srcThick a ∧ P.srcThick (P.actual a)) ∧ (P.actual a).1 = b)
    (q := fun a ↦ a.1 = P.siteGraph.target.symm b ∧ P.arcBit a = 0 ∧ P.arcBit (P.actual a) = 1)
    (fun a ↦ by
      change (P.arcBit a ≠ 1 ∧ _) ∧ P.siteGraph.target a.1 = b ↔ _
      rw [bit_ne_one_p1, ← Equiv.eq_symm_apply]
      tauto)
  exact (Fintype.card_congr e).trans (P.card_bundle_types hc _ 0 1)

theorem count_thinIn (l : Bool) (b : Site V Tag L × Fin d) :
    Fintype.card {a : Arc V H Tag L d c // (¬ P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧
      P.layoutPorts l (P.assignedBundle (sourcePosition (P.actual a))) = b} =
      d * 2 ^ (c - 2) := by
  let b' := (P.layoutPorts l).symm b
  let p := fun a : Arc V H Tag L d c ↦ ¬ P.srcThick (P.actual.symm a) ∧ ¬ P.srcThick a
  have e := P.actual.subtypeEquiv (p := fun a ↦ (¬ P.srcThick a ∧ ¬ P.srcThick (P.actual a)) ∧
      P.layoutPorts l (P.assignedBundle (sourcePosition (P.actual a))) = b)
    (q := fun a ↦ p a ∧ P.assignedBundle (sourcePosition a) = b') (fun a ↦ by
      simp only [p, b', Equiv.symm_apply_apply, ← Equiv.eq_symm_apply])
  rw [Fintype.card_congr (e.trans (P.assignedArcEquiv b' p)), Fintype.card_sigma]
  have count (i : Fin d) : Fintype.card {w : BitWord c // p (P.arcAtBundle b' i w)} =
      2 ^ (c - 2) := by
    let old := P.slots.target.symm (b'.1.1, i)
    have hne : P.color old.1 ≠ P.color b'.1.1 := by simpa [old] using P.proper old
    change Fintype.card {w : BitWord c //
      w (P.color old.1) - P.bitShift old (P.color old.1) ≠ 1 ∧ w (P.color b'.1.1) ≠ 1} = _
    simpa only [sub_eq_add_neg, add_zero, bit_ne_one_p1, Fintype.card_fin] using
      SlotPacking.card_translatedBits hne (-P.bitShift old (P.color old.1)) 0 0 0
  simp [count]

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotGreedyScan
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_symm_apply _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The indexed greedy scans for Appendix C

An indexed base admits deterministic choices of all colors and offsets.
Each scan visits the base in increasing index order. It stores one label
per vertex and selects the first index outside the bounded list of
forbidden values at that vertex. The two scans provide the first local
record construction in Appendix E of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V : Type*} {d : ℕ}

/-- The list of increments in Appendix C's `Lₓ`: zero and the tag
displacements of all the outgoing slots. Repeated values are harmless. -/
def tagIncrement {Tag : Type*} [Zero Tag] (τ : V × Fin d → Tag) (x : V) :
    Option (Fin d) → Tag
  | none => 0
  | some i => τ (x, i)

namespace SlotGraph

variable (G : SlotGraph V d) {N : ℕ}

/-- The tag exclusions imposed at both incidences of each arc in Appendix C. -/
def ValidTagOffsets {Tag : Type*} [AddCommGroup Tag] (τ : V × Fin d → Tag) (φ : V → Tag) : Prop :=
  ∀ e, (∀ a, φ e.1 ≠ τ e + tagIncrement τ e.1 a) ∧
    (∀ b, φ (G.target e).1 ≠ τ e + tagIncrement τ (G.target e).1 b) ∧
    ∀ a b, φ e.1 + φ (G.target e).1 ≠
      τ e + tagIncrement τ e.1 a + tagIncrement τ (G.target e).1 b

/-- Take the least candidate index absent from the forbidden list. -/
def firstMissing {I : Type*} [Fintype I] {J : ℕ}
    (f : I → Fin J) (hcard : Fintype.card I < J) : {j : Fin J // ∀ i, j ≠ f i} := by
  let choices := Finset.univ \ Finset.univ.image f
  have hn : choices.Nonempty := by
    by_contra! h
    have hs : Function.Surjective f := by
      intro j
      have hj : j ∉ choices := by simp [h]
      simpa [choices] using hj
    exact hcard.not_ge (by simpa using Fintype.card_le_of_surjective f hs)
  refine ⟨choices.min' hn, ?_⟩
  have h := (Finset.mem_sdiff.mp (choices.min'_mem hn)).2
  intro i hi
  exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)

def lookup {A : Type*} (order : V ≃ Fin N) (labels : Vector A N) (x : V) : A :=
  labels[(order x).val]

def visit {A : Type*} (order : V ≃ Fin N) (select : V → (V → A) → A)
    (labels : Vector A N) (i : Fin N) : Vector A N :=
  labels.set i (select (order.symm i) (lookup order labels))

def scan {A : Type*} (order : V ≃ Fin N) (init : A) (select : V → (V → A) → A) : V → A :=
  lookup order ((List.finRange N).foldl (visit order select) (Vector.replicate N init))

def goodOn {A : Type*} (allowed : V → A → Prop)
    (compatible : V × Fin d → A → A → Prop) (s : V → Prop) (f : V → A) : Prop :=
  (∀ x, s x → allowed x (f x)) ∧
    ∀ e, s e.1 → s (G.target e).1 → compatible e (f e.1) (f (G.target e).1)

theorem update_good {A : Type*} [DecidableEq V] {allowed : V → A → Prop}
    {compatible : V × Fin d → A → A → Prop} {s : V → Prop} {f : V → A}
    (hf : G.goodOn allowed compatible s f) {x : V} {a : A} (hu : allowed x a)
    (hout : ∀ i, compatible (x, i) a (f (G.target (x, i)).1))
    (hin : ∀ i, compatible (G.target.symm (x, i)) (f (G.target.symm (x, i)).1) a) :
    G.goodOn allowed compatible (fun y ↦ y = x ∨ s y) (Function.update f x a) := by
  constructor
  · intro y hy
    by_cases h : y = x
    · subst y
      simpa using hu
    · rw [Function.update_of_ne h]
      exact hf.1 y (hy.resolve_left h)
  · rintro ⟨y, i⟩ hy hz
    by_cases h : y = x
    · subst y
      rw [Function.update_self, Function.update_of_ne (G.ends_ne (x, i))]
      exact hout i
    · rw [Function.update_of_ne h]
      by_cases hz' : (G.target (y, i)).1 = x
      · rw [hz', Function.update_self]
        have eqn : G.target (y, i) = (x, (G.target (y, i)).2) := Prod.ext hz' rfl
        simpa only [← eqn, Equiv.symm_apply_apply] using hin (G.target (y, i)).2
      · rw [Function.update_of_ne hz']
        exact hf.2 (y, i) (hy.resolve_left h) (hz.resolve_left hz')

/-- One visit updates just the selected vertex of the partial label table. -/
def orderedUpdate {A : Type*} [DecidableEq V] (order : V ≃ Fin N)
    (select : V → (V → A) → A) (f : V → A) (i : Fin N) : V → A :=
  Function.update f (order.symm i) (select (order.symm i) f)

theorem lookup_visit {A : Type*} [DecidableEq V] (order : V ≃ Fin N)
    (select : V → (V → A) → A) (labels : Vector A N) (i : Fin N) :
    lookup order (visit order select labels i) = orderedUpdate order select (lookup order labels) i := by
  funext y
  by_cases hy : y = order.symm i
  · subst y
    simp [lookup, visit, orderedUpdate]
  · have hi : i.val ≠ (order y).val := fun h ↦ hy (order.eq_symm_apply.mpr (Fin.ext h.symm))
    simp [visit, lookup, hi, orderedUpdate, Function.update_of_ne hy]

theorem scan_valid {A : Type*} (order : V ≃ Fin N) (init : A) (select : V → (V → A) → A)
    (allowed : V → A → Prop) (compatible : V × Fin d → A → A → Prop)
    (step : ∀ x f, allowed x (select x f) ∧
      (∀ i, compatible (x, i) (select x f) (f (G.target (x, i)).1)) ∧
      (∀ i, compatible (G.target.symm (x, i)) (f (G.target.symm (x, i)).1) (select x f))) :
    (∀ x, allowed x (scan order init select x)) ∧
      ∀ e, compatible e (scan order init select e.1) (scan order init select (G.target e).1) := by
  classical
  have walk (ids : List (Fin N)) (s : V → Prop) (labels : Vector A N)
      (hs : G.goodOn allowed compatible s (lookup order labels)) :
      G.goodOn allowed compatible (fun x ↦ order x ∈ ids ∨ s x)
        (lookup order (ids.foldl (visit order select) labels)) := by
    induction ids generalizing s labels with
    | nil => simpa only [List.foldl_nil, List.not_mem_nil, false_or] using hs
    | cons i ids ih =>
      obtain ⟨hu, hout, hin⟩ := step (order.symm i) (lookup order labels)
      have h := G.update_good hs hu hout hin
      change G.goodOn _ _ _ (orderedUpdate order select (lookup order labels) i) at h
      rw [← lookup_visit order select] at h
      have ht := ih _ _ h
      simpa only [List.foldl_cons, List.mem_cons, order.eq_symm_apply,
        or_assoc, or_left_comm] using ht
  have h := walk (List.finRange N) (fun _ ↦ False) (Vector.replicate N init)
    (by simp [goodOn])
  exact ⟨fun x ↦ h.1 x (Or.inl (List.mem_finRange _)),
    fun e ↦ h.2 e (Or.inl (List.mem_finRange _)) (Or.inl (List.mem_finRange _))⟩

/-- The colors currently stored at the outgoing and incoming neighbors of a vertex, indexed by
direction and slot number. -/
def colorForbidden (x : V) (f : V → Fin (2 * d + 1)) : Bool × Fin d → Fin (2 * d + 1)
  | (true, i) => f (G.target (x, i)).1
  | (false, i) => f (G.target.symm (x, i)).1

/-- Least permissible color at a vertex of a partially filled table. -/
def chooseColor (x : V) (f : V → Fin (2 * d + 1)) : Fin (2 * d + 1) :=
  (firstMissing (G.colorForbidden x f) (by simp)).1

/-- Select a proper coloring by visiting the indexed base once, reading
only colors at the two lists of neighboring endpoints. -/
def orderedColor (order : V ≃ Fin N) : V → Fin (2 * d + 1) :=
  scan order 0 G.chooseColor

theorem orderedColor_proper (order : V ≃ Fin N) (e : V × Fin d) :
    G.orderedColor order e.1 ≠ G.orderedColor order (G.target e).1 := by
  let select (x : V) (f : V → Fin (2 * d + 1)) := (firstMissing (G.colorForbidden x f) (by simp)).1
  have h := G.scan_valid order 0 select (fun _ _ ↦ True) (fun _ a b ↦ a ≠ b) (fun x f ↦
    ⟨trivial, fun i ↦ (firstMissing (G.colorForbidden x f) (by simp)).2 (true, i),
      fun i ↦ ((firstMissing (G.colorForbidden x f) (by simp)).2 (false, i)).symm⟩)
  exact h.2 e

variable {Tag : Type*} [AddCommGroup Tag] {J : ℕ}

/-- Indices for the forbidden-tag tests, recording an incident arc and either one local
increment or a pair of endpoint increments. -/
abbrev TagTests (d : ℕ) :=
  (Bool × Fin d) × (Option (Fin d) ⊕ (Option (Fin d) × Option (Fin d)))

/-- Compute the excluded tag for one incident-arc test from its displacement and the specified
increments, using the neighboring tag assignment in the two-endpoint case. -/
def tagForbidden (τ : V × Fin d → Tag) (x : V) (f : V → Tag) : TagTests d → Tag
  | ((true, i), .inl a) => τ (x, i) + tagIncrement τ x a
  | ((false, i), .inl a) => τ (G.target.symm (x, i)) + tagIncrement τ x a
  | ((true, i), .inr (a, b)) =>
    let y := (G.target (x, i)).1
    τ (x, i) + tagIncrement τ x a + tagIncrement τ y b - f y
  | ((false, i), .inr (a, b)) =>
    let e := G.target.symm (x, i)
    τ e + tagIncrement τ e.1 a + tagIncrement τ x b - f e.1

/-- Choose the least indexed tag outside the forbidden list for the current vertex and partial
tag assignment. -/
def chooseTag (index : Tag ≃ Fin J) (τ : V × Fin d → Tag)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < J) (x : V) (f : V → Tag) : Tag :=
  index.symm (firstMissing (index ∘ G.tagForbidden τ x f)
    (by simpa [TagTests, pow_two] using hcard)).1

/-- Select tag offsets in one indexed base scan. Every step examines a
list of at most `2d((d+1)+(d+1)²)` forbidden indices, counting duplicates. -/
def orderedTagOffsets (order : V ≃ Fin N) (index : Tag ≃ Fin J) (τ : V × Fin d → Tag)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < J) : V → Tag :=
  scan order 0 (G.chooseTag index τ hcard)

theorem orderedTagOffsets_valid (order : V ≃ Fin N) (index : Tag ≃ Fin J) (τ : V × Fin d → Tag)
    (hcard : 2 * d * ((d + 1) + (d + 1) ^ 2) < J) :
    G.ValidTagOffsets τ (G.orderedTagOffsets order index τ hcard) := by
  let allowed (x : V) (t : Tag) := ∀ i a,
    t ≠ τ (x, i) + tagIncrement τ x a ∧ t ≠ τ (G.target.symm (x, i)) + tagIncrement τ x a
  let compatible (e : V × Fin d) (t u : Tag) := ∀ a b,
    t + u ≠ τ e + tagIncrement τ e.1 a + tagIncrement τ (G.target e).1 b
  have step (x : V) (f : V → Tag) :
      allowed x (G.chooseTag index τ hcard x f) ∧
      (∀ i, compatible (x, i) (G.chooseTag index τ hcard x f) (f (G.target (x, i)).1)) ∧
      (∀ i, compatible (G.target.symm (x, i)) (f (G.target.symm (x, i)).1)
        (G.chooseTag index τ hcard x f)) := by
    let t := G.chooseTag index τ hcard x f
    have ht (i : TagTests d) : t ≠ G.tagForbidden τ x f i := by
      intro hi
      exact (firstMissing (index ∘ G.tagForbidden τ x f)
        (by simpa [TagTests, pow_two] using hcard)).2 i
          (by simpa only [t, chooseTag, Equiv.apply_symm_apply, Function.comp_apply] using
            congrArg index hi)
    refine ⟨fun i a ↦ ⟨ht ((true, i), .inl a), ht ((false, i), .inl a)⟩, ?_, ?_⟩
    · intro i a b h
      exact ht ((true, i), .inr (a, b)) (eq_sub_iff_add_eq.mpr h)
    · intro i a b h
      apply ht ((false, i), .inr (a, b))
      apply eq_sub_iff_add_eq.mpr
      simpa only [Equiv.apply_symm_apply, add_comm t] using h
  obtain ⟨hu, he⟩ := G.scan_valid order 0 (G.chooseTag index τ hcard) allowed compatible step
  intro e
  refine ⟨fun a ↦ (hu e.1 e.2 a).1, ?_, he e⟩
  intro b
  simpa only [orderedTagOffsets, Prod.mk.eta, Equiv.symm_apply_apply] using
    (hu (G.target e).1 (G.target e).2 b).2

end SlotGraph

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotSeparation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separation of the three bases in each shrinking motif

Appendix C of *VP and VNP differ over every field* assigns one base and
tag to each packed position. Both layouts keep the three roles of a motif
at distinct such pairs. The binary tag group makes an arc displacement
the same in both directions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V H Tag L : Type*} {d c : ℕ}

/-- The base after packing consists of the old base and the packed tag. -/
def packedBase (s : Site V Tag L) : V × Tag := (s.1, s.2.1)

namespace PackingData

variable [AddCommGroup H] [AddCommGroup Tag] [Module (ZMod 2) Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- The tag component of the old arc displacement. -/
def tagShift (e : V × Fin d) : Tag := (P.siteShift e).1

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackingLanes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing and consuming binary lane coordinates

Appendix C uses one bit per base color, enough bits to index an outgoing
slot, and a tag large enough for the greedy exclusions. All three block
lengths depend only on the degree. The remaining coordinates are arbitrary.
The input may have any displacement on any directed base arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

/-- Split a binary vector into two coordinate blocks. Addition splits in the
same way, so both blocks retain constant displacements on each base arc. -/
def splitBitWord (a b : ℕ) : BitWord (a + b) ≃+ BitWord a × BitWord b where
  toEquiv := (finSumFinEquiv.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

/-- Logarithmic tag length sufficient to avoid all forbidden choices. -/
def packingTagBits (d : ℕ) : ℕ := Nat.log 2 (2 * d * ((d + 1) + (d + 1) ^ 2)) + 1

theorem packingTagBits_sufficient (d : ℕ) :
    2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ packingTagBits d :=
  Nat.lt_pow_succ_log_self (by decide) _

/-- For degree `2^a` and `g` unused coordinates, this is the whole original
lane length. Only the color and slot fields reduce the position count. -/
abbrev packingLaneBits (a g : ℕ) :=
  (2 * 2 ^ a + 1) + (a + (packingTagBits (2 ^ a) + g))

/-- Separate the color, slot, tag, and remaining-lane fields. -/
def packingFields (a g : ℕ) : BitWord (packingLaneBits a g) ≃+
    BitWord (2 * 2 ^ a + 1) × (BitWord a × (BitWord (packingTagBits (2 ^ a)) × BitWord g)) :=
  (splitBitWord _ _).trans ((AddEquiv.refl _).prodCongr
    ((splitBitWord _ _).trans ((AddEquiv.refl _).prodCongr (splitBitWord _ _))))

/-- Packing data for bit-word slots, tag shifts and residual lanes, with dyadic degree and the
corresponding finite color bound. -/
abbrev DyadicPackingData (V : Type*) (a g : ℕ) :=
  PackingData V (BitWord a) (BitWord (packingTagBits (2 ^ a))) (BitWord g)
    (2 ^ a) (2 * 2 ^ a + 1)

variable {V : Type*} {a g : ℕ}

/-- Reorder the actual arc coordinates after splitting its lane. -/
def packingArcEquiv (V : Type*) (a g : ℕ) :
    (V × Fin (2 ^ a)) × BitWord (packingLaneBits a g) ≃
    Arc V (BitWord a) (BitWord (packingTagBits (2 ^ a))) (BitWord g) (2 ^ a) (2 * 2 ^ a + 1) where
  toFun p :=
    let f := packingFields a g p.2
    (((p.1.1,f.2.2),p.1.2),f.1,f.2.1)
  invFun p := ((p.1.1.1,p.1.2),(packingFields a g).symm (p.2.1,p.2.2,p.1.1.2))
  left_inv := by rintro ⟨⟨x,i⟩, w⟩; simp
  right_inv := by rintro ⟨⟨⟨x,t,h⟩,i⟩,u,k⟩; simp

section Ordered

variable (G : LiftedSlots V (2 ^ a) (BitWord (packingLaneBits a g)))

/-- Construct the packing data by scanning the supplied base order. Candidate
tags are enumerated by their binary integers, independently of the unused lanes. -/
def orderedDyadicPacking {N : ℕ} (order : V ≃ Fin N) : DyadicPackingData V a g where
  slots := G.base
  color := G.base.orderedColor order
  proper := G.base.orderedColor_proper order
  slotLabel := bitWordFinEquiv a
  offset := G.base.orderedTagOffsets order (bitWordFinEquiv (packingTagBits (2 ^ a)))
    (fun p ↦ (packingFields a g (G.displacement p)).2.2.1) (packingTagBits_sufficient (2 ^ a))
  bitShift p := (packingFields a g (G.displacement p)).1
  slotShift p := (packingFields a g (G.displacement p)).2.1
  siteShift p := (packingFields a g (G.displacement p)).2.2

theorem orderedDyadicPacking_validTags {N : ℕ} (order : V ≃ Fin N) :
    G.base.ValidTagOffsets (orderedDyadicPacking G order).tagShift
      (orderedDyadicPacking G order).offset :=
  G.base.orderedTagOffsets_valid order (bitWordFinEquiv (packingTagBits (2 ^ a)))
    (fun p ↦ (packingFields a g (G.displacement p)).2.2.1) (packingTagBits_sufficient (2 ^ a))

/-- The relabeling respects the directed endpoints, slot numbers, and all
translated fields of the actual input for every choice of base order. -/
theorem orderedDyadicPacking_actual {N : ℕ} (order : V ≃ Fin N)
    (p : (V × Fin (2 ^ a)) × BitWord (packingLaneBits a g)) :
    (orderedDyadicPacking G order).actual (packingArcEquiv V a g p) =
      packingArcEquiv V a g (G.actualTarget p) := by
  rcases p with ⟨e,w⟩
  simp only [LiftedSlots.actualTarget_apply, packingArcEquiv, Equiv.coe_fn_mk, map_add]
  rfl

end Ordered

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and lane states of the compressor

A state retains the actual slots, their binary displacements and the width
of every individual wire. A substep specifies one such output per admitted
term of its local tensor identity. These types let Section 7.4 compose the
shrinking and degree-refresh identities even when the next topology depends
on all term choices made so far.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

/-- Degree exponent and available binary lane coordinates index a network. -/
structure State (a g : ℕ) where
  /-- Finite type of base vertices whose lifts by the lane bits give the sites of this
  compression state. -/
  Base : Type
  baseFintype : Fintype Base
  baseNonempty : Nonempty Base
  /-- Number the base vertices by consecutive finite ordinals for use in the descriptor tables. -/
  baseIndex : Base ≃ Fin (@Fintype.card Base baseFintype)
  /-- Directed slots and lane displacements describing the network lifted from the base
  vertices. -/
  slots : LiftedSlots Base (2 ^ a) (BitWord g)
  /-- Number of bits carried by an individual outgoing wire, indexed by base vertex, port, and
  lane. -/
  width : (Base × Fin (2 ^ a)) × BitWord g → ℕ

attribute [instance] State.baseFintype State.baseNonempty

variable {a b g n : ℕ}

namespace State

/-- The indexed order on a product base. The first component is the
old base address and the second is the promoted tag or port coordinate. -/
def productIndex {A B : Type*} [Fintype A] [Fintype B] {m n : ℕ}
    (e : A ≃ Fin m) (f : B ≃ Fin n) : A × B ≃ Fin (Fintype.card (A × B)) :=
  ((e.prodCongr f).trans finProdFinEquiv).trans (finCongr (by
    rw [Fintype.card_prod, Fintype.card_congr e, Fintype.card_congr f]
    simp))

/-- The wire tensor uses the finite binary word alphabet on each actual arc. -/
noncomputable def network (X : State a g) : Network := Refresh.actualWireGraph X.slots X.width

end State

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_BitSlotXor
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary tag arithmetic on the private RAM

Appendix C's greedy tag assignment uses the additive group of binary vectors.
With the slot numbering of `BitSlotIndex`, vector addition is one native XOR
instruction, including when the tag occupies only the low bits of a RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {j w : ℕ}

/-- Store a binary tag in the low bits of a RAM word, zero-extending its number. -/
def tagWord (hw : j ≤ w) (x : BitWord j) : Word w :=
  Fin.castLE (Nat.pow_le_pow_right (by decide) hw) (bitWordFinEquiv j x)

@[simp] theorem tagWord_val (hw : j ≤ w) (x : BitWord j) :
    (tagWord hw x).val = (bitWordFinEquiv j x).val := rfl

@[simp] theorem tagWord_neg (hw : j ≤ w) (x : BitWord j) : tagWord hw (-x) = tagWord hw x := by
  congr 1
  exact funext fun i ↦ CharTwo.neg_eq (x i)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedStackRAMCode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Operands of a straight-line instruction, with a two-bit literal format. -/
inductive Op (r k : ℕ) where
  | constant (dst : Fin r) (value : Word 2)
  | publicWord (dst : Fin r) (i : Fin k)
  | stateWord (dst : Fin r)
  | copy (dst src : Fin r)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r)
  | read (dst addr : Fin r)
  | write (addr src : Fin r)
  | guardEq (lhs rhs : Fin r)
  | guardLt (lhs rhs : Fin r)

/-- Translate one line using the successor and rejecting program counters. -/
def Op.emit (next bad : Fin p) : Op r k → Instr 2 p r k
  | .constant dst v => .constant dst v next
  | .publicWord dst i => .publicWord dst i next
  | .stateWord dst => .stateWord dst next
  | .copy dst src => .copy dst src next
  | .binary op dst x y => .binary op dst x y next
  | .read dst a => .readExternal dst a next
  | .write a s => .writeExternal a s next
  | .guardEq x y => .jumpEq x y next bad
  | .guardLt x y => .jumpLt x y next bad

/-- Contents of the `r` private registers, each holding a width-`w` word. -/
abbrev Regs (w r : ℕ) := Fin r → Word w

/-- Compile a whole block into a fixed table with a return and a reject instruction. -/
def template (ops : List (Op r k)) (result : Fin r) : Template (ops.length + 2) r k where
  literalWidth := 2
  entry := ⟨0, by omega⟩
  code i := if hi : i.val < ops.length then
      (ops[i.val]).emit ⟨i.val + 1, by omega⟩ ⟨ops.length + 1, by omega⟩
    else if i.val = ops.length then .returnState result else .reject

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordGreedy
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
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

/-- Pointer row traversal, with ordinary word-address arithmetic. -/
def readExpression (m : Memory w) : ℕ → Word w → Word w → Word w × Word w
  | 0, ptr, acc => (ptr, acc)
  | n + 1, ptr, acc => readExpression m n (ptr + 1)
      (BinaryOp.bitXor.eval acc (m (m ptr.val).val))

/-- Values of all forbidden expressions, in descriptor order. -/
def readRows (m : Memory w) (arity : ℕ) : ℕ → Word w → List (Word w)
  | 0, _ => []
  | n + 1, ptr =>
    let (next, value) := readExpression m arity ptr 0
    value :: readRows m arity n next

@[simp] theorem readRows_length (m : Memory w) (arity n : ℕ) (ptr : Word w) :
    (readRows m arity n ptr).length = n := by
  induction n generalizing ptr <;> simp [readRows, *]

end CompressorRecords.Greedy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_WidthRounding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer wire widths in the shrinking step

Section 7.2 of *VP and VNP differ over every field* divides a bundled wire
into equal-mass slots. An integral width `b` splits into slots of widths
`b / q` and `b / q + 1`. The excess in the sum of squares is exactly
`r * (q - r) / q`, where `r` is the remainder, and hence is at most `q / 4`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- The first `b % q` slots receive the extra bit. -/
def splitWidth (b q : ℕ) (i : Fin q) : ℕ :=
  if i.val < b % q then b / q + 1 else b / q

theorem sum_splitWidth_apply {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (b q : ℕ) (hq : 0 < q) :
    ∑ i : Fin q, f (splitWidth b q i) =
      (b % q) • f (b / q + 1) + (q - b % q) • f (b / q) := by
  let r : Fin q := ⟨b % q, Nat.mod_lt _ hq⟩
  have hlo : Finset.univ.filter (fun i : Fin q => i < r) = Finset.Iio r := by ext; simp
  have hhi : Finset.univ.filter (fun i : Fin q => ¬ i < r) = Finset.Ici r := by ext; simp
  change (∑ i : Fin q, f (if i < r then b / q + 1 else b / q)) = _
  simp only [apply_ite f, Finset.sum_ite, hlo, hhi, Finset.sum_const, Fin.card_Iio, Fin.card_Ici, r]

/-- Concatenating the split payloads recovers exactly the old bit count. -/
theorem sum_splitWidth (b q : ℕ) (hq : 0 < q) : ∑ i : Fin q, splitWidth b q i = b := by
  have hr := Nat.mod_lt b hq
  calc
    ∑ i : Fin q, splitWidth b q i =
        b % q * (b / q + 1) + (q - b % q) * (b / q) := by
      simpa using sum_splitWidth_apply id b q hq
    _ = (b % q + (q - b % q)) * (b / q) + b % q := by ring
    _ = b := by rw [show b % q + (q - b % q) = q by omega, Nat.div_add_mod]

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandEnergy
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

/-- The number Q of pieces in each concatenated payload. -/
abbrev pieceCount (d c : ℕ) := 3 * (2 ^ c * d) / 4

/-- Number the motifs assigned to each bundle in the common order used at A and B. -/
abbrev BundleNumbering :=
  ∀ b : Site V Tag L × Fin d, {m : P.Motif // P.bundle m = b} ≃ Fin (pieceCount d c)

/-- The original wires concatenated at A and B. -/
abbrev ThickWire := {a : Arc V H Tag L d c //
  P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a))}

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Total number of bits in the concatenation, before rounding. -/
def bundleWidth (w : Arc V H Tag L d c → ℕ) (b : Site V Tag L × Fin d) : ℕ :=
  ∑ a : {a : P.ThickWire // a.1.1 = b}, w a.1.1

/-- Width of the AB wire paired with the unchanged CD wire of a motif. -/
def abWidth (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ) (m : P.Motif) : ℕ :=
  splitWidth (P.bundleWidth w (P.bundle m)) (pieceCount d c) (number (P.bundle m) ⟨m,rfl⟩)

theorem abWidth_at (number : P.BundleNumbering) (w : Arc V H Tag L d c → ℕ)
    (b : Site V Tag L × Fin d) (m : {m : P.Motif // P.bundle m = b}) :
    P.abWidth number w m.1 = splitWidth (P.bundleWidth w b) (pieceCount d c) (number b m) := by
  rcases m with ⟨m, hm⟩
  subst b
  rfl

theorem pieces_arithmetic (hc : 2 ≤ c) (hd : 0 < d) :
    pieceCount d c = 3 * (2 ^ c * d / 4) ∧ 0 < pieceCount d c := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : 2 ^ (2 + n) * d = 4 * (2 ^ n * d) := by rw [pow_add]; ring
  have hp : 0 < 2 ^ n * d := Nat.mul_pos (pow_pos (by decide) _) hd
  simp only [pieceCount, h]
  omega

/-- Concatenation followed by the Q-way division preserves the payload width. -/
theorem sum_abWidth (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering)
    (w : Arc V H Tag L d c → ℕ) (b : Site V Tag L × Fin d) :
    ∑ m : {m : P.Motif // P.bundle m = b}, P.abWidth number w m.1 = P.bundleWidth w b := by
  simp_rw [P.abWidth_at number w b]
  rw [(number b).sum_comp]
  exact sum_splitWidth _ _ (pieces_arithmetic hc hd).2

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandKernel
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repartitioning wire payloads into the AB and CD demands

A thick–thick bundle is one ordered string at A and B. Each demand reads its
contiguous slice at both ends in the same order. This module identifies the
individual old bits with the repartitioned bits and proves the product of
the motif demand coefficients is exactly the original wire-network coefficient.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

/-- Enumerate all bit positions by concatenating fields in the given order. -/
def orderedBits {A : Type*} [Fintype A] {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) :
    (Σ a, Fin (w a)) ≃ Fin (∑ a, w a) :=
  (Equiv.sigmaCongr order (fun a ↦ finCongr (show w a = w (order.symm (order a)) by simp))).trans
    (finSigmaFinEquiv.trans (finCongr (order.symm.sum_comp w)))

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Old thick–thick wires whose underlying site and port identify bundle `b`. -/
abbrev ThickFiber (b : Site V Tag L × Fin d) := {a : P.ThickWire // a.1.1 = b}
/-- Shrinking motifs whose CD demand is assigned to bundle `b`. -/
abbrev MotifFiber (b : Site V Tag L × Fin d) := {m : P.Motif // P.bundle m = b}

/-- The numbering of old wires used at both packed ends. -/
abbrev ThickNumbering := ∀ b : Site V Tag L × Fin d, P.ThickFiber b ≃ Fin (2 ^ c * d / 4)

variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ)

/-- Pass from an AB slice and its local bit to an old wire and its local bit
through the common offset in the concatenated payload. -/
def demandBitEquiv (b : Site V Tag L × Fin d) :
    (Σ m : P.MotifFiber b, Fin (P.abWidth number w m.1)) ≃
      (Σ a : P.ThickFiber b, Fin (w a.1.1)) :=
  (orderedBits (number b) (fun m ↦ P.abWidth number w m.1)).trans
    ((finCongr (P.sum_abWidth hc hd number w b)).trans
      (orderedBits (order b) (fun a ↦ w a.1.1)).symm)

/-- Read the AB slice of a single motif at one packed endpoint. -/
def abWord (x : (a : Arc V H Tag L d c) → Fin (w a) → Bool) (m : P.Motif) :
    Fin (P.abWidth number w m) → Bool := fun i ↦
  let z := P.demandBitEquiv hc hd number order w (P.bundle m) ⟨⟨m,rfl⟩,i⟩
  x z.1.1.1 z.2

theorem abWord_at (x : (a : Arc V H Tag L d c) → Fin (w a) → Bool)
    (b : Site V Tag L × Fin d) (z : Σ m : P.MotifFiber b, Fin (P.abWidth number w m.1)) :
    P.abWord hc hd number order w x z.1.1 z.2 =
      let a := P.demandBitEquiv hc hd number order w b z
      x a.1.1.1 a.2 := by
  rcases z with ⟨⟨m,hm⟩,i⟩
  subst b
  rfl

/-- All AB tests together impose precisely equality on every old thick–thick wire. -/
theorem abWords_eq_iff (x y : (a : Arc V H Tag L d c) → Fin (w a) → Bool) :
    (∀ m, P.abWord hc hd number order w x m = P.abWord hc hd number order w y m) ↔
      ∀ a : P.ThickWire, x a.1 = y a.1 := by
  constructor
  · intro h a
    funext i
    let e := P.demandBitEquiv hc hd number order w a.1.1
    let z := e.symm ⟨⟨a,rfl⟩,i⟩
    have eqn := congrFun (h z.1.1) z.2
    rw [P.abWord_at hc hd number order w x _ z, P.abWord_at hc hd number order w y _ z] at eqn
    change x (e z).1.1.1 (e z).2 = y (e z).1.1.1 (e z).2 at eqn
    rw [show e z = ⟨⟨a,rfl⟩,i⟩ from e.apply_symm_apply _] at eqn
    exact eqn
  · intro h m
    funext i
    let a := P.demandBitEquiv hc hd number order w (P.bundle m) ⟨⟨m,rfl⟩,i⟩
    exact congrFun (h a.1.1) a.2

/-- Actual input network of the shrinking step. -/
def oldWireNetwork : NetworkKernel.Network where
  Site := Position V H Tag L c
  siteFintype := inferInstance
  Edge := Arc V H Tag L d c
  edgeFintype := inferInstance
  src := sourcePosition
  dst a := sourcePosition (P.actual a)
  Payload a := Fin (w a) → Bool
  payloadFintype _ := inferInstance

/-- Old source word of a directed wire. -/
def outgoingWord (x : ∀ s, (P.oldWireNetwork w).Half s) (a : Arc V H Tag L d c) :
    Fin (w a) → Bool :=
  (x (sourcePosition a)).1 a rfl

/-- Old destination word of the same wire, using its original outgoing label. -/
def incomingWord (x : ∀ s, (P.oldWireNetwork w).Half s) (a : Arc V H Tag L d c) :
    Fin (w a) → Bool :=
  (x (sourcePosition (P.actual a))).2 a rfl

/-- CD word at its designated thin endpoint. -/
def cWord (x : ∀ s, (P.oldWireNetwork w).Half s) (m : P.Motif) : Fin (w m.1) → Bool :=
  if P.thick (sourcePosition m.1) then P.incomingWord w x m.1 else P.outgoingWord w x m.1

/-- CD word at its other old endpoint. -/
def dWord (x : ∀ s, (P.oldWireNetwork w).Half s) (m : P.Motif) : Fin (w m.1) → Bool :=
  if P.thick (sourcePosition m.1) then P.outgoingWord w x m.1 else P.incomingWord w x m.1

omit [DecidableEq V] [DecidableEq Tag] [DecidableEq L] in
theorem cdWords_eq_iff (x : ∀ s, (P.oldWireNetwork w).Half s) (m : P.Motif) :
    P.cWord w x m = P.dWord w x m ↔ P.outgoingWord w x m.1 = P.incomingWord w x m.1 := by
  by_cases h : P.thick (sourcePosition m.1) <;> simp [cWord,dWord,h,eq_comm]

variable {k : Type*} [CommSemiring k]

/-- Coefficient of the two demand wires read from an arbitrary assignment of
independent old half-wires. -/
noncomputable def demandCoeff (m : P.Motif) (x : ∀ s, (P.oldWireNetwork w).Half s) : k :=
  if P.abWord hc hd number order w (P.outgoingWord w x) m =
    P.abWord hc hd number order w (P.incomingWord w x) m ∧
      P.cWord w x m = P.dWord w x m then 1 else 0

/-- Exact demand factorization for the shrinking step of equation (7.1). -/
theorem oldWireNetwork_coeff (x : ∀ s, (P.oldWireNetwork w).Half s) :
    (P.oldWireNetwork w).coeff (k := k) x = ∏ m, P.demandCoeff hc hd number order w m x := by
  classical
  have hcoeff : (P.oldWireNetwork w).coeff (k := k) x =
      if ∀ a, P.outgoingWord w x a = P.incomingWord w x a then (1 : k) else 0 := by
    let q := fun a : Arc V H Tag L d c ↦ P.outgoingWord w x a = P.incomingWord w x a
    apply (@Fintype.prod_boole _ k _ _ q (fun _ ↦ Classical.propDecidable _)).trans
    by_cases h : ∀ i, q i <;> simp only [q] at h ⊢ <;> simp [h]
  rw [hcoeff]
  simp only [demandCoeff, Fintype.prod_boole, forall_and,
    P.abWords_eq_iff hc hd number order w, P.cdWords_eq_iff w]
  congr 1
  apply propext
  constructor
  · exact fun h ↦ ⟨fun a ↦ h a.1, fun m ↦ h m.1⟩
  · intro ⟨h₁,h₂⟩ a
    by_cases h : P.thick (sourcePosition a) ∧ P.thick (sourcePosition (P.actual a))
    · exact h₁ ⟨a,h⟩
    · exact h₂ ⟨a,h⟩

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_NetworkHalfIso
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Half-wire coordinates under network relabelling

In a placed expansion, changing the coordinates of the input network gives
a bijection on the independent half-wire assignments at each old site. The
same expansion can then use the original output network for each choice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

namespace Network.Iso

variable {N M : Network}

/-- Relabel each site, edge and payload by its identity map. -/
def refl (N : Network) : N.Iso N where
  site := Equiv.refl _
  edge := Equiv.refl _
  src _ := rfl
  dst _ := rfl
  payload _ := Equiv.refl _

end Network.Iso

variable {k : Type*} [CommSemiring k] {N M : Network}

/-- Reindex the input of an exact step, retaining its chosen output for every term. -/
noncomputable def Step.reindexInput (s : Step k N) (input : N.Iso M) : Step k M :=
  s.reindex input fun i ↦ Network.Iso.refl (s.term i).output

/-- An input reindexing retains the output network at each choice. -/
@[simp] theorem Step.reindexInput_term_output (s : Step k N) (input : N.Iso M) (i : s.Choice) :
    ((s.reindexInput input).term i).output = (s.term i).output := rfl

end NetworkKernel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialIncidence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Six numeric incidence columns of the packed formula network -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords
open scoped Classical
noncomputable section

def axis (d i : ℕ) := if i < d then i else 2*d-1-i

def mask (g j port : ℕ) := if port = 1 ∧ j < g then 2^(g-1-j) else 0

def nextStage (d i : ℕ) := if i+1=2*d then 0 else i+1
def prevStage (d i : ℕ) := if i=0 then 2*d-1 else i-1

/-- The six columns are indexed by consecutive base slots or actual
slots. Only actual columns decode a lane coordinate from the row number. -/
def column (a g r : ℕ) (c : Fin 6) (row : ℕ) : ℕ :=
  let D := 2^a
  let V := 2^g
  let d := g+(r+2)
  let j := row/D
  let p := row%D
  let i := j/V
  let x := j%V
  let prev := prevStage d i
  ![nextStage d j*D+p,prevStage d j*D+p,mask g (axis d j) p,
    (nextStage d i*V+(x ^^^ mask g (axis d i) p))*D+p,
    (prev*V+(x ^^^ mask g (axis d prev) p))*D+p,
    if p<2 then 2^(r+2) else 0] c

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageLink
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_callback _root_.OAI.Computability.VPVNP.RAMTape.ISA.resume_entry _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linking finite native burst-RAM stages

Each call reads a stage tag at a designated public address. It then runs the
selected finite instruction table with fresh private memory and the original
persistent word. A continuing return stays in that stage. An accepting exit
can finish the entire program or store the next stage tag and return zero for
its first call. The tables have distinct program-counter spaces and share their
ordinary register and public-word spaces. Three extra registers hold the tag
address, its value, and a comparison or transfer literal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace LiveStageLink

open BurstRAM BurstRAM.PrivateRAM

variable {d r k w : ℕ} {pcs : Fin d → ℕ}

/-- Two startup instructions, a tag scan, relocated component code, and three
post-accept instructions per possible transfer. -/
abbrev Label (pcs : Fin d → ℕ) := Fin 2 ⊕ (Fin (d + 1) ⊕ (Fin d ⊕
  (((i : Fin d) × Fin (pcs i)) ⊕ (Fin d × Fin 3))))

/-- Number of linked program counters for bootstrap, tag scan, tag comparisons, component
bodies, and three handoff positions per stage. -/
def codeSize (pcs : Fin d → ℕ) := 2 + ((d + 1) + (d + ((∑ i, pcs i) + d * 3)))

/-- A concrete numbering for the linked program, independent of the runtime word width. -/
def labelEquiv (pcs : Fin d → ℕ) : Label pcs ≃ Fin (codeSize pcs) :=
  let body := ((finSigmaFinEquiv (n := pcs)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let compare := ((Equiv.refl (Fin d)).sumCongr body).trans finSumFinEquiv
  let scan := ((Equiv.refl (Fin (d + 1))).sumCongr compare).trans finSumFinEquiv
  ((Equiv.refl (Fin 2)).sumCongr scan).trans finSumFinEquiv

/-- Linked program counter for one of the two bootstrap instructions. -/
def boot (pcs : Fin d → ℕ) (j : Fin 2) := labelEquiv pcs (.inl j)
/-- Linked program counter for a tag-scan position, including the terminal scan position after
all stages. -/
def scan (pcs : Fin d → ℕ) (j : Fin (d + 1)) := labelEquiv pcs (.inr (.inl j))
/-- Linked program counter for the tag comparison with the specified stage. -/
def compareTag (pcs : Fin d → ℕ) (j : Fin d) := labelEquiv pcs (.inr (.inr (.inl j)))
/-- Embed a stage-local instruction address in the linked program's disjoint component-body
region. -/
def bodyPC (pcs : Fin d → ℕ) (s : Fin d) (j : Fin (pcs s)) := labelEquiv pcs (.inr (.inr (.inr (.inl ⟨s,j⟩))))
/-- Linked program counter for one of a stage's three handoff instructions. -/
def handoff (pcs : Fin d → ℕ) (s : Fin d) (j : Fin 3) := labelEquiv pcs (.inr (.inr (.inr (.inr (s,j)))))

/-- Component register numbers occupy the low end of the common file. -/
def reg (j : Fin r) : Fin (r + 3) := Fin.castAdd 3 j

/-- First extra register after the component bank, holding the address of the outer tag cell. -/
def addrReg (r : ℕ) : Fin (r + 3) := ⟨r, by omega⟩
/-- Second extra register, holding the tag value read from external memory. -/
def tagReg (r : ℕ) : Fin (r + 3) := ⟨r + 1, by omega⟩
/-- Third extra register, used for the comparison or transfer literal. -/
def tmpReg (r : ℕ) : Fin (r + 3) := ⟨r + 2, by omega⟩

/-- Relocate each operand and jump target while preserving the ordinary
opcode. A transfer replaces only the accepting halt of its component. -/
def bodyInstr (s : Fin d) (next : Option (Fin d)) : Instr w (pcs s) r k → Instr w (codeSize pcs) (r+3) (k+1)
  | .constant a val j => .constant (reg a) val (bodyPC pcs s j)
  | .publicWord a x j => .publicWord (reg a) x.castSucc (bodyPC pcs s j)
  | .stateWord a j => .stateWord (reg a) (bodyPC pcs s j)
  | .copy a b j => .copy (reg a) (reg b) (bodyPC pcs s j)
  | .binary op a b c j => .binary op (reg a) (reg b) (reg c) (bodyPC pcs s j)
  | .loadPrivate a b j => .loadPrivate (reg a) (reg b) (bodyPC pcs s j)
  | .storePrivate a b j => .storePrivate (reg a) (reg b) (bodyPC pcs s j)
  | .jumpEq a b yes no => .jumpEq (reg a) (reg b) (bodyPC pcs s yes) (bodyPC pcs s no)
  | .jumpLt a b yes no => .jumpLt (reg a) (reg b) (bodyPC pcs s yes) (bodyPC pcs s no)
  | .choose yes no => .choose (bodyPC pcs s yes) (bodyPC pcs s no)
  | .readExternal a b j => .readExternal (reg a) (reg b) (bodyPC pcs s j)
  | .writeExternal a b j => .writeExternal (reg a) (reg b) (bodyPC pcs s j)
  | .returnState a => .returnState (reg a)
  | .reject => .reject
  | .accept => match next with
    | none => .accept
    | some t => .constant (tmpReg r) (Fin.ofNat _ t.val) (handoff pcs s 0)

variable (T : (s : Fin d) → Template (pcs s) r k) (next : Fin d → Option (Fin d))

/-- The literal width accommodates every component constant and every stage tag. -/
def literalWidth := max (Finset.univ.sup fun s => (T s).literalWidth) (Nat.clog 2 d)

/-- Encode a stage ordinal as a RAM word at the specified width. -/
def tagWord (w : ℕ) (s : Fin d) : Word w := Fin.ofNat _ s.val

def instruction : Label pcs → Instr (literalWidth T) (codeSize pcs) (r+3) (k+1)
  | .inl 0 => .publicWord (addrReg r) (Fin.last k) (boot pcs 1)
  | .inl 1 => .readExternal (tagReg r) (addrReg r) (scan pcs 0)
  | .inr (.inl i) => if h : i.val < d then
      .constant (tmpReg r) (tagWord _ ⟨i.val,h⟩) (compareTag pcs ⟨i.val,h⟩) else .reject
  | .inr (.inr (.inl s)) => .jumpEq (tagReg r) (tmpReg r) (bodyPC pcs s (T s).entry) (scan pcs s.succ)
  | .inr (.inr (.inr (.inl ⟨s,j⟩))) => bodyInstr s (next s) (((T s).code j).resize _)
  | .inr (.inr (.inr (.inr (s,0)))) => .writeExternal (addrReg r) (tmpReg r) (handoff pcs s 1)
  | .inr (.inr (.inr (.inr (s,1)))) => .constant (tmpReg r) 0 (handoff pcs s 2)
  | .inr (.inr (.inr (.inr (_,2)))) => .returnState (tmpReg r)

/-- Combine the stage tables and successor map into a native template with three extra
registers and one extra public tag-address operand. -/
def linked : Template (codeSize pcs) (r+3) (k+1) where
  literalWidth := literalWidth T
  entry := boot pcs 0
  code j := instruction T next ((labelEquiv pcs).symm j)

/-- Extend the ordinary public words with the reserved external tag address. -/
def publicData (pub : Fin k → Word w) (addr : Word w) : Fin (k+1) → Word w := Fin.snoc pub addr

/-- Instantiate the linked template with the component public words and the tag-cell address. -/
def machine (pub : Fin k → Word w) (addr : Word w) := (linked T next).instantiate w (publicData pub addr)

theorem tag_fits (s : Fin d) : s.val < 2 ^ literalWidth T := by
  exact s.isLt.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) d).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

variable (pub : Fin k → Word w) (addr : Word w)

@[simp] theorem code_boot0 : (machine T next pub addr).code (boot pcs 0) =
    .publicWord (addrReg r) (Fin.last k) (boot pcs 1) := by
  simp [machine, linked, Template.instantiate, boot, instruction, Instr.resize]

@[simp] theorem code_boot1 : (machine T next pub addr).code (boot pcs 1) =
    .readExternal (tagReg r) (addrReg r) (scan pcs 0) := by
  simp [machine, linked, Template.instantiate, boot, instruction, Instr.resize]

@[simp] theorem code_scan (s : Fin d) : (machine T next pub addr).code (scan pcs s.castSucc) =
    .constant (tmpReg r) (tagWord w s) (compareTag pcs s) := by
  simp [machine, linked, Template.instantiate, scan, instruction, s.isLt, Instr.resize, tagWord, Nat.mod_eq_of_lt (tag_fits T s)]

@[simp] theorem code_scan_end : (machine T next pub addr).code (scan pcs (Fin.last d)) = .reject := by
  simp [machine, linked, Template.instantiate, scan, instruction, Instr.resize]

@[simp] theorem code_compareTag (s : Fin d) : (machine T next pub addr).code (compareTag pcs s) =
    .jumpEq (tagReg r) (tmpReg r) (bodyPC pcs s (T s).entry) (scan pcs s.succ) := by
  simp [machine, linked, Template.instantiate, compareTag, instruction, Instr.resize]

@[simp] theorem code_handoff0 (s : Fin d) : (machine T next pub addr).code (handoff pcs s 0) =
    .writeExternal (addrReg r) (tmpReg r) (handoff pcs s 1) := by
  simp [machine, linked, Template.instantiate, handoff, instruction, Instr.resize]

@[simp] theorem code_handoff1 (s : Fin d) : (machine T next pub addr).code (handoff pcs s 1) =
    .constant (tmpReg r) 0 (handoff pcs s 2) := by
  simp [machine, linked, Template.instantiate, handoff, instruction, Instr.resize]

@[simp] theorem code_handoff2 (s : Fin d) : (machine T next pub addr).code (handoff pcs s 2) =
    .returnState (tmpReg r) := by simp [machine, linked, Template.instantiate, handoff, instruction, Instr.resize]

@[simp] theorem code_body (s : Fin d) (j : Fin (pcs s)) :
    (machine T next pub addr).code (bodyPC pcs s j) = bodyInstr s (next s) ((T s).instantiate w pub |>.code j) := by
  have h : (T s).literalWidth ≤ literalWidth T :=
    (Finset.le_sup (f := fun t => (T t).literalWidth) (Finset.mem_univ s)).trans (le_max_left _ _)
  simp only [machine, linked, Template.instantiate, bodyPC, Equiv.symm_apply_apply, instruction]
  generalize (T s).code j = i
  have hc (v : Word (T s).literalWidth) : v.val < 2 ^ literalWidth T :=
    v.isLt.trans_le (Nat.pow_le_pow_right (by decide) h)
  cases i <;> cases next s <;> simp [bodyInstr, Instr.resize, bodyPC, Nat.mod_eq_of_lt (hc _),
    Nat.mod_eq_of_lt (tag_fits T _)]

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LiveStageLinkRun
attribute [-simp] _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty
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

def extraRegs (addr tag tmp : Word w) (i : Fin 3) := if i = 0 then addr else if i = 1 then tag else tmp

/-- Append the linker's address, tag, and temporary register values to the component registers. -/
def withExtras (small : Fin r → Word w) (addr tag tmp : Word w) : Fin (r+3) → Word w :=
  Fin.append small (extraRegs addr tag tmp)

@[simp] theorem withExtras_reg (small : Fin r → Word w) (a t v : Word w) (j : Fin r) :
    withExtras small a t v (reg j) = small j := by simp [withExtras, reg]

@[simp] theorem withExtras_addr (small : Fin r → Word w) (a t v : Word w) :
    withExtras small a t v (addrReg r) = a := by
  change Fin.append small (extraRegs a t v) (Fin.natAdd r (0 : Fin 3)) = a
  simp [extraRegs]

@[simp] theorem withExtras_tag (small : Fin r → Word w) (a t v : Word w) :
    withExtras small a t v (tagReg r) = t := by
  change Fin.append small (extraRegs a t v) (Fin.natAdd r (1 : Fin 3)) = t
  simp [extraRegs]

end LiveStageLink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsSchedule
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

/-- A worker with its actual finite register and parameter arities. -/
structure Pass where
  /-- Number of instruction labels in the pass’s native RAM table. -/
  pcs : ℕ
  /-- Number of private registers available to instructions in this pass. -/
  regs : ℕ
  /-- Number of public operand words expected by the native pass. A scheduled call loads these
  words from the active frame after the stop word. -/
  params : ℕ
  /-- The pass’s native instruction table, indexed by its own instruction labels, private
  registers, and public operands. -/
  table : Template pcs regs params

end CompressorRecords.Schedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor addresses across compressor levels

Appendix E uses a fixed number of words per slot and position. We allocate
the controller header, its active frame and its directory first. Each level
then has a persistent header, six packed incidence columns, and rectangular
tables of fixed-width slot records. The old levels remain addressable
after the next level has been written. The initial column addresses agree
with the native cursor scan. Both exclusive cursors and addresses fit a
machine word throughout the logarithmic block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace

open BurstRAM Filter
open scoped Fin.CommRing

/-- Fixed record dimensions of the program. A directory can contain both
whole-level passes and site-specific rows. The native workspace reserves
the runtime level stride immediately after the active frame. -/
structure Shape where
  /-- Number of parameter words in the planner's active frame and in each directory row. -/
  arity : ℕ
  /-- Number of directory rows reserved for initialization before any per-level visits. -/
  initialRows : ℕ
  /-- Number of whole-level passes scheduled at each level, independently of the number of
  positions. -/
  levelPasses : ℕ
  /-- Number of site-specific directory rows reserved per position at each level. -/
  sitePasses : ℕ
  /-- Number of scalar words preceding the incidence and table pointers in a level header. -/
  scalarFields : ℕ
  /-- Number of rectangular slot-record tables reserved at each level. -/
  tables : ℕ
  /-- Maximum number of slots reserved per position in a level's incidence columns and tables. -/
  slots : ℕ
  /-- Number of words in a single slot record of a rectangular table. -/
  fields : ℕ

end CompressorRecords.DescriptorSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotRegularization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularizing labeled wire slots

In Section 7.2 and Appendix C of *VP and VNP differ over every field*,
surviving role edges carry an identifier for their motif, role pair and
subdivision number. Once their two base-endpoint fibers have a common size,
the fibers can be numbered separately. Parallel dummy edges fill any
deficit. All numbering is at the base, so it transports along the remaining
lane without depending on widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {B E L : Type*} {k d : ℕ}

/-- Both endpoint numberings of a set of identified arcs, with their lane
displacements. The incoming slot of an ID is the target of its outgoing slot. -/
structure SlotIndexing (B E L : Type*) (d : ℕ) (src dst : E → B) (shift : E → L) where
  /-- The lifted slot graph implementing the given source, target, and lane displacement for
  every arc identifier. -/
  graph : LiftedSlots B d L
  /-- The bijection assigning each arc identifier its source base vertex and local outgoing
  slot number. -/
  outgoing : E ≃ B × Fin d
  /-- The bijection assigning each arc identifier its target base vertex and local incoming
  slot number. -/
  incoming : E ≃ B × Fin d
  src_eq : ∀ e, (outgoing e).1 = src e
  dst_eq : ∀ e, (incoming e).1 = dst e
  match_eq : ∀ e, graph.base.target (outgoing e) = incoming e
  displacement_eq : ∀ e, graph.displacement (outgoing e) = shift e

/-- Padding attaches one new ID per missing outgoing slot at each base. -/
abbrev PaddedId (B E : Type*) (deficit : ℕ) := E ⊕ B × Fin deficit

/-- All padded arcs leave the vertex in their ID. -/
def paddedSource (src : E → B) : PaddedId B E k → B := Sum.elim src Prod.fst

/-- The added slots advance the base through a common permutation. -/
def paddedTarget (dst : E → B) (next : Equiv.Perm B) : PaddedId B E k → B :=
  Sum.elim dst fun p ↦ next p.1

/-- Dummy arcs preserve the remaining lane. -/
def paddedShift [Zero L] (shift : E → L) : PaddedId B E k → L := Sum.elim shift (fun _ ↦ 0)

/-- Cyclic dummy slots change only the tag of the new base. -/
def cycleTags {V Tag : Type*} {J : ℕ} (index : Tag ≃ Fin J) : Equiv.Perm (V × Tag) :=
  (Equiv.refl V).prodCongr (index.trans ((finRotate J).trans index.symm))

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotTranslation
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.Compression.bundleTarget_apply _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_external _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_internal _root_.OAI.Computability.VPVNP.Compression.degreeRefresh_padding _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation on the unconsumed lane

In the last part of Appendix C, a common layout commutes with translation
in the remaining lane. Each orbit of actual motifs is represented uniquely
by the motif whose original wire starts at lane zero. A surviving role edge
over that representative lifts with one fixed lane displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V H Tag L : Type*} {d c : ℕ} [AddCommGroup L]

/-- Move a packed site in its remaining lane, retaining the old base and tag. -/
def translateSite (s : Site V Tag L) (g : L) : Site V Tag L := (s.1,s.2.1,s.2.2 + g)

/-- Move the packed-site component, retaining the slot label and color bits. -/
def translatePosition (p : Position V H Tag L c) (g : L) : Position V H Tag L c :=
  (translateSite p.1 g,p.2)

/-- The action on original arc labels is given in outgoing numbering. -/
def translateArc (a : Arc V H Tag L d c) (g : L) : Arc V H Tag L d c :=
  ((translateSite a.1.1 g,a.1.2),a.2)

@[simp] theorem translateSite_zero (s : Site V Tag L) : translateSite s 0 = s := by
  simp [translateSite]

@[simp] theorem translateSite_add (s : Site V Tag L) (g h : L) :
    translateSite (translateSite s g) h = translateSite s (g + h) := by
  simp [translateSite, add_assoc]

@[simp] theorem translateArc_zero (a : Arc V H Tag L d c) : translateArc a 0 = a := by
  simp [translateArc]

@[simp] theorem translateArc_add (a : Arc V H Tag L d c) (g h : L) :
    translateArc (translateArc a g) h = translateArc a (g + h) := by simp [translateArc]

@[simp] theorem sourcePosition_translate (a : Arc V H Tag L d c) (g : L) :
    sourcePosition (translateArc a g) = translatePosition (sourcePosition a) g := rfl

namespace PackingData

variable (P : PackingData V H Tag L d c)

@[simp] theorem thick_translate (p : Position V H Tag L c) (g : L) :
    P.thick (translatePosition p g) ↔ P.thick p := Iff.rfl

variable [AddCommGroup Tag]

@[simp] theorem siteGraph_translate (s : Site V Tag L) (i : Fin d) (g : L) :
    P.siteGraph.target (translateSite s g,i) =
      (translateSite (P.siteGraph.target (s,i)).1 g,(P.siteGraph.target (s,i)).2) := by
  rcases s with ⟨v,t,l⟩
  simp [siteGraph, translateSite, add_right_comm]
  rfl

@[simp] theorem assignedBundle_translate (x : Position V H Tag L c) (g : L) :
    P.assignedBundle (translatePosition x g) =
      (translateSite (P.assignedBundle x).1 g,(P.assignedBundle x).2) := rfl

variable [AddCommGroup H]

@[simp] theorem actual_translate (a : Arc V H Tag L d c) (g : L) :
    P.actual (translateArc a g) = translateArc (P.actual a) g := by
  rcases a with ⟨⟨s,i⟩,u,h⟩
  simp only [translateArc, actual_apply, siteGraph_translate]
  rfl

/-- Translation on actual arcs restricts to the wires indexing the motifs. -/
def translateMotif (m : P.Motif) (g : L) : P.Motif :=
  ⟨translateArc m.1 g, by simpa only [actual_translate, sourcePosition_translate,
    thick_translate] using m.2⟩

@[simp] theorem translateMotif_zero (m : P.Motif) : P.translateMotif m 0 = m :=
  Subtype.ext (translateArc_zero _)

@[simp] theorem translateMotif_add (m : P.Motif) (g h : L) :
    P.translateMotif (P.translateMotif m g) h = P.translateMotif m (g + h) :=
  Subtype.ext (translateArc_add ..)

@[simp] theorem C_translate (m : P.Motif) (g : L) :
    P.C (P.translateMotif m g) = translatePosition (P.C m) g := by
  by_cases h : P.thick (sourcePosition m.1) <;> simp [C, translateMotif, h]

@[simp] theorem D_translate (m : P.Motif) (g : L) :
    P.D (P.translateMotif m g) = translatePosition (P.D m) g := by
  by_cases h : P.thick (sourcePosition m.1) <;> simp [D, translateMotif, h]

@[simp] theorem bundle_translate (m : P.Motif) (g : L) :
    P.bundle (P.translateMotif m g) = (translateSite (P.bundle m).1 g,(P.bundle m).2) := by
  simp [bundle]

@[simp] theorem roleA_translate (m : P.Motif) (g : L) :
    P.roleA (P.translateMotif m g) = translateSite (P.roleA m) g := by simp [roleA]

@[simp] theorem roleB_translate (m : P.Motif) (g : L) :
    P.roleB (P.translateMotif m g) = translateSite (P.roleB m) g := by simp [roleB]

omit [AddCommGroup H] in
@[simp] theorem placement_translate (layout : Bool) (x : Position V H Tag L c) (g : L) :
    P.placement layout (translatePosition x g) = translateSite (P.placement layout x) g := by
  by_cases h : P.thick x <;> cases layout <;> simp [placement, h] <;> rfl

@[simp] theorem roleD_translate (layout : Bool) (m : P.Motif) (g : L) :
    P.roleD layout (P.translateMotif m g) = translateSite (P.roleD layout m) g := by simp [roleD]

/-- Unconsumed lane of the old wire in its original outgoing numbering. -/
def sourceLane (m : P.Motif) : L := (sourcePosition m.1).1.2.2

@[simp] theorem sourceLane_translate (m : P.Motif) (g : L) :
    P.sourceLane (P.translateMotif m g) = P.sourceLane m + g := rfl

/-- Finite orbit labels for motifs, indexed by representatives at source lane zero. -/
abbrev BaseMotif := {m : P.Motif // P.sourceLane m = 0}

/-- The representative obtained by translating the source back to zero. -/
def baseMotif (m : P.Motif) : P.BaseMotif :=
  ⟨P.translateMotif m (-P.sourceLane m), by simp⟩

@[simp] theorem baseMotif_translate (m : P.Motif) (g : L) :
    P.baseMotif (P.translateMotif m g) = P.baseMotif m := by
  apply Subtype.ext
  simp [baseMotif]

@[simp] theorem baseMotif_coe (m : P.BaseMotif) : P.baseMotif m.1 = m := by
  apply Subtype.ext
  simp [baseMotif,m.2]

/-- A motif is specified by its lane-zero label and the remaining lane. -/
def motifLaneEquiv : P.Motif ≃ P.BaseMotif × L where
  toFun m := (P.baseMotif m,P.sourceLane m)
  invFun a := P.translateMotif a.1.1 a.2
  left_inv m := by simp [baseMotif]
  right_inv a := by rcases a with ⟨m,g⟩; simp [m.2]

@[simp] theorem motifLaneEquiv_symm_apply (m : P.BaseMotif) (g : L) :
    P.motifLaneEquiv.symm (m,g) = P.translateMotif m.1 g := rfl

/-- Reindex an orbit by the lane of any chosen source role of a surviving edge. -/
def roleLaneEquiv (s : P.Motif → Site V Tag L)
    (hs : ∀ m g, s (P.translateMotif m g) = translateSite (s m) g) :
    P.Motif ≃ P.BaseMotif × L where
  toFun m := (P.baseMotif m,(s m).2.2)
  invFun a := P.translateMotif a.1.1 (a.2 - (s a.1.1).2.2)
  left_inv m := by simp [baseMotif, hs, translateSite]
  right_inv a := by rcases a with ⟨m,g⟩; simp [hs,translateSite]

/-- The lift of a surviving edge, enumerated by its source-role lane, has
displacement equal to the difference of the two lane-zero role coordinates. -/
theorem roleLane_endpoints (s t : P.Motif → Site V Tag L)
    (hs : ∀ m g, s (P.translateMotif m g) = translateSite (s m) g)
    (ht : ∀ m g, t (P.translateMotif m g) = translateSite (t m) g)
    (z : P.BaseMotif) (g : L) :
    let m := (P.roleLaneEquiv s hs).symm (z,g)
    s m = ((s z.1).1,(s z.1).2.1,g) ∧
      t m = ((t z.1).1,(t z.1).2.1,g + ((t z.1).2.2 - (s z.1).2.2)) := by
  simp [roleLaneEquiv, hs, ht, translateSite, sub_eq_add_neg, add_left_comm]

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SurvivingSlots
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Incidences of the surviving slots in a shrinking step

Section 7.2 of *VP and VNP differ over every field* splits each surviving
supply edge of type `t` into the same number of slots at every motif.
Each of the packed roles A, B, D occurs equally often at every site.
Counting by type gives the same incoming and outgoing degree at every site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.SurvivingSlots

/-- The three packed positions of one motif, with D denoting the placed D*. -/
inductive PackedRole where
  | a | b | d
  deriving DecidableEq

/-- Apply one of the three role maps of the chosen layout to a motif. -/
def roleMap {M V : Type*} (A B D : M → V) : PackedRole → M → V
  | .a => A
  | .b => B
  | .d => D

/-- Orient the surviving wires in the order of their party names. Layout
`false` retains BC, BN, CN, DM and layout `true` retains AC, AM, CM, DN. -/
def sourceRole (layout : Bool) : Fin 4 → PackedRole
  | 0 | 1 => if layout then .a else .b
  | 2 => if layout then .b else .a
  | 3 => .d

/-- Destination roles after identifying ACM and DN in the first layout,
or BCN and DM in the second layout. -/
def targetRole (layout : Bool) : Fin 4 → PackedRole
  | 0 | 3 => if layout then .b else .a
  | 1 | 2 => .d

/-- The type, original CD arc (motif), and index of a parallel slot. -/
abbrev Id (M : Type*) {T : Type*} (subdiv : T → ℕ) := Σ t, M × Fin (subdiv t)

variable {R M V T : Type*}

/-- The source or target of a surviving slot, determined by the role at
that end of its supply type. -/
def endpoint (role : R → M → V) (pick : T → R) {subdiv : T → ℕ} (i : Id M subdiv) : V :=
  role (pick i.1) i.2.1

end Compression.SurvivingSlots

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- The three role maps of the actual packed layout. -/
def survivingRole (layout : Bool) : PackedRole → P.Motif → Site V Tag L :=
  roleMap P.roleA P.roleB (P.roleD layout)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RegularizedMotifs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The regularized graph of a shrinking step

The graph constructed at the end of Section 7.2 of *VP and VNP differ
over every field* is a lift over the pairs consisting of an old base and a
tag. A motif in its lane-zero section supplies one base identifier for each
surviving type and subdivision. The role-to-role displacement restores the
actual lanes at its ends. The uniform role counts give the common deficit
that the cyclic dummy arcs fill.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Each role incidence at an absolute site corresponds to exactly one
lane-zero motif at its packed base. Reindexing by the role's lane handles
both ends of the edge and either layout. -/
def baseRoleFiberEquiv (role : P.Motif → Site V Tag L)
    (hr : ∀ m g, role (P.translateMotif m g) = translateSite (role m) g)
    (b : V × Tag) (g : L) :
    {z : P.BaseMotif // packedBase (role z.1) = b} ≃ {m : P.Motif // role m = (b.1, b.2, g)} := by
  let e := P.roleLaneEquiv role hr
  have atLane (z : P.BaseMotif) (h : L) :
      role (e.symm (z, h)) = ((role z.1).1, (role z.1).2.1, h) :=
    (P.roleLane_endpoints role role hr hr z h).1
  exact {
    toFun := fun z ↦ ⟨e.symm (z.1, g), (atLane z.1 g).trans
      (congrArg (fun b : V × Tag ↦ (b.1, b.2, g)) z.2)⟩
    invFun := fun m ↦ ⟨(e m.1).1, by
      have h := atLane (e m.1).1 (e m.1).2
      rw [Prod.mk.eta, e.symm_apply_apply] at h
      exact (congrArg packedBase h).symm.trans (congrArg packedBase m.2)⟩
    left_inv := fun z ↦ Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (z.1, g)))
    right_inv := fun m ↦ Subtype.ext (e.injective (by
      rw [e.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · rfl
      change g = (role m.1).2.2
      rw [m.2])) }

/-- The packed base of a role of a lane-zero motif. -/
def roleBase (layout : Bool) (r : PackedRole) (z : P.BaseMotif) : V × Tag :=
  packedBase (P.survivingRole layout r z.1)

theorem survivingRole_translate (layout : Bool) (r : PackedRole) (m : P.Motif) (g : L) :
    P.survivingRole layout r (P.translateMotif m g) =
      translateSite (P.survivingRole layout r m) g := by
  cases r with
  | a => exact P.roleA_translate m g
  | b => exact P.roleB_translate m g
  | d => exact P.roleD_translate layout m g

/-- Fixed displacement of a role edge on a lane-zero ID. -/
def roleDisplacement {T : Type*} (layout : Bool) (src dst : T → PackedRole) {subdiv : T → ℕ}
    (i : Id P.BaseMotif subdiv) : L :=
  (P.survivingRole layout (dst i.1) i.2.1.1).2.2 - (P.survivingRole layout (src i.1) i.2.1.1).2.2

/-- Reindex every actual subdivided role edge by its lane-zero ID and its
absolute source-role lane. The inverse recovers the same motif and
subdivision, including when several supply types use the same two roles. -/
def survivingLaneEquiv (layout : Bool) (subdiv : Fin 4 → ℕ) :
    Id P.Motif subdiv ≃ Id P.BaseMotif subdiv × L := by
  let e (t : Fin 4) := P.roleLaneEquiv (P.survivingRole layout (sourceRole layout t))
    (P.survivingRole_translate layout (sourceRole layout t))
  exact {
    toFun := fun ⟨t, m, i⟩ ↦ (⟨t, (e t m).1, i⟩, (e t m).2)
    invFun := fun ⟨⟨t, z, i⟩, g⟩ ↦ ⟨t, (e t).symm (z, g), i⟩
    left_inv := by rintro ⟨t, m, i⟩; simp
    right_inv := by rintro ⟨⟨t, z, i⟩, g⟩; simp }

/-- The reconstructed actual ID has precisely the source and target sites
of the corresponding lifted arc. -/
theorem survivingLane_endpoints (layout : Bool) (subdiv : Fin 4 → ℕ)
    (z : Id P.BaseMotif subdiv) (g : L) :
    let i := (P.survivingLaneEquiv layout subdiv).symm (z, g)
    let src := endpoint (P.roleBase layout) (sourceRole layout) z
    let dst := endpoint (P.roleBase layout) (targetRole layout) z
    endpoint (P.survivingRole layout) (sourceRole layout) i = (src.1, src.2, g) ∧
      endpoint (P.survivingRole layout) (targetRole layout) i =
        (dst.1, dst.2, g +
          P.roleDisplacement layout (sourceRole layout) (targetRole layout) z) := by
  rcases z with ⟨t, m, i⟩
  exact P.roleLane_endpoints _ _ (P.survivingRole_translate layout (sourceRole layout t))
    (P.survivingRole_translate layout (targetRole layout t)) m g

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- The uniform in- and outdegree before cyclic padding. -/
def survivingDegree (d c : ℕ) (subdiv : Fin 4 → ℕ) : ℕ :=
  d * (3 * (2 ^ c * d) / 4) * ∑ t, subdiv t

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkPayload
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared payloads of the shrinking step

Each surviving motif wire in §7.2 is divided into contiguous strings. Its
subdivision labels are numbered at the base by lane-zero motif IDs and then
lifted at the absolute lane of the source role. A padding slot has a unique
empty string. Thus summing shared output-slot assignments is equivalent to
summing one shared word on each original surviving motif wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkPayload

open SurvivingSlots

/-- In subdivision order, the bit coordinates of the slices exhaust exactly
the input wire. This includes zero-length slices. -/
def sliceBits (b q : ℕ) (hq : 0 < q) :
    (Σ i : Fin q, Fin (splitWidth b q i)) ≃ Fin b :=
  finSigmaFinEquiv.trans (finCongr (sum_splitWidth b q hq))

/-- Extract all slices of the shared wire word. The inverse concatenates
them in subdivision order. -/
def sliceWords (b q : ℕ) (hq : 0 < q) :
    (Fin b → Bool) ≃ ((i : Fin q) → Fin (splitWidth b q i) → Bool) :=
  ((sliceBits b q hq).symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.piCurry
    (fun (i : Fin q) (_ : Fin (splitWidth b q i)) ↦ Bool))

variable {M T D : Type*} (subdiv : T → ℕ) (width : M → T → ℕ)

/-- Classify output widths before outgoing slot numbering. -/
def classWidth : Id M subdiv ⊕ D → ℕ :=
  Sum.elim (fun i ↦ splitWidth (width i.2.1 i.1) (subdiv i.1) i.2.2) (fun _ ↦ 0)

/-- Split all genuine wires and insert the empty word on each padding ID. -/
def classPayloads (hpos : ∀ t, 0 < subdiv t) :
    ((m : M) → (t : T) → Fin (width m t) → Bool) ≃
      ((i : Id M subdiv ⊕ D) → Fin (classWidth subdiv width i) → Bool) where
  toFun x
    | .inl ⟨t,m,k⟩ => sliceWords (width m t) (subdiv t) (hpos t) (x m t) k
    | .inr _ => Fin.elim0
  invFun z m t := (sliceWords (width m t) (subdiv t) (hpos t)).symm (fun k ↦ z (.inl ⟨t,m,k⟩))
  left_inv x := by funext m t; exact (sliceWords ..).symm_apply_apply (x m t)
  right_inv z := by
    funext i
    rcases i with ⟨t,m,k⟩ | dummy
    · exact congrFun ((sliceWords (width m t) (subdiv t) (hpos t)).apply_symm_apply
        (fun j ↦ z (.inl ⟨t,m,j⟩))) k
    · funext j
      exact Fin.elim0 j

end Compression.ShrinkPayload

namespace Compression.PackingData

open SurvivingSlots ShrinkPayload

variable {V H Tag L : Type*} {c d d' pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Fin 4 → ℕ)
variable (outgoing : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad ≃ (V × Tag) × Fin d')

/-- An actual outgoing arc label is its source site (base and lane) and
slot number. The genuine label retains its motif, type and subdivision,
and the lane of its source role fixes the copy of the numbered base arc. -/
def shrinkArcEquiv :
    (Id P.Motif subdiv ⊕ ((V × Tag) × Fin pad) × L) ≃ ((V × Tag) × L) × Fin d' :=
  let atSource : (((V × Tag) × Fin d') × L) ≃ ((V × Tag) × L) × Fin d' := {
    toFun a := ((a.1.1,a.2),a.1.2)
    invFun a := ((a.1.1,a.2),a.1.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  ((P.survivingLaneEquiv layout subdiv).sumCongr (Equiv.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans ((outgoing.prodCongr (Equiv.refl L)).trans atSource))

/-- Read a genuine numbered outgoing arc in source-lane coordinates. -/
theorem shrinkArcEquiv_genuine (i : Id P.Motif subdiv) :
    P.shrinkArcEquiv layout subdiv outgoing (.inl i) =
      let z := P.survivingLaneEquiv layout subdiv i
      let p := outgoing (.inl z.1)
      ((p.1,z.2),p.2) := rfl

/-- Both ends of the numbered genuine wire coincide with its placed motif
roles, including the destination's translated lane and the incoming slot. -/
theorem shrinkArc_endpoints {next : Equiv.Perm (V × Tag)}
    (I : SlotIndexing (V × Tag) (PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) L d'
      (paddedSource (endpoint (P.roleBase layout) (sourceRole layout)))
      (paddedTarget (endpoint (P.roleBase layout) (targetRole layout)) next)
      (paddedShift (P.roleDisplacement layout (sourceRole layout) (targetRole layout))))
    (i : Id P.Motif subdiv) :
    let a := P.shrinkArcEquiv layout subdiv I.outgoing (.inl i)
    let src := endpoint (P.survivingRole layout) (sourceRole layout) i
    let dst := endpoint (P.survivingRole layout) (targetRole layout) i
    a.1 = (packedBase src,src.2.2) ∧
      (I.graph.actualGraph.target a).1 = (packedBase dst,dst.2.2) := by
  obtain ⟨⟨z,g⟩, rfl⟩ := (P.survivingLaneEquiv layout subdiv).symm.surjective i
  obtain ⟨hs,ht⟩ := P.survivingLane_endpoints layout subdiv z g
  simp only [shrinkArcEquiv_genuine, Equiv.apply_symm_apply, hs, ht, LiftedSlots.actualGraph_target,
    Prod.mk.eta, I.match_eq, I.dst_eq, I.displacement_eq]
  rw [I.src_eq]
  exact ⟨rfl,rfl⟩

/-- The actual lifted widths, indexed by outgoing base port and source lane,
as in `LiftedSlots.actualTarget`. -/
def shrinkSlotWidth (p : ((V × Tag) × Fin d') × L) : ℕ :=
  classWidth subdiv width ((P.shrinkArcEquiv layout subdiv outgoing).symm ((p.1.1,p.2),p.1.2))

/-- At a genuine arc the width is the designated subdivision of the
actual motif wire, including its lane-dependent width. -/
theorem shrinkSlotWidth_genuine (i : Id P.Motif subdiv) :
    let a := P.shrinkArcEquiv layout subdiv outgoing (.inl i)
    P.shrinkSlotWidth layout subdiv width outgoing ((a.1.1,a.2),a.1.2) =
      splitWidth (width i.2.1 i.1) (subdiv i.1) i.2.2 := by
  simp [shrinkSlotWidth, classWidth]

/-- One shared word per original surviving motif wire is equivalent to one
shared word per numbered arc of the padded output graph. Specializing
`outgoing` to `dyadicSurvivingSlots.outgoing` gives the graph of Lemma C.1. -/
def shrinkPayloadsEquiv (hpos : ∀ t, 0 < subdiv t) :
    ((m : P.Motif) → (t : Fin 4) → Fin (width m t) → Bool) ≃
      ((a : ((V × Tag) × L) × Fin d') →
        Fin (P.shrinkSlotWidth layout subdiv width outgoing ((a.1.1,a.2),a.1.2)) → Bool) :=
  (classPayloads subdiv width hpos).trans (Equiv.piCongrLeft'
    (fun i ↦ Fin (classWidth subdiv width i) → Bool) (P.shrinkArcEquiv layout subdiv outgoing))

/-- Looking up a genuine arc in the encoded assignment returns precisely
its slice of the original motif word. -/
theorem shrinkPayloadsEquiv_genuine (hpos : ∀ t, 0 < subdiv t)
    (x : (m : P.Motif) → (t : Fin 4) → Fin (width m t) → Bool) (i : Id P.Motif subdiv) :
    let a := P.shrinkArcEquiv layout subdiv outgoing (.inl i)
    cast (congrArg (fun n ↦ Fin n → Bool)
        (P.shrinkSlotWidth_genuine layout subdiv width outgoing i))
      (P.shrinkPayloadsEquiv layout subdiv width outgoing hpos x a) =
      sliceWords (width i.2.1 i.1) (subdiv i.1) (hpos i.1) (x i.2.1 i.1) i.2.2 := by
  let e := P.shrinkArcEquiv layout subdiv outgoing
  let z := classPayloads (D := ((V × Tag) × Fin pad) × L) subdiv width hpos x
  change cast _ (z (e.symm (e (.inl i)))) = z (.inl i)
  exact cast_eq_iff_heq.mpr (by rw [e.symm_apply_apply])

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_FlatteningKronecker
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank of a product flattening

The Kronecker product acts as the tensor product of the associated linear maps.
Its range identifies with the tensor product of the two ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks multiply under Kronecker products of rectangular matrices over any field. -/
theorem rank_kronecker {k m n i j : Type*} [Field k]
    [Fintype m] [Fintype n] [Fintype i] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.kronecker A B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun k m
  let bn := Pi.basisFun k n
  let bi := Pi.basisFun k i
  let bj := Pi.basisFun k j
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bi) (bn.tensorProduct bj),
    Matrix.kronecker, Matrix.toLin_kronecker, Matrix.rank_eq_finrank_range_toLin A bm bn,
    Matrix.rank_eq_finrank_range_toLin B bi bj, TensorProduct.range_map,
    ← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj, Module.finrank_tensorProduct]
  exact Module.Flat.tensorProduct_mapIncl_injective_of_right _ _

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_FlatteningBlockRank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rank of a block diagonal flattening

The linear map of a block diagonal matrix acts independently on the two
coordinate blocks, so its range is isomorphic to the product of their ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- The product of two submodules is equivalent to the product of the submodules. -/
def prodEquivQ564 {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (p : Submodule R M) (q : Submodule R N) :
    p.prod q ≃ₗ[R] p × q where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ranks add under direct sums of rectangular matrices over any field. -/
theorem rank_fromBlocks_zero {k m n i j : Type*} [Field k]
    [Fintype n] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow m i k k
  let d := LinearEquiv.sumArrowLequivProdArrow n j k k
  have h : e.toLinearMap.comp f = g.comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inl y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inr y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
  have he : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h, d.range_comp]
  calc
    _ = Module.finrank k g.range := (e.ofSubmodules f.range g.range he).finrank_eq
    _ = Module.finrank k (A.mulVecLin.range × B.mulVecLin.range) := by
      rw [show g.range = A.mulVecLin.range.prod B.mulVecLin.range from LinearMap.range_prodMap _ _]
      exact (prodEquivQ564 _ _).finrank_eq
    _ = _ := Module.finrank_prod

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorDistributivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct sums and products up to local restriction

Relabeling local bases lets us permute and regroup direct summands, and distribute
a tensor product over a direct sum. Pure coordinate blocks carry the entries of
their summands and mixed blocks vanish.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v}

/-- An assignment to disjoint local bases lies in one block at every party, or uses both. -/
theorem sum_assignment_cases {A : J → Type*} {B : J → Type*} (x : ∀ j, A j ⊕ B j) :
    (∃ a : ∀ j, A j, x = fun j ↦ Sum.inl (a j)) ∨
      (∃ b : ∀ j, B j, x = fun j ↦ Sum.inr (b j)) ∨
      (∃ (i j : J) (a : A i) (b : B j), x i = Sum.inl a ∧ x j = Sum.inr b) := by
  classical
  by_cases hl : ∀ j, ∃ a, x j = Sum.inl a
  · choose a ha using hl
    exact Or.inl ⟨a, funext ha⟩
  by_cases hr : ∀ j, ∃ b, x j = Sum.inr b
  · choose b hb using hr
    exact Or.inr (Or.inl ⟨b, funext hb⟩)
  push Not at hl hr
  obtain ⟨i, hi⟩ := hr
  obtain ⟨j, hj⟩ := hl
  cases hai : x i with
  | inr b => exact (hi b hai).elim
  | inl a =>
    cases hbj : x j with
    | inl b => exact (hj b hbj).elim
    | inr b => exact Or.inr (Or.inr ⟨i, j, a, b, hai, hbj⟩)

/-- Regrouping the three coordinate blocks at every party preserves the tensor. -/
theorem directSum_assoc_mutual [Fintype J] [CommSemiring k] (T U V : Tensor k J) :
    Restricts (directSum (directSum T U) V) (directSum T (directSum U V)) ∧
      Restricts (directSum T (directSum U V)) (directSum (directSum T U) V) := by
  classical
  let e (j : J) := Equiv.sumAssoc (T.Basis j) (U.Basis j) (V.Basis j)
  let M (j : J) (c b : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j)) : k := if c = b then 1 else 0
  let L (j : J) (c : T.Basis j ⊕ (U.Basis j ⊕ V.Basis j))
      (b : (T.Basis j ⊕ U.Basis j) ⊕ V.Basis j) := M j c (e j b)
  have h :
      applyLocal L (directSum (directSum T U) V).coeff =
      applyLocal M (directSum T (directSum U V)).coeff := by
    erw [applyLocal_directSum (directSum T U) V L, applyLocal_directSum T (directSum U V) M,
      applyLocal_directSum T U, applyLocal_directSum U V, add_assoc]
    rfl
  have hL : L = fun j c b ↦ if (e j).symm c = b then 1 else 0 := by
    funext j c b
    simp [L, M, Equiv.symm_apply_eq]
  dsimp only [M] at h
  erw [hL, applyLocal_pullback (fun j c ↦ (e j).symm c), applyLocal_id] at h
  apply restricts_of_reindex (fun j ↦ (e j).symm)
  exact fun c ↦ (congrFun h c).symm

variable [CommSemiring k] [Fintype J] [Nonempty J]

/-- Swapping the left and right local blocks interchanges the summands. -/
theorem directSum_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (directSum T U) (directSum U T) ∧ Restricts (directSum U T) (directSum T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.sumComm (U.Basis j) (T.Basis j))
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · exact (directSum_coeff_inl U T a).trans (directSum_coeff_inr T U a).symm
  · exact (directSum_coeff_inr U T b).trans (directSum_coeff_inl T U b).symm
  · rw [directSum_coeff_mixed U T x hi hj]
    symm
    apply directSum_coeff_mixed T U _ (a := j) (b := i) (i := b) (l := a)
    · rw [hj]
      rfl
    · rw [hi]
      rfl

/-- Local distribution of product coordinates over a disjoint union gives
mutual restrictions for the distributive law. -/
theorem tensorProduct_directSum_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (directSum U V))
      (directSum (tensorProduct T U) (tensorProduct T V)) ∧
    Restricts (directSum (tensorProduct T U) (tensorProduct T V))
      (tensorProduct T (directSum U V)) := by
  let e (j : J) := (Equiv.prodSumDistrib (T.Basis j) (U.Basis j) (V.Basis j)).symm
  apply restricts_of_reindex e
  intro x
  rcases sum_assignment_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨i, j, a, b, hi, hj⟩
  · rw [directSum_coeff_inl]
    change _ = T.coeff (fun j ↦ (a j).1) * (directSum U V).coeff (fun j ↦ Sum.inl (a j).2)
    rw [directSum_coeff_inl]
    rfl
  · rw [directSum_coeff_inr]
    change _ = T.coeff (fun j ↦ (b j).1) * (directSum U V).coeff (fun j ↦ Sum.inr (b j).2)
    rw [directSum_coeff_inr]
    rfl
  · rw [directSum_coeff_mixed _ _ x hi hj]
    change 0 = T.coeff _ * (directSum U V).coeff (fun l ↦ (e l (x l)).2)
    have hl : (e i (x i)).2 = Sum.inl a.2 := by rw [hi]; rfl
    have hr : (e j (x j)).2 = Sum.inr b.2 := by rw [hj]; rfl
    rw [directSum_coeff_mixed U V _ hl hr, mul_zero]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorFlattening
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flattening across one tensor party

The row of the matrix is the basis index at the distinguished party and
the column consists of the basis indices at all other parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*}

/-- Column indices for the flattening at party `a`. -/
abbrev OtherBasis (a : J) (B : J → Type*) := (j : {j : J // j ≠ a}) → B j

/-- Combine one row index and one column index into a full tensor index. -/
def joinBasis [DecidableEq J] (a : J) {B : J → Type*} (x : B a) (y : OtherBasis a B) :
    (j : J) → B j := (Equiv.piSplitAt a B).symm (x, y)

@[simp] theorem joinBasis_self [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) : joinBasis a x y a = x := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply]

@[simp] theorem joinBasis_other [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) (j : {j : J // j ≠ a}) : joinBasis a x y j = y j := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply, j.property]

/-- The matrix of a tensor across one party and its complement. -/
def flattening [DecidableEq J] (a : J) (T : Tensor k J) :
    Matrix (T.Basis a) (OtherBasis a T.Basis) k :=
  .of fun x y => T.coeff (joinBasis a x y)

section Rank

variable [DecidableEq J] [Fintype J] [Field k]

theorem prod_separate (a : J) (f : J → k) :
    ∏ j, f j = f a * ∏ j : {j : J // j ≠ a}, f j := by
  rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_subtype _ (by simp : ∀ j, j ∈ ({a}ᶜ : Finset J) ↔ j ≠ a)]

/-- Applying local maps multiplies the flattening on the left and the right.
The right-hand matrix combines the local maps on the complementary parties. -/
theorem flattening_rank_mono (a : J) {T U : Tensor k J} (h : Restricts T U) :
    (flattening a U).rank ≤ (flattening a T).rank := by
  obtain ⟨L, hL⟩ := h
  let A : Matrix (U.Basis a) (T.Basis a) k := .of (L a)
  let B : Matrix (OtherBasis a T.Basis) (OtherBasis a U.Basis) k :=
    .of fun y z => ∏ j : {j : J // j ≠ a}, L j (z j) (y j)
  have heq : flattening a U = A * (flattening a T * B) := by
    ext x z
    change U.coeff (joinBasis a x z) = _
    rw [← hL]
    let f (b : (j : J) → T.Basis j) :=
      (∏ j, L j (joinBasis a x z j) (b j)) * T.coeff b
    unfold applyLocal
    convert_to! ∑ b, f b = _ using 2
    · ext
      simp
    rw [← (Equiv.piSplitAt a T.Basis).symm.sum_comp f, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    change (∏ j, L j (joinBasis a x z j) (joinBasis a i y j)) *
      T.coeff (joinBasis a i y) =
      L a x i * (T.coeff (joinBasis a i y) * ∏ j : {j : J // j ≠ a}, L j (z j) (y j))
    rw [prod_separate a]
    simp [mul_left_comm, mul_comm]
  rw [heq]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Parallel tensor factors flatten to the Kronecker product after regrouping
the two column index tuples. -/
theorem flattening_product_rank (a : J) (T U : Tensor k J) :
    (flattening a (tensorProduct T U)).rank =
      (Matrix.kronecker (flattening a T) (flattening a U)).rank := by
  let e := Equiv.arrowProdEquivProdArrow {j : J // j ≠ a}
    (fun j => T.Basis j) (fun j => U.Basis j)
  have heq : flattening a (tensorProduct T U) =
      (Matrix.kronecker (flattening a T) (flattening a U)).submatrix (Equiv.refl _) e := by
    ext x y
    change T.coeff (fun j => (joinBasis a x y j).1) * U.coeff (fun j => (joinBasis a x y j).2) =
      T.coeff (joinBasis a x.1 (fun j => (y j).1)) * U.coeff (joinBasis a x.2 (fun j => (y j).2))
    congr 2 <;> funext j <;> by_cases hj : j = a
    all_goals first | subst j; simp | simp [joinBasis, Equiv.piSplitAt_symm_apply, hj]
  rw [heq]
  exact Matrix.rank_submatrix _ _ _

/-- A zero coefficient array has zero flattening rank. -/
theorem flattening_zero_rank (a : J) (T : Tensor k J) (h : T.coeff = 0) :
    (flattening a T).rank = 0 := by
  have hz : flattening a T = 0 := by
    ext
    simp [flattening, h]
  rw [hz, Matrix.rank_zero]

/-- Flattening the simple unit gives a one-by-one matrix of rank one. -/
theorem flattening_unit_rank (a : J) : (flattening a (unit (k := k) (J := J))).rank = 1 := by
  let e := Equiv.equivPUnit (OtherBasis a (fun _ => PUnit))
  let M := (1 : Matrix PUnit PUnit k)
  have heq : flattening a (unit (k := k) (J := J)) = M.submatrix (Equiv.refl _) e := by
    ext x y
    change PUnit at x
    change 1 = M x (e y)
    simp [M]
  rw [heq]
  exact (Matrix.rank_submatrix M (Equiv.refl _) e).trans (by simp [M])

end Rank

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorFlatteningSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct sums in one-party flattenings

Across a nontrivial cut, the pure columns form the block diagonal matrix of
the two summands. A column using both summands on the complementary parties
vanishes, so the full flattening and the block matrix have the same column span.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Fintype J] [Nontrivial J] in
theorem joinBasis_map {B C : J → Type*} (f : ∀ j, B j → C j)
    (a : J) (x : B a) (y : OtherBasis a B) :
    joinBasis a (f a x) (fun j ↦ f j (y j)) = fun j ↦ f j (joinBasis a x y j) := by
  funext j
  by_cases hj : j = a
  · subst j
    simp
  · exact (joinBasis_other a _ _ ⟨j, hj⟩).trans
      (congrArg (f j) (joinBasis_other a x y ⟨j, hj⟩)).symm

theorem flattening_directSum_pureColumn (a : J) (T U : Tensor k J)
    (y : OtherBasis a T.Basis ⊕ OtherBasis a U.Basis) :
    (flattening a (directSum T U)).col
        (y.elim (fun l j ↦ Sum.inl (l j)) (fun r j ↦ Sum.inr (r j))) =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).col y := by
  obtain ⟨b, hb⟩ := exists_ne a
  funext x
  rcases x with l | r <;> rcases y with l' | r'
  · change (directSum T U).coeff (joinBasis a (.inl l) (fun j ↦ .inl (l' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inl) a l l')).trans (directSum_coeff_inl T U _)
  · apply directSum_coeff_mixed T U _ (a := a) (b := b) (i := l) (l := r' ⟨b, hb⟩)
    · exact joinBasis_self a _ _
    · exact joinBasis_other a _ _ ⟨b, hb⟩
  · apply directSum_coeff_mixed T U _ (a := b) (b := a) (i := l' ⟨b, hb⟩) (l := r)
    · exact joinBasis_other a _ _ ⟨b, hb⟩
    · exact joinBasis_self a _ _
  · change (directSum T U).coeff (joinBasis a (.inr r) (fun j ↦ .inr (r' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inr) a r r')).trans (directSum_coeff_inr T U _)

/-- Mixed columns are zero, so deleting them from the direct-sum flattening
preserves its rank. -/
theorem flattening_directSum_rank_block (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun p : Submodule k ((T.Basis a ⊕ U.Basis a) → k) ↦ Module.finrank k p)
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨y, rfl⟩
  · rcases sum_assignment_cases (A := fun j : {j : J // j ≠ a} ↦ T.Basis j)
        (B := fun j ↦ U.Basis j) y with ⟨l, rfl⟩ | ⟨r, rfl⟩ | ⟨i, j, l, r, hi, hj⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inl l, (flattening_directSum_pureColumn a T U (.inl l)).symm⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inr r, (flattening_directSum_pureColumn a T U (.inr r)).symm⟩
    · have hz : (flattening a (directSum T U)).col y = 0 := by
        funext x
        apply directSum_coeff_mixed T U _ (a := i.1) (b := j.1) (i := l) (l := r)
        · exact (joinBasis_other a x y i).trans hi
        · exact (joinBasis_other a x y j).trans hj
      rw [hz]
      exact Submodule.zero_mem _
  · exact Submodule.subset_span (R := k) (M := (directSum T U).Basis a → k)
      ⟨_, flattening_directSum_pureColumn a T U y⟩

/-- Flattening rank is additive under direct sum when there are at least two parties. -/
theorem flattening_directSum_rank (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank = (flattening a T).rank + (flattening a U).rank :=
  (flattening_directSum_rank_block a T U).trans (rank_fromBlocks_zero _ _)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalizationRational
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational scalars in the localization of a spectral semiring

In characteristic zero the images of the positive natural numbers become
units when we invert the nonzero elements of the semiring. This supplies the
rational scalar action used in the algebraic separation argument. Clearing
denominators then writes each nonnegative rational as a ratio of naturals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Clearing the positive denominator of a nonnegative rational in any
rational algebra gives its natural numerator. -/
theorem den_mul_algebraMap_eq_num_toNat (A : Type*) [CommRing A] [Algebra ℚ A]
    (q : ℚ) (hq : 0 ≤ q) :
    (q.den : A) * algebraMap ℚ A q = (q.num.toNat : A) := by
  have h := congrArg (algebraMap ℚ A) (Rat.den_mul_eq_num q)
  simp only [map_mul, map_natCast, map_intCast] at h
  rw [← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  exact h

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SpectralLocalizationCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rational cone used for strict spectral comparison

Appendix A.1 writes a positive element as a sum of differences over nonzero
tensor denominators. Addition can be done over a common tensor denominator,
so a single ordered difference suffices. The witnesses are kept in the
original semiring so they can later be used to recover a restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- The order properties of restriction that enter the localization argument. -/
structure OrderBounds (S : Type*) [CommSemiring S] [Preorder S] : Prop where
  zero_le (a : S) : 0 ≤ a
  one_le {s : S} (hs : s ≠ 0) : 1 ≤ s
  bounded (a : S) : ∃ n : ℕ, a ≤ (n : S)
  add_mono {a b c d : S} : a ≤ b → c ≤ d → a + c ≤ b + d
  mul_mono (t : S) {a b : S} : a ≤ b → t * a ≤ t * b

variable {S A : Type*} [CommSemiring S] [Preorder S] [CommRing A]

/-- An ordered difference with a common nonzero denominator. -/
def FractionPositive (f : S →+* A) (x : A) : Prop :=
  ∃ a b s : S, b ≤ a ∧ s ≠ 0 ∧ x * f s = f a - f b

/-- Addition collects the two denominators and retains the numerator comparison. -/
theorem fractionPositive_add [NoZeroDivisors S] {f : S →+* A} (H : OrderBounds S) {x y : A}
    (hx : FractionPositive f x) (hy : FractionPositive f y) :
    FractionPositive f (x + y) := by
  obtain ⟨a,b,s,hab,hs,hx⟩ := hx
  obtain ⟨c,d,t,hcd,ht,hy⟩ := hy
  refine ⟨t*a+s*c, t*b+s*d, s*t, H.add_mono (H.mul_mono t hab) (H.mul_mono s hcd),
    mul_ne_zero hs ht, ?_⟩
  simp only [map_mul, map_add]
  linear_combination f t * hx + f s * hy

theorem fractionPositive_difference [Nontrivial S] {f : S →+* A} {a b : S} (hab : b ≤ a) :
    FractionPositive f (f a - f b) :=
  ⟨a, b, 1, hab, one_ne_zero, by simp⟩

variable [Nontrivial S] [NoZeroDivisors S] [CharZero S] [Algebra ℚ A]

/-- The order cone in the rational algebra. Positive rational multiples use
the positive denominator of the scalar and its nonnegative integer numerator. -/
def orderCone (f : S →+* A) (H : OrderBounds S) : PointedCone ℚ A where
  carrier := FractionPositive f
  zero_mem' := by
    change FractionPositive f 0
    simpa using fractionPositive_difference (f := f) (le_refl (0 : S))
  add_mem' := fractionPositive_add H
  smul_mem' q x hx := by
    obtain ⟨a,b,s,hab,hs,hx⟩ := hx
    let k := q.val.num.toNat
    have hden : (q.val.den : S) ≠ 0 := Nat.cast_ne_zero.mpr q.val.den_nz
    have hrat := den_mul_algebraMap_eq_num_toNat A q.val q.property
    refine ⟨(k:S)*a, (k:S)*b, (q.val.den:S)*s, H.mul_mono _ hab, mul_ne_zero hden hs, ?_⟩
    change (q.val • x) * _ = _
    simp only [Algebra.smul_def, map_mul, map_natCast]
    calc
      _ = ((q.val.den : A) * algebraMap ℚ A q.val) * (x * f s) := by ring
      _ = _ := by rw [hrat, hx, mul_sub]

@[simp] theorem mem_orderCone (f : S →+* A) (H : OrderBounds S) (x : A) :
    x ∈ orderCone f H ↔ FractionPositive f x := Iff.rfl

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorRestriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor classes modulo mutual restriction

Each class retains its concrete restriction comparisons. The smaller class
is the demand and the larger class is the supply. Direct sums and products
descend to the quotient because independent local maps act on both factors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

universe u v

variable (k : Type u) (J : Type v) [Field k] [Fintype J]

/-- Identifying exactly those tensors that restrict to each other. -/
def restrictionSetoid : Setoid (Tensor.{u,v,0} k J) where
  r T U := Restricts T U ∧ Restricts U T
  iseqv := ⟨fun T => ⟨.refl T, .refl T⟩, fun h => h.symm,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

/-- The restriction classes used to form the semiring of Section 2. -/
def RestrictionClass := Quotient (restrictionSetoid k J)

namespace RestrictionClass

variable {k J}

/-- Map a concrete tensor to its equivalence class under mutual restriction by local linear
maps. -/
def ofTensor (T : Tensor.{u,v,0} k J) : RestrictionClass k J :=
  Quotient.mk (restrictionSetoid k J) T

theorem ofTensor_eq_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T = ofTensor U ↔ Restricts T U ∧ Restricts U T :=
  Quotient.eq

theorem ofTensor_surjective : Function.Surjective (ofTensor (k := k) (J := J)) :=
  Quotient.exists_rep

instance instLE : LE (RestrictionClass k J) where
  le x y := Quotient.liftOn₂ x y (fun T U => Restricts U T) <| by
    intro a b c d hab hcd
    exact propext ⟨fun h => hcd.2.trans (h.trans hab.1), fun h => hcd.1.trans (h.trans hab.2)⟩

theorem ofTensor_le_iff (T U : Tensor.{u,v,0} k J) :
    ofTensor T ≤ ofTensor U ↔ Restricts U T := Iff.rfl

instance instPartialOrder : PartialOrder (RestrictionClass k J) where
  le_refl x := Quotient.inductionOn x Restricts.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h g => Restricts.trans g h
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h g => Quotient.sound ⟨g, h⟩

noncomputable instance instAdd : Add (RestrictionClass k J) where
  add := Quotient.map₂ directSum fun _ _ h _ _ g =>
    ⟨directSum_restricts h.1 g.1, directSum_restricts h.2 g.2⟩

instance instMul : Mul (RestrictionClass k J) where
  mul := Quotient.map₂ tensorProduct fun _ _ h _ _ g =>
    ⟨h.1.tensorProduct g.1, h.2.tensorProduct g.2⟩

noncomputable instance instZero : Zero (RestrictionClass k J) := ⟨ofTensor (diagonal (Fin 0))⟩

instance instOne : One (RestrictionClass k J) := ⟨ofTensor unit⟩

@[simp] theorem ofTensor_directSum (T U : Tensor.{u,v,0} k J) :
    ofTensor (directSum T U) = ofTensor T + ofTensor U := rfl

@[simp] theorem ofTensor_tensorProduct (T U : Tensor.{u,v,0} k J) :
    ofTensor (tensorProduct T U) = ofTensor T * ofTensor U := rfl

@[simp] theorem ofTensor_diagonal_zero : ofTensor (diagonal (Fin 0)) = (0 : RestrictionClass k J) :=
  rfl

@[simp] theorem ofTensor_unit : ofTensor unit = (1 : RestrictionClass k J) := rfl

end RestrictionClass
end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorUnitLaws
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_diagonal_zero _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor identities under mutual local restriction

Regrouping or permuting tensor factors only relabels their local bases.
The diagonal with empty bases represents zero under local restriction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k] [Fintype J]

/-- The simple tensor is the multiplicative unit up to local restriction. -/
theorem tensorProduct_unit_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (unit.{u,v,0})) T ∧
      Restricts T (tensorProduct T (unit.{u,v,0})) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodPUnit (T.Basis j)).symm)
  intro x
  exact (mul_one (T.coeff x)).symm

/-- Reassociating three tensor factors preserves the local restriction class. -/
theorem tensorProduct_assoc_mutual (T U V : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct (tensorProduct T U) V) (tensorProduct T (tensorProduct U V)) ∧
      Restricts (tensorProduct T (tensorProduct U V)) (tensorProduct (tensorProduct T U) V) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.prodAssoc (T.Basis j) (U.Basis j) (V.Basis j)).symm)
  intro x
  exact (mul_assoc _ _ _).symm

/-- Swapping the two factors preserves the local restriction class. -/
theorem tensorProduct_comm_mutual (T U : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T U) (tensorProduct U T) ∧
      Restricts (tensorProduct U T) (tensorProduct T U) := by
  apply restricts_of_reindex (fun j ↦ Equiv.prodComm (U.Basis j) (T.Basis j))
  intro x
  exact mul_comm _ _

variable [Nonempty J]

/-- The empty diagonal is the additive unit up to local restriction. -/
theorem directSum_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (directSum T (diagonal (Fin 0))) T ∧
      Restricts T (directSum T (diagonal (Fin 0))) := by
  apply restricts_of_reindex (fun j ↦ (Equiv.sumEmpty (T.Basis j) (Fin 0)).symm)
  intro x
  exact (directSum_coeff_inl T (diagonal (Fin 0)) x).symm

/-- Every tensor restricts to the empty diagonal. -/
theorem restricts_zero (T : Tensor.{u,v,0} k J) : Restricts T (diagonal (Fin 0)) := by
  refine ⟨fun _ _ _ ↦ 0, ?_⟩
  funext c
  exact Fin.elim0 (c (Classical.choice ‹Nonempty J›))

/-- The empty diagonal restricts exactly to tensors with zero coefficient array. -/
theorem zero_restricts_iff (T : Tensor.{u,v,0} k J) :
    Restricts (diagonal (Fin 0)) T ↔ T.coeff = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    rw [← hL]
    funext x
    simp [applyLocal, diagonal]
  · intro hT
    refine ⟨fun _ _ _ ↦ 0, ?_⟩
    rw [hT]
    funext x
    simp [applyLocal, diagonal]

/-- The tensor product with the empty diagonal has zero coefficient array. -/
theorem tensorProduct_zero_mutual (T : Tensor.{u,v,0} k J) :
    Restricts (tensorProduct T (diagonal (Fin 0))) (diagonal (Fin 0)) ∧
      Restricts (diagonal (Fin 0)) (tensorProduct T (diagonal (Fin 0))) := by
  refine ⟨restricts_zero _, (zero_restricts_iff _).2 ?_⟩
  funext x
  exact Fin.elim0 (x (Classical.choice ‹Nonempty J›)).2

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorRestrictionSemiring
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The restriction semiring on a finite party set

The direct sum and parallel tensor product of arrays make their mutual
restriction classes into a commutative semiring. The natural number `n`
is represented by the all-party diagonal with `n` entries. A nonzero array
restricts to the unit, and the product of its local dimensions gives a
natural number that restricts to the array. These are the order bounds
used in Appendix A.1 of *VP and VNP differ over every field*.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor.RestrictionClass

universe u v

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

theorem add_swap (a b : RestrictionClass k J) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (directSum_comm_mutual T U)

omit [Nonempty J] in
theorem mul_swap (a b : RestrictionClass k J) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun T U => Quotient.sound (tensorProduct_comm_mutual T U)

theorem mul_distrib (a b c : RestrictionClass k J) :
    a * (b + c) = a*b + a*c :=
  Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_directSum_mutual T U V)

theorem diagonal_succ (n : ℕ) :
    (ofTensor (diagonal (Fin (n+1))) : RestrictionClass k J) = ofTensor (diagonal (Fin n)) + 1 := by
  calc
    _ = ofTensor (diagonal (Fin n ⊕ Fin 1)) :=
      (ofTensor_eq_iff _ _).2 (diagonal_reindex_mutual finSumFinEquiv.symm)
    _ = ofTensor (directSum (diagonal (Fin n)) (diagonal (Fin 1))) :=
      (ofTensor_eq_iff _ _).2 (diagonal_sum_mutual _ _)
    _ = _ := congrArg (ofTensor (diagonal (Fin n)) + ·) ((ofTensor_eq_iff _ _).2 diagonal_unit_mutual)

noncomputable instance instCommSemiring : CommSemiring (RestrictionClass k J) where
  nsmul := nsmulRec
  natCast n := ofTensor (diagonal (Fin n))
  natCast_zero := rfl
  natCast_succ := diagonal_succ
  add_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (directSum_assoc_mutual T U V)
  add_comm := add_swap
  add_zero a := Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T)
  zero_add a := (add_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (directSum_zero_mutual T))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun T U V => Quotient.sound (tensorProduct_assoc_mutual T U V)
  mul_comm := mul_swap
  mul_one a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T)
  one_mul a := (mul_swap 1 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_unit_mutual T))
  mul_zero a := Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T)
  zero_mul a := (mul_swap 0 a).trans (Quotient.inductionOn a fun T => Quotient.sound (tensorProduct_zero_mutual T))
  left_distrib := mul_distrib
  right_distrib a b c := by rw [mul_swap (a+b), mul_distrib, mul_swap c a, mul_swap c b]

@[simp] theorem ofTensor_diagonal_fin (n : ℕ) :
    ofTensor (diagonal (Fin n)) = (n : RestrictionClass k J) := rfl

@[simp] theorem ofTensor_eq_zero_iff (T : Tensor.{u,v,0} k J) :
    ofTensor T = 0 ↔ T.coeff = 0 := by
  change ofTensor T = ofTensor (diagonal (Fin 0)) ↔ _
  rw [ofTensor_eq_iff, zero_restricts_iff, and_iff_right (restricts_zero T)]

/-- Rank bounds and monotonicity under independent restrictions supply all
the order hypotheses of strict spectral comparison. -/
theorem orderBounds : Spectral.OrderBounds (RestrictionClass k J) where
  zero_le a := Quotient.inductionOn a restricts_zero
  one_le {a} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact fun h => restricts_unit_of_ne_zero T (fun hT => h ((ofTensor_eq_zero_iff T).2 hT))
  bounded a := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    exact ⟨_, diagonal_restricts_of_card T⟩
  add_mono {a b c d} := by
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    obtain ⟨C, rfl⟩ := ofTensor_surjective c
    obtain ⟨D, rfl⟩ := ofTensor_surjective d
    exact fun h g => directSum_restricts h g
  mul_mono t {a b} := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective t
    obtain ⟨A, rfl⟩ := ofTensor_surjective a
    obtain ⟨B, rfl⟩ := ofTensor_surjective b
    exact fun h => (Restricts.refl T).tensorProduct h

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorRestrictionSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral points on the semiring of tensor restriction classes

A spectral point is constant on each class of mutually restricting tensors.
Its real values define a monotone semiring homomorphism on the quotient.
Conversely, monotonicity bounds the values of such a homomorphism below by
zero, so its evaluations on tensor representatives form a spectral point.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Real-valued evaluation of a spectral point on restriction classes. -/
noncomputable def ofSpectralPoint (F : SpectralPoint k J) : RestrictionClass k J →+* ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value T : ℝ))
    (fun _ _ h ↦ congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (F.value_eq_of_mutual h))
  map_zero' := by
    change (F.value (diagonal (Fin 0)) : ℝ) = 0
    simp [F.value_diagonal_fin]
  map_one' := by
    change (F.value unit : ℝ) = 1
    simp [F.value_unit]
  map_add' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (directSum T U) : ℝ) = (F.value T : ℝ) + F.value U
    rw [F.value_directSum, NNReal.coe_add]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (tensorProduct T U) : ℝ) = (F.value T : ℝ) * F.value U
    rw [F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem ofSpectralPoint_ofTensor (F : SpectralPoint k J) (T : Tensor.{u,v,0} k J) :
    ofSpectralPoint F (ofTensor T) = (F.value T : ℝ) := rfl

/-- Evaluate a monotone real-valued semiring homomorphism on tensor representatives. -/
noncomputable def toSpectralPoint (f : RestrictionClass k J →+* ℝ) (hf : Monotone f) :
    SpectralPoint k J where
  value T := ⟨f (ofTensor T), by simpa using hf (orderBounds.zero_le (ofTensor T))⟩
  monotone h := hf ((ofTensor_le_iff _ _).2 h)
  value_unit := NNReal.eq f.map_one
  value_zero T hT := NNReal.eq (show f (ofTensor T) = 0 by rw [(ofTensor_eq_zero_iff T).2 hT, map_zero])
  value_directSum T U := NNReal.eq (f.map_add (ofTensor T) (ofTensor U))
  value_tensorProduct T U := NNReal.eq (f.map_mul (ofTensor T) (ofTensor U))

@[simp] theorem coe_toSpectralPoint_value (f : RestrictionClass k J →+* ℝ) (hf : Monotone f)
    (T : Tensor.{u,v,0} k J) : ((toSpectralPoint f hf).value T : ℝ) = f (ofTensor T) := rfl

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_TensorFlatteningPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Flattening rank as a tensor spectral point

For a party set with at least two elements, separating any one party
from the rest gives an additive, multiplicative, restriction-monotone rank.
Appendix A.1 uses this natural-valued homomorphism on restriction classes
to exclude the negative order unit from the comparison cone.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace WireTensor

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]

/-- The matrix rank across a single-party cut, on mutual restriction classes. -/
noncomputable def flatteningRankHom (a : J) : RestrictionClass k J →+* ℕ where
  toFun := Quotient.lift (fun T => (flattening a T).rank)
    (fun _ _ h => le_antisymm (flattening_rank_mono a h.2) (flattening_rank_mono a h.1))
  map_zero' := by
    change (flattening a (diagonal (k := k) (Fin 0))).rank = 0
    apply flattening_zero_rank
    funext x
    exact (x a).elim0
  map_one' := flattening_unit_rank a
  map_add' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact flattening_directSum_rank a T U
  map_mul' x y := by
    obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
    obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
    exact (flattening_product_rank a T U).trans (rank_kronecker _ _)

@[simp] theorem flatteningRankHom_ofTensor (a : J) (T : Tensor.{u,v,0} k J) :
    flatteningRankHom a (RestrictionClass.ofTensor T) = (flattening a T).rank := rfl

theorem flatteningRankHom_monotone (a : J) : Monotone (flatteningRankHom (k := k) a) := by
  intro x y h
  obtain ⟨T, rfl⟩ := RestrictionClass.ofTensor_surjective x
  obtain ⟨U, rfl⟩ := RestrictionClass.ofTensor_surjective y
  exact flattening_rank_mono a ((RestrictionClass.ofTensor_le_iff T U).1 h)

/-- The spectral point measuring the rank across the chosen cut. -/
noncomputable def flatteningPoint (a : J) : SpectralPoint k J :=
  RestrictionClass.toSpectralPoint ((Nat.castRingHom ℝ).comp (flatteningRankHom a))
    (fun _ _ h => Nat.cast_le.mpr (flatteningRankHom_monotone a h))

@[simp] theorem coe_flatteningPoint_value (a : J) (T : Tensor.{u,v,0} k J) :
    ((flatteningPoint a).value T : ℝ) = (flattening a T).rank := rfl

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_FlatteningWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identity wires across a flattening cut

Flattening at one party gives the cut-rank examples of Section 2. A crossing wire
contains a full identity minor. A wire among the other parties contributes one row.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {J : Type v} [Field k] [Fintype J]

section CutRanks

variable [DecidableEq J]

/-- The cut through one endpoint of a wire has an identity minor of its full dimension. -/
theorem flattening_rank_wire_endpoint {a b : J} (hab : a ≠ b) (I : Type w) [Fintype I] :
    (flattening a (wire (k := k) a b I)).rank = Fintype.card I := by
  classical
  let T := wire (k := k) a b I
  let row (i : I) : T.Basis a := (fun _ ↦ i, fun _ ↦ i)
  let col (i : I) : OtherBasis a T.Basis := fun _ ↦ (fun _ ↦ i, fun _ ↦ i)
  let e : T.Basis a ≃ I :=
    { toFun := fun x ↦ x.1 rfl
      invFun := row
      left_inv := fun x ↦ by
        apply Prod.ext
        · funext h
          rfl
        · funext h
          exact (hab h).elim
      right_inv := fun _ ↦ rfl }
  have hm : (flattening a T).submatrix row col = 1 := by
    ext i j
    have hb := joinBasis_other a (row i) (col j) ⟨b, Ne.symm hab⟩
    change (if (joinBasis a (row i) (col j) a).1 rfl = (joinBasis a (row i) (col j) b).2 rfl
      then (1 : k) else 0) = _
    rw [joinBasis_self, hb]
    simp [row, col, Matrix.one_apply]
  apply le_antisymm
  · exact (Matrix.rank_le_card_height (flattening a T)).trans_eq (Fintype.card_congr e)
  · simpa [hm] using Matrix.rank_submatrix_le (flattening a T) row col

/-- If the cut party meets neither endpoint, a wire of positive dimension has
one row and contains a nonzero entry. -/
theorem flattening_rank_wire_away {a b c : J} (hca : c ≠ a) (hcb : c ≠ b)
    (I : Type w) [Fintype I] [Nonempty I] :
    (flattening c (wire (k := k) a b I)).rank = 1 := by
  classical
  let T := wire (k := k) a b I
  let i : I := Classical.choice ‹Nonempty I›
  let row (_ : Fin 1) : T.Basis c := (fun _ ↦ i, fun _ ↦ i)
  let col (_ : Fin 1) : OtherBasis c T.Basis := fun _ ↦ (fun _ ↦ i, fun _ ↦ i)
  let hu : Unique (T.Basis c) :=
    { default := row 0
      uniq := fun x ↦ by
        apply Prod.ext
        · funext h
          exact (hca h).elim
        · funext h
          exact (hcb h).elim }
  have hm : (flattening c T).submatrix row col = 1 := by
    ext x y
    have ha := joinBasis_other c (row x) (col y) ⟨a, Ne.symm hca⟩
    have hb := joinBasis_other c (row x) (col y) ⟨b, Ne.symm hcb⟩
    change (if (joinBasis c (row x) (col y) a).1 rfl = (joinBasis c (row x) (col y) b).2 rfl
      then (1 : k) else 0) = _
    rw [ha, hb]
    simp [col, Matrix.one_apply, Subsingleton.elim x y]
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (flattening c T)
  · simpa [hm] using Matrix.rank_submatrix_le (flattening c T) row col

/-- A positive-dimensional identity wire has its full rank across the cut
and rank one when both endpoints lie on the same side. -/
theorem flattening_rank_wire (a b c : J) (I : Type w) [Fintype I] [Nonempty I] :
    (flattening c (wire (k := k) a b I)).rank =
      if (c = a ∧ c ≠ b) ∨ (c ≠ a ∧ c = b) then Fintype.card I else 1 := by
  classical
  by_cases hca : c = a
  · subst c
    by_cases hab : a = b
    · subst b
      simp only [ne_self_iff_false, and_false, false_and, or_self, ite_false, if_false]
      let e : Fin 1 ↪ I := ⟨fun _ ↦ Classical.choice ‹Nonempty I›, fun _ _ _ ↦ Subsingleton.elim _ _⟩
      have hl := flattening_rank_mono a ((wire_restricts_of_embedding (k := k) a a e).trans
        (wire_one a a).2)
      have hu := flattening_rank_mono a (unit_restricts_loop (k := k) a I)
      rw [flattening_unit_rank] at hl hu
      exact le_antisymm hu hl
    · simpa [hab] using flattening_rank_wire_endpoint (k := k) hab I
  · by_cases hcb : c = b
    · subst c
      have hs := wire_swap (k := k) a b I
      have he := le_antisymm (flattening_rank_mono b hs.2) (flattening_rank_mono b hs.1)
      simpa [hca] using he.trans (flattening_rank_wire_endpoint hca I)
    · simpa [hca, hcb] using flattening_rank_wire_away (k := k) hca hcb I

end CutRanks

open scoped Classical

/-- Binary wires give exactly the cut distance at the flattening spectral point. -/
theorem flatteningPoint_wireDistance [Nontrivial J] (c a b : J) :
    (flatteningPoint (k := k) c).wireDistance a b =
      if (c = a ∧ c ≠ b) ∨ (c ≠ a ∧ c = b) then 1 else 0 := by
  classical
  change Real.log ((flatteningPoint (k := k) c).value (wire a b (Fin 2)) : ℝ) / Real.log 2 = _
  rw [coe_flatteningPoint_value, flattening_rank_wire]
  split_ifs
  · simp [Real.log_pos (show (1 : ℝ) < 2 by norm_num) |>.ne']
  · simp

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_LayerWalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop removal at bounded Poincaré cost

Section 5.3 of *VP and VNP differ over every field* removes loops from a
regular graph by doubling its vertex set. Each step moves to the opposite
layer, choosing equally between an old edge and a vertical edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]

omit [DecidableEq V] in
/-- A Poincaré inequality for a target with two separated points forces the
support of a symmetric walk to be connected. Test with a two-valued map
constant on every component. -/
theorem reachable_of_poincare (z₀ z₁ : X) (hsep : 0 < dist z₀ z₁) (P : Matrix V V ℝ) (hn : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i j, P i j = P j i) {γ : ℝ} (hP : HasPoincareBound X P γ) (u v : V) :
    Relation.ReflTransGen (fun i j ↦ 0 < P i j) u v := by
  classical
  let reachable := Relation.ReflTransGen (fun i j ↦ 0 < P i j) u
  by_contra hv
  let f (i : V) : X := if reachable i then z₀ else z₁
  have hsame (i j : V) (hij : 0 < P i j) : reachable i ↔ reachable j :=
    ⟨fun h ↦ h.tail hij, fun h ↦ h.tail ((hs i j) ▸ hij)⟩
  have zero (i j : V) : P i j * dist (f j) (f i) ^ 2 = 0 := by
    rcases (hn i j).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · simp [f, hsame i j h]
  have energy : walkEnergy P f = 0 := by simp [walkEnergy, zero]
  have hu : reachable u := .refl
  have hpair : 0 < dist (f u) (f v) ^ 2 := by
    change ¬ reachable v at hv
    simpa [f, hu, hv] using sq_pos_of_pos hsep
  have hp : 0 < ∑ i, ∑ j, dist (f i) (f j) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨u, Finset.mem_univ u, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v, Finset.mem_univ v, hpair⟩⟩
  have : Nonempty V := ⟨u⟩
  have hnCard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h := hP f
  rw [energy, mul_zero] at h
  exact (div_pos hp hnCard).not_ge h

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_GraphConnectivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connected support of the regular arc multigraph

In the last paragraph of Section 5.3 of *VP and VNP differ over every field*,
the Poincaré inequality for the real line forces connectivity. The multigraph
is specified by its arc multiplicities. Removing loops and identifying
parallel edges leaves the following simple graph, with the same reachability.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace SpectralGeometry

variable {V : Type*}

/-- The underlying simple graph of an arc multiplicity matrix. -/
def arcSupportGraph (M : Matrix V V ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v ↦ 0 < M u v)

/-- For symmetric multiplicities an edge is present precisely when its
distinct endpoints are joined by an arc. -/
theorem arcSupportGraph_adj (M : Matrix V V ℕ) (hs : ∀ u v, M u v = M v u) (u v : V) :
    (arcSupportGraph M).Adj u v ↔ u ≠ v ∧ 0 < M u v := by
  simp only [arcSupportGraph, SimpleGraph.fromRel_adj, ← hs u v, or_self]

/-- Reachability is unchanged when loops are removed and parallel arcs are
identified. -/
theorem arcSupportGraph_reachable_iff (M : Matrix V V ℕ) (hs : ∀ u v, M u v = M v u)
    (u v : V) : (arcSupportGraph M).Reachable u v ↔
      Relation.ReflTransGen (fun i j ↦ 0 < M i j) u v := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro path
    exact Relation.ReflTransGen.mono (fun i j h ↦ ((arcSupportGraph_adj M hs i j).mp h).2) u v path
  · intro path
    induction path with
    | refl => exact .refl
    | @tail i j _ hstep ih =>
      by_cases hij : i = j
      · exact hij ▸ ih
      · exact ih.tail ((arcSupportGraph_adj M hs i j).2 ⟨hij, hstep⟩)

end SpectralGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifGrid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational width grids for a fixed wire motif

In Theorem 6.1 of *VP and VNP differ over every field*, the spectral distances
on the demand and supply edges obey a weighted quadratic inequality. The
width grids below work simultaneously for every distance pattern satisfying
that inequality. All entries have one common denominator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifGrid

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Width norm for edges with positive masses `p`. -/
noncomputable def widthNorm (p x : I → ℝ) : ℝ := √(∑ i, x i ^ 2 / p i)

/-- Squared distance in the dual weighted norm. -/
noncomputable def distanceEnergy (p d : I → ℝ) : ℝ := ∑ i, p i * d i ^ 2

/-- Logarithmic spectral value of a collection of wires. -/
noncomputable def wireValue (x d : I → ℝ) : ℝ := ∑ i, x i * d i

/-- Weighted Cauchy–Schwarz for the primal width norm and dual distance norm. -/
theorem wireValue_le (p x d : I → ℝ) (hp : ∀ i, 0 < p i) :
    wireValue x d ≤ widthNorm p x * √(distanceEnergy p d) := by
  have hroot (i : I) : 0 < √(p i) := Real.sqrt_pos.mpr (hp i)
  have cross (i : I) : x i / √(p i) * (√(p i) * d i) = x i * d i := by
    field_simp [(hroot i).ne']
  have left (i : I) : (x i / √(p i)) ^ 2 = x i ^ 2 / p i := by
    rw [div_pow, Real.sq_sqrt (hp i).le]
  have right (i : I) : (√(p i) * d i) ^ 2 = p i * d i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  simpa only [wireValue, widthNorm, distanceEnergy, cross, left, right] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i / √(p i)) (fun i ↦ √(p i) * d i)

/-- Squaring the width norm recovers its weighted energy. -/
theorem norm_sq (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    widthNorm p x ^ 2 = ∑ i, x i ^ 2 / p i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)

/-- A single edge contributes at most the full width norm. -/
theorem coordinate_le (p x : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    x i ≤ √(p i) * widthNorm p x := by
  have h := Finset.single_le_sum (f := fun j ↦ x j ^ 2 / p j)
    (fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le) (Finset.mem_univ i)
  rw [← norm_sq _ _ hp] at h
  have hle := (div_le_iff₀ (hp i)).mp h
  have hsq : (√(p i) * widthNorm p x) ^ 2 = p i * widthNorm p x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  by_contra! hlt
  have hpos : 0 ≤ √(p i) * widthNorm p x := mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hle, mul_self_lt_mul_self hpos hlt]

/-- Cast a rational width vector into the real weighted space. -/
def realWidths (z : I → ℚ) : I → ℝ := fun i ↦ z i

variable {D S : Type*} [Fintype D] [Fintype S]

/-- The two finite grids, their common denominator, and their approximation and
comparison properties. The supply witness may depend on the spectral point. -/
structure StrictGrids (p : D → ℝ) (q : S → ℝ) (H R : ℝ) where
  /-- Positive integer giving the common mesh size through its reciprocal on both rational
  grids. -/
  denominator : ℕ
  denominator_pos : 0 < denominator
  /-- Finite rational demand-width vectors that cover every nonnegative demand of weighted norm
  at most one by coordinatewise rounding up. -/
  demands : Finset (D → ℚ)
  /-- Finite rational supply-width vectors of weighted norm at most the supply radius, among
  which strict domination is witnessed. -/
  supplies : Finset (S → ℚ)
  zero_mem_demands : (fun _ ↦ 0) ∈ demands
  zero_mem_supplies : (fun _ ↦ 0) ∈ supplies
  demand_integral : ∀ z ∈ demands, ∃ k : D → ℕ, ∀ i, z i = (k i : ℚ) / denominator
  supply_integral : ∀ w ∈ supplies, ∃ k : S → ℕ, ∀ i, w i = (k i : ℚ) / denominator
  slack : (1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)) * √H +
    (1 / denominator : ℝ) * widthNorm q (fun _ ↦ 1) < R
  demand_norm : ∀ z ∈ demands, widthNorm p (realWidths z) ≤
    1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)
  supply_norm : ∀ w ∈ supplies, widthNorm q (realWidths w) ≤ R
  cover : ∀ x : D → ℝ, (∀ i, 0 ≤ x i) → widthNorm p x ≤ 1 →
    ∃ z ∈ demands, ∀ i, x i ≤ z i ∧ (z i : ℝ) ≤ x i + 1 / denominator
  strict : ∀ z ∈ demands, ∀ (d : D → ℝ) (e : S → ℝ), (∀ i, 0 ≤ e i) →
    0 < distanceEnergy q e → distanceEnergy p d ≤ H * distanceEnergy q e →
    ∃ w ∈ supplies, wireValue (realWidths z) d < wireValue (realWidths w) e

/-- Scaling all widths by a nonnegative factor scales their norm by that factor. -/
theorem widthNorm_scale (p x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    widthNorm p (fun i ↦ a * x i) = a * widthNorm p x := by
  unfold widthNorm
  simp_rw [mul_pow, mul_div_assoc]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

namespace StrictGrids

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ} (G : StrictGrids p q H R)

/-- Demand bit widths when the base scale is `t * G.denominator`. -/
noncomputable def demandWidths (t : ℕ) (z : G.demands) (i : D) : ℕ :=
  t * (G.demand_integral _ z.property).choose i

/-- Supply bit widths on the same base scale. -/
noncomputable def supplyWidths (t : ℕ) (w : G.supplies) (i : S) : ℕ :=
  t * (G.supply_integral _ w.property).choose i

@[simp] theorem cast_demandWidths (t : ℕ) (z : G.demands) (i : D) :
    (G.demandWidths t z i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (z.val i : ℝ) := by
  rw [(G.demand_integral _ z.property).choose_spec i]
  unfold demandWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

@[simp] theorem cast_supplyWidths (t : ℕ) (w : G.supplies) (i : S) :
    (G.supplyWidths t w i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (w.val i : ℝ) := by
  rw [(G.supply_integral _ w.property).choose_spec i]
  unfold supplyWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

end StrictGrids

end MotifGrid

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifSelector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronizing selectors on a wire motif

In Theorem 6.1 of *VP and VNP differ over every field* the same finite
selector list is carried on every supply edge. Each party checks only
its incident edges. Connectivity makes the surviving selector lists
global, with each list contributing once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open Relation

variable {J E S R : Type*}

/-- Endpoint data and connectedness of the supply wires, with an incident
edge chosen at each party for reading its selector. -/
structure Supply (J E : Type*) where
  /-- Party at the source of each directed supply edge. -/
  src : E → J
  /-- Party at the destination of each directed supply edge. -/
  dst : E → J
  /-- Incident edge at each party whose selector is compared with the selectors on all other
  incident edges. -/
  anchor : J → E
  anchor_incident : ∀ j, src (anchor j) = j ∨ dst (anchor j) = j
  connected : ∀ j k, ReflTransGen
    (fun u v => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) j k

/-- Each selector incident to the party agrees with the selector at its anchor edge. -/
def Agrees (G : Supply J E) (x : E → S) (j : J) : Prop :=
  ∀ e, (G.src e = j ∨ G.dst e = j) → x e = x (G.anchor j)

/-- All local consistency checks succeed exactly on constant assignments. -/
theorem agrees_iff_constant [Nonempty J] (G : Supply J E) (x : E → S) :
    (∀ j, Agrees G x j) ↔ ∃ s, x = fun _ => s := by
  constructor
  · intro h
    let j₀ := Classical.choice ‹Nonempty J›
    have hloc (j k : J) : x (G.anchor j) = x (G.anchor k) := by
      induction G.connected j k with
      | refl => rfl
      | @tail j' k _ step ih =>
        obtain ⟨e, ⟨hs, hd⟩ | ⟨hs, hd⟩⟩ := step
        · exact ih.trans ((h j' e (Or.inl hs)).symm.trans (h k e (Or.inr hd)))
        · exact ih.trans ((h j' e (Or.inr hd)).symm.trans (h k e (Or.inl hs)))
    exact ⟨x (G.anchor j₀), funext fun e => (h (G.src e) e (Or.inl rfl)).trans (hloc _ _)⟩
  · rintro ⟨s, rfl⟩ j e _
    rfl

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifWidths
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selector and payload widths in a fixed motif

Theorem 6.1 of *VP and VNP differ over every field* first fixes a denominator
multiple and then a power of the base identity. This order matters because the
number of direct-sum copies can depend on the chosen multiple. Every subsequent
input uses repetitions of that single base block. Its selector overhead can
be made arbitrarily small, and its padding costs a constant in squared width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

/-- The least number of bits for a base selector, indexing a direct-sum
copy and the `h` independent choices of supply grid point. -/
def selectorBits (K n h : ℕ) : ℕ := Nat.clog 2 (K * n ^ h)

theorem selector_capacity (K n h : ℕ) : K * n ^ h ≤ 2 ^ selectorBits K n h :=
  Nat.le_pow_clog (by decide) _

variable {I : Type*} [Fintype I]

/-- Triangle inequality for the aggregate payload over any finite selector list. -/
theorem widthNorm_sum_le {T : Type*} [Fintype T] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (x : T → I → ℝ) :
    widthNorm p (fun i => ∑ t, x t i) ≤ ∑ t, widthNorm p (x t) := by
  let y := fun i => ∑ t, x t i
  let d := fun i => y i / p i
  have he : √(distanceEnergy p d) = widthNorm p y := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    field_simp [(hp i).ne']
  have hy : wireValue y d = widthNorm p y ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    ring
  have hval : wireValue y d = ∑ t, wireValue (x t) d := by
    unfold wireValue y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun t _ => wireValue_le p (x t) d hp)
  rw [he, ← Finset.sum_mul, ← hval, hy, sq] at hn
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2 / p i)).eq_or_lt with h0 | hpos
  · change widthNorm p y ≤ _
    rw [show widthNorm p y = 0 from h0.symm]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right hn hpos

/-- Number of repetitions of a block of width scale `L`. -/
noncomputable def copies (t : ℝ) (L : ℕ) : ℕ := ⌈t / L⌉₊

theorem copies_spec {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 0 < L) :
    t ≤ (copies t L : ℝ) * L ∧ (copies t L : ℝ) * L ≤ t + L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  constructor
  · exact (div_le_iff₀ hL').mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hL'.le)).le hL'.le
    rwa [add_mul, div_mul_cancel₀ _ hL'.ne', one_mul] at h

/-- The surplus demand bits can be fixed at both endpoints. -/
theorem copies_dominate (p : I → ℝ) (b base : I → ℕ) {L : ℕ} (hL : 0 < L)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i, (b i : ℝ) ≤ widthNorm p (fun j => b j) * z i)
    (hbase : ∀ i, (base i : ℝ) = L * z i) :
    ∀ i, b i ≤ copies (widthNorm p (fun j => b j)) L * base i := by
  intro i
  have hn : 0 ≤ widthNorm p (fun j => b j) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_right (copies_spec hn hL).1 (hz i)
  exact_mod_cast (show (b i : ℝ) ≤ (copies (widthNorm p (fun j => b j)) L : ℝ) * base i by
    rw [hbase, ← mul_assoc]; exact (hcover i).trans h)

end MotifWidths

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarContraction
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transport of a center covector

For the extension in Theorem 2.4, a covector on the output of a restriction
pulls back through the matrix at the new party. The matrices at the old
parties act after this contraction. Direct sums split the pulled-back
covector into its two coordinate blocks. An embedded old tensor has a
singleton center basis, so it factors through an arbitrary contraction.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w w'

namespace WireTensor

variable {k : Type u} {J : Type v} [CommSemiring k]

section Local

variable [Fintype J]

/-- The center covector pulled back through a local restriction matrix. -/
def pullCovector {A B : Type*} [Fintype B] (L : B → A → k) (ξ : B → k) (a : A) : k :=
  ∑ b, ξ b * L b a

open scoped Classical in
/-- Split the center index out of a sum over all local basis tuples. -/
theorem sum_withCenter {A : Option J → Type*} [∀ j, Fintype (A j)]
    (f : ((j : Option J) → A j) → k) :
    ∑ a, f a = ∑ t, ∑ b : (j : J) → A (some j), f (withCenter t b) := by
  classical
  rw [← Fintype.sum_prod_type']
  refine ((Equiv.piOptionEquivProd (β := A)).symm.sum_comp f).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg f
  funext j
  cases j <;> rfl

/-- The matrix at the center acts on its covector, and all other matrices act
on the resulting old-party array. -/
theorem contractCenter_applyLocal {A : Option J → Type w} {B : Option J → Type w'}
    [a : ∀ j, Fintype (A j)] [b : ∀ j, Fintype (B j)]
    (L : ∀ j, B j → A j → k) (T : Array k A) (ξ : B none → k) :
    (contractCenter (.mk B b (applyLocal L T)) ξ).coeff =
      applyLocal (fun j ↦ L (some j))
        (contractCenter (.mk A a T) (pullCovector (L none) ξ)).coeff := by
  classical
  funext x
  change (j : J) → B (some j) at x
  simp only [contractCenter, applyLocal, pullCovector]
  have split (c : B none) := sum_withCenter (A := A)
    (fun z ↦ (∏ j, L j (withCenter c x j) (z j)) * T z)
  calc
    _ = ∑ c, ξ c * ∑ t, ∑ y : (j : J) → A (some j),
          (∏ j, L j (withCenter c x j) (withCenter t y j)) * T (withCenter t y) := by
      apply Finset.sum_congr rfl
      intro c _
      apply congrArg (ξ c * ·)
      convert! split c using 2
      all_goals try with_reducible_and_instances rfl
      ext z
      simp
    _ = _ := ?_
  simp_rw [Fintype.prod_option]
  simp only [withCenter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y t ↦
    ∑ c, (∏ j, L (some j) (x j) (y j)) * (ξ c * L none c t * T (withCenter t y)))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

/-- Every contraction of the demand tensor is obtained by restricting a
contraction of the supply tensor. The pulled-back covector can be entangled
across all factors at the center. -/
theorem contractCenter_restricts {Y : Tensor.{u,v,w} k (Option J)}
    {X : Tensor.{u,v,w'} k (Option J)} (h : Restricts Y X) (ξ : X.Basis none → k) :
    ∃ η, Restricts (contractCenter Y η) (contractCenter X ξ) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨pullCovector (L none) ξ, fun j ↦ L (some j), ?_⟩
  have hcoeff := (contractCenter_applyLocal L Y.coeff ξ).symm
  rw [hL] at hcoeff
  exact hcoeff

/-- Each coordinate block of the center covector contracts its own summand.
The old-party bases still form a direct sum. -/
theorem contractCenter_directSum (T : Tensor.{u,v,w} k (Option J))
    (U : Tensor.{u,v,w'} k (Option J)) (ξ : (directSum T U).Basis none → k) :
    contractCenter (directSum T U) ξ =
      directSum (contractCenter T (fun x ↦ ξ (.inl x))) (contractCenter U (fun y ↦ ξ (.inr y))) := by
  classical
  let B (j : Option J) := T.Basis j ⊕ U.Basis j
  let l (j : Option J) (c : B j) (x : T.Basis j) : k := if c = Sum.inl x then 1 else 0
  let r (j : Option J) (c : B j) (x : U.Basis j) : k := if c = Sum.inr x then 1 else 0
  have hl : pullCovector (l none) ξ = fun x ↦ ξ (.inl x) := by
    funext x
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inl x)]
    · simp [l]
    · intro z _ hz
      simp [l, hz]
    · simp
  have hr : pullCovector (r none) ξ = fun y ↦ ξ (.inr y) := by
    funext y
    unfold pullCovector
    rw [Finset.sum_eq_single (Sum.inr y)]
    · simp [r]
    · intro z _ hz
      simp [r, hz]
    · simp
  have hlt := contractCenter_applyLocal l T.coeff ξ
  have hrt := contractCenter_applyLocal r U.coeff ξ
  rw [hl] at hlt
  rw [hr] at hrt
  unfold contractCenter directSum
  congr 1
  funext x
  change (j : J) → B (some j) at x
  change (∑ c, ξ c * ((applyLocal l T.coeff) (withCenter c x) +
      (applyLocal r U.coeff) (withCenter c x))) = _
  simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply]
  exact congrArg₂ (· + ·) (congrFun hlt x) (congrFun hrt x)

/-- An extended tensor can supply any center contraction with the trivial leg
restored. This lets an extending spectral point bound the old spectral value
of every contraction. -/
theorem restricts_embedOld_contractCenter (T : Tensor.{u,v,w} k (Option J))
    (ξ : T.Basis none → k) : Restricts T (embedOld (contractCenter T ξ)) := by
  classical
  let L (j : Option J) : (embedOld (contractCenter T ξ)).Basis j → T.Basis j → k :=
    match j with
    | none => fun _ t ↦ ξ t
    | some i => fun c t ↦ if c = t then 1 else 0
  refine ⟨L, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → T.Basis (some j),
          (∏ j, L j (x j) (withCenter t y j)) * T.coeff (withCenter t y) := by
      convert! sum_withCenter (A := T.Basis) (fun z ↦ (∏ j, L j (x j) (z j)) * T.coeff z) using 2
      all_goals try with_reducible_and_instances rfl
      ext z
      simp
    _ = _ := by
      let y₀ : (j : J) → T.Basis (some j) := fun j ↦ x (some j)
      simp only [Fintype.prod_option, L, withCenter, embedOld, contractCenter]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ y, (ξ t * ∏ j, if y₀ j = y j then 1 else 0) * T.coeff (withCenter t y)) =
        ξ t * T.coeff (withCenter t y₀)
      simp [Fintype.prod_boole, ← funext_iff, mul_ite, ite_mul]

/-- Adding a trivial party preserves local restriction. -/
theorem embedOld_restricts {T : Tensor.{u,v,w} k J} {U : Tensor.{u,v,w'} k J}
    (h : Restricts T U) : Restricts (embedOld T) (embedOld U) := by
  classical
  obtain ⟨L, hL⟩ := h
  let M (j : Option J) : (embedOld U).Basis j → (embedOld T).Basis j → k :=
    match j with
    | none => fun _ _ ↦ 1
    | some i => L i
  refine ⟨M, ?_⟩
  funext x
  unfold applyLocal
  calc
    _ = ∑ t, ∑ y : (j : J) → (embedOld T).Basis (some j),
          (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y) := by
      convert! sum_withCenter (A := (embedOld T).Basis)
        (fun z ↦ (∏ j, M j (x j) (z j)) * (embedOld T).coeff z) using 2
      all_goals try with_reducible_and_instances rfl
      ext z
      simp
    _ = _ := by
      change (∑ t : PUnit, ∑ y : (j : J) → T.Basis j,
        (∏ j, M j (x j) (withCenter t y j)) * (embedOld T).coeff (withCenter t y)) = _
      simpa only [Fintype.sum_unique, Fintype.prod_option, M, withCenter, embedOld, one_mul, applyLocal] using
        congrFun hL (fun j ↦ x (some j))

/-- Parallel products of embedded old tensors differ from the embedded
product only by the canonical bijection of their singleton center bases. -/
theorem embedOld_product_mutual (T : Tensor.{u,v,w} k J) (U : Tensor.{u,v,w'} k J) :
    Restricts (embedOld (tensorProduct T U)) (tensorProduct (embedOld T) (embedOld U)) ∧
      Restricts (tensorProduct (embedOld T) (embedOld U)) (embedOld (tensorProduct T U)) := by
  let e (j : Option J) : (tensorProduct (embedOld T) (embedOld U)).Basis j ≃
      (embedOld (tensorProduct T U)).Basis j :=
    match j with
    | none => (⟨fun _ ↦ .unit, fun _ ↦ (.unit, .unit), fun p ↦ by cases p; rfl,
        fun _ ↦ rfl⟩ : (PUnit × PUnit) ≃ PUnit)
    | some _ => Equiv.refl _
  exact restricts_of_reindex e (fun _ ↦ rfl)

end Local

/-- Evaluating the embedded singleton leg at one returns the old tensor. -/
theorem contractCenter_embedOld_one (T : Tensor.{u,v,w} k J) :
    contractCenter (embedOld T) (fun _ ↦ 1) = T := by
  cases T with
  | mk A a T =>
    unfold contractCenter embedOld
    congr 1
    funext x
    change (∑ _ : PUnit.{w+1}, 1 * T x) = T x
    rw [Fintype.sum_unique, one_mul]

/-- A scalar multiple of an old tensor is a local restriction: one old
party absorbs the scalar into its identity matrix. -/
theorem restricts_contractCenter_embedOld [Fintype J] [Nonempty J]
    (T : Tensor.{u,v,w} k J) (ξ : (embedOld T).Basis none → k) :
    Restricts T (contractCenter (embedOld T) ξ) := by
  classical
  let p : J := Classical.choice inferInstance
  let L (j : J) (c b : T.Basis j) : k :=
    if c = b then (if j = p then ξ PUnit.unit else 1) else 0
  refine ⟨L, ?_⟩
  funext x
  change (j : J) → T.Basis j at x
  change (∑ b, (∏ j, L j (x j) (b j)) * T.coeff b) =
    ∑ t : PUnit.{w+1}, ξ t * T.coeff x
  rw [Finset.sum_eq_single x, Fintype.sum_unique]
  · simp [L, Finset.prod_ite_eq']
  · intro b _ hb
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ b j := Classical.not_forall.mp (fun he ↦ hb (funext he).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [L, hj]), zero_mul]
  · simp

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_StarEmbedding
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embedded old tensor classes

Adjoining the trivial center leg preserves parallel products and reflects
local restrictions. The old factors in a monomial of Theorem 2.4 can thus
be multiplied in the old party set, then embedded as one tensor class.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v

namespace WireTensor.RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J]

/-- Embedding an old tensor induces a multiplicative map on restriction
classes which also preserves zero. -/
noncomputable def embedOldClass : RestrictionClass k J →*₀ RestrictionClass k (Option J) where
  toFun := Quotient.map embedOld fun _ _ h ↦ ⟨embedOld_restricts h.1, embedOld_restricts h.2⟩
  map_zero' := by
    change ofTensor (embedOld (diagonal (Fin 0))) = 0
    apply (ofTensor_eq_zero_iff _).2
    funext x
    simp [embedOld, diagonal]
  map_one' := by
    change ofTensor (embedOld unit) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    let e (j : Option J) : (unit (k := k) (J := Option J)).Basis j ≃ (embedOld (unit.{u,v,0} (k := k) (J := J))).Basis j :=
      match j with
      | none => Equiv.refl _
      | some _ => Equiv.refl _
    exact restricts_of_reindex e (fun _ ↦ rfl)
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    exact (ofTensor_eq_iff _ _).2 (embedOld_product_mutual T U)

@[simp] theorem embedOldClass_ofTensor (T : Tensor.{u,v,0} k J) :
    embedOldClass (ofTensor T) = ofTensor (embedOld T) := rfl

/-- Embedding a trivial center leg preserves and reflects restriction. To
reflect a restriction, contract the demand with the unit covector and pull
it back to the singleton center basis of the supply. -/
@[simp] theorem embedOldClass_le_iff (x y : RestrictionClass k J) :
    embedOldClass x ≤ embedOldClass y ↔ x ≤ y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  change Restricts (embedOld U) (embedOld T) ↔ Restricts U T
  refine ⟨?_, embedOld_restricts⟩
  intro h
  obtain ⟨ξ, hξ⟩ := contractCenter_restricts h (fun _ ↦ 1)
  rw [contractCenter_embedOld_one] at hξ
  exact (restricts_contractCenter_embedOld U ξ).trans hξ

/-- The concrete product indexed by `Fin n` represents the `n`-th power
in the semiring of restriction classes. -/
@[simp] theorem ofTensor_tensorPowerFin (n : ℕ) (T : Tensor.{u,v,0} k J) :
    ofTensor (tensorPowerFin n T) = ofTensor T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (tensorPowerFin 0 T) = ofTensor unit
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Equiv.ofUnique PUnit (Fin 0 → T.Basis j))
    intro x
    simp [tensorPowerFin, unit]
  | succ n ih =>
    rw [pow_succ', ← ih, ← ofTensor_tensorProduct]
    apply (ofTensor_eq_iff _ _).2
    apply restricts_of_reindex (fun j ↦ Fin.consEquiv (fun _ : Fin (n + 1) ↦ T.Basis j))
    intro x
    change (j : J) → T.Basis j × (Fin n → T.Basis j) at x
    change T.coeff (fun j ↦ (x j).1) * (∏ i, T.coeff (fun j ↦ (x j).2 i)) = _
    change _ = ∏ i, T.coeff (fun j ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ T.Basis j) (x j).1 (x j).2 i)
    rw [Fin.prod_univ_succ]
    simp

end WireTensor.RestrictionClass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed base identities for wire motifs

In Theorem 6.1, a finite supply grid beats each demand grid point at every
spectral point. The supply witness may depend on the spectral point.
Taking the direct sum of the supply grid and applying strict comparison
yields one copy bound for all powers. Distributing the powers yields actual
ordinary sums of local maps. Each summand is indexed by one copy and an
ordered list of grid points, with widths added edge by edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBase

open WireTensor WireTensor.RestrictionClass

universe u v
variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nontrivial J]
variable {D S : Type} [Fintype D] [Fintype S] {W Z : Type*} [Fintype W] [Finite Z]

/-- The ordinary tensor of binary equality wires with a given integer width profile. -/
noncomputable abbrev binaryWires {k : Type u} [CommSemiring k] {E : Type} [Fintype E]
    (a b : E → J) (width : E → ℕ) :
    Tensor.{u,v,0} k J := wireNetwork a b (fun e ↦ Fin (2 ^ width e))

/-- The supply widths of a selector are the totals of the selected grid profiles. -/
def payload {h : ℕ} (w : W → S → ℕ) (σ : Fin h → W) (e : S) : ℕ := ∑ i, w (σ i) e

/-- The base identity (6.2) before grouping repeated copies by payload. -/
def BaseIdentity (k : Type u) [CommSemiring k] {J : Type v} [Fintype J]
    (a b : D → J) (c d : S → J) (z : D → ℕ) (w : W → S → ℕ) (K h : ℕ) : Prop :=
  let X := binaryWires (k := k) a b (fun e ↦ h * z e)
  let T (σ : Fin K × (Fin h → W)) := binaryWires (k := k) c d (payload w σ.2)
  ∃ L : ∀ σ j, X.Basis j → (T σ).Basis j → k, X.coeff = ∑ σ, applyLocal (L σ) (T σ).coeff

open MotifGrid

end MotifBase

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifBlocks
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed block of wire identities for all demand widths

Theorem 6.1 of *VP and VNP differ over every field* chooses its rational
grids, common denominator multiple, tensor power, selector size and local
maps before seeing the demand widths. Only the rounded grid point, number of
repetitions and payload change with the widths. The energy error is uniform.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifBlocks

open MotifGrid MotifBase WireTensor

universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
variable {D S : Type} [Fintype D] [Fintype S]

/-- Data fixed before the demand widths are supplied, including the local
base identities and the global additive error in the width energy. -/
structure FixedBlock (k : Type u) [Field k] (a b : D → J) (P : MotifSelector.Supply J S)
    (p : D → ℝ) (q : S → ℝ) (H H' : ℝ) where
  /-- Positive rational radius bounding the supply-width grid. -/
  radius : ℚ
  radius_pos : 0 < radius
  /-- Strict demand and supply grids for the chosen masses, spectral comparison, and radius. -/
  grid : StrictGrids p q H (radius : ℝ)
  /-- Common positive multiplier used with the grid denominator to obtain integer wire widths. -/
  multiple : ℕ
  /-- Positive tensor power used in the fixed base identities. -/
  power : ℕ
  /-- Number of summands indexed by the copy selector in each base identity. -/
  copyCount : ℕ
  multiple_pos : 0 < multiple
  power_pos : 0 < power
  copyCount_pos : 0 < copyCount
  baseIdentity : ∀ z : grid.demands, BaseIdentity k a b P.src P.dst
    (grid.demandWidths multiple z) (grid.supplyWidths multiple) copyCount power
  base_payload_le : ∀ σ : Fin power → grid.supplies,
    widthNorm q (fun i ↦ (payload (grid.supplyWidths multiple) σ i : ℝ)) ≤
      (power * (multiple * grid.denominator) : ℕ) * radius
  select : ∀ w : D → ℕ, ∃ z : grid.demands, ∀ i,
    w i ≤ MotifWidths.copies (widthNorm p (fun j ↦ (w j : ℝ)))
      (power * (multiple * grid.denominator)) *
      (power * grid.demandWidths multiple z i)
  /-- Uniform additive constant in the squared supply-energy bound after selector padding. -/
  energyConstant : ℝ
  padded_energy_le : ∀ (w : D → ℕ) (v : S → ℕ),
    let L := power * (multiple * grid.denominator)
    let s := MotifWidths.selectorBits copyCount grid.supplies.card power
    let N := widthNorm p (fun i ↦ (w i : ℝ))
    let u := MotifWidths.copies N L
    widthNorm q (fun i ↦ (v i : ℝ)) ≤ (u : ℝ) * L * radius →
    widthNorm q (fun i ↦ (v i + u * s : ℕ)) ^ 2 ≤ H' * N ^ 2 + energyConstant

namespace FixedBlock

variable {a b : D → J} {P : MotifSelector.Supply J S} {p : D → ℝ} {q : S → ℝ} {H H' : ℝ}
variable (B : FixedBlock k a b P p q H H')

/-- Width scale of one fixed base identity. -/
def scale : ℕ := B.power * (B.multiple * B.grid.denominator)

/-- Bits used to choose a direct-sum copy and the supply profile in each factor. -/
def selectorBits : ℕ := MotifWidths.selectorBits B.copyCount B.grid.supplies.card B.power

/-- Number of fixed blocks required by the integer demand. -/
noncomputable def repetitions (w : D → ℕ) : ℕ :=
  MotifWidths.copies (widthNorm p (fun i ↦ w i)) B.scale

theorem scale_pos : 0 < B.scale :=
  Nat.mul_pos B.power_pos (Nat.mul_pos B.multiple_pos B.grid.denominator_pos)

/-- Every actual selector sequence is admitted by the numerical payload bound. -/
theorem sequence_payload_le (hq : ∀ i, 0 < q i) (n : ℕ)
    (σ : Fin n → Fin B.power → B.grid.supplies) :
    widthNorm q (fun i ↦ ((∑ j, payload (B.grid.supplyWidths B.multiple) (σ j) i : ℕ) : ℝ)) ≤
      (n : ℝ) * B.scale * B.radius := by
  push_cast
  calc
    _ ≤ ∑ j, widthNorm q (fun i ↦ (payload (B.grid.supplyWidths B.multiple) (σ j) i : ℝ)) :=
      MotifWidths.widthNorm_sum_le q hq _
    _ ≤ ∑ _j : Fin n, (B.scale : ℝ) * (B.radius : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ B.base_payload_le (σ j)
    _ = _ := by simp [mul_assoc]

end FixedBlock

end MotifBlocks

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshSupply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The expander supply motif of a degree refresh

Section 7.3 of *VP and VNP differ over every field* divides both arc masses
by the old arc mass. The two copies of the ordered port pairs then have
unit mass, and every directed expander arc has mass `D / d₀`. The Poincaré
bound for the spectral wire pseudometrics supplies the comparison required
by Theorem 6.1. The flattening spectral point also detects connectivity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Refresh

open SpectralGeometry WireTensor MotifGrid DegreeRefresh

variable {k : Type*} [Field k] {D dH d₀ : ℕ} {γ : ℝ}

/-- The common Poincaré bound for every labeling of the ports in every
spectral wire pseudometric on the port set. -/
def SpectralPortBound (k : Type*) [Field k] (G : RegularArcGraph (Fin D) dH) (γ : ℝ) : Prop :=
  ∀ F : SpectralPoint k (Fin D), letI := F.wirePseudoMetric
    HasPoincareBound (Fin D) (normalizeArcs G.multiplicity dH) γ

/-- The same Poincaré hypothesis implies connectivity and positivity of the
bound. The one-party flattening gives two ports at distance one. -/
theorem SpectralPortBound.connected_and_pos {G : RegularArcGraph (Fin D) dH}
    (hP : SpectralPortBound k G γ) (hD : 2 ≤ D) :
    (arcSupportGraph G.multiplicity).Connected ∧ 0 < γ := by
  let : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.mpr hD
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin D)
  let F := flatteningPoint (k := k) a
  let := F.wirePseudoMetric
  have hsep : 0 < dist a b := by
    change 0 < (flatteningPoint (k := k) a).wireDistance a b
    simp [flatteningPoint_wireDistance, hab]
  let P := normalizeArcs G.multiplicity dH
  have hn (i j : Fin D) : 0 ≤ P i j := by unfold P normalizeArcs; positivity
  have hs (i j : Fin D) : P i j = P j i := by
    simp only [P, normalizeArcs, G.multiplicity_symmetric i j]
  constructor
  · refine ⟨fun i j ↦ (arcSupportGraph_reachable_iff G.multiplicity G.multiplicity_symmetric i j).mpr ?_⟩
    apply Relation.ReflTransGen.mono _ i j (reachable_of_poincare a b hsep P hn hs (hP F) i j)
    intro u v h
    exact Nat.pos_of_ne_zero (fun hz ↦ by simp [P, normalizeArcs, hz] at h)
  · have hsquares : 0 < ∑ u, ∑ v, dist u v ^ 2 := Finset.sum_pos'
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨a, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨b, Finset.mem_univ _, sq_pos_of_pos hsep⟩⟩
    have hwalk : 0 ≤ walkEnergy P id := Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hn i j) (sq_nonneg _)
    have hprod : 0 < γ * walkEnergy P id :=
      (div_pos hsquares (Nat.cast_pos.mpr (Fintype.card_pos (α := Fin D)))).trans_le (hP F id)
    exact pos_of_mul_pos_left hprod hwalk

/-- Use every directed arc as one supply edge. Its source's first outgoing
slot is the local selector anchor. -/
def expanderSupply (G : RegularArcGraph (Fin D) dH) (hdH : 0 < dH)
    (hconn : (arcSupportGraph G.multiplicity).Connected) :
    MotifSelector.Supply (Fin D) (Fin D × Fin dH) where
  src := Prod.fst
  dst e := (G.reverse e).1
  anchor i := (i, ⟨0, hdH⟩)
  anchor_incident _ := Or.inl rfl
  connected u v := by
    have hpath := (arcSupportGraph_reachable_iff G.multiplicity G.multiplicity_symmetric u v).mp
      (hconn.preconnected u v)
    apply Relation.ReflTransGen.mono _ u v hpath
    intro i j hij
    obtain ⟨h, hh⟩ := (G.multiplicity_pos_iff i j).mp hij
    exact ⟨(i,h), Or.inl ⟨rfl, hh⟩⟩

/-- Each segment tie has unit mass after dividing out the old arc mass. -/
def tieMass (_ : Tie D) : ℚ := 1

/-- Each expander arc has mass equal to the ratio of the old degree to the new degree. -/
def expanderMass (d₀ : ℕ) (_ : Fin D × Fin dH) : ℚ := (D : ℚ) / d₀

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifAdmission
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

/-- Common denominator of the reciprocal edge masses. -/
def denominator (p : I → ℚ) : ℕ := ∏ i, (p i)⁻¹.den

/-- The positive integer coefficient of one squared width after clearing denominators. -/
def weight (p : I → ℚ) (i : I) : ℕ :=
  (p i)⁻¹.num.natAbs * (denominator p / (p i)⁻¹.den)

/-- Integral numerator of the squared width norm. -/
def energy (p : I → ℚ) (b : I → ℕ) : ℕ := ∑ i, weight p i * b i ^ 2

theorem denominator_pos (p : I → ℚ) : 0 < denominator p :=
  Finset.prod_pos fun i _ => (p i)⁻¹.den_pos

theorem numerator_cast (r : ℚ) (hr : 0 ≤ r) :
    (r.num.natAbs : ℝ) = (r.num : ℝ) := by
  rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hr)]

theorem rational_cast (r : ℚ) (hr : 0 ≤ r) :
    (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by
  rw [Rat.cast_def, numerator_cast r hr]

theorem weight_cast (p : I → ℚ) (hp : ∀ i, 0 < p i) (i : I) :
    (weight p i : ℝ) = (denominator p : ℝ) / (p i : ℝ) := by
  let r := (p i)⁻¹
  have hden : r.den ∣ denominator p :=
    Finset.dvd_prod_of_mem (fun j => (p j)⁻¹.den) (Finset.mem_univ i)
  have hclear : ((denominator p / r.den : ℕ) : ℝ) * r.den = denominator p := by
    exact_mod_cast Nat.div_mul_cancel hden
  have hr : 0 ≤ r := (inv_pos.mpr (hp i)).le
  have hrpos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  change (↑(r.num.natAbs * (denominator p / r.den)) : ℝ) = _
  calc
    _ = (r : ℝ) * denominator p := by
      rw [rational_cast r hr, ← hclear, Nat.cast_mul]
      field_simp
    _ = _ := by simp [r, div_eq_mul_inv, mul_comm]

/-- The integral energy with its fixed denominator recovers the real norm. -/
theorem norm_sq_eq (p : I → ℚ) (hp : ∀ i, 0 < p i) (b : I → ℕ) :
    widthNorm (realWidths p) (fun i => (b i : ℝ)) ^ 2 = (energy p b : ℝ) / denominator p := by
  rw [norm_sq (realWidths p) _ (fun i => Rat.cast_pos.mpr (hp i))]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (denominator_pos p).ne')).mpr
  simp only [energy, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul, realWidths]
  exact Finset.sum_congr rfl fun i _ => by rw [weight_cast p hp i]; ring

/-- Consume one base-four digit per recursive step. The result with enough
digits is the binary integer square root. -/
def sqrtDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    let a := 2 * sqrtDigits k (n / 4)
    if (a + 1) ^ 2 ≤ n then a + 1 else a

theorem sqrtDigits_eq (k n : ℕ) (hn : n < 4 ^ k) : sqrtDigits k n = n.sqrt := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := Nat.lt_one_iff.mp hn
    simp [h0, sqrtDigits]
  | succ k ih =>
    have hd : n / 4 < 4 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hn)
    let r := (n / 4).sqrt
    have hlo : (2 * r) ^ 2 ≤ n := by
      have h := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp (Nat.sqrt_le' (n / 4))
      calc
        (2 * r) ^ 2 = r ^ 2 * 4 := by ring
        _ ≤ n := h
    have hhi : n < (2 * r + 1 + 1) ^ 2 := by
      have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp (Nat.lt_succ_sqrt' (n / 4))
      calc
        n < (r + 1) ^ 2 * 4 := h
        _ = (2 * r + 1 + 1) ^ 2 := by ring
    simp only [sqrtDigits, ih _ hd]
    change (if (2 * r + 1) ^ 2 ≤ n then 2 * r + 1 else 2 * r) = n.sqrt
    split
    · rename_i h
      exact Nat.eq_sqrt'.mpr ⟨h, hhi⟩
    · rename_i h
      exact Nat.eq_sqrt'.mpr ⟨hlo, Nat.lt_of_not_ge h⟩

/-- Executable floor square root of a rational energy. Binary input length
bounds the number of recursive steps. -/
def floorRoot (n d : ℕ) : ℕ :=
  let m := n / d
  sqrtDigits m.size m

theorem floorRoot_eq (n d : ℕ) : floorRoot n d = (n / d).sqrt := by
  apply sqrtDigits_eq
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)

/-- Ceiling of the square root of an unsigned fraction. At a perfect square
the decrement prevents a spurious additional copy. -/
def ceilRoot (n d : ℕ) : ℕ :=
  if n = 0 then 0 else floorRoot (n - 1) d + 1

/-- Executable number of block repetitions. -/
def copies (p : I → ℚ) (b : I → ℕ) (L : ℕ) : ℕ :=
  ceilRoot (energy p b) (L ^ 2 * denominator p)

/-- Test the two integer sides of the payload constraint. -/
def admit (q : I → ℚ) (v : I → ℕ) (u L : ℕ) (R : ℚ) : Bool :=
  decide (energy q v * R.den ^ 2 ≤ (u * L * R.num.natAbs) ^ 2 * denominator q)

theorem admit_eq_true_iff (q : I → ℚ) (hq : ∀ i, 0 < q i) (v : I → ℕ)
    (u L : ℕ) (R : ℚ) (hR : 0 ≤ R) :
    admit q v u L R = true ↔
      widthNorm (realWidths q) (fun i => v i) ≤ (u : ℝ) * L * (R : ℝ) := by
  have hn : 0 ≤ widthNorm (realWidths q) (fun i => (v i : ℝ)) := Real.sqrt_nonneg _
  have hRden : (0 : ℝ) < R.den := Nat.cast_pos.mpr R.den_pos
  rw [admit, decide_eq_true_eq, rational_cast R hR, ← mul_div_assoc, le_div_iff₀ hRden,
    ← sq_le_sq₀ (mul_nonneg hn hRden.le) (show 0 ≤ (u : ℝ) * L * R.num.natAbs by positivity),
    mul_pow (widthNorm _ _), norm_sq_eq q hq v, div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr (denominator_pos q))]
  norm_cast

/-- Check that a nonnegative rational grid point dominates the normalized
demand in one coordinate, without division by the demand norm. -/
def coversCoordinate (p : I → ℚ) (b : I → ℕ) (i : I) (r : ℚ) : Bool :=
  decide (0 ≤ r ∧
    (b i * r.den) ^ 2 * denominator p ≤ energy p b * r.num.natAbs ^ 2)

theorem coversCoordinate_eq_true_iff (p : I → ℚ) (hp : ∀ i, 0 < p i)
    (b : I → ℕ) (i : I) (r : ℚ) :
    coversCoordinate p b i r = true ↔ 0 ≤ r ∧
      (b i : ℝ) ≤ widthNorm (realWidths p) (fun j => b j) * (r : ℝ) := by
  rw [coversCoordinate, decide_eq_true_eq, and_congr_right_iff]
  intro hr
  have hrd : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hn : 0 ≤ widthNorm (realWidths p) (fun j => (b j : ℝ)) := Real.sqrt_nonneg _
  rw [rational_cast r hr, ← mul_div_assoc, le_div_iff₀ hrd,
    ← sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) hrd.le) (mul_nonneg hn (Nat.cast_nonneg _)),
    mul_pow (widthNorm _ _), norm_sq_eq p hp b, div_mul_eq_mul_div,
    le_div_iff₀ (Nat.cast_pos.mpr (denominator_pos p))]
  norm_cast

/-- Choose the first covering point in a fixed ordering of the finite demand grid. -/
def selectGrid (p : I → ℚ) (b : I → ℕ) (table : List (I → ℚ)) : Option (I → ℚ) :=
  table.find? (fun z => decide (∀ i, coversCoordinate p b i (z i) = true))

theorem selectGrid_spec (p : I → ℚ) (hp : ∀ i, 0 < p i) (b : I → ℕ)
    {table : List (I → ℚ)} {z : I → ℚ} (h : selectGrid p b table = some z) :
    z ∈ table ∧ ∀ i, 0 ≤ z i ∧
      (b i : ℝ) ≤ widthNorm (realWidths p) (fun j => b j) * (z i : ℝ) := by
  refine ⟨List.mem_of_find?_eq_some h, fun i => (coversCoordinate_eq_true_iff p hp b i _).mp ?_⟩
  have hz := List.find?_some (p := fun w : I → ℚ =>
    decide (∀ j, coversCoordinate p b j (w j) = true)) h
  exact (of_decide_eq_true hz) i

/-- The strict demand grids have a covering entry, including at zero demand
where each coordinate of the demand vanishes. The choice depends only on the
ordered table, masses, and input widths. -/
theorem selectGrid_exists {S : Type*} [Fintype S] (p : I → ℚ) (hp : ∀ i, 0 < p i)
    {q : S → ℝ} {H R : ℝ} (G : StrictGrids (realWidths p) q H R)
    (b : I → ℕ) (table : List (I → ℚ)) (htable : ∀ z ∈ G.demands, z ∈ table) :
    ∃ z, selectGrid p b table = some z := by
  let N := widthNorm (realWidths p) (fun i => (b i : ℝ))
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  let x := fun i => N⁻¹ * (b i : ℝ)
  have hx i : 0 ≤ x i := mul_nonneg (inv_nonneg.mpr hn) (Nat.cast_nonneg _)
  have hnorm : widthNorm (realWidths p) x ≤ 1 := by
    rw [show x = (fun i => N⁻¹ * (b i : ℝ)) from rfl, widthNorm_scale _ _ (inv_nonneg.mpr hn)]
    change N⁻¹ * N ≤ 1
    rcases eq_or_ne N 0 with he | he <;> simp [he]
  obtain ⟨z, hz, hcov⟩ := G.cover x hx hnorm
  apply Option.isSome_iff_exists.mp
  apply List.find?_isSome.mpr
  refine ⟨z, htable z hz, decide_eq_true ?_⟩
  intro i
  refine (coversCoordinate_eq_true_iff p hp b i _).mpr
    ⟨Rat.cast_nonneg.mp ((hx i).trans (hcov i).1), ?_⟩
  change (b i : ℝ) ≤ N * (z i : ℝ)
  rcases hn.eq_or_lt with h0 | hpos
  · have h := coordinate_le (realWidths p) (fun j => (b j : ℝ))
      (fun j => Rat.cast_pos.mpr (hp j)) i
    change (b i : ℝ) ≤ _ * N at h
    simpa [← h0] using h
  · have h := mul_le_mul_of_nonneg_left (hcov i).1 hn
    dsimp only [x] at h
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h

/-- A finite search box containing every admitted outer payload. -/
def payloadCap (q : I → ℚ) (u L : ℕ) (R : ℚ) : ℕ :=
  u * L * R.num.natAbs * denominator q

theorem payload_le_cap (q : I → ℚ) (hq : ∀ i, 0 < q i) (v : I → ℕ)
    (u L : ℕ) (R : ℚ) (hv : admit q v u L R = true) (i : I) :
    v i ≤ payloadCap q u L R := by
  have hwreal : (0 : ℝ) < weight q i := by
    rw [weight_cast q hq i]
    exact div_pos (Nat.cast_pos.mpr (denominator_pos q)) (Rat.cast_pos.mpr (hq i))
  have hw : 0 < weight q i := Nat.cast_pos.mp hwreal
  have he : v i ^ 2 ≤ energy q v :=
    (Nat.le_mul_of_pos_left _ hw).trans
      (Finset.single_le_sum (f := fun j => weight q j * v j ^ 2) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i))
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  rw [payloadCap, mul_pow]
  exact (he.trans (Nat.le_mul_of_pos_right _ (pow_pos R.den_pos 2))).trans
    ((of_decide_eq_true hv).trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))

end MotifAdmission

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifDemandPadding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Demand padding in a repeated wire identity

Theorem 6.1 fixes surplus bits to zero at both ends of each demand wire.
A desired index is included as the same natural number in the larger range
and read in consecutive fields of the base width. Equality at the two ends
is then equivalent to equality in every field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifDemandPadding

open WireTensor

variable {J D R : Type*} [Fintype D]

/-- Widen an index by leading zeros, then split it into `u` fields of width `a`. -/
def padFields {b u a : ℕ} (h : b ≤ u * a) : Fin (2 ^ b) ↪ (Fin u → Fin (2 ^ a)) :=
  (Fin.castLEEmb (show 2 ^ b ≤ (2 ^ a) ^ u by
    rw [← pow_mul, Nat.mul_comm a u]
    exact Nat.pow_le_pow_right (by decide) h)).trans finFunctionFinEquiv.symm.toEmbedding

/-- The half-wire coordinates of a binary network at a party. -/
abbrev HalfBits (src dst : D → J) (w : D → ℕ) (j : J) :=
  ((e : D) → j = src e → Fin (2 ^ w e)) × ((e : D) → j = dst e → Fin (2 ^ w e))

/-- Read the fields of a single repeated base copy at all incident half-wires. -/
def demandChunk (src dst : D → J) {b a : D → ℕ} {u : ℕ} (hab : ∀ e, b e ≤ u * a e)
    (i : Fin u) (j : J) (x : HalfBits src dst b j) : HalfBits src dst a j :=
  (fun e h ↦ padFields (hab e) (x.1 e h) i, fun e h ↦ padFields (hab e) (x.2 e h) i)

end MotifDemandPadding

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifIntegralWires
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral coefficients of wire networks

The supply and demand networks in the motif identities of Section 6 use the
same bases over every field. Their coefficients are obtained from the integer
network by the canonical ring homomorphism.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable (R : Type*) [CommRing R] {E J : Type*} [Fintype E]
variable (a b : E → J) (I : E → Type*) [∀ e, Fintype (I e)]

/-- The equality check at each edge has integral coefficients in every characteristic. -/
theorem intCast_wireNetwork_coeff (x : ∀ j, (wireNetwork (k := ℤ) a b I).Basis j) :
    ((wireNetwork (k := ℤ) a b I).coeff x : R) = (wireNetwork (k := R) a b I).coeff x := by
  classical
  simp [wireNetwork, apply_ite Int.cast]

/-- Entrywise scalar extension of the integer network gives the network over the new ring. -/
theorem intCast_wireNetwork_coeff_fun :
    (fun x ↦ ((wireNetwork (k := ℤ) a b I).coeff x : R)) = (wireNetwork (k := R) a b I).coeff :=
  funext (intCast_wireNetwork_coeff R a b I)

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integral equations for the fixed motif maps

For each point of the demand grid in Theorem 6.1, impose its base tensor
identity in every output coordinate. Distinct entries of the selected local
maps are separate indeterminates. The equations can thus be specialized in
any commutative ring, using the same integer tensors and the same bases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifParameters

open WireTensor MvPolynomial

universe v w x y

/-- Integral arrays and the selectors indexing their local images. -/
structure Data (J : Type v) (Z : Type w) where
  /-- Finite type of admissible supply selections for a given demand grid point. -/
  Selector : Z → Type x
  finiteSelector : ∀ z, Fintype (Selector z)
  /-- Integer tensor to be expanded at the chosen demand grid point. -/
  demand : Z → Tensor.{0,v,y} ℤ J
  /-- Integer supply tensor used by one selector in the local-map expansion of the demand
  tensor. -/
  supply : (z : Z) → Selector z → Tensor.{0,v,y} ℤ J

attribute [instance] Data.finiteSelector

namespace Data

variable {J Z : Type*} (G : Data J Z)

/-- Each grid point, selector, party, row and column specifies one variable. -/
abbrev Entry := (z : Z) × (t : G.Selector z) × (j : J) ×
  (G.demand z).Basis j × (G.supply z t).Basis j

/-- One equation for every joint output coordinate at every grid point. -/
abbrev Output := (z : Z) × ((j : J) → (G.demand z).Basis j)

/-- The local matrices read from a single parameter assignment. -/
def localMap {R : Type*} (κ : G.Entry → R) (z : Z) (t : G.Selector z) (j : J)
    (a : (G.demand z).Basis j) (b : (G.supply z t).Basis j) : R := κ ⟨z, t, j, a, b⟩

variable [Fintype J]

/-- Difference of the two sides of a base identity at one output coordinate. -/
noncomputable def equation (o : G.Output) : MvPolynomial G.Entry ℤ :=
  C ((G.demand o.1).coeff o.2) - ∑ t,
    applyLocal (G.localMap X o.1 t) (fun b ↦ C ((G.supply o.1 t).coeff b)) o.2

/-- Simultaneous vanishing of the integral equations. -/
def IsSolution {R : Type*} [CommRing R] (κ : G.Entry → R) : Prop :=
  ∀ o : G.Output, eval₂Hom (Int.castRingHom R) κ (G.equation o) = 0

/-- Evaluating a base equation contracts the actual local matrices over the
ring of the assignment. -/
theorem eval_equation {R : Type*} [CommRing R] (κ : G.Entry → R) (o : G.Output) :
    eval₂Hom (Int.castRingHom R) κ (G.equation o) =
      ((G.demand o.1).coeff o.2 : R) - ∑ t, applyLocal (G.localMap κ o.1 t)
        (fun b ↦ ((G.supply o.1 t).coeff b : R)) o.2 := by
  classical
  simp only [equation, applyLocal, localMap, map_sub, map_sum, map_mul, map_prod,
    eval₂Hom_X', eval₂Hom_C]
  rfl

/-- Specialization of all the equations is equivalent to all the ordinary sum
identities, as equalities of arrays in the original demand bases. -/
theorem solution_iff {R : Type*} [CommRing R] (κ : G.Entry → R) :
    G.IsSolution κ ↔ ∀ z, (fun a ↦ ((G.demand z).coeff a : R)) =
      ∑ t, applyLocal (G.localMap κ z t) (fun b ↦ ((G.supply z t).coeff b : R)) := by
  constructor
  · intro h z
    funext a
    simpa only [eval_equation, sub_eq_zero, Finset.sum_apply] using h ⟨z, a⟩
  · intro h o
    simpa only [eval_equation, sub_eq_zero, Finset.sum_apply] using congrFun (h o.1) o.2

end Data

section WireBases

variable {J Z W : Type*} {D S : Type} [Fintype D] [Fintype S] [Fintype W]
variable (a b : D → J) (c d : S → J) (z : Z → D → ℕ) (w : W → S → ℕ) (K h : ℕ)

/-- The fixed integral tensors for the selectors in the spectral comparison. -/
noncomputable def wireData : Data J Z where
  Selector _ := Fin K × (Fin h → W)
  finiteSelector _ := inferInstance
  demand i := wireNetwork a b (fun e ↦ Fin (2 ^ (h * z i e)))
  supply _ σ := wireNetwork c d (fun e ↦ Fin (2 ^ MotifBase.payload w σ.2 e))

variable [Fintype J]

/-- Specialization recovers the binary wire identities over the assignment's
ring. All their matrix indices are taken in the original wire bases. -/
theorem wire_solution_iff {R : Type*} [CommRing R]
    (κ : (wireData a b c d z w K h).Entry → R) :
    (wireData a b c d z w K h).IsSolution κ ↔ ∀ i,
      (wireNetwork (k := R) a b (fun e ↦ Fin (2 ^ (h * z i e)))).coeff =
        ∑ σ : Fin K × (Fin h → W), applyLocal
          (B := ((wireData a b c d z w K h).supply i σ).Basis)
          ((wireData a b c d z w K h).localMap κ i σ)
          (wireNetwork (k := R) c d (fun e ↦ Fin (2 ^ MotifBase.payload w σ.2 e))).coeff := by
  rw [Data.solution_iff]
  apply forall_congr' fun i ↦ ?_
  have hd := intCast_wireNetwork_coeff_fun R a b (fun e ↦ Fin (2 ^ (h * z i e)))
  have hs (σ : Fin K × (Fin h → W)) := intCast_wireNetwork_coeff_fun R c d
    (fun e ↦ Fin (2 ^ MotifBase.payload w σ.2 e))
  simp_rw [← hd, ← hs]
  rfl

end WireBases

end MotifParameters

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifLocalSelectors
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local selector checks inside wire tensors

The selector carried by each edge is read at its two incident parties. This
realizes the global selector sum as a contraction of one wire network, and
retains the payload on each individual edge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S R : Type*}

/-- Half-wire coordinates local to one party. -/
abbrev Half (G : Supply J E) (I : E → Type*) (j : J) :=
  ((e : E) → j = G.src e → I e) × ((e : E) → j = G.dst e → I e)

/-- Apply a separate coordinate transformation at each incident wire. -/
def mapHalf {I I' : E → Type*} (G : Supply J E) {j : J} (f : ∀ e, I e → I' e)
    (x : Half G I j) : Half G I' j :=
  (fun e h => f e (x.1 e h), fun e h => f e (x.2 e h))

theorem mapHalf_edgeAssignment {I I' : E → Type*} (G : Supply J E) (j : J)
    (f : ∀ e, I e → I' e) (x : ∀ e, I e) :
    mapHalf G f (edgeAssignment G.src G.dst x j) =
      edgeAssignment G.src G.dst (fun e => f e (x e)) j := rfl

/-- Read the chosen incident edge through its appropriate half-wire. -/
noncomputable def readAnchor (G : Supply J E) {I : E → Type*} (j : J) (x : Half G I j) :
    I (G.anchor j) := by
  classical
  exact if h : j = G.src (G.anchor j) then x.1 (G.anchor j) h else
    x.2 (G.anchor j) ((G.anchor_incident j).resolve_left (fun he => h he.symm)).symm

@[simp] theorem readAnchor_edgeAssignment (G : Supply J E) {I : E → Type*} (j : J)
    (x : ∀ e, I e) : readAnchor G j (edgeAssignment G.src G.dst x j) = x (G.anchor j) := by
  unfold readAnchor
  split <;> rfl

/-- A party checks that all of its incident edges carry its anchor selector. -/
def HalfAgrees (G : Supply J E) {I : E → Type*} (j : J) (x : Half G (fun e => S × I e) j) :
    Prop :=
  (∀ e (h : j = G.src e), (x.1 e h).1 = (readAnchor G j x).1) ∧
    (∀ e (h : j = G.dst e), (x.2 e h).1 = (readAnchor G j x).1)

@[simp] theorem halfAgrees_edgeAssignment (G : Supply J E) {I : E → Type*} (j : J)
    (x : ∀ e, S × I e) :
    HalfAgrees G j (edgeAssignment G.src G.dst x j) ↔ Agrees G (fun e => (x e).1) j := by
  unfold HalfAgrees Agrees
  rw [readAnchor_edgeAssignment]
  constructor
  · rintro ⟨h₁, h₂⟩ e (he | he)
    · exact h₁ e he.symm
    · exact h₂ e he.symm
  · intro h
    exact ⟨fun e he => h e (Or.inl he.symm), fun e he => h e (Or.inr he.symm)⟩

open scoped Classical in
/-- Carry selector and payload on every supply edge and use only the payload
in the original map after the selectors have been checked. -/
noncomputable def selectedMap [Zero R] {I : E → Type*} {C : J → Type*} (G : Supply J E)
    (L : ∀ (_ : S) (j : J), C j → Half G I j → R) (j : J)
    (c : C j) (x : Half G (fun e => S × I e) j) : R :=
  if HalfAgrees G j x then
    L (readAnchor G j x).1 j c (mapHalf G (fun _ => Prod.snd) x) else 0

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifPayload
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping repeated motif maps by the total edge payload

Theorem 6.1 uses one outer term for each total supply-width vector. The
wire on an edge contains a selector list and the concatenated fields for
the selected base maps. The coordinate arithmetic below is mixed-radix
binary concatenation in the order of the copies.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S C₀ : Type*} {C : J → Type*}

/-- A width-`b` wire coordinate, numbered by its binary word. -/
abbrev Word (b : ℕ) := Fin (2 ^ b)

/-- Mixed-radix decomposition into the fields for consecutive copies. -/
def unpackFields {u : ℕ} (w : Fin u → ℕ) : Word (∑ i, w i) ≃ ∀ i, Word (w i) :=
  (finCongr (Finset.prod_pow_eq_pow_sum Finset.univ w 2).symm).trans finPiFinEquiv.symm

/-- The payload occupies the low bits, with the list of selectors above it. -/
def wireFields (u bits v : ℕ) : Word (v + u * bits) ≃ (Fin u → Word bits) × Word v :=
  (((finFunctionFinEquiv.prodCongr (Equiv.refl (Word v))).trans finProdFinEquiv).trans
    (finCongr (show (2 ^ bits) ^ u * 2 ^ v = 2 ^ (v + u * bits) by
      rw [pow_add, Nat.mul_comm u bits, pow_mul, Nat.mul_comm]))).symm

/-- Each edge's accumulated payload width. -/
def totalWidth (w : S → E → ℕ) {u : ℕ} (θ : Fin u → S) (e : E) : ℕ := ∑ i, w (θ i) e

/-- The complete list of table lookups for a single party. Each copy selects
one base map and supplies its output and input coordinates. -/
abbrev EntryIndices (G : Supply J E) (C : J → Type*) (w : S → E → ℕ) (u : ℕ) (j : J) :=
  (i : Fin u) → Σ s : S, C j × Half G (fun e => Word (w s e)) j

/-- Split the payload only if its total width agrees on every supply edge. -/
noncomputable def payloadIndices (G : Supply J E) (w : S → E → ℕ) {u : ℕ} (v : E → ℕ)
    (θ : Fin u → S) (j : J) (c : Fin u → C j) (x : Half G (fun e => Word (v e)) j) :
    Option (EntryIndices G C w u j) := by
  classical
  exact if hv : v = totalWidth w θ then some (fun i =>
    ⟨θ i, c i, mapHalf G (fun e y =>
      unpackFields (fun l => w (θ l) e) (Fin.cast (congrArg (2 ^ ·) (congrFun hv e)) y) i) x⟩)
  else none

/-- Encode the selectors for all copies using the same fixed code table. -/
def sequenceCode {T : Type*} (code : S ↪ T) (u : ℕ) : (Fin u → S) ↪ (Fin u → T) where
  toFun θ := fun i => code (θ i)
  inj' _ _ h := funext fun i => code.injective (congrFun h i)

/-- Invalid tags reject the entry. Membership in the image can be checked
copy by copy against the fixed finite table. -/
noncomputable def tagIndices (G : Supply J E) (w : S → E → ℕ) {u bits : ℕ}
    (code : S ↪ Word bits) (v : E → ℕ) (tags : Fin u → Word bits) (j : J)
    (c : Fin u → C j) (x : Half G (fun e => Word (v e)) j) :
    Option (EntryIndices G C w u j) := by
  classical
  exact if ht : tags ∈ Set.range (sequenceCode code u) then
    payloadIndices G w v ht.choose j c x else none

/-- The scalar-independent evaluator description at a party, including all
checks on the selector copies, their validity and the supplied widths. -/
noncomputable def groupedIndices (G : Supply J E) (w : S → E → ℕ) {u bits : ℕ}
    (code : S ↪ Word bits) (v : E → ℕ) (j : J) (c : Fin u → C j)
    (x : Half G (fun e => Word (v e + u * bits)) j) : Option (EntryIndices G C w u j) := by
  classical
  let fields := mapHalf G (fun e => wireFields u bits (v e)) x
  exact if HalfAgrees G j fields then
    tagIndices G w code v (readAnchor G j fields).1 j c (mapHalf G (fun _ => Prod.snd) fields)
  else none

/-- Evaluate a successful list of base entries multiplicatively. Failed checks
produce the zero scalar in any commutative semiring. -/
def evalIndices {R : Type*} [CommMonoidWithZero R] {G : Supply J E} {w : S → E → ℕ}
    (L : ∀ s j, C j → Half G (fun e => Word (w s e)) j → R) (j : J) {u : ℕ}
    (x : Option (EntryIndices G C w u j)) : R :=
  x.elim 0 fun t => ∏ i, L (t i).1 j (t i).2.1 (t i).2.2

/-- The map in one term of the grouped motif identity. -/
noncomputable def groupedMap {R : Type*} [CommMonoidWithZero R] (G : Supply J E)
    (w : S → E → ℕ) (L : ∀ s j, C j → Half G (fun e => Word (w s e)) j → R)
    {u bits : ℕ} (code : S ↪ Word bits) (v : E → ℕ) (j : J) (c : Fin u → C j)
    (x : Half G (fun e => Word (v e + u * bits)) j) : R :=
  evalIndices L j (groupedIndices G w code v j c x)

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifPayloadIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Contraction of a single grouped payload

For a fixed global selector sequence, a matching payload width allows all
wire values to be split into independent fields for the repeated copies.
Summing over those fields factors into the product of the base contractions.
A mismatched width makes the local entry vanish at every party.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S R : Type*} {C : J → Type*}

/-- Regroup the edgewise fields into one complete wire assignment per copy. -/
def assignmentEquiv (w : S → E → ℕ) {u : ℕ} (θ : Fin u → S) :
    (∀ e, Word (totalWidth w θ e)) ≃ (∀ i, (e : E) → Word (w (θ i) e)) where
  toFun x i e := unpackFields (fun j ↦ w (θ j) e) (x e) i
  invFun y e := (unpackFields (fun j ↦ w (θ j) e)).symm (fun i ↦ y i e)
  left_inv x := funext fun e ↦ (unpackFields (fun j ↦ w (θ j) e)).symm_apply_apply (x e)
  right_inv y := funext fun i ↦ funext fun e ↦
    congrFun ((unpackFields (fun j ↦ w (θ j) e)).apply_symm_apply (fun j ↦ y j e)) i

open scoped Classical in
/-- A fixed global sequence contributes precisely the product of its local
base contractions to the one outer term indexed by its accumulated widths. -/
theorem sum_payload_indices [Fintype J] [Nonempty J] [Fintype E] [CommSemiring R]
    (G : Supply J E) (w : S → E → ℕ)
    (L : ∀ s j, C j → Half G (fun e ↦ Word (w s e)) j → R) {u : ℕ}
    (v : E → ℕ) (θ : Fin u → S) (c : ∀ j, Fin u → C j) :
    (∑ x : ∀ e, Word (v e), ∏ j, evalIndices L j
      (payloadIndices G w v θ j (c j) (edgeAssignment G.src G.dst x j))) =
      if v = totalWidth w θ then
        ∏ i, ∑ y : ∀ e, Word (w (θ i) e),
          ∏ j, L (θ i) j (c j i) (edgeAssignment G.src G.dst y j)
      else 0 := by
  classical
  by_cases hv : v = totalWidth w θ
  · subst v
    let f (i : Fin u) (y : ∀ e, Word (w (θ i) e)) (j : J) :=
      L (θ i) j (c j i) (edgeAssignment G.src G.dst y j)
    let e := assignmentEquiv w θ
    have entry (x : ∀ d, Word (totalWidth w θ d)) (j : J) :
        evalIndices L j (payloadIndices G w (totalWidth w θ) θ j (c j)
          (edgeAssignment G.src G.dst x j)) = ∏ i, f i (e x i) j := by
      simp [payloadIndices, evalIndices, f, e, assignmentEquiv, mapHalf_edgeAssignment]
      rfl
    simp only [ite_true, if_true, eq_self]
    simp_rw [entry]
    change (∑ x, ∏ j, ∏ i, f i (e x i) j) = ∏ i, ∑ y, ∏ j, f i y j
    rw [Fintype.prod_sum]
    calc
      _ = ∑ x, ∏ i, ∏ j, f i (e x i) j := Finset.sum_congr rfl fun x _ ↦ Finset.prod_comm
      _ = _ := e.sum_comp (fun y ↦ ∏ i, ∏ j, f i (y i) j)
  · simp [payloadIndices, hv, evalIndices]

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifPowerExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The repeated motif identity as an ordinary sum over total widths

After copying a fixed base identity, choices of its summands form selector
lists. The supply edge payloads are grouped by their total width vector.
The selector and validity checks in the local maps count each admissible
list exactly once, as required by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifSelector

open WireTensor

variable {J E S R : Type*} [Fintype J] [Nonempty J] [Fintype E] [Fintype S] [CommSemiring R]
variable {C : J → Type*} (G : Supply J E) (w : S → E → ℕ)
variable (L : ∀ s j, C j → Half G (fun e => Word (w s e)) j → R)
variable {u bits : ℕ} (code : S ↪ Word bits)

open scoped Classical in
/-- The contribution of one selected base map after contracting its supply wires. -/
noncomputable def baseTerm (s : S) (d : ∀ j, C j) : R :=
  ∑ y : ∀ e, Word (w s e), ∏ j, L s j (d j) (edgeAssignment G.src G.dst y j)

open scoped Classical in
theorem sum_decoded_tags (v : E → ℕ) (c : ∀ j, Fin u → C j) :
    (∑ t : Fin u → Word bits, ∑ y : ∀ e, Word (v e),
        ∏ j, evalIndices L j (tagIndices G w code v t j (c j) (edgeAssignment G.src G.dst y j))) =
      ∑ θ : Fin u → S, ∑ y : ∀ e, Word (v e),
        ∏ j, evalIndices L j (payloadIndices G w v θ j (c j) (edgeAssignment G.src G.dst y j)) := by
  classical
  let e := sequenceCode code u
  let F (θ : Fin u → S) := ∑ y : ∀ i, Word (v i),
    ∏ j, evalIndices L j (payloadIndices G w v θ j (c j) (edgeAssignment G.src G.dst y j))
  let T (t : Fin u → Word bits) := ∑ y : ∀ i, Word (v i),
    ∏ j, evalIndices L j (tagIndices G w code v t j (c j) (edgeAssignment G.src G.dst y j))
  have valid (θ : Fin u → S) : T (e θ) = F θ := by
    simp [T, F, tagIndices, e]
  have invalid (t : Fin u → Word bits) (h : t ∉ Set.range e) : T t = 0 := by
    change ¬ ∃ θ, sequenceCode code u θ = t at h
    simp [T, tagIndices, h, evalIndices]
  change ∑ t, T t = ∑ θ, F θ
  symm
  apply Finset.sum_bij_ne_zero (fun θ _ _ => e θ) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ h => e.injective h) _ (fun θ _ _ => (valid θ).symm)
  intro t _ ht
  obtain ⟨θ, rfl⟩ : t ∈ Set.range e := by
    by_contra h
    exact ht (invalid t h)
  exact ⟨θ, Finset.mem_univ _, (valid θ) ▸ ht, rfl⟩

end MotifSelector

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_MotifConversion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Conversion of a fixed wire motif

Theorem 6.1 of *VP and VNP differ over every field* converts the spectral
inequality (6.1) into ordinary tensor identities. All scalar parameters and
their integer equations are chosen before the input widths. A local matrix
entry is represented independently of the coefficient ring by either failure
or the list of parameter indices whose product is the entry.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifConversion

open WireTensor MotifGrid MotifBlocks MotifSelector MotifDemandPadding

universe u v
variable {k : Type u} [Field k] {J : Type v} [Fintype J]
variable {D S : Type} [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- The integral demand and supply arrays used in the fixed polynomial equations. -/
noncomputable abbrev parameterData := MotifParameters.wireData a b P.src P.dst
  (B.grid.demandWidths B.multiple) (B.grid.supplyWidths B.multiple) B.copyCount B.power

/-- A base-identity selector, comprising a copy index and one supply-grid choice per
tensor-power factor. -/
abbrev Selector := Fin B.copyCount × (Fin B.power → B.grid.supplies)

/-- Supply widths of one selected copy of the base identity. -/
noncomputable def basePayload (σ : Selector B) : S → ℕ :=
  MotifBase.payload (B.grid.supplyWidths B.multiple) σ.2

/-- One fixed finite encoding of the base selectors, including invalid bit words. -/
noncomputable def selectorCode : Selector B ↪ Word B.selectorBits := by
  apply Classical.choice (Function.Embedding.nonempty_of_card_le ?_)
  simp only [Selector, Word, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe]
  exact
    MotifWidths.selector_capacity B.copyCount B.grid.supplies.card B.power

/-- Compute the block repetitions using integer arithmetic. -/
def repetitions (w : D → ℕ) : ℕ := MotifAdmission.copies p w B.scale

/-- The set of admitted outer supply payloads. Testing one supplied index uses
only the fixed integer mass coefficients, without enumerating this set. -/
noncomputable def outerIndices (w : D → ℕ) : Finset (S → ℕ) := by
  classical
  let u := repetitions B w
  let cap := MotifAdmission.payloadCap q u B.scale B.radius
  exact (Finset.univ.image (fun f : S → Fin (cap + 1) => fun e => (f e).val)).filter
    (fun v => MotifAdmission.admit q v u B.scale B.radius = true)

theorem mem_outerIndices_iff (hq : ∀ i, 0 < q i) (w : D → ℕ) (v : S → ℕ) :
    v ∈ outerIndices B w ↔ MotifAdmission.admit q v (repetitions B w) B.scale B.radius = true := by
  classical
  constructor
  · exact fun hv => (Finset.mem_filter.mp hv).2
  · intro hv
    let cap := MotifAdmission.payloadCap q (repetitions B w) B.scale B.radius
    let f : S → Fin (cap + 1) := fun i => ⟨v i, Nat.lt_succ_of_le
      (MotifAdmission.payload_le_cap q hq v _ _ _ hv i)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f), hv⟩

theorem sequence_mem_outerIndices (hq : ∀ i, 0 < q i) (w : D → ℕ)
    (θ : Fin (repetitions B w) → Selector B) :
    totalWidth (basePayload B) θ ∈ outerIndices B w := by
  rw [mem_outerIndices_iff B hq, MotifAdmission.admit_eq_true_iff q hq _ _ _ _ B.radius_pos.le]
  exact B.sequence_payload_le (fun i => Rat.cast_pos.mpr (hq i)) _ (fun i => (θ i).2)

/-- Total widths, including a complete selector list on each supply edge. -/
def supplyWidths (w : D → ℕ) (v : S → ℕ) (i : S) : ℕ := v i + repetitions B w * B.selectorBits

/-- Rounded demand grid point found by scanning the fixed table of grid points. -/
noncomputable def demandGrid (hp : ∀ i, 0 < p i) (w : D → ℕ) : B.grid.demands := by
  let table := B.grid.demands.toList
  let res := MotifAdmission.selectGrid p w table
  have hex := MotifAdmission.selectGrid_exists p hp B.grid w table
    (fun _ hz => Finset.mem_toList.mpr hz)
  have hs : res.isSome := Option.isSome_iff_exists.mpr hex
  have h := MotifAdmission.selectGrid_spec p hp w (Option.some_get hs).symm
  exact ⟨res.get hs, Finset.mem_toList.mp h.1⟩

theorem selectGrid_eq (hp : ∀ i, 0 < p i) (w : D → ℕ) :
    MotifAdmission.selectGrid p w B.grid.demands.toList = some (demandGrid B hp w).val :=
  (Option.some_get _).symm

/-- Demand width for edge `e` at grid point `z`, scaled by the block multiplier and tensor
power. -/
noncomputable abbrev baseDemand (z : B.grid.demands) (e : D) :=
  B.power * B.grid.demandWidths B.multiple z e

/-- An absent description evaluates to zero. A successful description evaluates
to one parameter per copy. -/
def evalEntry {Param A : Type*} [CommMonoidWithZero A] {n : ℕ} (κ : Param → A)
    (idx : Option (Fin n → Param)) : A := idx.elim 0 fun t => ∏ i, κ (t i)

end MotifConversion

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshCosts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost of each admitted expander-motif term

Apply the fixed block of Theorem 6.1 with unit mass on each internal tie
and mass `D / d₀` on each expander arc. A payload is admitted by its weighted
norm. Its wire carries both that payload and the common list of selectors.
The same padded widths are used in the actual slots for the energy bound and
the maximum-width bound.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.DegreeRefresh

open MotifBlocks MotifGrid MotifConversion

variable {D dH d₀ : ℕ} {k : Type*} [Field k]
variable {P : MotifSelector.Supply (Fin D) (Fin D × Fin dH)} {H H' : ℝ}

/-- Fixed motif block converting refresh tie wires into the specified supply on the port graph. -/
abbrev RefreshBlock (k : Type*) [Field k] (P : MotifSelector.Supply (Fin D) (Fin D × Fin dH))
    (d₀ : ℕ) (H H' : ℝ) :=
  FixedBlock k Refresh.tieSource Refresh.tieTarget P (realWidths Refresh.tieMass)
    (realWidths (Refresh.expanderMass d₀)) H H'

end Compression.DegreeRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Energy of the surviving wires in a shrinking step

Section 7.2 of *VP and VNP differ over every field* applies the six-party
identity separately at each motif, then chooses one layout for the entire
list of terms. The chosen layout retains at most half the total supply
energy. Subdivision into the graph's integral slots incurs the multiplicative
mass loss and a rounding error of at most one quarter per slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkEnergy

open SurvivingSlots

variable {M T : Type*} [Fintype M] [Fintype T]

/-- Energy in one of the two surviving supply groups, at actual mass `p*q`. -/
noncomputable def groupEnergy (p : ℝ) (q : T → ℝ) (w : M → Bool → T → ℕ) (layout : Bool) : ℝ :=
  ∑ m, ∑ e, (w m layout e : ℝ) ^ 2 / (p * q e)

/-- One deterministic choice of layout for the whole list. Equal costs retain
BC, BN, CN and DM (`false` in `SurvivingSlots`). -/
noncomputable def chosenLayout (p : ℝ) (q : T → ℝ) (w : M → Bool → T → ℕ) : Bool :=
  if groupEnergy p q w false ≤ groupEnergy p q w true then false else true

/-- Uniform mass of a single arc on a degree-`d` graph on `V`. -/
noncomputable def equalArcMass (V : Type*) [Fintype V] (d : ℕ) : ℝ :=
  1 / ((Fintype.card V : ℝ) * d)

end Compression.ShrinkEnergy

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateInput
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reindexing the actual input of a shrinking pass

The state network numbers an outgoing edge by a full site and a slot.
Appendix C writes the same edge in color, slot-label, tag and remaining-lane
coordinates. The following relabelling identifies both incident sites and
the entire payload of each directed edge, including parallel edges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

/-- Reassemble all lane fields of a packed input position. -/
def packingInputSites (V : Type) (a g : ℕ) :
    Position V (BitWord a) (BitWord (packingTagBits (2 ^ a))) (BitWord g) (2 * 2 ^ a + 1) ≃
      V × BitWord (packingLaneBits a g) where
  toFun p := (p.1.1, (packingFields a g).symm (p.2.1, p.2.2, p.1.2))
  invFun p :=
    let f := packingFields a g p.2
    ((p.1, f.2.2), f.1, f.2.1)
  left_inv := by rintro ⟨⟨v,j,l⟩,w,h⟩; simp
  right_inv := by rintro ⟨v,l⟩; simp

/-- Reassemble the outgoing edge in the original state network's site-first
numbering. The local slot index is retained at both ends. -/
def packingInputEdges (V : Type) (a g : ℕ) :
    Arc V (BitWord a) (BitWord (packingTagBits (2 ^ a))) (BitWord g) (2 ^ a) (2 * 2 ^ a + 1) ≃
      (V × BitWord (packingLaneBits a g)) × Fin (2 ^ a) where
  toFun e := (packingInputSites V a g (sourcePosition e), e.1.2)
  invFun e := packingArcEquiv V a g ((e.1.1, e.2), e.1.2)
  left_inv := by rintro ⟨⟨⟨v,j,l⟩,i⟩,w,h⟩; simp [packingInputSites, sourcePosition, packingArcEquiv]
  right_inv := by rintro ⟨⟨v,l⟩,i⟩; simp [packingInputSites, sourcePosition, packingArcEquiv]

namespace State

variable {a g : ℕ} (X : State a (packingLaneBits a g))

/-- Color and tag the base vertices in their stored numerical order. -/
abbrev packingData := orderedDyadicPacking X.slots X.baseIndex

/-- Old widths in the field order of the shrinking construction. -/
abbrev packingWidth :=
  X.width ∘ (packingArcEquiv X.Base a g).symm

/-- An isomorphism of the old wire tensor in the proof with the tensor of the
input state. On each word alphabet it is the identity. -/
noncomputable def packingInputIso :
    (X.packingData.oldWireNetwork X.packingWidth).Iso X.network where
  site := packingInputSites X.Base a g
  edge := packingInputEdges X.Base a g
  src _ := rfl
  dst e := by
    change Arc X.Base (BitWord a) (BitWord (packingTagBits (2 ^ a))) (BitWord g)
      (2 ^ a) (2 * 2 ^ a + 1) at e
    let A := packingArcEquiv X.Base a g
    have h := congrArg A.symm (orderedDyadicPacking_actual X.slots X.baseIndex (A.symm e))
    change A.symm (X.packingData.actual (A (A.symm e))) =
      A.symm (A (X.slots.actualTarget (A.symm e))) at h
    rw [A.apply_symm_apply, A.symm_apply_apply] at h
    change ((A.symm (X.packingData.actual e)).1.1,
      (A.symm (X.packingData.actual e)).2) = _
    rw [h]
    rfl
  payload _ := Equiv.refl _

/-- Transport an entire packed identity, including its local kernels, to the
actual input coordinates. Every output keeps its original numbering. -/
noncomputable def reindexPackingStep {R : Type*} [CommSemiring R]
    (s : Step R (X.packingData.oldWireNetwork X.packingWidth)) :
    Step R X.network :=
  s.reindexInput X.packingInputIso

end State
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotIdentifierOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer keys for the unweighted shrinking slots

Appendix C numbers surviving slots using their motif ID, surviving type
and subdivision. A lane-zero motif is recovered from the base and tag of
the original CD wire, its old outgoing slot, its color bits and its slot
coordinate. Packing these fields into integers gives an explicit order
with no dependence on widths, maps, or the unconsumed lane length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots

variable {V H Tag L : Type*} {d c N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Mixed-radix index of the source coordinates of the original CD wire,
suppressing its remaining lane, which is zero in a base representative. -/
def baseMotifIndex (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (m : P.BaseMotif) :
    Fin (N * (J * (d * (2 ^ c * d)))) :=
  let a := m.1.1
  finProdFinEquiv (vertices a.1.1.1, finProdFinEquiv (tags a.1.1.2.1,
    finProdFinEquiv (a.1.2, finProdFinEquiv (bitWordFinEquiv c a.2.1, P.slotLabel a.2.2))))

theorem baseMotifIndex_injective (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) :
    Function.Injective (P.baseMotifIndex vertices tags) := by
  rintro ⟨⟨⟨⟨⟨x, j, g⟩, i⟩, u, h⟩, hm⟩, hg⟩ ⟨⟨⟨⟨⟨x', j', g'⟩, i'⟩, u', h'⟩, hm'⟩, hg'⟩ eqn
  change g = 0 at hg
  change g' = 0 at hg'
  subst g
  subst g'
  simp only [baseMotifIndex, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at eqn
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eqn
  rfl

/-- Mixed-radix integer key for a role edge. Subdivision indices use the
sum of all four subdivision counts as their common radix. -/
def slotIdentifier (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (subdiv : Fin 4 → ℕ)
    (i : Id P.BaseMotif subdiv) :
    Fin (4 * ((N * (J * (d * (2 ^ c * d)))) * ∑ t, subdiv t)) :=
  let bound : subdiv i.1 ≤ ∑ t, subdiv t :=
    Finset.single_le_sum (fun t _ ↦ Nat.zero_le (subdiv t)) (Finset.mem_univ _)
  finProdFinEquiv (i.1, finProdFinEquiv
    (P.baseMotifIndex vertices tags i.2.1, Fin.castLE bound i.2.2))

theorem slotIdentifier_injective (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (subdiv : Fin 4 → ℕ) :
    Function.Injective (P.slotIdentifier vertices tags subdiv) := by
  rintro ⟨t, m, i⟩ ⟨t', m', i'⟩ h
  simp only [slotIdentifier, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, hm, hi⟩ := h
  obtain rfl := P.baseMotifIndex_injective vertices tags hm
  have hidx : i = i' := Fin.ext (congrArg (fun j : Fin (∑ t, subdiv t) ↦ j.val) hi)
  subst i'
  rfl

/-- Sorting the lane-zero IDs is ordinary integer sorting of their keys. -/
@[instance_reducible]
def slotIdentifierOrder (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (subdiv : Fin 4 → ℕ) :
    LinearOrder (Id P.BaseMotif subdiv) :=
  LinearOrder.lift' _ (P.slotIdentifier_injective vertices tags subdiv)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotBundleNumbering
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lane-independent combinatorial orders of the packed wires

For each base arc and source tag, order the old thick wires and the assigned
motifs at source-site lane zero. The order at every other lane is the transport
of that order. Thus the combinatorial identifiers used for Appendix E's scans
agree under translations even when the actual field widths vary by lane.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {V Tag L : Type*} {d : ℕ} [AddCommGroup L]

abbrev Port (V Tag L : Type*) (d : ℕ) := Site V Tag L × Fin d

/-- Preserve the bundle's base arc and tag while translating its remaining lane. -/
def translateBundle (b : Site V Tag L × Fin d) (g : L) : Site V Tag L × Fin d :=
  (translateSite b.1 g,b.2)

def zeroBundle (b : Port V Tag L d) : Port V Tag L d := ((b.1.1,b.1.2.1,0),b.2)

structure BundleAction (A : Type*) (port : A → Port V Tag L d) where
  move : A → L → A
  zero : ∀ a, move a 0 = a
  add : ∀ a g h, move (move a g) h = move a (g + h)
  port_move : ∀ a g, port (move a g) = translateBundle (port a) g

namespace BundleAction

variable {A : Type*} {port : A → Port V Tag L d} (S : BundleAction A port)

def zeroFiber (b : Port V Tag L d) :
    {a : A // port a = b} ≃ {a : A // port a = zeroBundle b} where
  toFun a := ⟨S.move a.1 (-b.1.2.2), by rw [S.port_move,a.2]; simp [translateBundle,translateSite,
    zeroBundle]⟩
  invFun a := ⟨S.move a.1 b.1.2.2, by rw [S.port_move,a.2]; simp [translateBundle,translateSite,
    zeroBundle]⟩
  left_inv a := Subtype.ext (by simp [S.add,S.zero])
  right_inv a := Subtype.ext (by simp [S.add,S.zero])

def numbering {n : ℕ} (initial : ∀ b, {a : A // port a = b} ≃ Fin n) (b : Port V Tag L d) :
    {a : A // port a = b} ≃ Fin n :=
  (S.zeroFiber b).trans (initial (zeroBundle b))

end BundleAction

namespace PackingData

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

def motifBundleAction : BundleAction P.Motif P.bundle where
  move := P.translateMotif
  zero := P.translateMotif_zero
  add := P.translateMotif_add
  port_move := P.bundle_translate

/-- Transport the chosen order of CD demands at lane zero to every bundle. -/
def laneBundleNumbering (initial : P.BundleNumbering) : P.BundleNumbering :=
  P.motifBundleAction.numbering initial

/-- The relative motif key distinguishes every old CD wire in a fixed bundle.
The role-A lane recovers the missing absolute coordinate from that bundle. -/
theorem motifFiberIndex_injective {N J : ℕ} (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)
    (b : Site V Tag L × Fin d) :
    Function.Injective (fun x : P.MotifFiber b ↦
      P.baseMotifIndex vertices tags (P.baseMotif x.1)) := by
  intro x y h
  apply Subtype.ext
  apply (P.roleLaneEquiv P.roleA P.roleA_translate).injective
  exact Prod.ext (P.baseMotifIndex_injective vertices tags h)
    (congrArg (fun t : Site V Tag L × Fin d ↦ t.1.2.2) (x.2.trans y.2.symm))

def keyNumbering {A : Type*} [Fintype A] {n q : ℕ} (key : A → Fin n)
    (hinj : Function.Injective key) (hcard : Fintype.card A = q) : A ≃ Fin q :=
  letI := LinearOrder.lift' key hinj
  (Fintype.orderIsoFinOfCardEq A hcard).symm.toEquiv

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

/-- Order the CD demands of each bundle by their relative integer keys. The
order at an arbitrary lane is the transport of the same lane-zero list. -/
def sortedBundleNumbering {N J : ℕ} (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J)
    (hc : 2 ≤ c) : P.BundleNumbering :=
  P.laneBundleNumbering fun b ↦ keyNumbering
    (fun x : P.MotifFiber b ↦ P.baseMotifIndex vertices tags (P.baseMotif x.1))
    (P.motifFiberIndex_injective vertices tags b) (P.card_motifs_bundle hc b)

end PackingData

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IncidenceMemory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Initial packed incidence memory for a formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM
open scoped Classical
noncomputable section

/-- The reserved size of each of the six column arrays, even when its active
entries are indexed only by base ports. -/
def rows (a g r : ℕ) := (2*(g+(r+2))-2+2)*2^g*2^a

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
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

/-- Read-only assignments in the straight-line source program. The native
two-bit immediates may be combined by arithmetic to build larger constants. -/
inductive RHS (r k : ℕ) where
  | literal (v : Word 2)
  | publicWord (i : Fin k)
  | state
  | copy (src : Fin r)
  | binary (op : BinaryOp) (lhs rhs : Fin r)
  | read (address : Fin r)

/-- One straight-line planner instruction that evaluates a read-only right-hand side and stores
its word in a specified register. -/
structure Assign (r k : ℕ) where
  /-- Register overwritten by this assignment before the next recipe line executes. -/
  dst : Fin r
  /-- Read-only operation that supplies the word assigned to the destination register. -/
  rhs : RHS r k

/-- Compute an assignment's word from the public operands, persistent state, external memory
and current registers. -/
def RHS.value (pub : Fin k → Word w) (s : Word w) (m : Memory w) (rs : Regs w r) :
    RHS r k → Word w
  | .literal v => Fin.ofNat _ v.val
  | .publicWord i => pub i
  | .state => s
  | .copy src => rs src
  | .binary op a b => op.eval (rs a) (rs b)
  | .read a => m (rs a).val

/-- The selected registers specify both the destination and the full padded row. -/
structure Recipe (r k g : ℕ) where
  /-- Straight-line assignments that compute the destination address and field values before
  any directory word is written. -/
  lines : List (Assign r k)
  /-- Register containing the address at which to write the first word of the directory row. -/
  dest : Fin r
  /-- Register containing the stage tag that selects the worker for this row. -/
  tag : Fin r
  /-- Register containing the cursor passed to the worker on its first call. -/
  start : Fin r
  /-- Register containing the exclusive stopping cursor for the worker's scan. -/
  stop : Fin r
  /-- Registers containing the worker's parameter words in their padded directory order. -/
  params : Fin g → Fin r

/-- Output registers in the order their contents are stored, starting with the tag and both
cursor bounds and ending with the parameter bank. -/
def Recipe.fields (R : Recipe r k g) := R.tag :: R.start :: R.stop :: List.ofFn R.params

def low (i : Fin r) := i.castAdd 2
def ptr (r : ℕ) := (0 : Fin 2).natAdd r
def one (r : ℕ) := (1 : Fin 2).natAdd r

def Assign.code (a : Assign r k) : Op (r+2) k := match a.rhs with
  | .literal v => .constant (low a.dst) v
  | .publicWord i => .publicWord (low a.dst) i
  | .state => .stateWord (low a.dst)
  | .copy i => .copy (low a.dst) (low i)
  | .binary op i j => .binary op (low a.dst) (low i) (low j)
  | .read i => .read (low a.dst) (low i)

def storeCode (i : Fin r) : List (Op (r+2) k) :=
  [.write (ptr r) (low i), .binary .add (ptr r) (ptr r) (one r)]

/-- Compile the assignments, write the fields to consecutive cells, and put the incoming state
plus one in the return register. -/
def Recipe.code (R : Recipe r k g) : List (Op (r+2) k) :=
  R.lines.map Assign.code ++ ([.copy (ptr r) (low R.dest), .constant (one r) 1] ++
    (R.fields.flatMap storeCode ++ [.stateWord (ptr r), .binary .add (ptr r) (ptr r) (one r)]))

/-- Native instruction template for publishing one recipe row and returning the advanced state. -/
def Recipe.table (R : Recipe r k g) := template R.code (ptr r)

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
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

/-- A word formula for planning a directory row from constants, the controller's five public
words, the current level pointer, memory loads and RAM binary operations. -/
inductive Expr where
  | lit (value : ℕ)
  | publicWord (index : Fin 5)
  | state
  | load (address : Expr)
  | binary (op : BinaryOp) (left right : Expr)

/-- Form the sum of two planner expressions using machine-word addition. -/
def Expr.add := Expr.binary .add
/-- Form the product of two planner expressions using machine-word multiplication. -/
def Expr.mul := Expr.binary .mul
/-- Subtract the second planner expression from the first at the machine's word width. -/
def Expr.sub := Expr.binary .sub
/-- Address expression for field offset `i` from the current level header, whose base is
carried in persistent state. -/
def Expr.headerAddress (i : ℕ) := Expr.state.add (.lit i)
/-- Load a level-header field at the given word offset from the current state pointer. -/
def Expr.header (i : ℕ) := Expr.load (Expr.headerAddress i)
/-- Address of the directory row to publish, computed as the directory base plus the stored
ordinal times the row width `g + 3`. -/
def Expr.rowBase (g : ℕ) := (Expr.publicWord 1).add ((Expr.load (.publicWord 2)).mul (.lit (g+3)))

/-- Parameters occupy a full catalog-width row, including any padding. -/
structure Phase (g : ℕ) where
  /-- Numeric worker tag written at the start of the directory row so the launcher can select
  the pass. -/
  tag : ℕ
  /-- Expression for the worker's first cursor, stored immediately after its tag. -/
  initial : Expr
  /-- Expression for the exclusive cursor bound at which the worker scan returns to the
  controller. -/
  stop : Expr
  /-- Expressions for the worker's public operands in directory order, including any padding to
  the catalog width. -/
  params : Fin g → Expr

def Phase.formulas (P : Phase g) : Fin (g+4) → Expr :=
  Fin.cons (.rowBase g) (Fin.cons (.lit P.tag) (Fin.cons P.initial (Fin.cons P.stop P.params)))

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaRow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of a consecutive row of computed descriptor fields

The finite program evaluates the destination and all field expressions against
entry memory before performing any store. The program works at every word width
and its instruction and probe counts depend only on the expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM RowRecipe

/-- A computed starting address and the consecutive words installed there. -/
structure FormulaRow (g : ℕ) where
  /-- Expression computing the destination address of the first word of the published row. -/
  dest : Expr
  /-- Expressions for the consecutive row words, evaluated against the entry memory before
  publication. -/
  fields : Fin (g+3) → Expr

namespace FormulaRow

variable {g w : ℕ} (R : FormulaRow g)

/-- Use the phase compiler's scratch allocation for exactly the requested
expressions. The extra phase prefix is omitted from the emitted assignments. -/
def carrier : Phase (g+4) := ⟨0, .lit 0, .lit 0, Fin.cons R.dest R.fields⟩

def paramIndex (j : Fin (g+4)) : Fin ((g+4)+4) := j.succ.succ.succ.succ

end FormulaRow

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorHeads
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the pointer words of a compressor level

After the scalar publisher has installed the current base count, degree and
lane count, a fixed burst writes the six incidence column heads and the heads
of all fixed-width record tables. The current row count comes from the current
header. The rectangular table capacity comes from the initial header, whose
base count times lane count gives the initial number of positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorHeads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

def loadAt (p : Fin 5) (j : ℕ) : Expr := .load ((Expr.publicWord p).add (.lit j))

def rowCount : Expr := ((loadAt 0 0).mul (loadAt 0 2)).mul (loadAt 0 1)

def capacity (F : Shape) : Expr := ((loadAt 1 0).mul (loadAt 1 2)).mul (.lit F.slots)

def firstColumn (F : Shape) : Expr := (Expr.publicWord 0).add (.lit (F.scalarFields+6+F.tables))

/-- The shape is compiled into the worker. Public words zero and one hold
the current level header address and the level-zero header address. -/
def publisher (F : Shape) : FormulaRow (F.tables + 3) where
  dest := (Expr.publicWord 0).add (.lit F.scalarFields)
  fields j := if j.val < 6 then (firstColumn F).add ((Expr.lit j.val).mul rowCount)
    else ((firstColumn F).add ((Expr.lit 6).mul (capacity F))).add
      ((Expr.lit (j.val-6)).mul ((capacity F).mul (.lit F.fields)))

end CompressorRecords.DescriptorHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotSubdivision
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The subdivision counts in degree regularization

In §7.2 of *VP and VNP differ over every field*, an old wire has mass
`p` and a new slot has mass `p * K * d / d'`. Thus the floor count depends
only on the degrees, the packing ratio and the supply type's relative mass.
The same degree threshold works for every position count and every term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.SlotSubdivision

/-- Number of regularized slots for one surviving supply edge. -/
noncomputable def count (K d d' : ℕ) (q : ℝ) : ℕ := ⌊(d' : ℝ) * q / (K * d)⌋₊

end Compression.SlotSubdivision

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkMotifGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The six-party motif for the shrinking step

The parties are A, B, C, D, M, N in that order. Each supply edge carries
a layout bit recording the layout in which it survives, and a type from
zero to three. These are the same labels as in `SurvivingSlots`.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

/-- The two demands in the order AB, CD. -/
def demandSource : Bool → Fin 6 | false => 0 | true => 2

/-- Target party of each demand edge, B for the AB demand and D for the CD demand. -/
def demandTarget : Bool → Fin 6 | false => 1 | true => 3

/-- The source party for each of BC, BN, CN, DM and AC, AM, CM, DN. -/
def supplySource : Bool × Fin 4 → Fin 6
  | (l, 0) | (l, 1) => if l then 0 else 1
  | (_, 2) => 2
  | (_, 3) => 3

/-- The target party in the same two supply groups. -/
def supplyTarget : Bool × Fin 4 → Fin 6
  | (_, 0) => 2
  | (l, 1) | (l, 2) => if l then 4 else 5
  | (l, 3) => if l then 5 else 4

def adjacent (x y : Fin 6) : Prop := ∃ e,
  (supplySource e = x ∧ supplyTarget e = y) ∨ (supplySource e = y ∧ supplyTarget e = x)

theorem path_to_center (x : Fin 6) : Relation.ReflTransGen adjacent x 2 := by
  fin_cases x
  · exact .single ⟨(true,0), Or.inl ⟨rfl,rfl⟩⟩
  · exact .single ⟨(false,0), Or.inl ⟨rfl,rfl⟩⟩
  · exact .refl
  · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single
      (r := adjacent) (b := 4) ⟨(false,3), Or.inl ⟨rfl,rfl⟩⟩) ⟨(true,2), Or.inr ⟨rfl,rfl⟩⟩
  · exact .single ⟨(true,2), Or.inr ⟨rfl,rfl⟩⟩
  · exact .single ⟨(false,2), Or.inr ⟨rfl,rfl⟩⟩

/-- Connected supply graph with one incident edge at every party for reading selectors. -/
def supply : MotifSelector.Supply (Fin 6) (Bool × Fin 4) where
  src := supplySource
  dst := supplyTarget
  anchor := ![(true,0), (false,0), (true,0), (false,3), (true,2), (false,2)]
  anchor_incident j := by fin_cases j <;> decide
  connected x y := by
    have hsym (i j : Fin 6) (h : adjacent j i) : adjacent i j := by
      obtain ⟨e, he⟩ := h
      exact ⟨e, he.symm⟩
    exact (path_to_center x).trans ((path_to_center y).swap.mono hsym 2 y)

/-- Relative masses of AB and CD. -/
def demandMass : Bool → ℚ | false => 1 / 3 | true => 1

/-- Relative masses in each group of Lemma 6.2. -/
def relativeMass : Fin 4 → ℚ := ![8 / 31, 4 / 31, 40 / 93, 16 / 31]

/-- Relative supply-edge mass indexed by edge type, using the same four masses in each layout. -/
def supplyMass (e : Bool × Fin 4) : ℚ := relativeMass e.2

theorem demandMass_pos (i : Bool) : 0 < demandMass i := by
  cases i <;> norm_num [demandMass]

theorem relativeMass_pos (e : Fin 4) : 0 < relativeMass e := by
  fin_cases e <;> (first | (simp [relativeMass]; all_goals first | (norm_num [relativeMass]; done) | rfl | decide) | (norm_num [relativeMass]; done) | norm_num [relativeMass])

theorem supplyMass_pos (e : Bool × Fin 4) : 0 < supplyMass e := relativeMass_pos e.2

end Compression.ShrinkMotif

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Additivity under subparty normalization

The direct-sum expansion on a subset of parties in Lemma 2.3 of *VP and VNP
differ over every field* has `m + 1` binomial groups. Bounding each group by
the whole expansion and the whole expansion by the sum of group values
suffices to recover exact additivity after normalizing by the diagonal
exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The number of binomial groups has exponential growth rate one. -/
theorem tendsto_binomialGroupCount_root :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have lim := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, one_div] using lim

/-- A factor `m + 1` in a comparison of all powers disappears in the growth rate. -/
theorem le_of_binomialGroupCount_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m → x ^ m ≤ ((m : ℝ) + 1) * y ^ m) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹ * y) atTop (𝓝 y) := by
    simpa only [one_mul] using tendsto_binomialGroupCount_root.mul_const y
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have := Real.rpow_le_rpow (pow_nonneg hx m) (h m hm) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  simpa only [Real.mul_rpow (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg hy m),
    Real.pow_rpow_inv_natCast hx hm.ne', Real.pow_rpow_inv_natCast hy hm.ne'] using this

/-- Lemma 2.3's binomial-group bounds imply additivity of the normalized
value. `h` is the positive exponent of the embedded local diagonal, `a` and
`b` are the normalized values of two tensors, and `z` is the normalized
value of their direct sum. -/
theorem normalizedAdditivity_of_binomialBounds {a b z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 < h)
    (group_le : ∀ m j : ℕ, 0 < m → j ≤ m →
      (a ^ j * b ^ (m - j) * m.choose j) ^ h ≤ (z ^ m) ^ h)
    (expansion_le : ∀ m : ℕ, 0 < m → (z ^ m) ^ h ≤
      ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * m.choose j) ^ h) :
    z = a + b := by
  let A (m j : ℕ) := a ^ j * b ^ (m - j) * m.choose j
  have hA (m j : ℕ) : 0 ≤ A m j := by dsimp [A] <;> positivity
  have sumA (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A m j = (a + b)^m := (add_pow a b m).symm
  have constSum (m : ℕ) (c : ℝ) :
      ∑ _j ∈ Finset.range (m + 1), c = ((m : ℝ) + 1) * c := by simp
  apply le_antisymm
  · apply (Real.rpow_le_rpow_iff hz (add_nonneg ha hb) hh).mp
    apply le_of_binomialGroupCount_pow_le (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
    intro m hm
    calc
      (z ^ h) ^ m = (z ^ m) ^ h := by
        rw [← Real.rpow_natCast_mul hz, mul_comm (m : ℝ), Real.rpow_mul_natCast hz]
      _ ≤ ∑ j ∈ Finset.range (m + 1), A m j ^ h := expansion_le m hm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ((a + b)^m) ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.rpow_le_rpow (hA m j) _ hh.le
        rw [← sumA m]
        exact Finset.single_le_sum (fun k _ ↦ hA m k) hj
      _ = ((m : ℝ) + 1) * ((a + b) ^ h) ^ m := by
        rw [constSum, ← Real.rpow_natCast_mul (add_nonneg ha hb), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (add_nonneg ha hb)]
  · apply le_of_binomialGroupCount_pow_le (add_nonneg ha hb) hz
    intro m hm
    rw [← sumA, ← constSum]
    apply Finset.sum_le_sum
    intro j hj
    exact (Real.rpow_le_rpow_iff (hA m j) (pow_nonneg hz _) hh).mp
      (group_le m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem subadditive_sum_le {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {ι : Type*} (s : Finset ι) (t : ι → S) :
    f (∑ i ∈ s, t i) ≤ ∑ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The numerical bounds of Lemma 2.3 follow from the semiring binomial
expansion. The embedded tensor value is multiplicative, subadditive on
direct sums, and monotone under projection onto either direct summand. -/
theorem normalized_multiplicative_value_add {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsummand : ∀ x y, f x ≤ f (x + y))
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {h : ℝ} (hh : 0 < h)
    (hdiag : ∀ n : ℕ, f n = (n : ℝ) ^ h) (x y : S) :
    f (x + y) ^ h⁻¹ = f x ^ h⁻¹ + f y ^ h⁻¹ := by
  let term (m j : ℕ) := x ^ j * y ^ (m - j) * m.choose j
  have hx := hf x
  have hy := hf y
  have groupValue (m j : ℕ) :
      ((f x ^ h⁻¹) ^ j * (f y ^ h⁻¹) ^ (m - j) * m.choose j) ^ h = f (term m j) := by
    dsimp only [term]
    rw [map_mul, map_mul, map_pow, map_pow, hdiag]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_mul (hf x), ← Real.rpow_mul (hf y)]
    have cancel (n : ℕ) : h⁻¹ * ((n : ℝ) * h) = n := by field_simp
    rw [cancel, cancel, Real.rpow_natCast, Real.rpow_natCast]
  have totalValue (m : ℕ) : ((f (x + y) ^ h⁻¹) ^ m) ^ h = f ((x + y) ^ m) := by
    rw [map_pow, ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _), ← Real.rpow_mul (hf _),
      show h⁻¹ * ((m : ℝ) * h) = m by field_simp, Real.rpow_natCast]
  apply normalizedAdditivity_of_binomialBounds (Real.rpow_nonneg (hf x) _)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (hf _) _) hh
  · intro m j _ hj
    rw [groupValue, totalValue, add_pow]
    change f (term m j) ≤ f (∑ i ∈ Finset.range (m + 1), term m i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact hsummand _ _
  · intro m _
    simp only [groupValue, totalValue, add_pow]
    exact subadditive_sum_le f hadd _ _

end Spectral

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SubpartyEmbedding
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trivial legs outside a subset of parties

Section 2.2 of *VP and VNP differ over every field* restricts a spectral
point to a smaller party set, with a one-dimensional leg at every remaining
party. The embedding preserves products and restrictions. The embedded
direct sum is a restriction of the full-party direct sum.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

namespace WireTensor

variable {k : Type u} {I : Type v} {O : Type w}

/-- Extend a tensor to the disjoint union of its parties with a new set, giving each new party
a one-dimensional leg. -/
def trivialExtension (O : Type w) (T : Tensor.{u, v, 0} k I) :
    Tensor.{u, max v w, 0} k (I ⊕ O) where
  Basis
    | .inl i => T.Basis i
    | .inr _ => PUnit
  finiteBasis
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  coeff x := T.coeff (fun i ↦ x (.inl i))

def extendTuple (T : Tensor.{u, v, 0} k I) (x : ∀ i, T.Basis i) :
    (j : I ⊕ O) → (trivialExtension O T).Basis j
  | .inl i => x i
  | .inr _ => .unit

def tupleEquiv (T : Tensor.{u, v, 0} k I) :
    ((j : I ⊕ O) → (trivialExtension O T).Basis j) ≃ ((i : I) → T.Basis i) where
  toFun x i := x (.inl i)
  invFun := extendTuple T
  left_inv x := by
    funext j
    cases j with
    | inl i => rfl
    | inr o => exact Subsingleton.elim (α := PUnit) _ _
  right_inv _ := rfl

variable [Fintype I] [Fintype O] [Field k]

/-- Local maps supported on the old parties act on the original tensor. -/
theorem applyLocal_trivialExtension (T : Tensor.{u, v, 0} k I) {C : I ⊕ O → Type}
    (L : ∀ j, C j → (trivialExtension O T).Basis j → k)
    (hout : ∀ (o : O) c b, L (.inr o) c b = 1) (c : ∀ j, C j) :
    applyLocal L (trivialExtension O T).coeff c =
      applyLocal (fun i ↦ L (.inl i)) T.coeff (fun i ↦ c (.inl i)) := by
  classical
  let : DecidableEq (I ⊕ O) := Classical.decEq _
  unfold applyLocal
  apply Fintype.sum_equiv (tupleEquiv T)
  intro x
  rw [Fintype.prod_sum_type]
  simp [hout, tupleEquiv, trivialExtension]
  rfl

/-- Local restrictions extend to the larger set of parties. -/
theorem trivialExtension_restricts {T U : Tensor.{u, v, 0} k I} (h : Restricts T U) :
    Restricts (trivialExtension O T) (trivialExtension O U) := by
  obtain ⟨L, hL⟩ := h
  let K : ∀ j, (trivialExtension O U).Basis j → (trivialExtension O T).Basis j → k :=
    fun j ↦ match j with
    | .inl i => L i
    | .inr _ => fun _ _ ↦ 1
  refine ⟨K, ?_⟩
  funext c
  exact (applyLocal_trivialExtension T K (fun _ _ _ ↦ rfl) c).trans (congrFun hL _)

/-- Extension commutes with the tensor product after identifying singleton factors. -/
theorem trivialExtension_product (T U : Tensor.{u, v, 0} k I) :
    Restricts (trivialExtension O (tensorProduct T U))
      (tensorProduct (trivialExtension O T) (trivialExtension O U)) ∧
    Restricts (tensorProduct (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (tensorProduct T U)) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.prodPUnit PUnit)
  intro c
  rfl

theorem trivialExtension_unit :
    Restricts (trivialExtension O (unit (k := k) (J := I))) (unit.{u, max v w, 0}) ∧
    Restricts (unit.{u, max v w, 0}) (trivialExtension O (unit (k := k) (J := I))) := by
  apply restricts_of_reindex (fun j ↦ match j with
    | .inl _ => Equiv.refl _
    | .inr _ => Equiv.refl _)
  intro c
  rfl

/-- Merging the two singleton blocks at each outside party produces the
embedded direct sum on the old parties. -/
theorem trivialExtension_directSum (T U : Tensor.{u, v, 0} k I) :
    Restricts (directSum (trivialExtension O T) (trivialExtension O U))
      (trivialExtension O (directSum T U)) := by
  classical
  let L : ∀ j, (trivialExtension O (directSum T U)).Basis j →
      ((trivialExtension O T).Basis j ⊕ (trivialExtension O U).Basis j) → k :=
    fun j ↦ match j with
    | .inl _ => fun c b ↦ if c = b then 1 else 0
    | .inr _ => fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  refine (applyLocal_directSum (trivialExtension O T) (trivialExtension O U) L).trans ?_
  funext c
  rw [Pi.add_apply, applyLocal_trivialExtension T _ (fun _ _ _ ↦ rfl),
    applyLocal_trivialExtension U _ (fun _ _ _ ↦ rfl)]
  simp only [L, trivialExtension, directSum, Pi.add_apply]
  congr 1 <;> congr 2 <;> funext i c b <;> split_ifs with hb <;> simp [hb]

end WireTensor

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SubpartyNormalization
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_le_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing a spectral point on fewer parties

Lemma 2.3 of *VP and VNP differ over every field* embeds tensors on the used
parties by trivial legs outside them. Raising the old values to the reciprocal
of the embedded diagonal exponent makes their direct sums additive and thus
defines a spectral point on the smaller set.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v w

open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {I : Type v} {O : Type w} [Field k] [Fintype I] [Nonempty I]
  [Fintype O] (F : SpectralPoint k (I ⊕ O))

/-- The old value on trivial extensions descends to the restriction classes
on the smaller party set. -/
noncomputable def embeddedValue : RestrictionClass k I →*₀ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.value (trivialExtension O T) : ℝ))
    (fun _ _ h ↦ congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) <| F.value_eq_of_mutual
      ⟨trivialExtension_restricts h.1, trivialExtension_restricts h.2⟩)
  map_one' := by
    change (F.value (trivialExtension O unit) : ℝ) = 1
    rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.coe_one]
  map_zero' := by
    change (F.value (trivialExtension O (diagonal (Fin 0))) : ℝ) = 0
    rw [F.value_zero, NNReal.coe_zero]
    funext c
    simp [trivialExtension, diagonal]
  map_mul' a b := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective a
    obtain ⟨U, rfl⟩ := ofTensor_surjective b
    change (F.value (trivialExtension O (tensorProduct T U)) : ℝ) =
      (F.value (trivialExtension O T) : ℝ) * (F.value (trivialExtension O U) : ℝ)
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.coe_mul]

@[simp] theorem embeddedValue_ofTensor (T : Tensor.{u, v, 0} k I) :
    F.embeddedValue (ofTensor T) = F.value (trivialExtension O T) := rfl

theorem embeddedValue_nonneg (x : RestrictionClass k I) : 0 ≤ F.embeddedValue x := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  exact (F.value _).coe_nonneg

theorem embeddedValue_summand (x y : RestrictionClass k I) :
    F.embeddedValue x ≤ F.embeddedValue (x + y) := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact F.monotone (trivialExtension_restricts (directSum_restricts_left T U))

theorem embeddedValue_add_le (x y : RestrictionClass k I) :
    F.embeddedValue (x + y) ≤ F.embeddedValue x + F.embeddedValue y := by
  obtain ⟨T, rfl⟩ := ofTensor_surjective x
  obtain ⟨U, rfl⟩ := ofTensor_surjective y
  exact_mod_cast (F.monotone (trivialExtension_directSum T U)).trans_eq (F.value_directSum _ _)

/-- Base-two logarithm of the value of the embedded two-dimensional diagonal. -/
noncomputable def subpartyExponent : ℝ := Real.log (F.embeddedValue 2) / Real.log 2

/-- The power law for local diagonal tensors on the used parties. -/
theorem embeddedValue_natCast {q : ℕ} (hq : 0 < q) :
    F.embeddedValue q = (q : ℝ) ^ F.subpartyExponent := by
  let g := F.embeddedValue.toMonoidHom.comp (Nat.castRingHom (RestrictionClass k I)).toMonoidHom
  have hg : Monotone g := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    change F.embeddedValue a ≤ F.embeddedValue (↑(a+c))
    simpa only [Nat.cast_add] using F.embeddedValue_summand a c
  exact monotone_dimension_power_law g hg hq

/-- The smaller-party spectral point, with the local diagonal normalized to
dimension. Its evaluations include every tensor supported on the used parties. -/
noncomputable def subpartyNormalization (hpos : 0 < F.subpartyExponent) : SpectralPoint k I where
  value T := F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹
  monotone h :=
    NNReal.rpow_le_rpow (F.monotone (trivialExtension_restricts h)) (inv_nonneg.mpr hpos.le)
  value_unit := by rw [F.value_eq_of_mutual trivialExtension_unit, F.value_unit, NNReal.one_rpow]
  value_zero T hT := by
    rw [F.value_zero, NNReal.zero_rpow (inv_pos.mpr hpos).ne']
    funext c
    exact congrFun hT _
  value_tensorProduct T U := by
    rw [F.value_eq_of_mutual (trivialExtension_product T U), F.value_tensorProduct, NNReal.mul_rpow]
  value_directSum T U := by
    apply NNReal.eq
    simp only [NNReal.coe_rpow, NNReal.coe_add]
    apply Spectral.normalized_multiplicative_value_add F.embeddedValue F.embeddedValue_nonneg
      F.embeddedValue_summand F.embeddedValue_add_le hpos _ (ofTensor T) (ofTensor U)
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hpos.ne']
    · exact F.embeddedValue_natCast hn

@[simp] theorem subpartyNormalization_value (hpos : 0 < F.subpartyExponent)
    (T : Tensor.{u, v, 0} k I) :
    (F.subpartyNormalization hpos).value T =
      F.value (trivialExtension O T) ^ F.subpartyExponent⁻¹ := rfl

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ContractionValue
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.coe_toSpectralPoint_value _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.embedOldClass_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofSpectralPoint_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_directSum _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_eq_zero_iff _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorPowerFin _root_.OAI.Computability.VPVNP.WireTensor.RestrictionClass.ofTensor_tensorProduct _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Supremum of spectral values of center contractions

In the proof of Theorem 2.4 of *VP and VNP differ over every field*, the
center contraction may use any covector, including on products of several
wires. Its supremal spectral value is monotone under local restrictions.
Direct sums separate into independent blocks, and an embedded old factor
can be evaluated separately.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

variable {k : Type u} {J : Type v} [Field k] [Fintype J] (F : SpectralPoint k J)

/-- Supremum over all covectors on the center, before acting at the old parties. -/
noncomputable def contractionValue (T : Tensor.{u,v,0} k (Option J)) : ℝ≥0 :=
  ⨆ ξ, F.value (contractCenter T ξ)

/-- A common bound for all contractions depends only on the dimensions at the old parties. -/
theorem contractionValues_bddAbove [Nonempty J] (T : Tensor.{u,v,0} k (Option J)) :
    BddAbove (Set.range (fun ξ ↦ F.value (contractCenter T ξ))) := by
  refine ⟨((∏ j : J, Fintype.card (T.Basis (some j)) : ℕ) : ℝ≥0), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact F.value_le_basis_product (contractCenter T ξ)

variable [Nonempty J]

theorem value_le_contractionValue (T : Tensor.{u,v,0} k (Option J)) (ξ : T.Basis none → k) :
    F.value (contractCenter T ξ) ≤ F.contractionValue T :=
  le_ciSup (F.contractionValues_bddAbove T) ξ

/-- A restriction can only decrease the supremal contraction value. -/
theorem contractionValue_mono {Y X : Tensor.{u,v,0} k (Option J)} (h : Restricts Y X) :
    F.contractionValue X ≤ F.contractionValue Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := contractCenter_restricts h ξ
  exact (F.monotone hη).trans (F.value_le_contractionValue Y η)

omit [Nonempty J] in
/-- Each contraction of a zero array is zero. -/
theorem contractionValue_zero (T : Tensor.{u,v,0} k (Option J)) (hT : T.coeff = 0) :
    F.contractionValue T = 0 := by
  apply le_antisymm _ bot_le
  apply ciSup_le
  intro ξ
  apply (F.value_zero _ ?_).le
  funext x
  simp [contractCenter, hT]

/-- The two blocks of the center admit independent covectors, so the
supremum of contractions is additive on direct sums. -/
theorem contractionValue_directSum (T U : Tensor.{u,v,0} k (Option J)) :
    F.contractionValue (directSum T U) = F.contractionValue T + F.contractionValue U := by
  apply le_antisymm
  · apply ciSup_le
    intro ξ
    rw [contractCenter_directSum, F.value_directSum]
    exact add_le_add (F.value_le_contractionValue T _) (F.value_le_contractionValue U _)
  · apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_add, contractionValue, NNReal.coe_iSup]
    apply ciSup_add_ciSup_le
    intro ξ η
    have h := F.value_le_contractionValue (directSum T U) (Sum.elim ξ η)
    rw [contractCenter_directSum T U (Sum.elim ξ η), F.value_directSum] at h
    change F.value (contractCenter T ξ) + F.value (contractCenter U η) ≤ F.contractionValue _ at h
    simpa only [contractionValue, NNReal.coe_iSup, NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ContractionClass
attribute [-simp] _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.embeddedValue_ofTensor _root_.OAI.Computability.VPVNP.WireTensor.SpectralPoint.subpartyNormalization_value _root_.OAI.Computability.VPVNP.WireTensor.coe_flatteningPoint_value _root_.OAI.Computability.VPVNP.WireTensor.flatteningRankHom_ofTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Center contractions on restriction classes

The supremal contraction value descends to the extended-party restriction
classes. Its additivity evaluates the copy multiplicities on both sides of
the comparison in Theorem 2.4. Multiplication by an embedded old tensor
can also be evaluated, even with an arbitrary covector on the other factor.
-/

namespace OAI
namespace Computability
namespace VPVNP

universe u v
open scoped NNReal

namespace WireTensor.SpectralPoint

open RestrictionClass

variable {k : Type u} {J : Type v} [Field k] [Fintype J] [Nonempty J] (F : SpectralPoint k J)

/-- Real-valued supremal contraction on classes, preserving finite direct sums. -/
noncomputable def contractionClassValue : RestrictionClass k (Option J) →+ ℝ where
  toFun := Quotient.lift (fun T ↦ (F.contractionValue T : ℝ)) (fun _ _ h ↦
    congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) (le_antisymm (F.contractionValue_mono h.2)
      (F.contractionValue_mono h.1)))
  map_zero' := by
    change (F.contractionValue (diagonal (Fin 0)) : ℝ) = 0
    rw [F.contractionValue_zero]
    · rfl
    · funext x
      exact Fin.elim0 (x none)
  map_add' x y := by
    obtain ⟨T, rfl⟩ := ofTensor_surjective x
    obtain ⟨U, rfl⟩ := ofTensor_surjective y
    change (F.contractionValue (directSum T U) : ℝ) = F.contractionValue T + F.contractionValue U
    rw [F.contractionValue_directSum, NNReal.coe_add]

@[simp] theorem contractionClassValue_ofTensor (T : Tensor.{u,v,0} k (Option J)) :
    F.contractionClassValue (ofTensor T) = (F.contractionValue T : ℝ) := rfl

end WireTensor.SpectralPoint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkMotif
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Converting the six-party demands over every field

The spectral CAT(0) inequality for this motif gives exact base identities
and the term energy estimate used to shrink a packed graph in Section 7.2.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

open WireTensor MotifGrid MotifBlocks MotifConversion

variable {k : Type*} [Field k]

/-- Width profile of a single motif. -/
def demandWidths (ab cd : ℕ) : Bool → ℕ | false => ab | true => cd

end Compression.ShrinkMotif

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PackedShrinkStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quadratic energy bound for the actual shrinking step

The degree threshold in Section 7.2 works for every packed graph with the
same old degree and number of color bits. Each list of admitted six-party
terms determines a single layout. With the paper's floor subdivisions, the
energy of its numbered outgoing arcs (including the zero-width dummies)
satisfies equation (7.2), with a constant independent of the old widths and
of the number of positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

/-- Parallel slots assigned to each of the four surviving supply types. -/
noncomputable def subdivisions (d c d' : ℕ) (e : Fin 4) : ℕ :=
  SlotSubdivision.count (2 ^ c * d) d d' (relativeMass e)

/-- The same integral subdivision profile is used on all motifs and all lanes. -/
structure Ready (d c d' : ℕ) (δ : ℝ) : Prop where
  degree_pos : 0 < d'
  count_pos : ∀ e, 0 < subdivisions d c d' e
  degree_budget : d * PackingData.pieceCount d c * ∑ e, subdivisions d c d' e ≤ d'
  mass : ∀ {p p' : ℝ}, 0 < p → p' = p * ((2 ^ c * d : ℕ) * (d : ℝ)) / d' →
    ∀ e, (1 - δ) * p * relativeMass e ≤ (subdivisions d c d' e : ℝ) * p'

end Compression.ShrinkMotif

namespace Compression.PackingData

open MotifGrid MotifBlocks MotifConversion ShrinkMotif ShrinkEnergy SurvivingSlots

variable {V H Tag L : Type} {d c d' : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {k : Type*} [Field k] {factor δ : ℝ}
variable (P : PackingData V H Tag L d c)
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (number : P.BundleNumbering) (old : Arc V H Tag L d c → ℕ)
variable (choice : ∀ m : P.Motif,
  ↥(outerIndices B (demandWidths (P.abWidth number old m) (old m.val))))

/-- All eight supply widths at each occurrence, for the selected term list. -/
noncomputable def termWidths (m : P.Motif) (l : Bool) (e : Fin 4) : ℕ :=
  supplyWidths B (demandWidths (P.abWidth number old m) (old m.val)) (choice m).val (l,e)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing one fixed compression block

Section 7.4 chooses the number of shrinking steps before their output
degrees. The refresh multiplier depends only on the common expander bound,
the expander degree and the fixed initial degree. Each subsequent power of
two can therefore be chosen large enough to represent the four supply masses,
and the last one can be an order of the common expander family.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SpectralGeometry

/-- An admissible strict version of the six-party squared-distance bound. -/
noncomputable def shrinkComparison : ℝ := 63 / 32

/-- The relative mass lost in replacing real weights by integral slots. -/
noncomputable def shrinkLoss : ℝ := 1 / 128

/-- Leading energy factor of a shrinking step with the chosen constants. -/
noncomputable def shrinkMultiplier : ℝ := shrinkComparison / (2 * (1 - shrinkLoss))

/-- A transition between exponents meets the mass and slot capacity bounds
of the actual regularized shrinking step. -/
abbrev AllowsShrink (a a' : ℕ) : Prop :=
  ShrinkMotif.Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ a') shrinkLoss

/-- The leading refresh factor (7.3), independent of the port count. -/
noncomputable def refreshMultiplier (d₀ dH : ℕ) (γ : ℝ) : ℝ :=
  d₀ + 2 * (2 * γ * d₀ / dH + 1)

/-- A fixed block of shrinking degrees followed by an expander refresh. -/
structure BlockSchedule (k : Type*) [Field k] where
  /-- Binary logarithm of the common expander degree used in the final refresh. -/
  expanderExponent : ℕ
  /-- Uniform Poincaré bound required of the port graph at the end of the block. -/
  poincare : ℝ
  poincare_pos : 0 < poincare
  /-- Number of shrinking substeps before the degree refresh. -/
  steps : ℕ
  steps_pos : 0 < steps
  /-- Base-two degree exponent at each boundary of the shrinking sequence, including its
  initial and final boundaries. -/
  degreeExponent : Fin (steps + 1) → ℕ
  initial : degreeExponent 0 = expanderExponent + 1
  shrink : ∀ i : Fin steps, AllowsShrink (degreeExponent i.castSucc) (degreeExponent i.succ)
  port_order : 2 ≤ 2 ^ degreeExponent (Fin.last steps)
  /-- Regular port graph on the final shrinking degree's ports, with degree fixed by
  `expanderExponent`. -/
  graph : RegularArcGraph (Fin (2 ^ degreeExponent (Fin.last steps))) (2 ^ expanderExponent)
  port_bound : Refresh.SpectralPortBound k graph poincare
  quarter : refreshMultiplier (2 ^ degreeExponent 0) (2 ^ expanderExponent) poincare *
    shrinkMultiplier ^ steps ≤ 1 / 4

variable {k : Type*} [Field k]

namespace BlockSchedule

variable (S : BlockSchedule k)

/-- Initial and final restored degree. -/
def baseDegree : ℕ := 2 ^ S.degreeExponent 0

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionTemplates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The fixed equations for one compressor block

The shrinking identities all use the same six-party template, independently
of the base degree. The degree refresh uses one template on the chosen
port graph. Tagging their parameter and equation indices gives a single
finite system over the integers, fixed before the input network or the
number of iterations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.BlockSchedule

open MotifBlocks MotifGrid MotifConversion

variable {k : Type*} [Field k] (S : BlockSchedule k)

/-- Comparison constant for the internal port demands, before the unit slack. -/
noncomputable def portComparison : ℝ := 2 * S.poincare * S.baseDegree / (2 ^ S.expanderExponent : ℕ)

/-- The expander as the connected supply motif for the fixed refresh graph. -/
noncomputable abbrev portSupply := Refresh.expanderSupply S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1

/-- The two families of base maps and all their widths. -/
structure Templates where
  /-- Fixed six-party block used for the local wire identity at each shrinking substep. -/
  shrink : FixedBlock k ShrinkMotif.demandSource ShrinkMotif.demandTarget ShrinkMotif.supply
    (realWidths ShrinkMotif.demandMass) (realWidths ShrinkMotif.supplyMass)
    (31 / 16) shrinkComparison
  /-- Fixed block implementing the refresh identity on the schedule's chosen port graph. -/
  refresh : DegreeRefresh.RefreshBlock k S.portSupply S.baseDegree
    S.portComparison (S.portComparison + 1)

namespace Templates

variable {S} (P : S.Templates)

/-- Parameter indices of the joint equation system, tagged by the shrinking or refresh block
they belong to. -/
abbrev Entry := (parameterData P.shrink).Entry ⊕ (parameterData P.refresh).Entry

/-- Output-equation indices of the joint system, tagged by which of the two fixed blocks
supplies the equation. -/
abbrev EquationIndex := (parameterData P.shrink).Output ⊕ (parameterData P.refresh).Output

/-- Distinct variable names for the two sets of integral equations. -/
noncomputable def equation (o : P.EquationIndex) : MvPolynomial P.Entry ℤ :=
  match o with
  | .inl z => MvPolynomial.rename Sum.inl ((parameterData P.shrink).equation z)
  | .inr z => MvPolynomial.rename Sum.inr ((parameterData P.refresh).equation z)

/-- Simultaneous vanishing of the fixed template equations in a coefficient ring. -/
def IsSolution {R : Type*} [CommRing R] (f : P.Entry → R) : Prop :=
  ∀ o, MvPolynomial.eval₂Hom (Int.castRingHom R) f (P.equation o) = 0

theorem solution_iff {R : Type*} [CommRing R] (f : P.Entry → R) :
    P.IsSolution f ↔ (parameterData P.shrink).IsSolution (f ∘ Sum.inl) ∧
      (parameterData P.refresh).IsSolution (f ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨fun o => by simpa only [equation, MvPolynomial.eval₂Hom_rename] using h (.inl o),
      fun o => by simpa only [equation, MvPolynomial.eval₂Hom_rename] using h (.inr o)⟩
  · rintro ⟨h₁, h₂⟩ (o | o)
    · exact (MvPolynomial.eval₂Hom_rename ..).trans (h₁ o)
    · exact (MvPolynomial.eval₂Hom_rename ..).trans (h₂ o)

end Templates
end Compression.BlockSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkSupplyReadout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a surviving motif word at its two packed sites

The subdivisions of a surviving wire occupy numbered outgoing arcs at its
source and numbered incoming arcs at its target. Each of the two packed
sites can reconstruct the original word from its own half-wire fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open SurvivingSlots ShrinkPayload NetworkKernel WireTensor

variable {V H Tag L : Type} {c d : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (layout : Bool) (subdiv : Fin 4 → ℕ)

/-- Numbering for the surviving subdivisions and cyclic padding slots. -/
abbrev ShrinkIndex (next : Equiv.Perm (V × Tag)) (d' pad : ℕ) :=
  SlotIndexing (V × Tag) (PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) L d'
    (paddedSource (endpoint (P.roleBase layout) (sourceRole layout)))
    (paddedTarget (endpoint (P.roleBase layout) (targetRole layout)) next)
    (paddedShift (P.roleDisplacement layout (sourceRole layout) (targetRole layout)))

variable [Fintype V] [Fintype Tag] [Fintype L] {d' pad : ℕ} {next : Equiv.Perm (V × Tag)}
variable (width : P.Motif → Fin 4 → ℕ) (I : P.ShrinkIndex layout subdiv next d' pad)

/-- The output word network on the numbered lifted arcs of a shrinking step. -/
noncomputable abbrev shrinkOutput : Network :=
  Refresh.actualWireGraph I.graph (P.shrinkSlotWidth layout subdiv width I.outgoing)

variable (hpos : ∀ t, 0 < subdiv t) (m : P.Motif) (t : Fin 4)

/-- Concatenate the genuine outgoing slices at the packed source role. -/
def localSurvivingSource
    (z : (P.shrinkOutput layout subdiv width I).Half
      (let s := P.survivingRole layout (sourceRole layout t) m; (packedBase s, s.2.2))) :
    Fin (width m t) → Bool :=
  (sliceWords (width m t) (subdiv t) (hpos t)).symm fun k ↦
    let i : Id P.Motif subdiv := ⟨t, m, k⟩
    let a := P.shrinkArcEquiv layout subdiv I.outgoing (.inl i)
    cast (congrArg (fun n ↦ Fin n → Bool)
      (P.shrinkSlotWidth_genuine layout subdiv width I.outgoing i))
      (z.1 a (P.shrinkArc_endpoints layout subdiv I i).1.symm)

/-- Concatenate the same genuine slices at the packed target role, reading
the incoming half of each arc with its actual lane translation. -/
def localSurvivingTarget
    (z : (P.shrinkOutput layout subdiv width I).Half
      (let s := P.survivingRole layout (targetRole layout t) m; (packedBase s, s.2.2))) :
    Fin (width m t) → Bool :=
  (sliceWords (width m t) (subdiv t) (hpos t)).symm fun k ↦
    let i : Id P.Motif subdiv := ⟨t, m, k⟩
    let a := P.shrinkArcEquiv layout subdiv I.outgoing (.inl i)
    cast (congrArg (fun n ↦ Fin n → Bool)
      (P.shrinkSlotWidth_genuine layout subdiv width I.outgoing i))
      (z.2 a (P.shrinkArc_endpoints layout subdiv I i).2.symm)

variable (x : (m : P.Motif) → (t : Fin 4) → Fin (width m t) → Bool)

/-- The local outgoing readout recovers the original motif word. -/
theorem localSurvivingSource_eval :
    let N := P.shrinkOutput layout subdiv width I
    P.localSurvivingSource layout subdiv width I hpos m t
      (edgeAssignment N.src N.dst (P.shrinkPayloadsEquiv layout subdiv width I.outgoing hpos x) _) =
      x m t := by
  apply (sliceWords (width m t) (subdiv t) (hpos t)).injective
  simp only [localSurvivingSource, Equiv.apply_symm_apply]
  funext k
  exact P.shrinkPayloadsEquiv_genuine layout subdiv width I.outgoing hpos x ⟨t, m, k⟩

/-- The local incoming readout recovers the same original motif word. -/
theorem localSurvivingTarget_eval :
    let N := P.shrinkOutput layout subdiv width I
    P.localSurvivingTarget layout subdiv width I hpos m t
      (edgeAssignment N.src N.dst (P.shrinkPayloadsEquiv layout subdiv width I.outgoing hpos x) _) =
      x m t := by
  apply (sliceWords (width m t) (subdiv t) (hpos t)).injective
  simp only [localSurvivingTarget, Equiv.apply_symm_apply]
  funext k
  exact P.shrinkPayloadsEquiv_genuine layout subdiv width I.outgoing hpos x ⟨t, m, k⟩

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStateOutput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The output state of a selected shrinking layout

The surviving output is already a directed regular lift over the old base
and the tag field. Its subdivisions supply the widths of the new numbered
arcs, including the zero widths on cyclic padding arcs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open PackingData SurvivingSlots ShrinkEnergy

variable {a b g pad : ℕ} (X : State a (packingLaneBits a g))
variable (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)

/-- The tag becomes part of the base, and only the unconsumed binary lane
field participates in the next lift. -/
noncomputable def shrinkOutputState : State b g where
  Base := X.Base × BitWord (packingTagBits (2 ^ a))
  baseFintype := inferInstance
  baseNonempty := inferInstance
  baseIndex := productIndex X.baseIndex (bitWordFinEquiv (packingTagBits (2 ^ a)))
  slots := I.graph
  width := X.packingData.shrinkSlotWidth layout subdiv width I.outgoing

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkConversion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six-party identities on the packed demand words

Section 7.2 applies one fixed instance of Theorem 6.1 to every AB/CD pair.
The independently supplied old half-wire words give the four terminal inputs
of the identity. Its outer index determines the supply widths, while one
shared value per supply edge is summed over inside the selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector MotifDemandPadding ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ)

/-- The widths of the AB and CD wires in the local identity. -/
abbrev shrinkDemandWidths (m : P.Motif) := demandWidths (P.abWidth number w m) (w m.val)

/-- Read the AB and CD words independently at both old endpoints. -/
def shrinkDemandArg (m : P.Motif) (x : ∀ u, (P.oldWireNetwork w).Half u) (j : Fin 6) :
    HalfBits demandSource demandTarget (P.shrinkDemandWidths number w m) j :=
  (fun e _ ↦ match e with
    | false => (RAMSerialization.wordBits _).symm
        (P.abWord hc hd number order w (P.outgoingWord w x) m)
    | true => (RAMSerialization.wordBits _).symm (P.cWord w x m),
   fun e _ ↦ match e with
    | false => (RAMSerialization.wordBits _).symm
        (P.abWord hc hd number order w (P.incomingWord w x) m)
    | true => (RAMSerialization.wordBits _).symm (P.dWord w x m))

variable {k : Type*} [Field k] {H' : ℝ}
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)

/-- The admissible outer indices in the local conversion of one demand. -/
noncomputable abbrev ShrinkChoice (m : P.Motif) :=
  ↥(outerIndices B (P.shrinkDemandWidths number w m))

/-- Supply width of an admitted local term. -/
noncomputable abbrev shrinkSupplyWidths (m : P.Motif) (i : P.ShrinkChoice number w B m) :=
  supplyWidths B (P.shrinkDemandWidths number w m) i.val

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkRoles
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placing the six parties in the two shrinking layouts

In the first layout C and M move to A, and N moves to D. In the second
layout C and N move to B, and M moves to D. Each absorbed edge has one
owner, while the endpoints of the other four edges agree with the roles of
the surviving slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SurvivingSlots

namespace ShrinkMotif

/-- Site role of A, B, C, D, M and N in each layout. -/
def partyRole (layout : Bool) : Fin 6 → PackedRole
  | 0 => .a
  | 1 => .b
  | 2 => if layout then .b else .a
  | 3 => .d
  | 4 => if layout then .d else .a
  | 5 => if layout then .b else .d

/-- Owner of the edge of this type from the absorbed group. -/
def internalRole (layout : Bool) (t : Fin 4) : PackedRole :=
  partyRole layout (supply.src (!layout,t))

theorem role_src_survives (l : Bool) (t : Fin 4) :
    partyRole l (supply.src (l,t)) = sourceRole l t :=
  (by decide : ∀ l t, partyRole l (supply.src (l,t)) = sourceRole l t) l t

theorem role_dst_survives (l : Bool) (t : Fin 4) :
    partyRole l (supply.dst (l,t)) = targetRole l t :=
  (by decide : ∀ l t, partyRole l (supply.dst (l,t)) = targetRole l t) l t

theorem role_src_absorbed (l : Bool) (t : Fin 4) :
    partyRole l (supply.src (!l,t)) = internalRole l t := rfl

theorem role_dst_absorbed (l : Bool) (t : Fin 4) :
    partyRole l (supply.dst (!l,t)) = internalRole l t :=
  (by decide : ∀ l t, partyRole l (supply.dst (!l,t)) = internalRole l t) l t

variable {M V k : Type*} [Fintype M] [Fintype V] [DecidableEq V] [CommMonoid k]

/-- All six-party factors resident at a site, with its equality proof available
when reading the factor's local arguments. -/
def partyProduct (site : M → Fin 6 → V) (v : V)
    (factor : ∀ m j, v = site m j → k) : k :=
  ∏ m, ∏ j, if h : v = site m j then factor m j h else 1

/-- Placing the factors at their resident sites preserves the full product. -/
theorem prod_partyProduct (site : M → Fin 6 → V) (factor : ∀ v m j, v = site m j → k) :
    (∏ v, partyProduct site v (factor v)) = ∏ m, ∏ j, factor (site m j) m j rfl := by
  unfold partyProduct
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro m _
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  exact Fintype.prod_dite_eq' _ _

end ShrinkMotif

/-- Site coordinates used in the new lifted graph, with the tag in its base. -/
def packedSiteEquiv {V Tag L : Type*} : Site V Tag L ≃ (V × Tag) × L :=
  (Equiv.prodAssoc V Tag L).symm

namespace PackingData

variable {V H Tag L : Type*} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- Placement of each whole old position on the new lifted graph. -/
def shrinkPlace (l : Bool) (u : Position V H Tag L c) : (V × Tag) × L :=
  packedSiteEquiv (P.placement l u)

/-- The six map matrices are assigned to three packed positions. -/
def shrinkPartySite (l : Bool) (m : P.Motif) (j : Fin 6) : (V × Tag) × L :=
  packedSiteEquiv (P.survivingRole l (ShrinkMotif.partyRole l j) m)

/-- Each absorbed supply edge is summed at the common site of its endpoints. -/
def shrinkInternalOwner (l : Bool) (e : P.Motif × Fin 4) : (V × Tag) × L :=
  packedSiteEquiv (P.survivingRole l (ShrinkMotif.internalRole l e.2) e.1)

theorem shrinkPartySite_C (l : Bool) (m : P.Motif) :
    P.shrinkPartySite l m 2 = P.shrinkPlace l (P.C m) := by
  cases l <;> simp [shrinkPartySite, shrinkPlace, ShrinkMotif.partyRole, survivingRole, roleMap]

end PackingData
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_SlotDemandLocal
attribute [-simp] _root_.OAI.Computability.VPVNP.Compression.PackingData.C_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.D_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.actual_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.assignedBundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_coe _root_.OAI.Computability.VPVNP.Compression.PackingData.baseMotif_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.bundle_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.motifLaneEquiv_symm_apply _root_.OAI.Computability.VPVNP.Compression.PackingData.placement_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleA_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleB_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.roleD_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.siteGraph_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.sourceLane_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.thick_translate _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_add _root_.OAI.Computability.VPVNP.Compression.PackingData.translateMotif_zero _root_.OAI.Computability.VPVNP.Compression.sourcePosition_translate _root_.OAI.Computability.VPVNP.Compression.translateArc_add _root_.OAI.Computability.VPVNP.Compression.translateArc_zero _root_.OAI.Computability.VPVNP.Compression.translateSite_add _root_.OAI.Computability.VPVNP.Compression.translateSite_zero _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the four demand words locally

The bit slices of an AB demand can contain pieces from several old wires.
Every outgoing old factor in those pieces lands at the single packed A site,
and every incoming factor lands at B. The unsplit CD words are read at the
new site of their respective old endpoint. This supplies the demand arguments
of the local map rows in equation (7.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)

/-- All thick source positions of a bundle are packed together at A. -/
theorem place_thick_source (layout : Bool) (a : P.ThickWire) :
    P.placement layout (sourcePosition a.1) = a.1.1.1 := by
  rw [placement, ite_eq_left a.2.1]
  rfl

/-- All thick destination positions of the same bundle are packed at B. -/
theorem place_thick_target (layout : Bool) (a : P.ThickWire) :
    P.placement layout (sourcePosition (P.actual a.1)) = (P.siteGraph.target a.1.1).1 := by
  rw [placement, ite_eq_left a.2.2]
  rfl

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ) (layout : Bool)

/-- Half-wire fields of all whole old vertices placed at a single new site. -/
abbrev PlacedHalf (s : Site V Tag L) :=
  NetworkKernel.Placed (P.placement layout) (P.oldWireNetwork w).Half s

/-- Extract the source half of the AB slice from the local inputs at A. -/
def localAWord (m : P.Motif) (x : P.PlacedHalf w layout (P.roleA m)) :
    Fin (P.abWidth number w m) → Bool := fun i ↦
  let z := P.demandBitEquiv hc hd number order w (P.bundle m) ⟨⟨m,rfl⟩,i⟩
  let h : P.roleA m = P.placement layout (sourcePosition z.1.1.1) :=
    (congrArg Prod.fst z.1.2.symm).trans (P.place_thick_source layout z.1.1).symm
  (x (sourcePosition z.1.1.1) h).1 z.1.1.1 rfl z.2

/-- Extract the destination half of the same slice from the inputs at B. -/
def localBWord (m : P.Motif) (x : P.PlacedHalf w layout (P.roleB m)) :
    Fin (P.abWidth number w m) → Bool := fun i ↦
  let z := P.demandBitEquiv hc hd number order w (P.bundle m) ⟨⟨m,rfl⟩,i⟩
  let h : P.roleB m = P.placement layout (sourcePosition (P.actual z.1.1.1)) :=
    (congrArg (fun b ↦ (P.siteGraph.target b).1) z.1.2.symm).trans
      (P.place_thick_target layout z.1.1).symm
  (x (sourcePosition (P.actual z.1.1.1)) h).2 z.1.1.1 rfl z.2

/-- Extract the CD half-wire at C, whichever original slot supplied it. -/
def localCWord (m : P.Motif) (x : P.PlacedHalf w layout (P.placement layout (P.C m))) :
    Fin (w m.1) → Bool :=
  if h : P.thick (sourcePosition m.1) then
    (x (sourcePosition (P.actual m.1)) (by simp [C,h])).2 m.1 rfl
  else (x (sourcePosition m.1) (by simp [C,h])).1 m.1 rfl

/-- Read the opposite CD half-wire at D's new position. -/
def localDWord (m : P.Motif) (x : P.PlacedHalf w layout (P.roleD layout m)) :
    Fin (w m.1) → Bool :=
  if h : P.thick (sourcePosition m.1) then
    (x (sourcePosition m.1) (by simp [roleD,D,h])).1 m.1 rfl
  else (x (sourcePosition (P.actual m.1)) (by simp [roleD,D,h])).2 m.1 rfl

@[simp] theorem localAWord_eval (m : P.Motif) (x : ∀ s, (P.oldWireNetwork w).Half s) :
    P.localAWord hc hd number order w layout m (fun u _ ↦ x u) =
      P.abWord hc hd number order w (P.outgoingWord w x) m := rfl

@[simp] theorem localBWord_eval (m : P.Motif) (x : ∀ s, (P.oldWireNetwork w).Half s) :
    P.localBWord hc hd number order w layout m (fun u _ ↦ x u) =
      P.abWord hc hd number order w (P.incomingWord w x) m := rfl

omit [DecidableEq V] [DecidableEq Tag] [DecidableEq L] in
@[simp] theorem localCWord_eval (m : P.Motif) (x : ∀ s, (P.oldWireNetwork w).Half s) :
    P.localCWord w layout m (fun u _ ↦ x u) = P.cWord w x m := by
  by_cases h : P.thick (sourcePosition m.1) <;> simp [localCWord,cWord,h] <;> rfl

omit [DecidableEq V] [DecidableEq Tag] [DecidableEq L] in
@[simp] theorem localDWord_eval (m : P.Motif) (x : ∀ s, (P.oldWireNetwork w).Half s) :
    P.localDWord w layout m (fun u _ ↦ x u) = P.dWord w x m := by
  by_cases h : P.thick (sourcePosition m.1) <;> simp [localDWord,dWord,h] <;> rfl

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkLocalMaps
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Demand rows of the six maps at their packed sites

A and B read their respective slices of the old bundle from whole vertex
factors placed at their sites. C and D read the two ends of their old wire,
including the reversal when its source is thick. The resulting matrix row
indices agree with the global demand indices used in the conversion identity.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open ShrinkMotif NetworkKernel MotifDemandPadding RAMSerialization

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ) (l : Bool)

/-- Use the coordinates of the old packed site to access its placed old factors. -/
def shrinkPlacedHalf (s : Site V Tag L) {v : (V × Tag) × L} (hv : v = packedSiteEquiv s)
    (x : Placed (P.shrinkPlace l) (P.oldWireNetwork w).Half v) :
    P.PlacedHalf w l s :=
  fun u h ↦ x u (hv.trans (congrArg packedSiteEquiv h))

/-- Each party reads only the demand coordinates located at its own site. -/
def shrinkLocalDemandArg (m : P.Motif) (j : Fin 6)
    (x : Placed (P.shrinkPlace l) (P.oldWireNetwork w).Half (P.shrinkPartySite l m j)) :
    HalfBits demandSource demandTarget (P.shrinkDemandWidths number w m) j := by
  constructor
  · intro e he
    subst j
    cases e with
    | false => exact (wordBits _).symm (P.localAWord hc hd number order w l m
        (P.shrinkPlacedHalf w l _ rfl x))
    | true => exact (wordBits _).symm (P.localCWord w l m
        (P.shrinkPlacedHalf w l _ (P.shrinkPartySite_C l m) x))
  · intro e he
    subst j
    cases e with
    | false => exact (wordBits _).symm (P.localBWord hc hd number order w l m
        (P.shrinkPlacedHalf w l _ rfl x))
    | true => exact (wordBits _).symm (P.localDWord w l m
        (P.shrinkPlacedHalf w l _ rfl x))

/-- On the restrictions of a global assignment, the local rows read precisely
the four demand words of the unplaced six-party identity. -/
theorem shrinkLocalDemandArg_eval (m : P.Motif) (j : Fin 6)
    (x : (u : (P.oldWireNetwork w).Site) → (P.oldWireNetwork w).Half u) :
    P.shrinkLocalDemandArg hc hd number order w l m j (fun u _ ↦ x u) =
      P.shrinkDemandArg hc hd number order w m x j := by
  apply Prod.ext
  · funext e he
    subst j
    cases e with
    | false => rfl
    | true => exact congrArg (wordBits _).symm (P.localCWord_eval w l m x)
  · funext e he
    subst j
    cases e with
    | false => rfl
    | true => exact congrArg (wordBits _).symm (P.localDWord_eval w l m x)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkSupplyLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a six-party supply map at its packed site

The four surviving wires are read from the contiguous slices incident at the
site. Each absorbed wire is read from the single internal index at its owner.
This reconstructs both endpoint columns of every map in the shrinking layout,
including when the half-wire indices on the output graph are independent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.ShrinkMotif

/-- Indices of the four absorbed wires of each motif. -/
abbrev internalLabel {M : Type} (width : M → Bool × Fin 4 → ℕ) (layout : Bool)
    (e : M × Fin 4) := Fin (2 ^ width e.1 (!layout,e.2))

/-- Read one of two dependent fields, according to its layout bit. -/
def layoutCases (F : Bool → Type*) :
    (l : Bool) → F l → F (!l) → (b : Bool) → F b
  | false, x, _, false => x
  | false, _, y, true => y
  | true, _, y, false => y
  | true, x, _, true => x

theorem layoutCases_active (F : Bool → Type*) (l : Bool) (x : F l) (y : F (!l)) :
    layoutCases F l x y l = x := by cases l <;> rfl

theorem layoutCases_absorbed (F : Bool → Type*) (l : Bool) (x : F l) (y : F (!l)) :
    layoutCases F l x y (!l) = y := by cases l <;> rfl

/-- Split all eight motif labels into the surviving words and the four
internally summed indices. -/
def splitSupply {M : Type} (width : M → Bool × Fin 4 → ℕ) (layout : Bool) :
    ((m : M) → (e : Bool × Fin 4) → Fin (2 ^ width m e)) ≃
      ((m : M) → (t : Fin 4) → Fin (width m (layout,t)) → Bool) ×
        ((e : M × Fin 4) → internalLabel width layout e) where
  toFun x := (fun m t ↦ RAMSerialization.wordBits _ (x m (layout,t)),
    fun e ↦ x e.1 (!layout,e.2))
  invFun z m e := layoutCases (fun l ↦ (t : Fin 4) → Fin (2 ^ width m (l,t))) layout
    (fun t ↦ (RAMSerialization.wordBits _).symm (z.1 m t)) (fun t ↦ z.2 (m,t)) e.1 e.2
  left_inv x := by
    funext m ⟨l,t⟩
    by_cases h : l = layout
    · subst l
      simp only [layoutCases_active, Equiv.symm_apply_apply]
    · rw [Bool.eq_not_of_ne h]
      simp only [layoutCases_absorbed]
  right_inv z := by
    apply Prod.ext
    · funext m t
      simp only [layoutCases_active, Equiv.apply_symm_apply]
    · funext e
      simp only [layoutCases_absorbed]

end Compression.ShrinkMotif

namespace Compression.PackingData

open ShrinkMotif SurvivingSlots NetworkKernel WireTensor

variable {V H Tag L : Type} {c d d' pad : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (layout : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Bool × Fin 4 → ℕ) {next : Equiv.Perm (V × Tag)}
variable (I : P.ShrinkIndex layout subdiv next d' pad) (hpos : ∀ t, 0 < subdiv t)
variable [Fintype V] [Fintype Tag] [Fintype L]

local notation "N" => P.shrinkOutput layout subdiv (fun m t ↦ width m (layout,t)) I

/-- Reindex a sum over all shared supply labels by one shared assignment
to the output graph and one shared index per absorbed edge. -/
noncomputable def shrinkAssignmentsEquiv :
    ((m : P.Motif) → (e : Bool × Fin 4) → Fin (2 ^ width m e)) ≃
      ((a : (N).Edge) → (N).Payload a) × ((e : P.Motif × Fin 4) → internalLabel width layout e) :=
  (splitSupply width layout).trans ((P.shrinkPayloadsEquiv layout subdiv
    (fun m t ↦ width m (layout,t)) I.outgoing hpos).prodCongr (Equiv.refl _))

variable (m : P.Motif) (j : Fin 6)

def readSupplyEnd (endParty : Bool × Fin 4 → Fin 6) (role : Fin 4 → PackedRole)
    (active : ∀ t, partyRole layout (endParty (layout,t)) = role t)
    (absorbed : ∀ t, partyRole layout (endParty (!layout,t)) = internalRole layout t)
    (readWord : (t : Fin 4) → (N).Half (packedSiteEquiv (P.survivingRole layout (role t) m)) →
      Fin (width m (layout,t)) → Bool)
    (h : Placed (P.shrinkInternalOwner layout) (internalLabel width layout) (P.shrinkPartySite layout m j))
    (z : (N).Half (P.shrinkPartySite layout m j)) (e : Bool × Fin 4) :
    j = endParty e → Fin (2 ^ width m e) :=
  layoutCases (fun l ↦ (t : Fin 4) → j = endParty (l,t) → Fin (2 ^ width m (l,t))) layout
    (fun t hj ↦
      let hs := congrArg (fun r ↦ packedSiteEquiv (P.survivingRole layout r m))
        ((congrArg (partyRole layout) hj).trans (active t))
      (RAMSerialization.wordBits _).symm (readWord t
        ⟨fun a ha ↦ z.1 a (hs.trans ha), fun a ha ↦ z.2 a (hs.trans ha)⟩))
    (fun t hj ↦ h (m,t) (congrArg (fun r ↦ packedSiteEquiv (P.survivingRole layout r m))
      ((congrArg (partyRole layout) hj).trans (absorbed t)))) e.1 e.2

/-- All columns of the supply basis at a party, using only half-wires
and absorbed indices available at that party's packed site. -/
noncomputable def shrinkLocalSupplyArg
    (h : Placed (P.shrinkInternalOwner layout) (internalLabel width layout) (P.shrinkPartySite layout m j))
    (z : (N).Half (P.shrinkPartySite layout m j)) :
    ((e : Bool × Fin 4) → j = supply.src e → Fin (2 ^ width m e)) ×
      ((e : Bool × Fin 4) → j = supply.dst e → Fin (2 ^ width m e)) :=
  ⟨P.readSupplyEnd layout subdiv width I m j supply.src (sourceRole layout)
    (role_src_survives layout) (role_src_absorbed layout)
    (P.localSurvivingSource layout subdiv _ I hpos m) h z,
   P.readSupplyEnd layout subdiv width I m j supply.dst (targetRole layout)
    (role_dst_survives layout) (role_dst_absorbed layout)
    (P.localSurvivingTarget layout subdiv _ I hpos m) h z⟩

theorem readSupplyEnd_eval (endParty : Bool × Fin 4 → Fin 6) (role : Fin 4 → PackedRole)
    (active : ∀ t, partyRole layout (endParty (layout,t)) = role t)
    (absorbed : ∀ t, partyRole layout (endParty (!layout,t)) = internalRole layout t)
    (readWord : (t : Fin 4) → (N).Half (packedSiteEquiv (P.survivingRole layout (role t) m)) →
      Fin (width m (layout,t)) → Bool)
    (x : (m : P.Motif) → (e : Bool × Fin 4) → Fin (2 ^ width m e)) (z : (a : (N).Edge) → (N).Payload a)
    (heval : ∀ t, readWord t (edgeAssignment (N).src (N).dst z _) =
      RAMSerialization.wordBits _ (x m (layout,t))) :
    P.readSupplyEnd layout subdiv width I m j endParty role active absorbed readWord
      (fun e _ ↦ x e.1 (!layout,e.2)) (edgeAssignment (N).src (N).dst z _) = fun e _ ↦ x m e := by
  funext ⟨l,t⟩ hj
  by_cases hl : l = layout
  · subst l
    simp only [readSupplyEnd, layoutCases_active]
    change (RAMSerialization.wordBits _).symm (readWord t (edgeAssignment (N).src (N).dst z _)) = _
    rw [heval, Equiv.symm_apply_apply]
  · have hl' := Bool.eq_not_of_ne hl
    subst l
    simp only [readSupplyEnd, layoutCases_absorbed]

/-- A shared assignment gives exactly the original motif column at every
party after slicing the surviving words and placing the absorbed indices. -/
theorem shrinkLocalSupplyArg_eval (x : (m : P.Motif) → (e : Bool × Fin 4) → Fin (2 ^ width m e)) :
    P.shrinkLocalSupplyArg layout subdiv width I hpos m j (fun e _ ↦ x e.1 (!layout,e.2))
      (edgeAssignment (N).src (N).dst (P.shrinkPayloadsEquiv layout subdiv _ I.outgoing hpos
        (fun m t ↦ RAMSerialization.wordBits _ (x m (layout,t)))) _) =
      edgeAssignment supply.src supply.dst (x m) j := by
  apply Prod.ext
  · exact P.readSupplyEnd_eval layout subdiv width I m j supply.src _
      (role_src_survives layout) (role_src_absorbed layout) _ x _
      (fun t ↦ P.localSurvivingSource_eval layout subdiv _ I hpos m t _)
  · exact P.readSupplyEnd_eval layout subdiv width I m j supply.dst _
      (role_dst_survives layout) (role_dst_absorbed layout) _ x _
      (fun t ↦ P.localSurvivingTarget_eval layout subdiv _ I hpos m t _)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkLayout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regrouping all six-party matrices at the sites of the shrinking step

For one choice of outer term at every motif, the layout uses one new
numbered wire per surviving subdivision. Each absorbed wire is internal
to a single site. The product of the six-party matrices agrees with the
product of the entries at the new sites for every original assignment.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open NetworkKernel WireTensor MotifDemandPadding ShrinkMotif

variable {V H Tag L : Type} {d c : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (hc : 2 ≤ c) (hd : 0 < d) (number : P.BundleNumbering) (order : P.ThickNumbering)
variable (w : Arc V H Tag L d c → ℕ) (l : Bool) (subdiv : Fin 4 → ℕ)
variable (width : P.Motif → Bool × Fin 4 → ℕ) {d' pad : ℕ} {next : Equiv.Perm (V × Tag)}
variable (I : P.ShrinkIndex l subdiv next d' pad) (hpos : ∀ t, 0 < subdiv t)
variable {R : Type*} [CommSemiring R]
variable (matrix : ∀ m j,
  HalfBits demandSource demandTarget (P.shrinkDemandWidths number w m) j →
  HalfBits supply.src supply.dst (width m) j → R)

/-- Layout of the selected six-party terms, including each absorbed word's
owner and the arguments available to every map at its site. -/
noncomputable def shrinkLayout : Layout R (P.oldWireNetwork w) where
  output := P.shrinkOutput l subdiv (fun m t ↦ width m (l,t)) I
  place := P.shrinkPlace l
  Internal := P.Motif × Fin 4
  internalFintype := inferInstance
  Label := ShrinkMotif.internalLabel width l
  labelFintype _ := inferInstance
  owner := P.shrinkInternalOwner l
  entry v a h z := partyProduct (P.shrinkPartySite l) v fun m j hv ↦
    matrix m j (P.shrinkLocalDemandArg hc hd number order w l m j (hv ▸ a))
      (P.shrinkLocalSupplyArg l subdiv width I hpos m j (hv ▸ h) (hv ▸ z))

/-- Regrouping the selected motif factors, the final hypothesis of
`Step.ofMotifProduct` for the actual padded output graph. -/
theorem shrinkLayout_group (x : (m : P.Motif) → (e : Bool × Fin 4) → Fin (2 ^ width m e))
    (a : ∀ u, (P.oldWireNetwork w).Half u) :
    let T := P.shrinkLayout hc hd number order w l subdiv width I hpos matrix
    let z := P.shrinkAssignmentsEquiv l subdiv width I hpos x
    (∏ m, ∏ j, matrix m j (P.shrinkDemandArg hc hd number order w m a j)
      (edgeAssignment supply.src supply.dst (x m) j)) =
      ∏ v, T.entry v (fun u _ ↦ a u) (fun e _ ↦ z.2 e)
        (edgeAssignment T.output.src T.output.dst z.1 v) := by
  let : DecidableEq (P.shrinkOutput l subdiv (fun m t ↦ width m (l,t)) I).Site :=
    inferInstanceAs (DecidableEq ((V × Tag) × L))
  dsimp only [shrinkLayout]
  erw [prod_partyProduct]
  apply Finset.prod_congr rfl
  intro m _
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  · exact (P.shrinkLocalDemandArg_eval hc hd number order w l m j a).symm
  · exact (P.shrinkLocalSupplyArg_eval l subdiv width I hpos m j x).symm

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact contraction of the shrinking step

For any list of admissible six-party terms, one common layout minimizes
surviving energy. This determines the placement of every old factor and the
regular lift carrying the surviving payloads. Equation (7.1) sums the placed
kernels on these lifts, with one shared value on each new wire.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.PackingData

open NetworkKernel WireTensor MotifGrid MotifBlocks MotifConversion MotifSelector
open ShrinkMotif ShrinkEnergy

variable {V H Tag L : Type} {d c d' pad : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable (P : PackingData V H Tag L d c)
variable {k : Type*} [Field k] {H' δ : ℝ} (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) H')
variable {R : Type*} [CommRing R] (κ : (parameterData B).Entry → R)
variable (hκ : (parameterData B).IsSolution κ) (hc : 2 ≤ c) (hd : 0 < d)
variable (number : P.BundleNumbering) (order : P.ThickNumbering) (w : Arc V H Tag L d c → ℕ)
variable (ready : Ready d c d' δ) {next : Equiv.Perm (V × Tag)}
variable (I : ∀ l : Bool, P.ShrinkIndex l (subdivisions d c d') next d' pad)

/-- Select one layout for all motifs using their aggregate supply energies. -/
noncomputable def shrinkTermLayout (s : ∀ m, P.ShrinkChoice number w B m) : Bool :=
  chosenLayout (equalArcMass (Position V H Tag L c) d) (fun t ↦ (relativeMass t : ℝ))
    (P.termWidths B number w s)

end Compression.PackingData

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_ShrinkStatePass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A shrinking pass on a compressor state

Both numberings of each thick bundle are fixed before the local identities
are applied. The term choices then determine the layout and the widths of
the indexed output slots. The resulting state has the output degree and
unconsumed lane length required by the block schedule.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.State

open NetworkKernel MotifBlocks MotifGrid MotifConversion PackingData
open ShrinkMotif ShrinkEnergy SurvivingSlots

variable {a b g : ℕ} {δ factor : ℝ} (X : State a (packingLaneBits a g))

/-- Classical equality test on base sites used in the dyadic shrinking pass. -/
noncomputable local instance instDecidableEqBase : DecidableEq X.Base := Classical.decEq _

/-- The dyadic coloring has enough coordinates for two distinct endpoint colors. -/
theorem two_le_packingColors (a : ℕ) : 2 ≤ 2 * 2 ^ a + 1 := by
  have := Nat.two_pow_pos a
  omega

/-- Use the same finite base enumeration as the dyadic coloring and offset scans. -/
abbrev shrinkBaseOrder := X.baseIndex

/-- Order the CD pieces by their lane-relative old arc identifiers. -/
noncomputable abbrev shrinkNumber :=
  X.packingData.sortedBundleNumbering X.shrinkBaseOrder
    (bitWordFinEquiv (packingTagBits (2 ^ a))) (two_le_packingColors a)

variable {k : Type*} [Field k]
variable (B : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (ready : Ready (2 ^ a) (2 * 2 ^ a + 1) (2 ^ b) δ)

/-- A choice of one admitted local term on each CD occurrence. -/
noncomputable abbrev ShrinkSelection :=
  ∀ m, X.packingData.ShrinkChoice X.shrinkNumber X.packingWidth B m

end Compression.State

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PrimedCounterGuessWord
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

variable {M : Machine w p r k}
  {c c' c'' : Config w p r}

@[simp] theorem digit_false : (finTwoEquiv.symm false).val = 0 := rfl

end PrimedCounter.GuessWord

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorScalars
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

/-- The input and output indices are degree exponents. A terminal level spends
no lanes and records its current degree as the output degree. -/
inductive Pass : ℕ → ℕ → Type
  | shrink (a b : ℕ) : Pass a b
  | refresh (a b expanderExponent : ℕ) : Pass a b
  | terminal (a : ℕ) : Pass a a

variable {a b c w : ℕ}

/-- Expander degree published for a refresh, with zero in the corresponding header field for
other passes. -/
def Pass.expanderDegree : Pass a b → ℕ
  | .refresh _ _ e => 2^e
  | _ => 0

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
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

/-- One scheduled scan, pairing its worker with expressions for the initial cursor, exclusive
stopping cursor, and public operands. -/
structure Visit where
  /-- The native pass selected for this scan and the arity of its operand bank. -/
  worker : Schedule.Pass
  /-- Expression giving the state word passed to the worker at the start of the scan. -/
  initial : Expr
  /-- Expression giving the exclusive end cursor at which this worker's scan finishes. -/
  stop : Expr
  /-- An operand expression for each public input of the selected worker. -/
  params : Fin worker.params → Expr

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPlan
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

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe BlockPlanner DescriptorSpace
open scoped Fin.CommRing

/-- The address gap from the active frame to the directory is two plus the
catalog arity. Reading the runtime row count therefore locates level zero
without a literal for the arity of the program currently being constructed. -/
def firstHeader : Expr :=
  (Expr.publicWord 1).add ((((Expr.publicWord 1).sub (.publicWord 0)).add (.lit 1)).mul (.load
    (.publicWord 3)))

end CompressorRecords.BlockHeaderPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_InitialHeader
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the level-zero header of the formula graph -/

namespace OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM
open scoped Classical Fin.CommRing
noncomputable section

def vertices (g r : ℕ) := 2*(g+(r+2))-2+2

end
end OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence
end


