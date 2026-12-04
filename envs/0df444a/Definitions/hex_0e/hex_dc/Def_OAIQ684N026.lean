-- Prove2me | Definitions.hex_0e.hex_dc.Def_OAIQ684N026
-- name    : OAIQ684N026
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:54:34.11066+00:00
-- url     : https://prove2.me/theorems/0edc88df-235c-5b56-919c-a23f4a8ecfde
-- title:
--   Definitions bundle OAIQ684N026 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 40 declarations of OpenAI's Lean: 23 definitions, 2 inductive types or structures and 15 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.procedure`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.GoodClock`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.Procedure`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.SourceRun`, `OAI.Computability.NearSquareRoot.FixedCandidate.EffectiveCRTAt`, `OAI.Computability.NearSquareRoot.FixedCandidate.EffectiveTransformAt`, `OAI.Computability.NearSquareRoot.FixedCandidate.EffectiveTransportsAt`, `OAI.Computability.NearSquareRoot.FixedLayer.EffectiveImplements`, `OAI.Computability.NearSquareRoot.FixedLayer.EffectiveImplementsAt`, `OAI.Computability.NearSquareRoot.FixedLayer.EffectivePassAt`, `OAI.Computability.NearSquareRoot.FixedLayer.SelectedRowFamilyAt`, `OAI.Computability.NearSquareRoot.FixedLayer.WalshTicket`, `OAI.Computability.NearSquareRoot.FixedLayer.readMask`, `OAI.Computability.NearSquareRoot.FixedLayer.walshBits`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawArgument`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawReply`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRowOutput`, `OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.NativeAt`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.NativePositionAt`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.PositionTotalAt`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.positionCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.sweepCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.N`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.source`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_FixedCandidateArena`, `NearSquareRoot_FixedCandidateCRTJointBudget`, `NearSquareRoot_FixedCandidateCRTKernelCases`, `NearSquareRoot_FixedLayerEffective`, `NearSquareRoot_FixedLayerEffectiveDispatch`, `NearSquareRoot_FixedLayerEffectiveWalshAt`, `NearSquareRoot_FixedLayerWalshTemplateAt`, `NearSquareRoot_InterchangeROMBinaryFamily`, `NearSquareRoot_PhysicalBoxWalsh`, `NearSquareRoot_PhysicalBoxWalshFrames`, `NearSquareRoot_PhysicalWalshAgendaCommand`, `NearSquareRoot_PhysicalWalshEffectiveHeaders`, `NearSquareRoot_PhysicalWalshGatherTotal`, `NearSquareRoot_PhysicalWalshPositionCommand`, `NearSquareRoot_PhysicalWalshSwapPrefix`, `NearSquareRoot_PhysicalWalshSwapPrefixCommand`, `NearSquareRoot_ScheduleGeneratorStagedFinal`, `NearSquareRoot_SelectedKernelProfiles`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000` and `Def_OAIQ684E003`; the bundles `OAIQ684N023` and `OAIQ684N024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N028`, `OAIQ684N034` and `OAIQ684N036`; the statements `OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationProcedure`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_uniform_of_procedures`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_arenaFiles_of_rows`, `OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_compiledWalshRowsFor`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveDiagonalAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveDiagonalAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromPlacedBatchesAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePlansAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePlansAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalshProfile`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalsh_of_selectedFamilyAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalsh_of_selectedFamilyAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effective_sweepCmd_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawArgument_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawArgument_size_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawReply_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawReply_size_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_within_sweepCmd_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_digitRows_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_source_family_q684`, `OAI_Computability_NearSquareRoot_Generator_Staged_arenaPrograms_effective`, `OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms_effective_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMOuter_native_components`, `OAI_Computability_NearSquareRoot_PhaseTable_grainRat_value_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_paddedDigit_norm_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_paddedIsometry_ordinary_q684` and `OAI_Computability_NearSquareRoot_Uniform_IndexedSlot_Source_uniformMultiplicationSpec_scaled_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_uniform_of_procedures`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.uniform_of_procedures_q684`, `OAI_Computability_NearSquareRoot_FixedCandidate_arenaFiles_of_rows`, `OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_compiledWalshRowsFor`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveDiagonalAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveDiagonalAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromPlacedBatchesAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalsh_of_selectedFamilyAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalsh_of_selectedFamilyAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effective_sweepCmd_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawArgument_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawArgument_size_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawReply_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawReply_size_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_within_sweepCmd_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_digitRows_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_paddedRows_q684`, `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_source_family_q684`, `OAI_Computability_NearSquareRoot_Generator_Staged_arenaPrograms_effective`, `OAI.Computability.NearSquareRoot.Generator.Staged.arenaPrograms_effective_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_adjoint_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_dilation_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_grainRat_value_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_paddedDigit_norm_q684`, `OAI_Computability_NearSquareRoot_ResidueFourier_paddedIsometry_ordinary_q684` and `OAI_Computability_NearSquareRoot_Uniform_IndexedSlot_Source_uniformMultiplicationSpec_scaled_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_bd.hex_06.Def_OAIQ684N023
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArena
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing every candidate tuple with its certified time and arena

The space budget can depend on the tuple and the input width. This admits
correct slow guesses alongside the tuples for which the arena is linear.
The bounds are proofs about one emitted command file for each tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open IntegerMultiplication Code DigitPacking FixedPoint Space EffectiveBoundedTask

variable {P : Type} [Primcodable P] (K : P → ℕ)
variable (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
variable (plans : ∀ p i, Plan (hv p i)) (c : P → Clocks)

noncomputable section

noncomputable abbrev EffectiveCRTAt (arena clock : P → ℕ → ℕ)
    (op : ∀ p (i : LargeInput (K p)), Array i.val.width → Array i.val.width) :=
  Family (fun p (r : StreamDomain K p) => clock p r.1.val.width) (fun p r => arena p r.1.val.width)
    (fun _ r => framed r.2) (fun p r => framed (op p r.1 r.2))

noncomputable abbrev EffectiveTransformAt (arena clock : P → ℕ → ℕ)
    (op : ∀ p (i : LargeInput (K p)), Array i.val.width → Array i.val.width) :=
  Family (fun p (r : NormDomain K hv p) => clock p r.val.1.val.width) (fun p r => arena p r.val.1.val.width)
    (fun _ r => framed r.val.2) (fun p r => framed (op p r.val.1 r.val.2))

structure EffectiveTransportsAt (arena : P → ℕ → ℕ) : Prop where
  crt : EffectiveCRTAt K arena (fun p => (c p).route) (fun p i => route (hv p i))
  undoCRT : EffectiveCRTAt K arena (fun p => (c p).route) (fun p i => afterInverseCRT (hv p i))
  fourier : EffectiveTransformAt K hv arena (fun p => (c p).forward) (fun p i => eval (hv p i) (plans p i).forward)
  adjoint : EffectiveTransformAt K hv arena (fun p => (c p).inverse) (fun p i => eval (hv p i) (plans p i).inverse)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTKernelCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The single family of original coefficient arrays presented to native CRT kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Adic Strip Loom Space Controlled CRTTable DigitPacking FixedPoint
open CRTDispatch

noncomputable section

namespace Site

variable {ρ : ℝ} {inv : Bool} (x : Site ρ inv)

theorem actual_seed : x.actual.seed = issue _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.low (seed inv x.stage,tally x.β.val) := by
  rw [issueAt x.valid]
  unfold CRTKernel.Batch.seed CRTTable.Native.seed
  congr 2
  exact Prod.ext (congrArg tally x.actual_k) rfl

end Site
end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the two-bit physical Fourier-row dispatcher -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate Space FixedPoint DigitPacking FixedLayerTickets
  SynchronizedLayers SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord SynchronizedPadding Matrix
open EffectiveBoundedTask

set_option maxRecDepth 3500
noncomputable section

open _root_.OAI.Computability.NearSquareRoot.FixedLayer (classify)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)
  (hd : ∀ p i, 4 ≤ (box (n p i)).length)

/-- A generated command for one of the three row types, including the
accuracy certificate for the actual array the command returned. -/
noncomputable def EffectiveImplementsAt (arena clock : P → ℕ → ℕ) (kind : Kind) : Prop :=
  ∃ y : ∀ p (e : {e : RowInput (n p) (hv p) (dir p) // HasKind (n p) (hv p) (dir p) kind e}),
      Array (n p e.val.instanceIndex),
    Family (fun p e => clock p (n p e.val.instanceIndex)) (fun p e => arena p (n p e.val.instanceIndex))
      (fun p e => send (encodedInput (n p) (hv p) (dir p) e.val)) (fun p e => framed (y p e)) ∧
      ∀ p e, rowError (n p) (hv p) (dir p) (hd p) e.val (y p e)

/-- A linearly bounded generated row family. -/
noncomputable def EffectiveImplements (clock : P → ℕ → ℕ) (kind : Kind) : Prop :=
  EffectiveImplementsAt n hv dir hd (fun _ j => j) clock kind

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalBoxWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The synchronized Walsh branch with its real ticket and operand frame

The ordinal of the directed row determines the mask read by the stable-gather
program. Both permutations, the grouped Walsh recursion and the terminal
normalized butterfly contribute to the raw pass's time and visited tape bound.
The chronological interpreter receives a new record stream with its original
operand length, measured against the exact matrix on the Fourier axes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2400000
noncomputable section
namespace FixedLayer
open IntegerMultiplication Code Space Strip FixedPoint FixedCandidate DigitPacking
open ShortFourier.BatchWord SynchronizedLayers.ScheduleProgram SynchronizedPadding Matrix
open PhysicalWalsh PhysicalWalsh.GatherProgram KernelPass PhysicalWalshNode Filter

noncomputable def walshBits {k : ℕ} (h : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (dir : Bool) (j : ℕ) (inside : j < (directedPlan (dir,tally k)).length) : Finset (Fin k) :=
  (rowActive (k:=k) (directedPlan (dir,tally k))[j]).image (BoxFin.selectedPosition h)

/-- Output function of a Walsh ticket at a valid directory. -/
noncomputable def walshRowOutput {a W n : ℕ} (hw : 0<W) (p : Plan (a+1) W W) (h : Directory n)
    (dir : Bool) (j : ℕ) (ok : j < (directedPlan (dir,tally (addressBits n))).length) (x : FixedCandidate.Array n) :=
  selectedResult hw p (walshBits h dir j ok) x

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalBoxWalshFrames
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed ticket and data frames for the selected Walsh command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space Strip FixedPoint FixedCandidate DigitPacking
open ShortFourier.BatchWord PhysicalWalsh PhysicalWalsh.GatherProgram

noncomputable abbrev WalshTicket := (Bool × Bool) × Tally × Bool × Tally

noncomputable def readMask (t : WalshTicket) := emittedMask ((t.2.2.1,t.2.1),t.2.2.2)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshEffectiveHeaders
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective source family for selected-Walsh piece headers

One interpreter reads both template parameters and the compact width rulers.
Its program and polynomial exponent are uniform. Specialization prepends the
parameter pair as a computably emitted program literal.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Carry Staff Strip PhysicalWalshNode CommonRegisters GeneratorSyntax

variable {I : Type} {r : Regime I} {a b k s w j t : I → ℕ}

/-- The native agenda program is effectively emitted from the two template
parameters. One exponent and one register ceiling serve all choices. -/
theorem effectiveHeaders :
    ∃ (cmd : ℕ×ℕ → Cmd) (R d : ℕ), Effective ltr cmd ∧ 0<R ∧
      (∀ p, Within R (cmd p)) ∧ ∀ A W (_hA : 1 < A) (hW : 0 < W),
        let t (z : ℕ×ℕ×ℕ) := (z.1+z.2.1+z.2.2+1)^d
        EffectiveBoundedTask.Runs (cmd (A,W)) t t
          (fun z => send ((tally z.1,tally z.2.1),tally (z.2.2+1)))
          (fun z => send ((schedule A W hW z.1 z.2.1 z.2.2).map (Header.wire A))) := by
  obtain ⟨d,C,core,F,H⟩ := jointTask
  have all : EffectiveBoundedTask.Runs core (fun x : Instance => C*(jointInput.scale x+1)^d)
      (fun x => C*(jointInput.scale x+1)^d) jointInput.header
      (fun x => send (native x.1.val.1 x.1.val.2 x.1.property.2 x.2)) := ⟨F,H⟩
  obtain ⟨R,Rpos,Rok⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (RegisterSelect.within_eventually core)).exists
  refine ⟨fun p => ParamLiterals.command p.1 p.2 core,R,d+1,ParamLiterals.effective core,Rpos,
    fun p => ParamLiterals.within Rpos Rok _ _,?_⟩
  intro A W hA hW t
  let src := scheduleInput.header
  let vol (z : ℕ×ℕ×ℕ) := z.1+z.2.1+z.2.2+1
  let row (z : ℕ×ℕ×ℕ) : Instance := (⟨(A,W),hA,hW⟩,z)
  let work z := C*(jointInput.scale (row z)+1)^d
  let tall z := work z + (src z).count
  have coreRun : EffectiveBoundedTask.Runs core tall tall (fun z => .fork (ParamLiterals.literal A W) (src z))
      (fun z => send (native A W hW z)) :=
    (all.on row).mono (fun z => Nat.le_add_right (work z) _) (fun z => Nat.le_add_right (work z) _)
  have emitted := ParamLiterals.runs A W coreRun (fun z => Nat.le_add_left (src z).count _)
  let cap := C*(A+W+1)^d+10
  have charge (z : ℕ×ℕ×ℕ) : tall z + 1 ≤ cap*(t z+1) := by
    have hv : 1 ≤ vol z := Nat.succ_pos _
    have hp : vol z ≤ vol z^(d+1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hv)
    have hq : vol z^d ≤ vol z^(d+1) := Nat.pow_le_pow_right hv (Nat.le_succ d)
    have inc : jointInput.scale (row z)+1 ≤ (A+W+1)*vol z := by
      dsimp only [jointInput,row]
      have := Nat.le_mul_of_pos_right (A+W) hv
      rw [Nat.succ_mul]; dsimp only [vol] at *; omega
    have cost : work z ≤ C*(A+W+1)^d * t z := by
      apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left inc d)).trans
      rw [mul_pow,Nat.mul_assoc]
      exact Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ hq)
    have input : (src z).count + 1 ≤ 9*t z := by
      change size ((tally z.1,tally z.2.1),tally (z.2.2+1))+1 ≤ _
      simp only [size_prod,size_tally,tally_length]
      change vol z ≤ t z at hp
      dsimp only [vol] at hp
      omega
    dsimp only [cap,tall]
    rw [Nat.add_mul,Nat.mul_add]
    omega
  exact emitted.bound cap cap charge charge

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective emitted source for the complete recursive Walsh-piece sweep

The same source emitter attaches a template-specific agenda generator before
the tail-recursive, record-preserving loop over the generated descriptors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode CommonRegisters GeneratorSyntax

noncomputable def sweepCmd (A W : ℕ) (step : Cmd) :=
  agendaCmd (List Dusk.Pair) (effectiveHeaders.choose (A,W)) step

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective full Fourier and adjoint words

The arithmetic input header is generated by one fixed command. Each candidate
has a computably emitted row dispatcher, repeated over the actual chronological
ticket tape by a fixed finite loop. The numerical programs use the outputs of
precisely these executions throughout their admitted domain.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space FixedLayerTickets
  DigitPacking ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type}

noncomputable abbrev EffectivePassAt (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i))
    (arena clock : P → ℕ → ℕ) (op : ∀ p (i : I p), Array (n p i) → Array (n p i)) :=
  Family (fun p (e : Admitted (n p) (hv p)) => clock p (n p e.val.1))
    (fun p e => arena p (n p e.val.1)) (fun _ e => framed e.val.2) (fun p e => framed (op p e.val.1 e.val.2))

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleGeneratorStagedFinal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal programs for the fallback and every positive pair of parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Generator.Staged
open CommonAlphabet IntegerMultiplication TM ChunkControl GeneratorInputRun
noncomputable section

attribute [local instance] OAI.Computability.NearSquareRoot.Generator.Staged.instFinitePC
variable {I : Type} [Fintype I] [DecidableEq I] {Q : ℕ → Type}
    (d : Driver) (C : ℕ)
variable (i : CommonAlphabet.CNumbering I) (q : ∀ j, CNumbering (Q j))
    (g : ∀ j, Rule Public.Letter (Q j) (Pipeline.Index I)) (e : ∀ j, Q j)

variable {T : ℕ → ℕ → ℕ}

attribute [local instance] OAI.Computability.NearSquareRoot.Generator.Staged.instDecidableEqLetter
/-- The full proof uses this version when unselected arithmetic guesses may consume
a superlinear arena. Their finite controllers and generated rules have the same format. -/
noncomputable abbrev arenaPrograms {S : ℕ → ℕ → ℕ} (f : FixedCandidate.ArenaFiles T S) (d : Driver) (C : ℕ) :=
  programs d C f.digitStates f.digitRule f.digitStart

end
end Generator.Staged

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a Walsh lane to a dyadic prefix

Only the trailing prefix groups are padded. A binary computation on the
original compact node descriptor determines how many zero records to append
and the exact truncation length. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefix

open IntegerMultiplication Code Strip Carry PhysicalWalsh Space

theorem length_pos (A W : ℕ) (s : Shape) : 0 < length A W s :=
  Nat.mul_pos (Nat.zero_lt_one.trans_le (le_max_left ..)) (Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos)

theorem length_le (A W : ℕ) (s : Shape) : length A W s ≤ paddedSize A W s :=
  Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem paddedSize_le (A W : ℕ) (s : Shape) : paddedSize A W s ≤ 2 * length A W s := by
  have pos : 0 < groups W s := Nat.zero_lt_one.trans_le (le_max_left ..)
  have bound : 2^(Nat.clog 2 (groups W s)) ≤ 2 * groups W s := by
    by_cases one : groups W s = 1
    · simp [one]
    · have gt : 1 < groups W s := by omega
      have hp := Nat.clog_pos (by decide : 1 < 2) gt
      have prev := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) gt
      rw [show Nat.clog 2 (groups W s) = Nat.clog 2 (groups W s) - 1 + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_left _ prev.le
  simpa only [length,paddedSize,Nat.mul_assoc] using Nat.mul_le_mul_right (inner A s) bound

theorem length_le_count (A W : ℕ) (s : Shape) : length A W s ≤ count A s :=
  Nat.mul_le_mul_right _ (max_le s.pref_pos (Nat.div_le_self _ _))

theorem capacity (A W : ℕ) (s : Shape) (d : ℕ) :
    (length A W s+1)*(s.w+1) ≤ allowance A d s := by
  calc
    _ ≤ (count A s+1)*(grow A s.level+s.w+1) := by
      exact Nat.mul_le_mul (by have := length_le_count A W s; omega) (by omega)
    _ ≤ _ := Nat.le_add_right ..

theorem stream_cost (A W d : ℕ) (s : Shape) (N : ℕ) (x : Data s) (hN : N ≤ paddedSize A W s) :
    size (stream N x) ≤ 16*allowance A d s + 1 := by
  have h := hN.trans (paddedSize_le A W s)
  have hm := Nat.mul_le_mul_right (s.w+1) h
  have hc := capacity A W s d
  rw [stream_size]
  ring_nf at h hm hc ⊢
  omega

end PhysicalWalshNode.SwapPrefix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedKernelProfiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The six physical source files on the common effective parameter tuple

The scheduler enumerates every tuple. Eventual inequalities on the three
reserve parameters serve to identify one simultaneous comparison for each
requested exponent. They do not enter its executable control.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer
  SynchronizedLayers SynchronizedPermutationBudget Filter KernelPass.ComputableSyntax

/-- Source and result interface of each emitted elementary transport. -/
noncomputable def SourceRun (degree : ℕ) (kind : TransportKind) (arena clock : Guess → ℕ → ℕ) : Prop :=
  match kind with
  | .crt d => EffectiveCRTAt (inputCut degree) arena clock (fun p i =>
      if d then afterInverseCRT (directory degree p i) else route (directory degree p i))
  | .permutation d => EffectiveImplementsAt (operandWidth degree) (directory degree)
      (fun _ _ => d) (axes degree) arena clock .permutation
  | .walsh d => EffectiveImplementsAt (operandWidth degree) (directory degree)
      (fun _ _ => d) (axes degree) arena clock .walsh

noncomputable def GoodClock (kind : TransportKind) (j : ℕ) (ticks : ℕ → ℕ) : Prop :=
  match kind with
  | .crt _ => RouteBound (Generator.targetExponent j) ticks
  | .permutation _ | .walsh _ => RowClock (Generator.midExponent j) ticks

/-- The file is uniformly emitted across all parameter tuples. Each reserve
estimate is required only eventually at a fixed comparison index. -/
structure Procedure (degree : ℕ) (kind : TransportKind) where
  arena : Guess → ℕ → ℕ
  clock : Guess → ℕ → ℕ
  run : SourceRun degree kind arena clock
  good : ∀ j : ℕ, EventuallyReserves j (fun p => LinearArena (arena p) ∧ GoodClock kind j (clock p))

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJointBudget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource profiles of the jointly enumerated CRT procedures -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open Filter DigitPacking CandidateParameters SynchronizedPermutationBudget

/-- Joint acceptability across the reserve enumeration, allowing arbitrary
constant-factor comparisons on the eventual accepted input widths. -/
theorem good_of_profileAt (tick arena : Guess → ℕ → ℕ) (need : ℕ → ℕ) (inv : Bool)
    (profile : ∀ p, Enough need p → ProfileAt tick arena (exponent p) p) (j : ℕ) :
    EventuallyReserves j (fun p => LinearArena (peak arena p) ∧ GoodClock (.crt inv) j (clock tick p)) := by
  filter_upwards [eventually_enough need j] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with D hd
  exact bounds_of_profile j (j,a,b,D) (profile _ hd)

/-- Apply the good-width equalities of the compiled kernel. The cutoff may
depend on the complete reserve tuple and need not be executable. -/
theorem good_of_profile (tick arena : Guess → ℕ → ℕ) (need : ℕ → ℕ) (cut : Guess → ℕ) (inv : Bool)
    (profile : ∀ p, Enough need p → ∀ n ≥ cut p, arena p n = n ∧
      tick p n = max n (CRTBudget.batchClock (Generator.midExponent (exponent p)) (addressBits n) (CRTBudget.volume n)))
    (j : ℕ) :
    EventuallyReserves j (fun p => LinearArena (peak arena p) ∧ GoodClock (.crt inv) j (clock tick p)) := by
  apply good_of_profileAt tick arena need inv _ j
  intro p hp
  refine ⟨1,1,?_⟩
  filter_upwards [eventually_ge_atTop (cut p)] with n hn
  obtain ⟨hs,ht⟩ := profile p hp n hn
  simp [hs,ht]

/-- Assemble one direction directly at the selector's source and profile
types from the joint physical command and its reserve-conditional estimates. -/
noncomputable def procedure (degree : ℕ) (inv : Bool) (tick arena : Guess → ℕ → ℕ)
    (run : SourceRun degree (.crt inv) (peak arena) (clock tick)) (need : ℕ → ℕ) (cut : Guess → ℕ)
    (profile : ∀ p, Enough need p → ∀ n ≥ cut p, arena p n = n ∧
      tick p n = max n (CRTBudget.batchClock (Generator.midExponent (exponent p)) (addressBits n) (CRTBudget.volume n))) :
    Procedure degree (.crt inv) :=
  ⟨peak arena,clock tick,run,good_of_profile tick arena need cut inv profile⟩

end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveWalshAt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical selected Walsh rows at a tuple-dependent arena and clock -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1200000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint FixedLayerTickets DigitPacking
  ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram
  PhysicalWalsh PhysicalWalshNode PhysicalWalsh.GatherProgram KernelPass EffectiveBoundedTask

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)

/-- The raw selected pass reads the flags of the actual schedule row and
returns its rounded output in address order. -/
noncomputable def SelectedRowFamilyAt {a W : P → ℕ} (arena clock : P → ℕ → ℕ) (hw : ∀ p, 0 < W p)
    (plan : ∀ p, Plan (a p+1) (W p) (W p)) : Prop :=
  Family (fun p (e : WalshRowInput n hv dir p) => clock p (n p e.val.instanceIndex))
    (fun p e => arena p (n p e.val.instanceIndex))
    (fun p e => send (flags (walshBits (hv p e.val.instanceIndex) (dir p e.val.instanceIndex)
      e.val.position.val e.val.position.isLt), Odd.words e.val.payload))
    (fun p e => send (Odd.words (walshRowOutput (hw p) (plan p) (hv p e.val.instanceIndex)
      (dir p e.val.instanceIndex) e.val.position.val e.val.position.isLt e.val.payload)))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshTemplateAt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource profiles for one emitted selected-Walsh program

The source depends on the parsed dimensions and the two physical subprograms.
A proof of its resource bounds may use different estimates for different
controller parameters. The command, its actual schedule mask and its rounded
output are independent of those estimates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

variable {P : Type} [Primcodable P] {I : P → Type}
  (r : P → Raw) {num den : P → ℕ} (sel : ∀ j, Selected (num j) (den j) (r j))
  (router piece : P → Cmd) (n : ∀ j,I j → ℕ) (hv : ∀ j i,Directory (n j i))
  (dir : ∀ j,I j → Bool)

noncomputable def walshRawArgument (j : P) (e : WalshRowInput n hv dir j) : Tree :=
  send (flags (walshBits (hv j e.val.instanceIndex) (dir j e.val.instanceIndex)
    e.val.position.val e.val.position.isLt), Odd.words e.val.payload)

noncomputable def walshRawReply (j : P) (e : WalshRowInput n hv dir j) : Tree :=
  send (Odd.words (walshRowOutput ((show 0<2 by decide).trans_le (sel j).wide)
    (sel j).plan (hv j e.val.instanceIndex) (dir j e.val.instanceIndex)
    e.val.position.val e.val.position.isLt e.val.payload))

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the native binary rectangular program

The radix literal is attached to the compact geometry at the left of the
input, leaving the dense record stripe in place. The padding scan produces a
native request and keeps a compact ticket for the final cropping scan.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Family
open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax KernelEffectiveFamily PhysicalWalsh

/-- Compose the exact named programs under any clock and arena. The saved
crop ticket is accounted for through the padding program's actual output. -/
theorem runs {I : Type} {T S : I → ℕ} (ht : ∀ i, S i ≤ T i) (b : ℕ)
    {pre core post : Cmd} {description stripe saved issue reply out : I → Tree}
    (decode : ClosedRuns pre T S (fun i => .fork (.fork (send (tally b)) (description i)) (stripe i))
      (fun i => .fork (saved i) (issue i)))
    (native : ClosedRuns core T S issue reply)
    (encode : ClosedRuns post T S (fun i => .fork (saved i) (reply i)) out) :
    ClosedRuns (command b pre core post) T S (fun i => .fork (description i) (stripe i)) out := by
  have first : EffectiveBoundedTask.Runs pre T S _ _ := decode
  have mid : EffectiveBoundedTask.Runs core T S _ _ := native
  obtain ⟨C,room⟩ := first.task.endpointSize
  have enough (i : I) : (description i).count+(stripe i).count ≤ C*(S i+1) ∧ (saved i).count ≤ C*(S i+1) := by
    have h := room i
    change max (((send (tally b)).count+(description i).count+1)+(stripe i).count+1)
      ((saved i).count+(issue i).count+1) ≤ C*(S i+1) at h
    omega
  have raw := AgendaOps.left (putRuns b description) stripe
  have add := raw.bound (t':=T) (s':=S) 1 (C+1) (fun _ => by simp)
    (fun i => by have h := (enough i).1;change (description i).count+0+(stripe i).count+1 ≤ _;rw [Nat.succ_mul];omega)
  have parked : EffectiveBoundedTask.Runs (rightCmd core) (fun i => (saved i).count+T i) (fun i => S i+(saved i).count)
      (fun i => .fork (saved i) (issue i)) (fun i => .fork (saved i) (reply i)) :=
    (
        Exists.intro (Classical.choose mid + 100)
          fun (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r j).length ≤ base) =>
          let z := saved i;
          let subcap := base + z.count + Classical.choose mid * (S i + 1);
          let depth := (Classical.choose mid + 100) * (S i + z.count + 1);
          let cap := base + depth;
          have sub :=
            Classical.choose_spec mid i env (pile 1 z r) (base + z.count)
              (DeckCap.pile
                (have this := hr;
                this)
                1 z);
          id
            (fun
                (sub :
                  BoundedFits env core (pile 0 (issue i) (pile 1 z r)) (pile 0 (reply i) (pile 1 z r))
                    (Classical.choose mid * (T i + 1)) subcap (Classical.choose mid * (S i + 1))) =>
              have run := (Exists.choose_spec sub).right;
              have initial := BoundedRun.start run;
              have finalCap := BoundedRun.finish run;
              have inputCap := initial;
              have outputCap := finalCap;
              have movedCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (issue i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      inputCap))
                  0 z;
              have backCap :=
                DeckCap.pile
                  (DeckCap.unpile
                    (Eq.mp
                      (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                        (pile_comm 0 (reply i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                      outputCap))
                  0 z;
              have room :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrFun'
                                    (congrArg HAdd.hAdd
                                      (congrArg (HAdd.hAdd (base + z.count))
                                        (Eq.trans (Nat.mul_add (Classical.choose mid) (S i) 1)
                                          (congrArg (HAdd.hAdd (Classical.choose mid * S i))
                                            (Nat.mul_one (Classical.choose mid))))))
                                    z.count))
                                (42 * z.count)))
                            1))
                        (congrArg (HAdd.hAdd base)
                          (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i + z.count) 1)
                            (congr
                              (congrArg HAdd.hAdd
                                (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i) z.count)
                                  (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose mid) 100 (S i)))
                                    (Nat.add_mul (Classical.choose mid) 100 z.count))))
                              (Nat.mul_one (Classical.choose mid + 100)))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + z.count + (Classical.choose mid * S i + Classical.choose mid) + z.count + 42 * z.count + 1 ≤ base + (Classical.choose mid * S i + 100 * S i + (Classical.choose mid * z.count + 100 * z.count) + (Classical.choose mid + 100)))));
              have hrmove :=
                id
                  (Eq.mpr
                    (id
                      (congrArg (LE.le (42 * z.count + 1))
                        (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose mid) 100 (S i)))
                                  (Nat.add_mul (Classical.choose mid) 100 z.count))))
                            (Nat.mul_one (Classical.choose mid + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * z.count + 1 ≤ Classical.choose mid * S i + 100 * S i + (Classical.choose mid * z.count + 100 * z.count) + (Classical.choose mid + 100))));
              have hrsub :=
                id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose mid) (S i) 1)
                                (congrArg (HAdd.hAdd (Classical.choose mid * S i)) (Nat.mul_one (Classical.choose mid)))))
                            1))
                        (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i + z.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (S i) z.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose mid) 100 (S i)))
                                  (Nat.add_mul (Classical.choose mid) 100 z.count))))
                            (Nat.mul_one (Classical.choose mid + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose mid * S i + Classical.choose mid + 1 ≤ Classical.choose mid * S i + 100 * S i + (Classical.choose mid * z.count + 100 * z.count) + (Classical.choose mid + 100))));
              have out :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) z env (pile 0 (issue i) r)
                  movedCap
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → subcap + z.count + 42 * z.count ≤ cap)
                    room)
                  le_rfl;
              have back :=
                BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) z env (pile 0 (reply i) r)
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (reply i) r 1 z ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    outputCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose mid * (S i + 1) + 1 ≤ depth → subcap + 42 * z.count ≤ cap)
                    room hrsub)
                  le_rfl;
              have last :=
                BoundedFits.pack z (reply i) r 0 env
                  (DeckCap.mono (DeckCap.coverFork backCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose mid * (S i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub));
              have first :=
                BoundedFits.mono sub le_rfl
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose mid * (S i + 1) + 1 ≤ depth → subcap ≤ cap)
                    room hrsub)
                  le_rfl;
              have joined :=
                BoundedFits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) =>
                        BoundedFits env (move 0 1 2) (pile 0 z (pile 0 (issue i) r)) _a (42 * z.count) cap (42 * z.count))
                      (pile_comm 1 z r 0 (issue i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    out)
                  (BoundedFits.join first
                    (BoundedFits.join
                      (Eq.mp
                        (congrArg
                          (fun (_a : Deck) =>
                            BoundedFits env (move 1 0 2) _a (pile 0 z (pile 0 (reply i) r)) (42 * z.count) cap (42 * z.count))
                          (pile_comm 1 z r 0 (reply i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                        back)
                      last hrmove)
                    hrsub)
                  hrmove;
              have all :=
                BoundedFits.pair joined
                  (DeckCap.mono (DeckCap.coverFork movedCap)
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z.count + 42 * z.count + 1 ≤ cap → Classical.choose mid * (S i + 1) + 1 ≤ depth → subcap + z.count + 1 ≤ cap)
                      room hrsub))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose mid * (S i + 1) + 1 ≤ depth → 1 ≤ depth) hrsub);
              BoundedFits.mono all
                (id
                  (Eq.mpr
                    (id
                      (congr
                        (congrArg LE.le
                          (congrFun'
                            (congrArg HAdd.hAdd
                              (congrFun'
                                (congrArg HAdd.hAdd
                                  (congrArg (HAdd.hAdd (42 * (saved i).count))
                                    (congrFun'
                                      (congrArg HAdd.hAdd
                                        (congrFun'
                                          (congrArg HAdd.hAdd
                                            (Eq.trans (Nat.mul_add (Classical.choose mid) (T i) 1)
                                              (congrArg (HAdd.hAdd (Classical.choose mid * T i))
                                                (Nat.mul_one (Classical.choose mid)))))
                                          (42 * (saved i).count + 1 + 2)))
                                      2)))
                                2))
                            4))
                        (Eq.trans (Nat.mul_add (Classical.choose mid + 100) ((saved i).count + T i) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose mid + 100) (saved i).count (T i))
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose mid) 100 (saved i).count))
                                  (Nat.add_mul (Classical.choose mid) 100 (T i)))))
                            (Nat.mul_one (Classical.choose mid + 100))))))
                    ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (saved i).count + (Classical.choose mid * T i + Classical.choose mid + (42 * (saved i).count + 1 + 2) + 2) + 2 + 4 ≤ Classical.choose mid * (saved i).count + 100 * (saved i).count + (Classical.choose mid * T i + 100 * T i) + (Classical.choose mid + 100)))))
                le_rfl le_rfl)
            sub)
  have close := parked.bound (t':=T) (s':=S) (C+1) (C+1)
    (fun i => by have h : (saved i).count ≤ C*(T i+1) := (enough i).2.trans (Nat.mul_le_mul_left C (Nat.succ_le_succ (ht i)));rw [Nat.succ_mul];omega)
    (fun i => by have h := (enough i).2;rw [Nat.succ_mul];omega)
  exact ((add.sequence first).sequence close).sequence encode

end InterchangeROMBinary.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected-bit controller with unrestricted subroutine clocks

Both physical routing calls and the grouped transform retain their named
command files. Their time and workspace may depend on the complete input row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code KernelPass FixedPoint EffectiveBoundedTask Controlled.Reflections
open KernelEffectiveFamily

/-- The router physically returns the permuted records at each admitted width. -/
noncomputable def PositionTotalAt (router : Cmd) (K : ℕ := 0) : Prop :=
  ∃ t s : {v : PositionInput // K ≤ v.k} → ℕ, EffectiveBoundedTask.Runs router t s
    (fun q => send (table q.val.positions,Odd.words q.val.row))
    (fun q => send (Odd.words (q.val.row ∘ (BoxFin.bitAddress q.val.positions).symm)))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named native position router on physical Walsh records

The forward native read at an output address agrees with the inverse numeric
bit-address permutation. The selected Walsh program therefore supplies its
position table directly to the native command. Each film conversion scans the
record array once, regardless of the supplied command's time bound.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled Controlled.Reflections
open Adic Strip PositionCloth CommonRegisters KernelEffectiveFamily GeneratorSyntax Filter

noncomputable section

theorem packWords_easy : Easy packWords := Easy.fst.pair (Easy.snd.compose Dusk.tie_easy.mapping)

/-- Pack equal-width components, execute the chosen native command, and split
both components back out at each returned film's midpoint. -/
noncomputable def positionCmd (native : Cmd) : Cmd :=
  (packWords_easy.choose.join native).join easy_untie.mapping.choose

/-- The physical route acts on the table and (2^k) equal-length films.
`read` is the native source block for each target block. -/
noncomputable def NativeAt (native : Cmd) {K : ℕ} (t r : NativeInput K → ℕ)
    (read : (q : NativeInput K) → Equiv.Perm (Block 2 q.val.k)) :=
  let k (q : NativeInput K) := q.val.k
  let row (q : NativeInput K) := q.val.row
  EffectiveBoundedTask.Runs native t r
    (fun q => .fork (send (table q.val.positions))
      (nativeRows k (fun q a => row q (flatAddress 2 (k q) a)) q))
    (nativeRows k (fun q a => row q (flatAddress 2 (k q) (read q a))))

/-- The native clock counts complete traversals of both component words. -/
noncomputable abbrev NativePositionAt (native : Cmd) (ρ : ℝ) (K : ℕ) := NativeAt native
  (fun q : NativeInput K => nativeVolume q.val.k*(PositionProgram.positionFactor ρ q.val.k+1))
  (fun q => nativeVolume q.val.k) (fun q => flatBitPullback q.val.positions)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective prefix extension and truncation for a Walsh lane

A shared program reads the radix and fanout beside the node descriptor,
computes the exact two row counts in binary, and materializes the required
tallies. Specialization to a candidate writes just its two literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.SwapPrefixCmd

open IntegerMultiplication Code Space Strip Carry Staff PhysicalWalsh
open CommonRegisters GeneratorSyntax SwapPrefix

noncomputable def N (f : Frame) := length f.A f.W f.s

theorem capacity' (d : ℕ) (f : Frame) : (N f+1)*(f.s.w+1) ≤ budget d f :=
  (capacity f.A f.W f.s 1).trans (baseline d f)

theorem n_le (d : ℕ) (f : Frame) : N f ≤ budget d f :=
  (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (capacity' d f))

theorem rowSize (d : ℕ) (f : Frame) (n : ℕ) (hn : n ≤ M f) (x : Data f.s) :
    size (stream n x) ≤ 16*budget d f+1 :=
  (stream_cost f.A f.W 1 f.s n x hn).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (baseline d f)) _)

noncomputable def source (pad : Bool) (f : Frame) := send (start (if pad then N else M) f)

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end


