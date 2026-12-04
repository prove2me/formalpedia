-- Prove2me | Definitions.hex_bd.hex_06.Def_OAIQ684N023
-- name    : OAIQ684N023
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:47:46.46039+00:00
-- url     : https://prove2.me/theorems/bd060731-a0f8-5587-8762-1f0ce860f0d6
-- title:
--   Definitions bundle OAIQ684N023 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 128 declarations of OpenAI's Lean: 43 definitions, 1 inductive type or structure and 84 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Olive.Ticket`, `OAI.Computability.IntegerMultiplication.Olive.formula`, `OAI.Computability.IntegerMultiplication.Olive.tokenx`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.MiddleTotal`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.cutoffInput`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.StageCase`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.TableShape.rowPerm`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.TableShape.rowStep`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.tableRegime`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.RowCommand.RawGroupedRuns`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.RowCommandLow.data`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.RowCommandLow.wide`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.Window.Packets.cost`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.Window.Packets.degree`, `OAI.Computability.NearSquareRoot.Controlled.ReserveStage.flatRead`, `OAI.Computability.NearSquareRoot.Controlled.ReserveStage.flatReads`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digitBank`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digitCmd`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digitRule`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digitStart`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digitStates`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.positiveSlots`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.metric`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTDispatch.qreg`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.controller`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.placement`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.prepared`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.seed`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.input`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.seedRegime`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.BatchFamily`, `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.seeds`, `OAI.Computability.NearSquareRoot.FixedCandidate.framed`, `OAI.Computability.NearSquareRoot.InterchangeROMBinary.Family.command`, `OAI.Computability.NearSquareRoot.InterchangeROMBinary.Family.put`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherMask.backward`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherMask.forward`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherMask.ordinals`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.PositionRunsAt` and 4 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Compass_Screen`, `IntegerMultiplication_Dune_Lace`, `IntegerMultiplication_Dune_Site`, `IntegerMultiplication_Lea_Input`, `IntegerMultiplication_Lea_Output`, `IntegerMultiplication_Moira_Pass`, `IntegerMultiplication_Moira_Sage`, `IntegerMultiplication_Olive_Roll`, `IntegerMultiplication_Olive_Roses`, `NearSquareRoot_CRTControlledReserveAddress`, `NearSquareRoot_CRTPositionEffectiveTable`, `NearSquareRoot_CRTPositionFourCommandCutoff`, `NearSquareRoot_CRTPositionFourCommandRun`, `NearSquareRoot_CRTPositionFourCommandTotal`, `NearSquareRoot_CRTPositionFourCommandWidths`, `NearSquareRoot_CRTPositionNamedOpcode`, `NearSquareRoot_CRTPositionOpcodeCall`, `NearSquareRoot_CRTPositionProgramTable`, `NearSquareRoot_CRTPositionRowCommandClock`, `NearSquareRoot_CRTPositionRowCommandLow`, `NearSquareRoot_CRTPositionRowCommandPackets`, `NearSquareRoot_CRTPositionRowCommandRaw`, `NearSquareRoot_CRTPositionSmallCommand`, `NearSquareRoot_FixedCandidateArenaLiteral`, `NearSquareRoot_FixedCandidateArenaRelease`, `NearSquareRoot_FixedCandidateCRTBatchEffective`, `NearSquareRoot_FixedCandidateCRTBatchEffectiveNamed`, `NearSquareRoot_FixedCandidateCRTBatchKernel`, `NearSquareRoot_FixedCandidateCRTBatchPriceSize`, `NearSquareRoot_FixedCandidateCRTBatchPriceTable`, `NearSquareRoot_FixedCandidateCRTCloth`, `NearSquareRoot_FixedCandidateCRTDirectory`, `NearSquareRoot_FixedCandidateCRTDispatch`, `NearSquareRoot_FixedCandidateCRTDispatchCases`, `NearSquareRoot_FixedCandidateCRTHalfStageBounds`, `NearSquareRoot_FixedCandidateCRTProcedureProfile`, `NearSquareRoot_FixedCandidateCRTSweep`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_FixedLayerFrame`, `NearSquareRoot_InterchangeROMBinaryFamily`, `NearSquareRoot_PhysicalWalshGatherMask`, `NearSquareRoot_PhysicalWalshGatherProgram`, `NearSquareRoot_PhysicalWalshParamLiterals`, `NearSquareRoot_PhysicalWalshPositionCloth`, `NearSquareRoot_PhysicalWalshSelectedCommand`, `NearSquareRoot_PhysicalWalshSwapPrefix`, `NearSquareRoot_ScheduleArithmeticClocks`, `NearSquareRoot_SynchronizedPermutationSweepEffectiveConjugate`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N017`, `OAIQ684N018`, `OAIQ684N019` and `OAIQ684N020` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N025`, `OAIQ684N026` and `OAIQ684N084`; the statements `OAI_Computability_NearSquareRoot_FixedCandidate_ArenaFiles_digits`, `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digits_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_phaseRowBranch` and `OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_ArenaFiles_digits` and `OAI.Computability.NearSquareRoot.FixedCandidate.ArenaFiles.digits_q684`.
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
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b3.hex_ca.Def_OAIQ684N017
import Definitions.hex_38.hex_30.Def_OAIQ684N018
import Definitions.hex_df.hex_22.Def_OAIQ684N019
import Definitions.hex_75.hex_44.Def_OAIQ684N020

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
open Morse Axon Grid Dusk
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)(s:(i:I)→Series (A i))(v:License n len wid s)
variable (x:(i:I)→A i→ Morse.Deck (len i) (wid i) (Scale.W (n i)))
variable (b:(i:I)→ℕ→Grain (Scale.W (n i))) (q:I→Bits.Word)
variable (g:(city n).Has (pub n len b q))
include v g
variable {u:I→Tree}

noncomputable section

omit g in
theorem taxWave :
    ∃ C:ℕ,∀ i, (s i).count*((len i+1:ℝ)*((2^len i*(wid i+1)*(Scale.W (n i)+1)*Grid.tax (Scale.W (n i)):ℕ):ℝ))+1 ≤ C*grant n (Bureau.hue n) i := by
  obtain ⟨k,H⟩:= Param.taxFund 8192
  refine ⟨8193*2*k+1,fun i=>?_⟩
  let t:=n i
  have e:= v.final_p n len wid s i
  have Z : (s i).count*(2^len i)*(wid i+1)*(Scale.W t+1) ≤ 8193*2*ton n i := by
    have U:(s i).count*2^len i*(wid i)=load t:=v.whole i
    calc
      _ ≤ (s i).count*2^len i*(2*wid i)*(8193*P t) := by gcongr <;> first|omega| exact near_ t
      _ = _:=by unfold ton; nlinarith [U] -- multiply U by P explicitly
  have ca : (Grid.tax (Scale.W t):ℝ)*((span_ t:ℝ)+1)≤ (k:ℝ)*hue n i:=
    H t (Scale.W t) (by unfold Scale.W P; omega)
  have q0:(len i:ℝ)≤ span_ t:= by exact_mod_cast v.middle i
  have M := ca.trans' (mul_le_mul_of_nonneg_left (add_le_add_left q0 1) (Nat.cast_nonneg (Grid.tax (Scale.W t))))
  let V:=((s i).count:ℝ)
  have N : V*2^len i*(wid i+1)*(Scale.W t+1)≤8193*2*_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i:=by unfold V _root_.OAI.Computability.IntegerMultiplication.Bureau.token; exact_mod_cast Z
  change V*_+1≤_
  push_cast
  let B:= Grid.tax (Scale.W t)
  change V*((len i+1:ℝ)*(2^len i*(wid i+1)*(Scale.W t+1)*↑B))+1≤_
  have T : 0 ≤ (8193:ℝ)*2*_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i:=by unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; positivity
  have Q:= mint_ n (color_p n) i
  have L : V*2^len i*(wid i+1)*(Scale.W t+1)* (B * (len i+1):ℝ)≤
      8193*2*_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i*(k*hue n i):= mul_le_mul N (by simpa only [add_comm (1:ℝ) (len i:ℝ)] using M) (by positivity) T
  unfold grant at *; nlinarith

include g
set_option maxHeartbeats 500000 in
/-- Full release one FFT axis on flat grammar.  Factors and precision p provided in the Scroll via header, for all ghost payloads uniformly. -/
theorem saga :
    Spun n (hue n) (dust n len wid s x) (dust n len wid s (certn n len wid x b q)) := by
  let Y:= certn n len wid x b q
  apply IntegerMultiplication.Moira.conform s (stepN len) (tendN wid) (scriptv n len wid Y)
  rw [align]
  have W:=primed n len wid s v x
  have t:=authorized n len wid s v b q g (Volume.right W.small)
  let r(i:I)(a:A i):=BOM n len wid x b q i a
  have T : Wood n (dust n len wid s x) (stackRun s fun i a=>ready (r i a)) := by
    exact Strip.coalesce s _ _ t W
  let d (i:I):ℝ:= (len i+1:ℝ)*((2^len i*(wid i+1)*(Scale.W (n i)+1)*Grid.tax (Scale.W (n i)):ℕ):ℝ)
  have L:=liftoff s (fun i a=> ready (r i a)) (fun i a=>react (r i a)) d
    (Morse.money.slide (fun j:Sigma A=>r j.1 j.2))
  obtain ⟨c,P⟩:= taxWave n len wid s v
  exact (inherit T (color_p n)).chain (L.times (mint_ n (color_p n)) c P)
end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Pass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Param Halo Scale Brief Carry Strip Code Cap Echo Cone
open Morse Adic Dusk Axon Earth Grid Bureau Loom
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
variable (x:(i:I)→Farm (n i))
noncomputable section
include h
set_option maxHeartbeats 750000
theorem invokeB(i:I)(p : primeV (n i)):
    certn n (reach ∘ n) (wall ∘ n) (aX n h x) (β0 n b) (q0 n h) i p=
      aX n h (toB n h b x) i p := by
  let m:=n i
  funext v y
  change Morse.pulse (Scale.F _) (q0 n h i) _ _ v =
    Halo.orbit (sightB (h i)) _ _ (uX _ p (localE _ v) y)
  change _=Halo.orbit _ _ _ ((sightB (h i)).symm (lonely (localE _ v),p,y))
  rw [Halo.cup]
  exact (Morse.apex (q:=q0 n h i) (b:=β0 n b i) (fun t=>x i (uX (h i) p t y)) v).symm

include V
theorem cenotaph :
    Spun n (hue n) (LandN n h x) (LandN n h (toB n h b x)) := by
  have H:= saga n (reach ∘ n) (wall ∘ n) (poets n) (licenseB n h) (aX n h x)
    (β0 n b) (q0 n h) (q0_B n h b V)
  have e:= funext (fun i=>funext (fun p=>invokeB n h b x i p))
  rw [e] at H
  have t(x:(i:I)→Farm (n i)): dust n (reach ∘ n) (wall ∘ n) (poets n) (aX n h x)=LandN n h x :=
    funext (dustB n h x)
  rwa [t,t] at H

theorem ascent :
    Spun n (hue n) (LandN n h x) (LandN n h (IntegerMultiplication.Moira.toC n h b x)) := by
  have H:=saga n (ell ∘ n) (fun _=>1) (horizon n) (licenseC n h) (cX n h x)
    b (q1 n h) (q1_B n h b V)
  have e:=funext (fun i=>funext (fun p=>invokeC n h b x i p))
  rw [e] at H
  have t(x:(i:I)→Farm (n i)): dust n (ell ∘ n) (fun _=>1) (horizon n) (cX n h x)=LandN n h x :=
    funext (dustC n h x)
  rwa [t,t] at H
end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roses
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀ i,Season (n i))(x y:(i:I)→Farm (n i))
noncomputable section

set_option maxHeartbeats 700000 in
theorem erase (x:(i:I)→Farm (n i)):
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (ξ n h x) (ξ n h (fun _=>0)) := by
  let f:Dusk.Pair→Dusk.Pair:= fun x=>Dusk.gather (x,Dusk.lower x) -- ambiguous
  have e : Easy f:=(Easy.identity.pair lower_easy).compose gather_easy
  have q(i:I)(y:Tri (n i)):
      f (coda (n i) (x i) y)=coda (n i) (0) y :=
    by unfold f coda; dsimp only [Function.comp_apply,Pi.zero_apply]; rw [lowered, meet,add_neg_cancel]
  let p:= fun i=>pet n h x i
  have u : Volume (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (send ∘ p):=by
    have M:=sedan n h x
    change Volume _ (ξ n h x) at M
    unfold Function.comp p
    simp_rw [← med]
    exact M
  have U:= Carries.func (chargep n) u (List.map f) e.mapping
  have eq i : List.map f (p i)=pet n h (fun i=>0) i:=by
    unfold p pet; rw [Series.map_tab]
    exact congrArg ((Halo.walk (h i)).tab (B:=Dusk.Pair)) (funext fun j=>q i j)
  change Carries _ (fun i=>LandN n h x i) (fun i=>LandN n h (fun i=>0) i)
  simp_rw [med]
  change Carries _ _ (fun i=>send ((List.map f) (p i))) at U
  simp only [eq] at U; exact U
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roll
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀i,Season (n i))
variable (N:I→ℕ)(a:Realizes r N) (f:I→ℝ)(hf:∀ i,1≤f i)
noncomputable section
variable (o:(i:I)→Fin (N i)→Fx n i→Fx n i)
noncomputable abbrev formula (v:Ctx n N) : Fx n (pivot n N v) :=
  o (pivot n N v) (Dial.focus N v) v.1.value.1
noncomputable abbrev tokenx (v:Ctx n N)(x: Fx n (pivot n N v)):= flat (h (pivot n N v)) x
-- Kit
noncomputable abbrev Ticket :=
  Mid (n ∘ pivot n N) (rctx n N a) (f ∘ pivot n N)
    (fun v=> tokenx n h N v (v.1.value.1))
    (fun v=> tokenx n h N v (formula n N o v))

theorem value0 (x:(i:I)→Tr n i) : close n (fun i=>Rz n h i (x i)) :=
  (sedan n h (fun i=>(x i).1)).fork (sedan n h (fun i=>(x i).2)) (chargep n)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Compass_Screen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Compass
open Scale Param Strip Dims Code Halo Olive Echo Brief Bureau Grid Cone Phase Net Dusk
open Well
variable {I:Type}(n:I→ℕ)
variable (h:∀ i,Season (n i))(x y:(i:I)→Farm (n i))
noncomputable section
theorem point:
    Spun n (hue n) (together (V n h x) (V n h y)) (V n h (tip n x y)) := by
  let J(i:I):=Halo.walk (h i)
  let o(p:(i:I)→Farm (n i))(i:I)(a:Tri (n i)):=send (coda (n i) (p i) a)
  have e(p:(i:I)→Farm (n i)) :
      stackRun J (o p)=V n h p:=rfl
  let L:=together (V n h x) (V n h y)
  have g:= (sedan n h x).fork (sedan n h y) (chargep n)
  change close n L at g
  have Q:= me g
  let W := Scale.W ∘ n
  let F:= Scale.F ∘ n
  let v:= guide_city n
  let S:=Scale.birthday h
  let d:=Carry.Figure.repeated (Carry.Figure.natural (r:=city n) 2) ((guide_city n).exSize n)
  have ixx: Wood n L (fun i=>send (Code.tally (J i).count)) := by
    have Q:= (scoop g).chain (dispatchT (Param.load ∘ n) d (fun i=>Nat.le_mul_of_pos_right _ (budget_p _)))
    simpa only [J,census,Function.comp_def] using Q
  have f0:Wood n L (fun i=>send (Code.tally (F i))) := rescue g (S.fraction n)
  have B:= Strip.spread J (fun i=>send (Code.tally (F i))) (ixx.twice f0)
  have r : Wood n L (stackRun J fun i _=>send (Code.tally (F i))) := B (by
    refine ⟨20000,fun i=>?_⟩
    rw [census (h i)]
    change _*(size _:ℝ)≤_
    rw [size_tally,Code.tally_length]
    unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton F Scale.F
    have p : 1≤(P (n i):ℝ):=by exact_mod_cast budget_p _
    have v : 1≤(load (n i):ℝ):=by exact_mod_cast (Nat.pow_pos (by decide):1≤load (n i))
    push_cast
    dsimp only [Function.comp_apply]
    push_cast
    nlinarith)
  have q(p:(i:I)→Farm (n i)): close n (V n h p):=sedan n h p
  have X:=Q.chain (Carries.dropRight Q.budget (q x) (q y))
  have Y:=Q.chain (Carries.dropLeft Q.budget (q x) (q y))
  rw [← e] at X Y -- might no occurrence L abbrev
  let A i (j:Tri (n i)): Tree:=send ((coda (n i) (x i) j),(Code.tally (F i),coda (n i) (y i) j))
  have U:Wood n L (stackRun J A):=
    Strip.coalesce J (o x) _ X (Strip.coalesce J _ _ r Y)
  let idx:=Σ i:I,Tri (n i)
  let root(v:idx):=v.1
  let f(v:idx): Grid.Orb:=(Code.tally (F v.1),coda _ (y v.1) v.2)
  have H:= Grid.ferry (W ∘ root) f (fun v:idx=> x v.1 v.2) 12 (by
    intro v
    unfold f; rw [size_prod]; dsimp only; rw [size_tally,Code.tally_length,coda,Function.comp_apply,Dusk.volume]
    have z: F v.1≤W v.1:=by unfold F W Scale.F Scale.W Function.comp; dsimp; omega
    change _≤12*(W v.1+1); change 2*F v.1+1+(4*(W v.1+1)+3)+1≤_; omega)
  have M:= liftoff J A (o (tip n x y)) (Grid.cost W) H
  rw [← e]
  have P0:= inherit U (color_p n)
  apply P0.chain
  obtain ⟨k,t⟩:= taxFund 8192
  apply M.times P0.budget (8193*k+1)
  intro i
  rw [show (J i).count=load (n i) from census (h i)]
  unfold Grid.cost grant _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  let m:=n i
  push_cast
  have p : (1:ℝ)≤Param.fund m:= Param.fund1 _
  have E:=mint_ n (color_p n) i
  have a : (W i:ℝ)+1 ≤ 8193*(P m):=by exact_mod_cast near_ m
  have b:(Grid.tax (W i):ℝ)≤ k*(Param.fund m):=
    calc
      _ ≤ Grid.tax (W i)*((span_ m:ℝ)+1):=le_mul_of_one_le_right (by positivity) (by simp)
      _ ≤ _ := t m _ (by unfold W Scale.W; change 8192*budget m≤_; omega)
  have L:= mul_le_mul a b (Nat.cast_nonneg _) (by have := budget_p m; positivity)
  have Z:= mul_le_mul_of_nonneg_left L (Nat.cast_nonneg (α:=ℝ) (load m))
  unfold grant _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton at E
  unfold m Bureau.hue at *
  push_cast at E
  nlinarith
end
end Compass

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Site
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
include h
include T
variable {p:I→Tree}(U:close n p)
include U
theorem baseM :
    Mix n r p (Mask n fun _ _=>true):= by
  let s i:=load (n i)
  have M:Figure r s := (Figure.natural 2).repeated (T.guide.exSize n)
  have v := dispatchS T s M (fun i=>Nat.le_mul_of_pos_right (s i) (budget_p _))
  have V:= (Well.start_ T U).chain v
  have G:=V.chain (Carries.func V.budget V.out (fill true) (easy_fill _ Easy.identity))
  unfold Mask
  rw [Wave.specs]
  change Mix n r p (fun i=>send ((bot (criterion (n i))).tab (fun a=>true)))
  have e(i):(bot (criterion (n i))).tab (fun _=> true)=fill true (Code.tally (s i)):= by
    unfold Series.tab; rw [List.map_const']; change List.replicate (bot (criterion (n i))).count true=_
    rw [samples n h i]; simp [fill]
    rfl
  simp_rw [e]; exact G
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Lace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave Dusk
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
variable (z:(i:I)→ Cone.Farm (n i))
noncomputable section

include h
omit h
include T
variable {p:I→Tree}(U:close n p)
include h U
theorem emptySite :
    Well.Mix n r p (fun i=>send ((fullF n i).tab (fun _=>Dusk.mark (0:Cone.G (n i))))) := by
  let s:= load ∘ n
  have E : Figure r s:= (Figure.natural 2).repeated (T.guide.exSize n)
  have H:(fun i=>(fullF n i).count)=s:=funext fun i=> samples n h i
  have v:= (Well.start_ T U).chain (dispatchS T s E (fun i=>Nat.le_mul_of_pos_right _ (budget_p _)))
  rw [← H] at v
  have o:=Well.start T U (ink0 n T)
  have J:= spread (fullF n) (fun i=>send (Dusk.mark (0:Cone.G (n i)))) (v.twice o)
    (⟨80000,fun i=>by
      change _*(size (Dusk.mark _):ℝ)≤_
      rw [Dusk.volume]
      have a:=near_ (n i); have b:0<P (n i):=budget_p _
      rw [samples n h]
      unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; norm_cast
      have c:1≤load (n i):=Nat.pow_pos (by decide)
      unfold Scale.W at *
      nlinarith⟩)
  unfold stackRun at J
  simp_rw [stripe_eq' (fullF n _) (fun _=>Dusk.mark (0:Cone.G (_)))] at J
  exact J
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Input
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits
noncomputable section
-- msb
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))(x:I→Word)(hx:∀ i,(x i).length=n i)

include h hx

-- data transfer
variable {Z:Type}[Codec Z]
theorem loomso :
    Wood n (send ∘ x) (Lexi n (water n x)) := by
  have E:=sizeInput n x hx
  let a:= scoop E
  have J:= me E
  let p:= P ∘ n; let k:=tagK n
  have L:= (a.chain (planT n h _ (tagP n) 1 (fun i=>Nat.le_mul_of_pos_left _ (le_refl 1)))).twice (a.chain (periodT n h))
  have V:=L.twice (J.chain (Carries.func J.budget J.out List.reverse Easy.reverse))
  have V': Wood n (send ∘ x) (fun i=>send (List.ofFn (rays n x i))):= by
    let y i:= ((List.replicate (k i) (Code.tally (p i)),Code.tally (k i*p i)),(x i).reverse)
    have q:= V.chain (Carries.func V.budget (show Volume (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (send ∘ y) from V.out) saw sawE)
    unfold Function.comp at q
    simp_rw [y,sawn] at q
    exact q
  let J₀:=(Scale.birthday h).fraction n
  have W:= a.chain (planT n h _ (dispatch J₀) 4096 (fun i=>le_refl (Scale.F (n i))))
  have w(i):stripT n (Scale.F ∘ n) i=send (List.replicate (k i) (Code.tally (Scale.F (n i)))):=rfl
  have B:= V'.twice W
  let z:I →List Word × List Tally:= fun i=> (List.ofFn (rays n x i),List.replicate (k i) (Code.tally (Scale.F (n i))))
  have G:=B.chain (Carries.func B.budget (show Volume (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (send ∘ z) from B.out) (lock pedal [] []) (easy_lock _ pedalE _ _))
  have Y(i:I): lock pedal ([]:Word) [] (z i)=List.ofFn (Dusk.mark ∘ water n x i):= by
    unfold z k tagK
    dsimp only [Function.comp_apply]
    rw [maskLock (m:=boxes ..)] -- boxes .. fills too much
    congr 1
    funext j
    exact runs (n i) (lotP n x i j)
  simp_rw [Y] at G
  exact G
end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Output
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dusk Cone Param Scale Bureau Birch Grid Strip Dune Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))
variable (x:(i:I)→GrainV (n i))
include h

theorem leaf :
    Wood n (Lexi n x) (fun i=>send (emit n x i)):= by
  -- Dune.small_ requires Guild, supply sth separately via e(:close Lexi) or use # args. derive size here. parameter instead!
  have e0:close n (Lexi n x):= Dune.small_ n h x
  let p:=scoop e0
  have g:=guide_city n
  have v:= (Scale.birthday h).fraction n
  have c:Realizes (city n) (wx ∘ n):= v.minused (.fix 1)
  have w:=planT n h (wx ∘ n) (dispatch c) 4096 (fun i=> Nat.sub_le ..)
  let l i : List Dusk.Pair × List Tally:=(List.ofFn (Dusk.mark ∘ x i), List.replicate (boxes (n i)) (Code.tally (wx (n i))))
  have T₀: Wood n (Lexi n x) (send ∘ l):=(me e0).twice (p.chain w)
  let f(x:Dusk.Pair×Tally):=roundedG (x.2,x.1)
  have m:= T₀.chain (Carries.func T₀.budget (y:=l) T₀.out (lock f ([],[]) []) (easy_lock _ (Easy.exchange.compose fluent) _ _))
  have W i: lock f ([],[]) [] (l i)=List.ofFn (ear n x i):= maskLock _ _ f (mark ∘ x i) _
  simp_rw [W] at m
  have d:=tagP n
  have a:= p.chain ((planT n h _ d 1 (fun i=> Nat.le_mul_of_pos_left _ (le_refl 1))).twice d)
  let s i:=(Code.tally (2*n i),List.ofFn (ear n x i),scale0 (boxes (n i)) (P (n i)))
  have y:Wood n (Lexi n x) (send ∘ s):= (p.chain (lengthT n)).twice (m.twice a)
  exact y.chain (Carries.func y.budget y.out spritz spritzE)
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledReserveAddress
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical record addresses for the reserved-position schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled
open IntegerMultiplication.Adic
noncomputable section

variable {k lo hi : ℕ}

namespace ReserveStage

/-- Address read by a forward swap pass, the middle pass, and the reversed swap pass. -/
noncomputable def flatRead (s : ReserveStage k lo hi) (m : Equiv.Perm (Block 2 k)) : Equiv.Perm (Block 2 k) :=
  ((swapsFlat s.moves.reverse).trans m).trans (swapsFlat s.moves)

theorem flatRead_prefixBit (s : ReserveStage k lo hi) (m : Equiv.Perm (Block 2 k))
    (reads : ∀ y j, prefixBit (m y) j = prefixBit y (ReserveMiddle.extend lo hi s.inner j))
    (y : Block 2 k) (j : Fin k) :
    prefixBit (s.flatRead m y) j = prefixBit y (s.act j) := by
  rw [flatRead, Equiv.trans_apply, Equiv.trans_apply, swapsFlat_prefixBit, reads,
    swapsFlat_reverse_prefixBit]
  rfl

/-- The address read by a sequence of physical stages, listed in execution order. -/
noncomputable def flatReads (stages : List (ReserveStage k lo hi)) (m : ReserveStage k lo hi → Equiv.Perm (Block 2 k)) :
    Equiv.Perm (Block 2 k) :=
  stages.foldr (fun s tail => tail.trans (s.flatRead (m s))) (Equiv.refl _)

theorem flatReads_prefixBit (stages : List (ReserveStage k lo hi))
    (m : ReserveStage k lo hi → Equiv.Perm (Block 2 k))
    (reads : ∀ s ∈ stages, ∀ y j, prefixBit (m s y) j = prefixBit y (ReserveMiddle.extend lo hi s.inner j))
    (y : Block 2 k) (j : Fin k) :
    prefixBit (flatReads stages m y) j = prefixBit y (stages.foldl (fun z s => s.act z) j) := by
  induction stages generalizing j with
  | nil => rfl
  | cons s stages ih =>
    change prefixBit (s.flatRead (m s) (flatReads stages m y)) j = _
    rw [flatRead_prefixBit _ _ (reads s List.mem_cons_self)]
    exact ih (fun t ht => reads t (List.mem_cons_of_mem s ht)) (s.act j)

theorem four_flatReads (q : Equiv.Perm (Fin k)) (cap : lo + hi ≤ k / 2 - 2)
    (m : ReserveStage k lo hi → Equiv.Perm (Block 2 k))
    (reads : ∀ s ∈ four q cap, ∀ y j,
      prefixBit (m s y) j = prefixBit y (ReserveMiddle.extend lo hi s.inner j)) :
    flatReads (four q cap) m = flatBitPullback q := by
  apply eq_flatBitPullback
  intro y j
  rw [flatReads_prefixBit _ _ reads, four_act]

/-- Four physical passes on the interior fields suffice. The high/low packing
and all forward and reversed flat swaps are included in the address equality. -/
theorem four_middleReads (q : Equiv.Perm (Fin k)) (cap : lo + hi ≤ k / 2 - 2)
    (m : ReserveStage k lo hi → Equiv.Perm (Block 2 (k - lo - hi)))
    (reads : ∀ s ∈ four q cap, ∀ y j, prefixBit (m s y) j = prefixBit y (s.inner j)) :
    flatReads (four q cap) (fun s => ReserveTile.lift (by omega) (m s)) = flatBitPullback q := by
  apply four_flatReads
  intro s hs
  exact ReserveTile.lift_prefixBit _ _ _ (reads s hs)

/-- The coordinate action holds without auxiliary choices when the interior
uses its canonical physical bit permutation. -/
theorem four_canonicalReads (q : Equiv.Perm (Fin k)) (cap : lo + hi ≤ k / 2 - 2) :
    flatReads (four q cap) (fun s => ReserveTile.lift (by omega) (flatBitPullback s.inner)) =
      flatBitPullback q :=
  four_middleReads q cap _ (fun s _ => flatBitPullback_prefixBit s.inner)

end ReserveStage
end
end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data packets and resource accounting for a fixed multiplication candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint Space

noncomputable def framed {n : ℕ} (r : Array n) : Tree := send (tally n, records r)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionProgramTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The uniform table regime for a flat position-permutation sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic IntegerMultiplication.Loom Reflections

namespace TableShape

noncomputable def rowStep (s : TableShape) (q : Op) (f : s.Data) := f ∘ nativeOp s.k (guardWidth s.k) q

noncomputable def rowPerm (s : TableShape) (q : Op) : Equiv.Perm s.Data :=
  (show Function.Involutive (rowStep s q) from by
    intro f; funext a; exact congrArg f (nativeOp_twice _ _ q a)).toPerm (rowStep s q)

end TableShape

noncomputable abbrev StageCase := (s : TableShape) × {q // q ∈ s.stream} × s.Data

noncomputable def tableRegime : Regime StageCase where
  scale := fun i => i.1.k
  header := fun i => i.1.key i.2.1
  gauge := tableHeader_key_dom (fun i : StageCase => i.1.k) (fun i => i.1.p) (fun i => i.2.1.val) (fun i => i.2.1.property)

theorem table_wf (i : StageCase) : WellFormed i.1.k (guardWidth i.1.k) i.2.1.val :=
  assemble_valid i.1.p _ i.2.1.property

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionOpcodeCall
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Canonical physical input for a named position opcode -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom NamedPacked

theorem opAt_table {ρ : ℝ} {c : Cmd} (h : OpAt c ρ id) :
    BreezeAt c (Spindle.modes (fun i : StageCase => i.1.k) (τ:=ρ)) tableRegime
      (fun i => (line 2 i.1.k).count) (fun i => i.1.width)
      (fun i => Tree.fork (i.1.key i.2.1) (i.1.packet i.2.2)) (fun i => i.1.packet (i.1.rowStep i.2.1 i.2.2)) := by
  let pick (i : StageCase) : Call id := ⟨i.1.k,i.2.1.val,table_wf i,i.1.width,i.2.2⟩
  exact h.on pick

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for low packing around a generated middle permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandLow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip NearSquareRoot.Space CommonRegisters GeneratorSyntax
open PositionProgram Window

noncomputable section

/-- Logical indexing used by the grouped table program. -/
noncomputable def wide (z : Window.Row) := (line 2 z.1.lo).cart (Window.natural z)

noncomputable def data (z : Window.Row) (a : Block 2 z.1.mid) (j : Block 2 z.1.lo × Fin z.1.w) : Bead :=
  Window.src z ((prefixView rfl).cast (a,j.1)) j.2

theorem groupedIn_eq :
    groupedIn = cloth (fun z : Window.Row => line 2 z.1.mid) wide data := rfl

theorem groupedOut_eq : groupedOut = cloth (fun z : Window.Row => line 2 z.1.mid) wide
    (fun z a => data z ((permuteNative z.1.perm.symm).symm a)) := by
  funext z
  apply congrArg (stripe _)
  funext a
  apply congrArg (stripe _)
  funext j
  change send (Window.dst z ((prefixView rfl).cast (a,j.1)) j.2) =
    send (Window.src z ((prefixView rfl).cast ((permuteNative z.1.perm.symm).symm a,j.1)) j.2)
  rw [permuteNative_symm_pullback, Equiv.symm_symm]
  exact congrArg (fun t => send (z.1.record t j.2))
    (ReserveTile.lift_view z.1.fit (flatBitPullback z.1.perm) z.2 a j.1)

end
end Controlled.PositionRows.RowCommandLow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandPackets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for carving and collecting the high-prefix row packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.Window.Packets

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom
open NearSquareRoot.Space NearSquareRoot.EffectiveBoundedTask

noncomputable section

noncomputable def degree : ℕ := program.degree

/-- The unconditional window budget includes the ruler work and the sizes of both row streams. -/
noncomputable def cost : Window → ℕ := program.cost

/-- The fixed program files act on every window, including windows with no reserved bits. -/
theorem allRuns : Runs preCmd cost cost (fun x => Tree.fork (regime.header x) (flat x)) ins ∧
    Runs postCmd cost cost outs result :=
  ⟨program.prepare, program.gather⟩

end
end Controlled.PositionRows.Window.Packets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the named grouped table program to its physical row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom PositionProgram
noncomputable section

/-- The original P192 table clock on the canonical grouped record family
implies the exact fixed-row clock used by the physical scan. -/
theorem groupedRunsOfClock {c : Cmd} {ρ : ℝ} (positive : 0 ≤ ρ) (d : ℕ)
    (run : EffectiveTask.Runs c (fun z : Window.Row =>
      ⌈tableRate ρ z.1.mid ((RowCommandLow.wide z).count+(z.1.mid+1)^d)⌉₊)
      (together (fun z => send (Reflections.table z.1.perm.symm))
        (cloth (fun z => line 2 z.1.mid) RowCommandLow.wide RowCommandLow.data))
      (cloth (fun z => line 2 z.1.mid) RowCommandLow.wide (fun z a =>
        RowCommandLow.data z ((permuteNative z.1.perm.symm).symm a)))) : GroupedRuns c ρ := by
  have data : EffectiveTask.Runs c (fun z : Window.Row =>
      ⌈tableRate ρ z.1.mid ((RowCommandLow.wide z).count+(z.1.mid+1)^d)⌉₊)
      RowCommandLow.middleInput RowCommandLow.groupedOut := by
    simpa only [RowCommandLow.middleInput,RowCommandLow.groupedIn_eq,RowCommandLow.groupedOut_eq] using run
  refine ⟨d,fun select low => (data.on select).bound 1 (fun i => ?_)⟩
  let x := (select i).1
  let w := 2^x.lo*x.w
  have hw : (RowCommandLow.wide (select i)).count = w := by
    simp only [RowCommandLow.wide,Window.natural,Series.count_cart,lineSize,Series.count_natural,w,x]
  have mid : x.mid ≤ x.k := by unfold Window.mid; omega
  have slack : (x.mid+1)^d ≤ w :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ mid) d).trans
      ((payload_capacity d x.k x.w x.pos).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (low i))))
  have positiveRate : 0 ≤ positionRate ρ x.mid := (by norm_num : (0:ℝ) ≤ 1).trans (one_le_positionRate positive _)
  have hr : 2 * positionRate ρ x.mid ≤ positionFactor ρ x.k := positionFactor_pays positive mid
  change ⌈tableRate ρ x.mid ((RowCommandLow.wide (select i)).count+(x.mid+1)^d)⌉₊+1 ≤
    1*(2^x.mid*w*positionFactor ρ x.k+1)
  rw [one_mul,hw]
  apply Nat.add_le_add_right
  apply Nat.ceil_le.mpr
  rw [tableRate_eq]
  push_cast
  have ex : (((x.mid:ℝ)+1)^d) ≤ (w : ℝ) := by exact_mod_cast slack
  calc
    _ ≤ (2:ℝ)^x.mid * ((w:ℝ)+w) * positionRate ρ x.mid := by gcongr
    _ = (2:ℝ)^x.mid * w * (2*positionRate ρ x.mid) := by ring
    _ ≤ _ := by gcongr

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionEffectiveTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A generated P192 command for the complete position-table sweep -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom CommonRegisters GeneratorSyntax Reflections Filter
open EffectiveTask NamedPacked

theorem sweep_runs {c : Cmd} {ρ : ℝ} (dispatch : OpAt c ρ id) :
    ∃ d C : ℕ, Runs (sweepCmd c) (fun i : (s : TableShape) × s.Data =>
      i.1.stream.length * ((C+2)*⌈tableMass ρ i.1 d⌉₊) + 1)
      (fun i => .fork (Task.forest i.1.key i.1.stream) (i.1.packet i.2))
      (fun i => i.1.packet (i.2 ∘ (permuteNative i.1.p).symm)) := by
  obtain ⟨_,d,carry⟩ := opAt_table dispatch
  have hmass (i : StageCase) : runrate (Spindle.modes (fun i : StageCase => i.1.k) (τ := ρ)) tableRegime
      (fun i => (line 2 i.1.k).count) (fun i => i.1.width) d i = tableMass ρ i.1 d := by
    simp only [mass,runrate,lineSize,tableRegime,Spindle.modes,tableMass,Nat.cast_add,Nat.cast_one]
  obtain ⟨C,hC⟩ := carry.small.left
  let amt (s : TableShape) := ⌈tableMass ρ s d⌉₊
  have prog : Runs c (fun i : StageCase => amt i.1) (fun i => .fork (i.1.key i.2.1) (i.1.packet i.2.2))
      (fun i => i.1.packet (i.1.rowPerm i.2.1 i.2.2)) :=
    carry.release.conform (fun i => congrArg Nat.ceil (hmass i)) (fun _ => rfl) (fun _ => rfl)
  have cost (s : TableShape) (q : Op) (hq : q ∈ s.stream) :
      amt s + (s.key q).count + 1 ≤ (C+2)*amt s := by
    let i : StageCase := ⟨s,⟨q,hq⟩,fun _ _ => 0⟩
    have cap : ((s.key q).count:ℝ) ≤ C * tableMass ρ s d := (hmass i) ▸ (hC i)
    have one : (1:ℝ) ≤ tableMass ρ s d := (hmass i) ▸ carry.budget i
    have big : 1 ≤ amt s := by exact_mod_cast one.trans (Nat.le_ceil _)
    have keycap : (s.key q).count ≤ C*amt s := by
      exact_mod_cast cap.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
    rw [Nat.add_mul]
    omega
  have run := physicalScheduleRuns TableShape.stream TableShape.key TableShape.packet TableShape.rowPerm
    (fun s _ => amt s) (fun s => (C+2)*amt s) c prog cost
  refine ⟨d,C,run.conform (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  exact congrArg i.1.packet (assemble_native_rows (G := guardWidth i.1.k) (by simp [guardWidth]) i.1.p i.2)

/-- One slack exponent works for all word widths, image tables, real payload
widths, and contents. The same named program runs at every one of them. -/
theorem tableCmd_runs {c : Cmd} {ρ : ℝ} (positive : 0 ≤ ρ) (dispatch : OpAt c ρ id) :
    ∃ D : ℕ, ∀ {X : Type} (k : X → ℕ) (p : (x : X) → Equiv.Perm (Fin (k x)))
      {U : X → Type} (u : (x : X) → Series (U x)) (f : (x : X) → Block 2 (k x) → U x → Bead),
      Runs (tableCmd c) (fun x => ⌈tableRate ρ (k x) ((u x).count+(k x+1)^D)⌉₊)
        (together (fun x => send (table (p x))) (cloth (fun x => line 2 (k x)) u f))
        (cloth (fun x => line 2 (k x)) u (fun x a => f x ((permuteNative (p x)).symm a))) := by
  obtain ⟨d,C,sweep⟩ := sweep_runs dispatch
  obtain ⟨a,B,setup⟩ : HeaderRuns tablePrepCmd := header_exists.choose_spec
  let D := max a d
  refine ⟨D,?_⟩
  intro X k p U u f
  let s (x : X) : TableShape := ⟨k x,p x,(u x).count⟩
  let forward (x : X) (v : Block 2 (k x) → U x → Bead) : (s x).Data :=
    fun b i => v b ((u x).follow i)
  let row (x : X) : (s : TableShape) × s.Data := ⟨s x,forward x (f x)⟩
  have packed (x : X) (v : Block 2 (k x) → U x → Bead) :
      (s x).packet (forward x v) = stripe (line 2 (k x)) (fun y => stripe (u x) (fun t => send (v y t))) := by
    apply congrArg (stripe _)
    funext t
    exact stripe_natural_follow (u x) (fun i => send (v t i))
  have r := (setup.comp sweep).on row
  have t := r.conform (fun _ => rfl)
    (show ∀ x : X, _ = together (fun x => send (table (p x))) (cloth (fun x => line 2 (k x)) u f) x from
      fun x => congrArg (Tree.fork (send (table (p x)))) (packed x (f x)))
    (show ∀ x : X, _ = cloth (fun x => line 2 (k x)) u (fun x y => f x ((permuteNative (p x)).symm y)) x from
      fun x => packed x (fun y => f x ((permuteNative (p x)).symm y)))
  apply t.bound (B + 5412*(C+2) + 2)
  intro x
  let K := B + 5412*(C+2) + 2
  let rate := tableRate ρ (k x) ((u x).count+(k x+1)^D)
  have le := table_raw_clock_le positive (s x) a d D B C (le_max_left ..) (le_max_right ..)
  have cl : B*((s x).k+1)^a + (s x).stream.length*((C+2)*⌈tableMass ρ (s x) d⌉₊) + 2 ≤ K*⌈rate⌉₊ := by
    exact_mod_cast le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil rate) (Nat.cast_nonneg K))
  exact (by simpa only [Function.comp_apply,row,Nat.add_assoc] using cl : _ ≤ K*⌈rate⌉₊) |>.trans
    (Nat.mul_le_mul_left K (Nat.le_succ _))

theorem tableCmd_grouped {c : Cmd} {ρ : ℝ} (positive : 0 ≤ ρ) (dispatch : OpAt c ρ id) :
    PositionRows.RowCommand.GroupedRuns (tableCmd c) ρ := by
  obtain ⟨D,run⟩ := tableCmd_runs positive dispatch
  exact PositionRows.RowCommand.groupedRunsOfClock positive D
    (run _ _ PositionRows.RowCommandLow.wide PositionRows.RowCommandLow.data)

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshParamLiterals
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing a physical Walsh command to two fixed parameters

The emitted prefix pushes the unary base and branching factor in register
zero and pairs them with the untouched run-time input. The cost constant
may depend on those two literals. All parameter choices use the same register
names as the joint interpreter together with register zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.ParamLiterals

open IntegerMultiplication Code CommonRegisters GeneratorSyntax EffectiveBoundedTask

theorem runs {I : Type} (A W : ℕ) {core : Cmd} {t s : I → ℕ} {u v : I → Tree}
    (h : EffectiveBoundedTask.Runs core t s (fun i => .fork (literal A W) (u i)) v)
    (input : ∀ i, (u i).count ≤ s i) : EffectiveBoundedTask.Runs (command A W core) t s u v := by
  let c := (Task.prepare 0 (literal A W)).join (pack 0)
  have prefixRun : EffectiveBoundedTask.Runs c (fun _ : I => 0) (fun i => (u i).count+0)
      u (fun i => .fork (literal A W) (u i)) := by
    apply EffectiveBoundedTask.Runs.of_time
    refine ⟨5*(literal A W).count+3,fun i env deck => ?_⟩
    simpa only [Nat.zero_add,Nat.mul_one] using
      (Task.fits_prepare 0 (literal A W) env (pile 0 (u i) deck)).join
        (fits_pack (literal A W) (u i) deck 0 env)
  exact (prefixRun.mono (fun _ => Nat.zero_le _) (fun i => by simpa using input i)).sequence h

end PhysicalWalsh.ParamLiterals

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named width guard for the position commands

The cutoff is emitted as a unary literal. The fixed comparison command reads
the actual table length and retains the original table and data for the
selected branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter
open Reflections (Table table)

noncomputable section

/-- The physical input contains the actual permutation table next to its data. -/
noncomputable def cutoffInput {I : Type} {k : I → ℕ} (p : ∀ i, Equiv.Perm (Fin (k i))) (data : I → Tree)
    (i : I) := Tree.fork (send (table (p i))) (data i)

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact native action of the generated four-stage position command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic
open IntegerMultiplication.Loom PositionProgram NearSquareRoot.Space KernelEffectiveFamily CommonRegisters
open EffectiveBoundedTask GeneratorSyntax ReserveStage PositionRows
noncomputable section

theorem takeStep {k lo hi : ℕ} (stages : List (ReserveStage k lo hi))
    (m : ReserveStage k lo hi → Equiv.Perm (Block 2 k)) {j : ℕ} (h : j < stages.length)
    (x : Block 2 k) : flatReads (stages.take (j+1)) m x =
      flatReads (stages.take j) m (stages[j].flatRead (m stages[j]) x) := by
  rw [List.take_succ_eq_append_getElem h]
  generalize stages[j] = s
  generalize stages.take j = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    change a.flatRead (m a) (flatReads (l++[s]) m x) = a.flatRead (m a) _
    exact congrArg (a.flatRead (m a)) ih

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandWidths
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two reserve widths from the runtime position table -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Staff
open IntegerMultiplication.Carry IntegerMultiplication.Strip
open NearSquareRoot.GeneratorSyntax NearSquareRoot.CommonRegisters NearSquareRoot.KernelEffectiveFamily
open NearSquareRoot.EffectiveBoundedTask
open Reflections (Table table)

noncomputable section

theorem widthHeader_value (a b : ℕ) {k : ℕ} (p : Equiv.Perm (Fin k)) :
    widthHeader ((tally a, tally b), table p) = (tally (payloadBits a k), tally (payloadBits b k), table p) := by
  simp [widthHeader, Reflections.table]

/-- Reserve preparation runs at linear cost in the array volume. It also computes
both widths when their sum exceeds the address width. -/
theorem width_runs {I : Type} (a b : ℕ) (k V : I → ℕ) (p : ∀ i, Equiv.Perm (Fin (k i)))
    (area : ∀ i, 2^(k i) ≤ V i) (data : I → Tree) (C : ℕ) (cap : ∀ i, (data i).count ≤ C*V i) :
    EffectiveBoundedTask.Runs (widthCmd a b) V V
      (fun i => .fork (send (table (p i))) (data i))
      (fun i => .fork (send (tally (payloadBits a (k i)),tally (payloadBits b (k i)), table (p i))) (data i)) := by
  obtain ⟨t, poly, run⟩ := coreProgram.choose_spec
  let input (i : I) : WidthInput := ((tally a,tally b),table (p i))
  have sizeTab : Dom k (fun i => size (table (p i))) := ⟨2,2,fun i => Reflections.table_size (p i)⟩
  have sizeInput : Dom k (fun i => size (input i)) := by
    simpa only [input, size_prod] using
      (((Dom.const k (size (tally a,tally b))).add sizeTab).add (Dom.const k 1))
  obtain ⟨A,hA⟩ := chargeHeader area ((poly.map input).sub sizeInput)
  obtain ⟨B,hB⟩ := chargeHeader area sizeTab
  let literal := PhysicalWalsh.ParamLiterals.literal a b
  have tag : EffectiveScale.TimedAt ((Task.prepare 0 literal).join (pack 0)) (fun _ : I => 0)
      (fun i => send (table (p i))) (fun i => send (input i)) :=
    (
        Exists.intro (5 * literal.count + 3) fun (i : I) (env : Env) (r : Deck) =>
          Eq.mpr
            (id
              (congrArg
                (Fits env (Prog.join (Task.prepare 0 literal) (pack 0)) (pile 0 ((fun (i : I) => send (table (p i))) i) r)
                  (pile 0 (literal.fork ((fun (i : I) => send (table (p i))) i)) r))
                (Eq.trans (congrArg (HMul.hMul (5 * literal.count + 3)) (Nat.zero_add 1))
                  (Nat.mul_one (5 * literal.count + 3)))))
            (Eq.mp
              (congrArg
                (Fits env (Prog.join (Task.prepare 0 literal) (pack 0)) (pile 0 ((fun (i : I) => send (table (p i))) i) r)
                  (pile 0 (literal.fork ((fun (i : I) => send (table (p i))) i)) r))
                (Nat.add_assoc (5 * literal.count) 1 2))
              (Fits.join (Task.fits_prepare 0 literal env (pile 0 ((fun (i : I) => send (table (p i))) i) r))
                (fits_pack literal ((fun (i : I) => send (table (p i))) i) r 0 env))))
  have head : EffectiveScale.TimedAt (PhysicalWalsh.ParamLiterals.command a b coreProgram.choose) V
      (fun i => send (table (p i)))
      (fun i => send (tally (payloadBits a (k i)),tally (payloadBits b (k i)),table (p i))) := by
    have h := EffectiveScale.TimedAt.join tag (EffectiveScale.TimedAt.on run input)
    have cut := EffectiveScale.TimedAt.bound (b := V) h (A+1) (fun i => by
      change 0 + t (input i) + 1 ≤ (A+1)*(V i+1)
      have := hA i
      change t (input i) ≤ A*V i at this
      simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one, zero_add]
      omega)
    have output : (send ∘ widthHeader) ∘ input =
        fun i => send (tally (payloadBits a (k i)), tally (payloadBits b (k i)), table (p i)) :=
      funext (fun i => congrArg send (widthHeader_value a b (p i)))
    rw [output] at cut
    exact cut
  have timed := EffectiveScale.TimedAt.left head data
  have result := EffectiveBoundedTask.Runs.of_time timed
  apply result.bound 1 (B+C+3)
  · intro i; simp
  · intro i
    change (send (table (p i))).count+(data i).count+1+V i+1 ≤ (B+C+3)*(V i+1)
    have sizeB : (send (table (p i))).count ≤ B*V i := hB i
    have hd := cap i
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandRaw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted correctness of the generated high-row command

A finite physical row stream admits a common step clock even when its size
does not pay the fast space bound. Both the fast and unrestricted contracts
refer to the identical scan and the identical grouped callback.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom Window.Packets PositionProgram
open NearSquareRoot.Space

noncomputable section

/-- Total correctness on the actual grouped table packets, allowing any finite
clock on each full row. -/
noncomputable def RawGroupedRuns (core : Cmd) : Prop :=
  ∃ t : Window.Row → ℕ, EffectiveTask.Runs core t RowCommandLow.middleInput RowCommandLow.groupedOut

/-- The slack-bearing table theorem runs even on a single short low record. -/
theorem rawGroupedTable {c : Cmd} {ρ : ℝ} (positive : 0 ≤ ρ) (dispatch : OpAt c ρ id) :
    RawGroupedRuns (tableCmd c) := by
  obtain ⟨d,uniform⟩ := tableCmd_runs positive dispatch
  have run := uniform (fun z : Window.Row => z.1.mid) (fun z => z.1.perm.symm)
    RowCommandLow.wide RowCommandLow.data
  refine ⟨fun z => ⌈tableRate ρ z.1.mid ((RowCommandLow.wide z).count+(z.1.mid+1)^d)⌉₊,?_⟩
  rw [RowCommandLow.middleInput,RowCommandLow.groupedIn_eq,RowCommandLow.groupedOut_eq]
  exact run

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic correctness of four position stages at every reserve width

The only geometric condition is the number of fixed endpoints. The arbitrary
clocks in this file need not be bounded by the fast permutation rate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic
open IntegerMultiplication.Loom NearSquareRoot.Space GeneratorSyntax CommonRegisters KernelEffectiveFamily
open ReserveStage PositionRows
noncomputable section

theorem park {I : Type} {a : Cmd} {x y : I → Tree} (s : I → Tree)
    (h : SomeTime a x y) :
    SomeTime (rightCmd a) (fun i => .fork (s i) (x i)) (fun i => .fork (s i) (y i)) := by
  obtain ⟨t,ha⟩ := h
  exact ⟨fun i => (s i).count+t i, (
      Exists.intro (91 + Classical.choose ha) fun (x_1 : I) (env : Env) (r : Deck) =>
        have h₁ := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) (s x_1) env (pile 0 (x x_1) r);
        have h₂ := Classical.choose_spec ha x_1 env (pile 1 (s x_1) r);
        have h₃ := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (s x_1) env (pile 0 (y x_1) r);
        have h₄ := fits_pack (s x_1) (y x_1) r 0 env;
        Fits.mono
          (fits_pair
            (Fits.join
              (Eq.mp
                (congrArg
                  (fun (_a : Deck) => Fits env (move 0 1 2) (pile 0 (s x_1) (pile 0 (x x_1) r)) _a (42 * (s x_1).count))
                  (pile_comm 1 (s x_1) r 0 (x x_1) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                h₁)
              (Fits.join h₂
                (Fits.join
                  (Eq.mp
                    (congrArg
                      (fun (_a : Deck) => Fits env (move 1 0 2) _a (pile 0 (s x_1) (pile 0 (y x_1) r)) (42 * (s x_1).count))
                      (pile_comm 1 (s x_1) r 0 (y x_1) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                    h₃)
                  h₄))))
          (have H := (by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 11 ≤ 91);
          Eq.mpr
            (id
              (congr
                (congrArg LE.le
                  (congrFun'
                    (congrArg HAdd.hAdd
                      (congrFun'
                        (congrArg HAdd.hAdd
                          (congrArg (HAdd.hAdd (42 * (s x_1).count))
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrFun'
                                  (congrArg HAdd.hAdd
                                    (Eq.trans (Nat.mul_add (Classical.choose ha) (t x_1) 1)
                                      (congrArg (HAdd.hAdd (Classical.choose ha * t x_1))
                                        (Nat.mul_one (Classical.choose ha)))))
                                  (42 * (s x_1).count + 1 + 2)))
                              2)))
                        2))
                    4))
                (Eq.trans (Nat.mul_add (91 + Classical.choose ha) ((s x_1).count + t x_1) 1)
                  (congr
                    (congrArg HAdd.hAdd
                      (Eq.trans (Nat.mul_add (91 + Classical.choose ha) (s x_1).count (t x_1))
                        (congr (congrArg HAdd.hAdd (Nat.add_mul 91 (Classical.choose ha) (s x_1).count))
                          (Nat.add_mul 91 (Classical.choose ha) (t x_1)))))
                    (Nat.mul_one (91 + Classical.choose ha))))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (s x_1).count + (Classical.choose ha * t x_1 + Classical.choose ha + (42 * (s x_1).count + 1 + 2) + 2) + 2 + 4 ≤ 91 * (s x_1).count + Classical.choose ha * (s x_1).count + (91 * t x_1 + Classical.choose ha * t x_1) + (91 + Classical.choose ha)))))⟩

theorem stageRaw {I : Type} {k lo hi : I → ℕ} (s : (i : I) → ReserveStage (k i) (lo i) (hi i))
    {a b c : Cmd} {x y z w : I → Tree}
    (f : SomeTime a (fun i => .fork (swapKey (s i)) (x i)) y)
    (m : SomeTime b (fun i => .fork (middleKey (s i)) (y i)) z)
    (g : SomeTime c (fun i => .fork (swapKey (s i)) (z i)) w) :
    SomeTime (stageCmd a b c) (fun i => shell (s i) (x i)) w :=
  before (before (park _ (park _ f)) (park _ m)) g

theorem underRaw {I : Type} {k lo hi : I → ℕ} (s : (i : I) → ReserveStage (k i) (lo i) (hi i))
    {c : Cmd} {x y : I → Tree} (h : SomeTime c x y) :
    SomeTime (underCmd c) (fun i => shell (s i) (x i)) (fun i => shell (s i) (y i)) :=
  park _ (park _ (park _ h))

theorem fourRaw {I : Type} {k lo hi : I → ℕ} {c : Cmd}
    (s : (j : Fin 4) → (i : I) → ReserveStage (k i) (lo i) (hi i)) (v : Fin 5 → I → Tree)
    (h : ∀ j : Fin 4, SomeTime c (fun i => shell (s j i) (v j.castSucc i)) (v j.succ)) :
    SomeTime (fourCmd c) (fun i => fullShell (fun j => s j i) (v 0 i)) (v 4) :=
  before (before (before (underRaw (s 3) (underRaw (s 2) (underRaw (s 1) (h 0))))
    (underRaw (s 3) (underRaw (s 2) (h 1)))) (underRaw (s 3) (h 2))) (h 3)

noncomputable abbrev MiddleTotal (cmd : Cmd) : Prop :=
  ∀ {I : Type} (k lo hi : I → ℕ) (fit : ∀ i, lo i+hi i ≤ k i)
    {U : I → Type} (u : (i : I) → Series (U i)) (_pos : ∀ i, 0<(u i).count)
    (q : (i : I) → Equiv.Perm (Fin (k i-lo i-hi i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead),
    SomeTime cmd (fun i => .fork (send (tally (hi i),tally (k i-lo i-hi i),tally (lo i),Reflections.table (q i)))
      (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i a => f i (ReserveTile.lift (fit i) (flatBitPullback (q i)) a)))

theorem read_append {k lo hi : ℕ} (l : List (ReserveStage k lo hi))
    (s : ReserveStage k lo hi) (m : ReserveStage k lo hi → Equiv.Perm (Block 2 k)) (a : Block 2 k) :
    flatReads (l++[s]) m a = flatReads l m (s.flatRead (m s) a) := by
  induction l with
  | nil => rfl
  | cons t l ih => exact congrArg (t.flatRead (m t)) ih

set_option maxHeartbeats 1000000 in
theorem reserve_raw {core : Cmd} (middle : MiddleTotal (RowCommand.command core))
    {I : Type} (k lo hi : I → ℕ) (cap : ∀ i,lo i+hi i ≤ k i/2-2)
    {U : I → Type} (u : (i : I) → Series (U i)) (pos : ∀ i,0<(u i).count)
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i : I) → Block 2 (k i) → U i → Bead) :
    SomeTime (reserveCmd core) (fun i => .fork (send (tally (lo i),tally (hi i),Reflections.table (p i)))
      (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i a => f i (flatBitPullback (p i) a))) := by
  let W i := 5*(2^k i*(u i).count)
  let stages i := four (p i) (cap i)
  let s (j : Fin 4) i := ReserveProgram.atStage (p i) (cap i) j
  have fit i : lo i+hi i ≤ k i := by have := cap i; omega
  let m i (s : ReserveStage (k i) (lo i) (hi i)) := ReserveTile.lift (fit i) (flatBitPullback s.inner)
  let act i (n : ℕ) := flatReads ((stages i).take n) (m i)
  let current (j : Fin 5) i a := f i (act i j.val a)
  let file (j : Fin 5) := cloth (fun i => line 2 (k i)) u (current j)
  have wc (y : (i : I) → Block 2 (k i) → U i → Bead) i :
      (cloth (fun i => line 2 (k i)) u y i).count ≤ W i :=
    ReserveSmall.beadClothCap k (fun i => (u i).count) u y pos (fun _ => le_rfl) i
  let pick i : PreCase := ⟨k i,lo i,hi i,p i,cap i,W i,
    (Nat.le_mul_of_pos_right (2^k i) (pos i)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<5)),
    file 0 i,wc _ i⟩
  have step (j : Fin 4) : SomeTime (stageCmd (swapCmd false) (RowCommand.command core) (swapCmd true))
      (fun i => shell (s j i) (file j.castSucc i)) (file j.succ) := by
    have h i := four_bounds (p i) (cap i) (s j i) (ReserveProgram.atStage_mem (p i) (cap i) j)
    have len i := (h i).1.trans (fit i)
    let y i := current j.castSucc i ∘ swapsFlat (s j i).moves
    let z i := y i ∘ m i (s j i)
    have forward := swap_runs false k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (current j.castSucc i a)) (wc _)
    have back := swap_runs true k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (z i a)) (wc _)
    apply stageRaw (s j) ⟨_,forward.withoutSpace⟩ (middle k lo hi fit u pos (fun i => (s j i).inner) y)
    refine ⟨_,back.withoutSpace.conform (fun _ => rfl) (fun _ => rfl) ?_⟩
    intro i
    apply congrArg (stripe (line 2 (k i)))
    funext a
    apply congrArg (strip (u i))
    apply congrArg (f i)
    change (act i j.val) ((s j i).flatRead (m i (s j i)) a) = flatReads ((stages i).take (j.val+1)) (m i) a
    rw [List.take_succ_eq_append_getElem (by simp [stages]), read_append]
    rfl
  obtain ⟨t,h⟩ := before (show SomeTime prepareCmd _ _ from ⟨_,(prepare_runs.on pick).withoutSpace⟩)
    (fourRaw s file step)
  refine ⟨t,h.conform (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro i
  change stripe _ (fun a => strip (u i) (f i (flatReads ((stages i).take 4) (m i) a))) = _
  have len : (stages i).length = 4 := length_four _ _
  rw [← len,List.take_length,show flatReads (stages i) (m i) = flatBitPullback (p i) from four_canonicalReads _ _]
  rfl

theorem large_raw_of_middle {core : Cmd} (middle : MiddleTotal (RowCommand.command core))
    (a b : ℕ) {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (pos : ∀i, 0<(u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead)
    (cap : ∀i, payloadBits a (k i)+payloadBits b (k i) ≤ k i/2-2) :
    SomeTime ((widthCmd a b).join (reserveCmd core))
      (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  let V i := 2^k i*(u i).count
  have pre := width_runs a b k V p (fun i => Nat.le_mul_of_pos_right _ (pos i))
    (cloth (fun i => line 2 (k i)) u f) 5 (ReserveSmall.beadClothCap k _ u f pos (fun _ => le_rfl))
  exact before ⟨_,pre.withoutSpace⟩ (reserve_raw middle k _ _ cap u pos p f)

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionNamedOpcode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single effective source for the native position instruction -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom CommonRegisters GeneratorSyntax

theorem opcodeCmd_runs {ρ : ℝ} {rect : Cmd} (hρ : 0 ≤ ρ) (run : Effective.rectContract rect ρ) :
    OpAt (opcodeCmd rect) ρ id := opcodeTemplate.choose_spec rect ρ hρ run

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionSmallCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One named position-routing fallback for every cutoff -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open NearSquareRoot.Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

noncomputable section

theorem small_runs_all {I : Type} (k V : I → ℕ) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → Tree) (fits : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    Runs smallCmd (fun i => (2*k i+2)*V i) V
      (fun i => .fork (send (Reflections.table (p i))) (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ flatBitPullback (p i))) :=
  (show Runs smallCmd (fun x : SmallCase => (2*x.k+2)*x.V) SmallCase.V SmallCase.input SmallCase.output
    from smallTask.choose_spec).on (fun i => ⟨k i,V i,p i,f i,fits i⟩)

/-- Restrict the clock of the same fallback to widths at most `K`. -/
theorem small_runs {I : Type} (K : ℕ) (k V : I → ℕ) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (width : ∀ i, k i ≤ K) (f : (i : I) → Block 2 (k i) → Tree)
    (fits : ∀ i, (stripe (line 2 (k i)) (f i)).count ≤ V i) :
    Runs smallCmd V V
      (fun i => .fork (send (Reflections.table (p i))) (stripe (line 2 (k i)) (f i)))
      (fun i => stripe (line 2 (k i)) (f i ∘ flatBitPullback (p i))) := by
  apply (small_runs_all k V p f fits).bound (2*K+2) 1
  · intro i
    have c := Nat.mul_le_mul_right (V i) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (width i)) 2)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · simp

/-- A cloth of bead records uses the same fallback, including empty payload strips. -/
theorem small_cloth_runs {I : Type} {U : I → Type} (K : ℕ) (k w : I → ℕ) (u : (i : I) → Series (U i))
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i : I) → Block 2 (k i) → U i → Loom.Bead)
    (width : ∀ i, k i ≤ K) (pos : ∀ i, 0 < w i) (payload : ∀ i, (u i).count ≤ w i) :
    Runs smallCmd (fun i => 2^(k i)*w i) (fun i => 2^(k i)*w i)
      (fun i => .fork (send (Reflections.table (p i))) (Loom.cloth (fun i => line 2 (k i)) u f i))
      (Loom.cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  have task := small_runs K k (fun i => 5*(2^(k i)*w i)) p width (fun i z => Loom.strip (u i) (f i z))
    (ReserveSmall.beadClothCap k w u f pos payload)
  exact task.bound 5 5 (fun i => by rw [Nat.mul_add]; omega) (fun i => by rw [Nat.mul_add]; omega)

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective protected-search candidates, including slow parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter

variable {P : Type} [Primcodable P]

/-- Body files for all tuples, including every guess with superlinear space.
The proof fields impose no computability on resource coefficients or budgets. -/
structure ArenaFiles (T S : ℕ → ℕ → ℕ) where
  registers : ℕ
  positive : 0 < registers
  cmd : ℕ → Cmd
  effective : Effective ltr cmd
  bounded : ∀ j, Within registers (cmd j)
  coeff : ℕ → ℕ
  body : ∀ j, Pack.ArenaBody (cmd j) (T j) (S j) (coeff j) (fun i => Lea.answer i.operands)

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaLiteral
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local four-letter digit rules for the released multiplication candidate family -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.ArenaFiles

open IntegerMultiplication CommonAlphabet GeneratorSyntax.Pack

variable {T S : ℕ → ℕ → ℕ} (f : ArenaFiles T S)

/-- The private bank is independent of the candidate index. -/
noncomputable abbrev digitBank := (GeneratorSyntax.Padding.fixed f.registers).option

noncomputable abbrev digitCmd (j : ℕ) := multiplyWrap (f.cmd j)

noncomputable abbrev digitStates (j : ℕ) := digitNum f.registers (f.digitCmd j)
noncomputable abbrev digitStart (j : ℕ) := digitEntry f.registers (f.digitCmd j)
noncomputable abbrev digitRule (j : ℕ) :=
  digitMachine f.positive (f.digitCmd j) (within_multiplyWrap f.positive (f.bounded j))

end FixedCandidate.ArenaFiles

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Keeping the operand-width ruler across a physical layer

Only the short stage header is passed to the local program. The unary operand
width is parked while it runs and is reattached to the resulting array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate

theorem linearTree {I X Y : Type} [Codec X] [Codec Y] (g : X → Y) (hg : Easy g)
    (x : I → X) {t n : I → ℕ} (K : ℕ) (hn : ∀ i, n i ≤ t i)
    (h : ∀ i, size (x i) ≤ K*(n i+1)) :
    BoundedTask t n (fun i => send (x i)) (fun i => send (g (x i))) := by
  apply (BoundedTask.of_time (hg.on x)).bound (K+1) (2*K+1)
  · intro i
    have u := (h i).trans (Nat.mul_le_mul_left K (Nat.succ_le_succ (hn i)))
    change size (x i) ≤ K*(t i+1) at u
    change size (x i)+1 ≤ (K+1)*(t i+1)
    rw [Nat.add_mul]
    omega
  · intro i
    have u := h i
    change size (x i)+size (x i)+1 ≤ (2*K+1)*(n i+1)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One prepared forest of bounded physical CRT switch calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking

noncomputable def seeds (inv : Bool) (t : Tally) : List CRTTable.HeaderSeed :=
  CRTTable.seedStream (inv,tally (BoxScale.width t.length),BoxProgram.encoded t)

theorem seeds_poly (inv : Bool) : Poly (seeds inv) :=
  ((Easy.const inv).poly.pair (BoxParameterTask.width_poly.pair BoxProgram.encoded_poly)).compose
    CRTTable.seedStream_poly

theorem seedStream_length_cast (D d : ℕ) (ds : List CRTTable.ControlAxis) (inv : Bool)
    (hl : ds.length = d) :
    CRTTable.seedStream (inv,tally D,ds) = (CRTTable.switchOrder d D inv).map
      (fun s => ((s.2.1,tally s.2.2),inv,tally s.1.val,ds)) := by
  subst d
  exact CRTTable.seedStream_eq _ _ _

theorem seeds_eq (inv : Bool) (n : ℕ) :
    seeds inv (tally (addressBits n)) = (order n inv).map (seed inv) := by
  unfold seeds order seed
  rw [tally_length]
  exact seedStream_length_cast _ _ _ _ (by simp [BoxProgram.encoded])

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical sparse batch on the original padded CRT array -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication Code Adic Strip Loom Dims Staff
open NearSquareRoot.Space Controlled Controlled.PermutationLayout CRTTable

noncomputable section

namespace Batch
noncomputable abbrev seed (p : Batch) : Native.Seed := Native.seed (k := p.k) p.sel p.side p.inv p.j p.G p.low

end Batch

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

/-- The actual header register contains the CRT generator seed. Its scale is
the address width, for a family whose physical seed has polynomial size. -/
noncomputable def seedRegime (sizeBound : Dom (fun x => (p x).k) (fun x => size (p x).seed)) : Regime X :=
  ⟨fun x => (p x).k,fun x => send (p x).seed,sizeBound⟩

/-- Recover all dimensions used in the masked interchange directly from the
seed. This includes the prefix, computed by subtracting the guarded chunks
and the low word from the original width. -/
theorem dimensions (sizeBound : Dom (fun x => (p x).k) (fun x => size (p x).seed)) :
    let r := seedRegime p sizeBound
    Realizes r (fun x => (p x).A) ∧ Realizes r (fun x => (p x).low) ∧
    Realizes r (Packed.extent (fun x => (p x).G-1) (fun _ => 0) (fun x => (p x).b)) ∧
    r.Has (fun x => Packed.signs ((p x).G-1) 0 (p x).b) := by
  let r := seedRegime p sizeBound
  have s : r.Has (fun x => (p x).seed) := Regime.self
  have lo : Realizes r (fun x => (p x).low) := ((s.ez Easy.snd).ez Easy.fst).ez Easy.fst
  have g : Realizes r (fun x => (p x).G) := ((s.ez Easy.snd).ez Easy.fst).ez Easy.snd
  have k : Realizes r (fun x => (p x).k) := ((s.ez Easy.snd).ez Easy.snd).ez Easy.fst
  have c : Realizes r (fun x => (p x).b) := by
    have sIds := (((s.ez Easy.snd).ez Easy.snd).ez Easy.snd).ez (Easy.ruler Easy.identity)
    have m (x : X) : ruler (List.ofFn fun q => tally ((p x).sel q).val) = tally (p x).b := by
      rw [← recover_tally (ruler _),ruler_length,List.length_ofFn]
    simpa only [Batch.seed,Native.seed,id_eq,m,Realizes,Function.comp_def] using sIds
  have h := g.minused (Realizes.fix 1)
  have chunk := (c.plus (Realizes.fix 1)).times ((h.plus (Realizes.fix 1)).plus (Realizes.fix 0))
  refine ⟨?_,lo,chunk,h.pair ((Realizes.fix 0).pair c)⟩
  have pre := k.minused ((chunk.plus chunk).plus lo)
  convert pre using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  simp only [Batch.k,maskWidth,Packed.cap,Packed.width,Nat.add_zero]
  omega

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveConjugate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective conjugation of the native sparse switch pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout

open IntegerMultiplication Code Adic Strip Packed Loom Dims Staff Space EffectiveBoundedTask PositionProgram

noncomputable section

/-- Extract both physical relocation tables from typed metadata. The first
projection is the table applied after the mask and the second places the
natural records before the mask. -/
theorem relocationTables {X H : Type} [Codec H] {r : Regime X} {k : X → ℕ}
    (π : (x : X) → Equiv.Perm (Fin (k x))) (metadata : X → H) (supplied : r.Has metadata)
    (tables : H → Reflections.Table × Reflections.Table) (project : Easy tables)
    (emit : ∀ x, tables (metadata x) = (Reflections.table (π x),Reflections.table (π x).symm)) :
    (r.Has fun x => Reflections.table (π x)) ∧ (r.Has fun x => Reflections.table (π x).symm) := by
  have both := supplied.ez project
  constructor
  · simpa only [emit] using both.ez (Easy.fst (X := Reflections.Table) (Y := Reflections.Table))
  · simpa only [emit] using both.ez (Easy.snd (X := Reflections.Table) (Y := Reflections.Table))

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective physical batch composition for an actual CRT seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication Code Adic Strip Loom Dims Staff
open NearSquareRoot.Space Controlled Controlled.PermutationLayout CRTTable EffectiveBoundedTask
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel (dimensions)

noncomputable section

namespace Batch

noncomputable abbrev prepared (p : Batch) :=
  Native.prepare_spec p.valid p.sel p.side p.inv p.j p.G p.low p.depth.le p.injective p.wide p.positive p.fit

noncomputable def placement (p : Batch) : Equiv.Perm (Fin p.k) := p.prepared.choose

noncomputable def controller (p : Batch) : Block 2 p.A → Fin p.b → Bool :=
  Native.ctrl p.valid p.sel p.j p.placement p.side p.inv

theorem prepare_eq (p : Batch) :
    Native.prepare p.seed = ((Reflections.table p.placement,Reflections.table p.placement.symm),
      Native.model p.valid p.sel p.side p.inv p.j (PermutationLayout.offset p.placement p.G p.low p.b)) :=
  p.prepared.choose_spec.2.2.2

theorem scatter (p : Batch) {V : Type} (f : p.Address → V) (a : Block 2 p.k) :
    f (p.view (naturalStage p.placement p.controller a)) = Benes.scatter p.action f (p.view a) :=
  Native.execute_scatter p.valid p.sel p.j p.positive p.fit p.placement p.which p.batch p.side p.inv
    p.depth p.wide p.selected p.complete p.prepared.choose_spec.1 p.prepared.choose_spec.2.1 f a

end Batch

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

/-- Physical reads used by the candidate-indexed grouped masker. These reads
are fixed independently of the candidate's rectangle code and reserve guesses. -/
theorem seedReads (sizeBound : Dom (fun x => (p x).k) (fun x => size (p x).seed)) :
    let r := seedRegime p sizeBound
    ∃ A : Realizes r (fun x => (p x).A),
      Realizes r (fun x => (p x).low) ∧
      Realizes r (Packed.extent (fun x => (p x).G-1) (fun _ => 0) (fun x => (p x).b)) ∧
      r.Has (fun x => Packed.signs ((p x).G-1) 0 (p x).b) ∧
      (fixedRowRegime r (fun x => (p x).A) A).Has (fun z => List.ofFn ((p z.1).controller z.2)) := by
  let r := seedRegime p sizeBound
  obtain ⟨hA,hB,hC,hS⟩ := dimensions p sizeBound
  have hs : r.Has (fun x => (p x).seed) := Regime.self
  refine ⟨hA,hB,hC,hS,?_⟩
  simpa only [Batch.prepare_eq,Native.ctrl_word,Batch.controller] using
    Native.mask_has (fun x => (p x).A) hA hs

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchPriceTable
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the seed and both reflection tables to a batch's storage -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel

open IntegerMultiplication.Code NearSquareRoot.Controlled

/-- A single bound applies to every forward and inverse permutation on a
batch's bit positions, regardless of the coefficient values. -/
theorem seed_tables_le_width {X : Type} (p : X → Batch) {c width : X → ℕ}
    (seedBound : Dom (fun x => (p x).k) (fun x => size (p x).seed))
    (occupied : ∀ x, 0 < c x)
    (volume : ∃ C : ℕ, ∀ x, 2 ^ (p x).k * c x ≤ C * (width x + 1)) :
    ∃ A : ℕ, ∀ x (π : Equiv.Perm (Fin (p x).k)),
      size (p x).seed + size (Reflections.table π) + size (Reflections.table π.symm) ≤
        A * (width x + 1) := by
  have tables : Dom (fun x => (p x).k) (fun x => 4 * ((p x).k + 1)^2) :=
    ⟨2, 4, fun _ => le_rfl⟩
  obtain ⟨A, bound⟩ := polynomial_setup_le_width (seedBound.add tables) occupied volume
  refine ⟨A, fun x π => ?_⟩
  have fwd := Reflections.table_size π
  have inv := Reflections.table_size π.symm
  have both := bound x
  change size (p x).seed + 4 * ((p x).k + 1)^2 ≤ A * (width x + 1) at both
  omega

end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchPriceSize
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Width bounds for the serialized bit arrays of a CRT batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel
open IntegerMultiplication Code Adic Strip Loom
open Controlled

/-- For positive-width payloads the delimiters fit in five times the data volume. -/
theorem cloth_count_le_volume {X : Type} (k : X → ℕ) {U : X → Type}
    (u : (x : X) → Series (U x)) (pos : ∀ x, 0 < (u x).count)
    (f : (x : X) → Block 2 (k x) → U x → Bead) (x : X) :
    (cloth (fun x => line 2 (k x)) u f x).count ≤ 5*(2^(k x)*(u x).count) :=
  ReserveSmall.beadClothCap k (fun x => (u x).count) u f pos (fun _ => le_rfl) x

/-- The same constants bound the initial and scattered arrays, independently of the stored bits. -/
theorem batchArrayCaps {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (pos : ∀ x, 0 < (u x).count) (f : (x : X) → (p x).Address → U x → Bead) (x : X) :
    (array p u f x).count ≤ 5*volume p u x ∧ (result p u f x).count ≤ 5*volume p u x := by
  constructor <;> apply cloth_count_le_volume (fun x => (p x).k) u pos

end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTBatchEffectiveNamed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The named CRT batch command on arbitrary position-reserve guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTKernel
open IntegerMultiplication Code Adic Strip Loom
open Controlled Controlled.PermutationLayout EffectiveBoundedTask CommonRegisters GeneratorSyntax

noncomputable section

variable {X : Type} (p : X → Batch) {U : X → Type} (u : (x : X) → Series (U x))
    (f : (x : X) → (p x).Address → U x → Bead)

noncomputable abbrev input : X → Tree := together (fun x => send (p x).seed) (array p u f)

end
end FixedCandidate.CRTKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating the physical grouped Walsh pass by bit-position routing

The input controller supplies both orientations of the compact routing table.
The return table is parked throughout the forward routing and the grouped
Walsh pass. All three commands share the ordered-list record encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

variable {I : Type}

noncomputable def prepare (v : Header × R) := ((v.1.2.1,v.2),(v.1.1,v.1.2.2))
noncomputable def middle (v : R × (Tally × Tally) × Table) := ((v.2.1,v.1),v.2.2)
theorem easy_prepare : Easy prepare := by unfold prepare; fun_prop

noncomputable def beginCmd : Cmd := easy_prepare.choose

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPositionCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered fixed-point records in the native position permuter

Each record travels as one film containing both component words. Their equal
lengths let the receiver retrieve the split point by halving the film's ruler.
The native permutation therefore requires one linear conversion at either end.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PositionCloth

open IntegerMultiplication Code Adic Packed Strip Loom FixedPoint Space
open Controlled Controlled.PositionProgram Controlled.Reflections
noncomputable section

theorem easy_untie : Easy untie := by
  unfold untie
  apply easy_cut
  exact ((Easy.ruler Easy.identity).compose Carry.halfCost).fstCompose.pair (Easy.finite notify).mapping

end
end PhysicalWalsh.PositionCloth

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charged conversion of arbitrary CRT record arrays to and from physical bit rows -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space Adic Packed Loom Strip Controlled
open PhysicalWalsh.PositionCloth

noncomputable section

variable {I H : Type} [Codec H] (n : I → ℕ)

theorem clothRows_encode (x : (i : I) → Array (n i)) (i : I) :
    clothRows n x i = send ((records (x i)).map Dusk.tie) := by
  unfold clothRows nativeRows recordCloth cloth stackRun
  simp only [stripe_eq',Dusk.stockera]
  have tab := line_tab_addresses 2 (addressBits (n i)) (fun j => Dusk.tie (Dusk.mark (x i j)))
  change _ = send ((List.ofFn (fun j : Fin (2^addressBits (n i)) => Dusk.mark (x i j))).map Dusk.tie)
  simpa only [Function.comp_def,List.map_ofFn] using congrArg send tab

theorem ties_le (l : List Dusk.Pair) : size (l.map Dusk.tie) ≤ size l := by
  have hf (q : Dusk.Film) : size q = 2*q.length+1 := by
    induction q with
    | nil => rfl
    | cons a as ih => simp only [size_cons,List.length_cons,ih,show size a = 1 from rfl]; omega
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,size_cons,hf,Dusk.tie_length,size_prod,Bits.size_word]
    omega

theorem easyAt {X Y : Type} [Codec X] [Codec Y] (f : X → Y) (ef : Easy f)
    (x : I → X) (C : ℕ) (h : ∀ i, size (x i) ≤ C*(n i+1)) :
    BoundedTask n n (send ∘ x) (send ∘ f ∘ x) := by
  exact (BoundedTask.of_time (ef.on x)).bound (C+1) (2*C+1)
    (fun i => by have := h i; rw [Nat.add_mul]; omega)
    (fun i => by have := h i; change size (x i)+size (x i)+1 ≤ _; rw [Nat.add_mul,Nat.mul_assoc]; omega)

theorem packFilm_easy : Easy (packFilm (H := H)) :=
  Easy.snd.fstCompose.pair (Easy.fst.pair (Easy.snd.sndCompose.compose Dusk.tie_easy.mapping))

theorem unpackFilm_easy : Easy unpackFilm := Easy.fst.pair (Easy.snd.compose easy_untie.mapping)

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting active CRT targets by physical batch and switch depth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry
open ShortFourier.BatchWord

noncomputable def qreg (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

theorem numeric {X : Type} [Codec X] (f : X → Tally) (P : Poly f) :
    Realizes (qreg X) (fun x => (f x).length) := by
  change Poly (fun x : X => tally (f x).length)
  simpa only [recover_tally] using P

theorem selected_poly : Poly selected := by
  let X := IDQuery × Tally
  let band (p : X) : Tally := p.1.1.2.1
  have C := numeric (fun p : X => p.1.1.1) (by fun_prop)
  have I := numeric (fun p : X => p.2) Easy.snd.poly
  have cap : Realizes (qreg X) (fun p => p.1.1.1.length) := C
  have idx : Poly (fun p : X => tally (p.2.length / p.1.1.1.length)) := I.dividing cap
  have eqn := (idx.pair (show Poly band by unfold band; fun_prop)).compose
    (Iter.linked (X := Unit) (Y := Unit)).poly
  have width := (show Easy (fun p : X => (p.1.2,p.2)) by fun_prop).compose (Iter.facile ([] : Tally))
  have test := ((show Easy (fun p : X => p.1.1.2.2) by fun_prop).pair width).compose (Iter.small_easy (X := Unit) (Y := Unit))
  have h : Poly (fun p : X => decide (p.2.length / p.1.1.1.length = p.1.1.2.1.length)) := by
    simpa only [tally_length,band] using eqn
  exact (h.pair test.poly).compose (Easy.finite (fun p : Bool × Bool => p.1 && p.2)).poly

theorem activeIDs_poly : Poly activeIDs := by
  have idx := (Easy.ruler (Easy.snd (X := Tally × Tally × Tally) (Y := List Tally))).poly.compose Iter.poly_line
  have both := (Code.Poly.identity.pair idx).compose
    (Poly.push default [] (Easy.snd.poly.pair selected_poly))
  exact (both.compose (Poly.filter Prod.snd Easy.snd.poly)).compose (Poly.maps _ Easy.fst.poly)


end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDirectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete physical batch directory generated from each CRT stage seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Carry Controlled CRTTable

noncomputable def metric (X : Type) [Codec X] : Regime X := ⟨Code.size,send,Dom.base _⟩

theorem units {X : Type} [Codec X] (f : X → Tally) (p : Poly f) :
    Realizes (metric X) (fun x => (f x).length) := by
  change Poly (fun x : X => tally (f x).length)
  simpa only [recover_tally] using p

theorem guard_poly : Poly (fun t : Tally => tally (guardWidth t.length)) := by
  have N := units id (Code.Poly.identity (X := Tally))
  have log := (Figure.of_spoken (N.plus (.fix 1))).short_log
  exact (Realizes.fix 7).plus ((Realizes.fix 2).times log)

theorem cap_poly : Poly (fun t : Tally => tally (Cap t.length)) := by
  have N := units id (Code.Poly.identity (X := Tally))
  have G : Realizes (metric Tally) (fun t => guardWidth t.length) := guard_poly
  have W : Realizes (metric Tally) (fun t => BoxScale.width t.length) := BoxParameterTask.width_poly
  have stride := G.plus (W.minused G)
  have cap := N.dividing ((Realizes.fix (8*4)).times stride)
  change Realizes (metric Tally) (fun t => Cap t.length)
  have hm (k : ℕ) : guardWidth k + (BoxScale.width k - guardWidth k) = CRTBudget.stride k := by
    unfold CRTBudget.stride; omega
  change Realizes (metric Tally) (fun t => t.length/(8*4*CRTBudget.stride t.length))
  simpa only [id_eq,hm] using cap

theorem bits_easy : Easy bits :=
  ((show Easy (fun s : HeaderSeed => s.2.2.2) by fun_prop).compose Easy.fst.mapping).compose Easy.flatten

theorem widths_poly : Poly widths :=
  (stageHeader_poly.compose Easy.snd.poly).compose
    (Poly.maps _ (show Poly (fun b : Benes.BlockPlan TargetTag => b.2.1) by fun_prop))

theorem batchN_poly : Poly (fun s : HeaderSeed => tally (batchN s)) := by
  have N := units (fun s : HeaderSeed => ruler s.2.2.2) ((Easy.ruler (by fun_prop)).poly)
  have C : Realizes (metric HeaderSeed) (fun s => Cap (bits s).length) := bits_easy.poly.compose cap_poly
  have h := ((N.plus C).minused (Realizes.fix 1)).dividing C
  change Realizes (metric HeaderSeed) (fun s => (s.2.2.2.length+Cap (bits s).length-1)/Cap (bits s).length)
  simpa only [ruler_length] using h

theorem issue_poly (low : Tally → Tally) (pl : Poly low) : Poly (issue low) := by
  let X := HeaderSeed × Tally
  have k := (Easy.fst (X := HeaderSeed) (Y := Tally)).compose bits_easy
  have heads := (k.poly.compose pl).pair (k.poly.compose guard_poly)
  have key := (k.poly.compose cap_poly).pair ((Easy.snd (X := HeaderSeed) (Y := Tally)).poly.pair
    (show Poly (fun p : X => p.1.1.2) by fun_prop))
  have ids := (key.pair (Easy.fst.poly.compose widths_poly)).compose activeIDs_poly
  exact Easy.fst.poly.pair (heads.pair (k.poly.pair ids))

theorem directory_poly (low : Tally → Tally) (pl : Poly low) : Poly (directory low) :=
  (Code.Poly.identity.pair (batchN_poly.compose Iter.poly_line)).compose (Poly.push default [] (issue_poly low pl))

variable {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) {d : ℕ}

theorem widths_row (side : Bool) (j : ℕ) (inv : Bool) (depth : ℕ) (hd : depth ≤ Nat.clog 2 box.length) :
    widths (row side j inv depth box) = List.ofFn (fun b => tally (targetWidth box depth b)) := by
  rw [widths,row,stageHeader_makePlan _ _ depth hd]
  simp [Benes.makePlan,Function.comp_def,targetWidth]

include hb in
theorem actual_issue (side inv : Bool) (depth j β : ℕ) (hd : depth ≤ Nat.clog 2 box.length)
    (low : Tally → Tally) :
    issue low (row side j inv depth box,tally β) = Native.seed
      (k := k) (selectBlock (Cap k) β j (targetWidth box depth)) side inv j (guardWidth k) (low (tally k)).length := by
  simp only [issue,bits_row hb,tally_length,widths_row side j inv depth hd,activeIDs_ofFn]
  simp [Native.seed,row,recover_tally]

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatchCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coverage, size and effective native-seed bounds for active CRT batches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTDispatch
open IntegerMultiplication Code Staff Strip Controlled CRTTable

theorem low_poly : Poly low := by
  let r : Regime Tally := ⟨size,send,Dom.base _⟩
  have n : Realizes r List.length := by
    change Poly (fun t : Tally => tally t.length)
    simpa only [recover_tally] using (Code.Poly.identity (X := Tally))
  exact n.dividing (Realizes.fix 16)

variable {box : List (ℕ × ℕ)} {k depth j β : ℕ}

theorem issueAt {n : ℕ} (h : Directory n) (inv : Bool) (s : CRTStream.Switch n) (β : ℕ) :
    issue low (CRTStream.seed inv s,tally β) =
      Native.seed (k := DigitPacking.addressBits n)
        (selection (FixedCandidate.box n) s.1.val (DigitPacking.addressBits n) s.2.2 β) s.2.1 inv s.2.2
        (guardWidth (DigitPacking.addressBits n)) (DigitPacking.addressBits n/16) := by
  rw [seed_eq_row,actual_issue h _ _ _ _ _ s.1.isLt.le]
  simp [low]

theorem contained {A : Type} [Codec A] (xs : List A) {a : A} (ha : a ∈ xs) : size a ≤ size xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · rw [size_cons]; omega
    · rw [size_cons]; have := ih h; omega

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageBounds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coverage of the fixed-candidate CRT half-stage directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking CRTTable
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream (ties_le)

theorem directory_forest {u : ℕ} (h : Directory u) (inv : Bool) (s : Switch u)
    (low : Tally → Tally) :
    Task.forest (fun β => send (CRTDispatch.issue low (seed inv s, tally β)))
      (List.range (CRTBudget.batches (addressBits u))) =
      send (CRTDispatch.directory low (seed inv s)) := by
  rw [← Task.forest_map send (fun β => CRTDispatch.issue low (seed inv s, tally β)),
    Task.forest_send, CRTDispatch.directory_eq, ← CRTDispatch.countAt h inv s]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Generating both position tables for a selected-bit mask

The unary header lists one destination position for each source bit.
Its inverse is read directly from a stable partition of the source ordinals.
Both tables use the increasing, least-significant-first order of mask bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherMask

open IntegerMultiplication Code Controlled.Reflections

@[fun_prop] theorem poly_rankWord : Poly rankWord := by
  have pre : Easy (fun p : List Bool × Tally => (cutLists (p.2,p.1)).1) :=
    (easy_cut Easy.exchange).fstCompose
  exact Poly.choose (Iter.facile false).poly (pre.poly.compose (poly_countWord true))
    (((Easy.fst.poly.compose (poly_countWord true)).pair (pre.poly.compose (poly_countWord false))).compose
      Easy.append.poly)

noncomputable def ordinals (mask : List Bool) : List Tally := Iter.lineup (ruler mask)

@[fun_prop] theorem poly_ordinals : Poly ordinals := (Easy.ruler Easy.identity).poly.compose Iter.poly_line

/-- Forward table obtained by an increasing scan of all source positions. -/
noncomputable def forward (mask : List Bool) := polyPush rankWord (mask,ordinals mask)

@[fun_prop] theorem poly_forward : Poly forward :=
  (Poly.identity.pair poly_ordinals).compose (Poly.push [] [] poly_rankWord)

/-- The inverse permutation lists the original positions of the marked bits
followed by the original positions of the unmarked bits. -/
noncomputable def backward (mask : List Bool) :=
  let tagged := zipFair false ([] : Tally) (mask,ordinals mask)
  Ribbon.read true tagged ++ Ribbon.read false tagged

@[fun_prop] theorem poly_backward : Poly backward := by
  have pairs := (Poly.identity.pair poly_ordinals).compose (easy_zip false ([] : Tally)).poly
  exact ((pairs.compose (Ribbon.easyRead true Easy.identity).poly).pair
    (pairs.compose (Ribbon.easyRead false Easy.identity).poly)).compose Easy.append.poly

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective command for Walsh on any Boolean selection mask

Only the grouped transform and the positional router appear as source parameters.
The mask scan, cursor rearrangements and their controller arithmetic have fixed
command files across all plans, record widths, and selected sets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code KernelPass FixedPoint EffectiveBoundedTask CommonRegisters
  KernelEffectiveFamily GeneratorSyntax Filter Space Controlled.Reflections

noncomputable section

/-- The numerical permutation router at the command file actually emitted. -/
noncomputable def PositionRunsAt (cmd : Cmd) (ρ : ℝ) (K : ℕ := 0) :=
  EffectiveBoundedTask.Runs cmd
    (fun q : {v : PositionInput // K ≤ v.k} => Pieces.sparseTime ρ q.val.k)
    (fun q => Pieces.sparseSpace q.val.k)
    (fun q => send (Controlled.Reflections.table q.val.positions,Odd.words q.val.row))
    (fun q => send (Odd.words (q.val.row ∘ (BoxFin.bitAddress q.val.positions).symm)))

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleArithmeticClocks
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calibration of arithmetic files before choosing a physical digit split -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open Filter GeneratorSyntax

/-- Shift all possible calibrations to positive template slots, leaving slot
zero available for any fixed fallback convention. -/
noncomputable def ArenaFiles.positiveSlots {T S : ℕ → ℕ → ℕ} (f : ArenaFiles T S) :
    ArenaFiles (fun i => T i.pred) (fun i => S i.pred) where
  registers := f.registers
  positive := f.positive
  cmd := fun i => f.cmd i.pred
  effective := f.effective.comp Primrec.pred.to_comp
  bounded := fun i => f.bounded i.pred
  coeff := fun i => f.coeff i.pred
  body := fun i => f.body i.pred

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def length (A W : ℕ) (s : Shape) := groups W s * inner A s

end PhysicalWalshNode.SwapPrefix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTProcedureProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective CRT procedures from the native batch profile -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint
open IntegerMultiplication Code DigitPacking CandidateParameters EffectiveBoundedTask

noncomputable section

variable (degree : ℕ) (pos : 0 < degree) (rho : Guess → ℝ)
    (h₀ : ∀ p, 0 ≤ rho p) (h₁ : ∀ p, rho p ≤ 1)
    (inv : Bool) (tick arena : Guess → ℕ → ℕ)

/-- The physical batch input consists of the actual seed and the array after
all preceding scatter operations. -/
noncomputable abbrev BatchFamily : Prop :=
  let f := site degree pos rho h₀ h₁ inv
  Family (fun p (z : Job degree inv p) => tick p (N degree p z.1.1))
    (fun p z => arena p (N degree p z.1.1))
    (fun p z => .fork (send (f p z).actual.seed) (CRTKernel.array Site.actual Site.u Site.f (f p z)))
    (fun p z => CRTKernel.result Site.actual Site.u Site.f (f p z))

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Push a unary radix on the existing description. -/
noncomputable def put (b : ℕ) : Cmd := (Task.prepare 0 (send (tally b))).join (pack 0)

/-- The radix and the native program are the two varying parts of this file. -/
noncomputable def command (b : ℕ) (pre core post : Cmd) : Cmd :=
  (((leftCmd (put b)).join pre).join (rightCmd core)).join post

theorem effective {J : Type} [Primcodable J] {b : J → ℕ} {c : J → Cmd}
    (hb : Computable b) (hc : Effective ltr c) (pre post : Cmd) :
    Effective ltr (fun j => command (b j) pre (c j) post) := by
  have num : Effective ltr (fun j => Task.prepare 0 (send (tally (b j)))) := PhysicalWalshCompile.effective_tally_prepare.comp hb
  have literal := num.join (effective_const ltr (pack 0))
  exact (((effective_left literal).join (effective_const ltr pre)).join (effective_right hc)).join (effective_const ltr post)

theorem putRuns {I : Type} (b : ℕ) (h : I → Tree) :
    EffectiveBoundedTask.Runs (put b) (fun _ => 0) (fun i => (h i).count+0) h
      (fun i => .fork (send (tally b)) (h i)) := by
  apply EffectiveBoundedTask.Runs.of_time
  refine ⟨5*(send (tally b)).count+3,fun i env deck => ?_⟩
  apply ((Task.fits_prepare 0 (send (tally b)) env (pile 0 (h i) deck)).join
    (fits_pack (send (tally b)) (h i) deck 0 env)).mono
  omega

end InterchangeROMBinary.Family

end NearSquareRoot
end Computability
end OAI
end


