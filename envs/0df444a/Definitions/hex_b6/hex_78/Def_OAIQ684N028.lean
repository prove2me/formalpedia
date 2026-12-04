-- Prove2me | Definitions.hex_b6.hex_78.Def_OAIQ684N028
-- name    : OAIQ684N028
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:57:57.835208+00:00
-- url     : https://prove2.me/theorems/b6784583-6d2c-5e22-a978-116e8bac176a
-- title:
--   Definitions bundle OAIQ684N028 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 49 declarations of OpenAI's Lean: 25 definitions and 24 theorems. The definitions and types are `OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream.Joint.procedureOfProfile`, `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.selectedFiles`, `OAI.Computability.NearSquareRoot.FixedLayer.walshSource`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.guessedRouter`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.maskCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.planCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.rectangleRouter`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.selectedCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand.command`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand.groupedCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GroupedCommand.oddCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileInterior.NativeOn`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileInterior.NativeTotalOn`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileInterior.SquareNative`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileInterior.moved`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileSwapUpper.route`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.command`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.counts`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.degree`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.dest`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.d₀`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.extended`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.marks`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.post`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefixCmd.pre`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `NearSquareRoot_FixedCandidateCRTEffectiveHalfStage`, `NearSquareRoot_FixedCandidateCRTEffectiveNative`, `NearSquareRoot_FixedCandidateCRTEffectiveSweep`, `NearSquareRoot_FixedCandidateCRTJoint`, `NearSquareRoot_FixedCandidateCRTProcedureProfile`, `NearSquareRoot_FixedCandidateNativeFiles`, `NearSquareRoot_FixedLayerEffectiveSweep`, `NearSquareRoot_FixedLayerWalshTemplateAt`, `NearSquareRoot_InterchangeROMBinaryFamily`, `NearSquareRoot_InterchangeROMBinarySelected`, `NearSquareRoot_InterchangeROMBinarySelectedCore`, `NearSquareRoot_PhysicalWalshCompileInteriorEnds`, `NearSquareRoot_PhysicalWalshCompileInteriorNative`, `NearSquareRoot_PhysicalWalshCompileInteriorNativeSquare`, `NearSquareRoot_PhysicalWalshCompileSwapUpper`, `NearSquareRoot_PhysicalWalshGatherMask`, `NearSquareRoot_PhysicalWalshGroupedCommand`, `NearSquareRoot_PhysicalWalshGroupedFixed`, `NearSquareRoot_PhysicalWalshOdd`, `NearSquareRoot_PhysicalWalshPlanCommand`, `NearSquareRoot_PhysicalWalshRectangleFamily`, `NearSquareRoot_PhysicalWalshRectangleRouter`, `NearSquareRoot_PhysicalWalshSelectedCommand`, `NearSquareRoot_PhysicalWalshSelectedPass`, `NearSquareRoot_PhysicalWalshSwapPrefix`, `NearSquareRoot_PhysicalWalshSwapPrefixCommand`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N025` and `OAIQ684N026` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N029`, `OAIQ684N037`, `OAIQ684N038`, `OAIQ684N039`, `OAIQ684N040`, `OAIQ684N041`, `OAIQ684N042` and `OAIQ684N046`; the statements `OAI_Computability_NearSquareRoot_FixedLayer_walshSource_sparse`, `OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshSource_total`, `OAI.Computability.NearSquareRoot.FixedLayer.walshSource_total_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_effective`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.planCmd_effective_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_within` and `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.planCmd_within_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedLayer_effectivePlansAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePlansAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalshProfile`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshSource_sparse`, `OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshSource_total`, `OAI.Computability.NearSquareRoot.FixedLayer.walshSource_total_q684`, `OAI_Computability_NearSquareRoot_InterchangeROMOuter_native_components`, `OAI_Computability_NearSquareRoot_PhysicalWalshEffectiveRoutes_profilesFromRectangle`, `OAI.Computability.NearSquareRoot.PhysicalWalshEffectiveRoutes.profilesFromRectangle_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_effective`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.planCmd_effective_q684`, `OAI_Computability_NearSquareRoot_PhysicalWalsh_GatherProgram_planCmd_within` and `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.planCmd_within_q684`.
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
import Mathlib.Data.Nat.ModEq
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
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3c.hex_29.Def_OAIQ684N025
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the complete ordered CRT sweep from a varying physical stage program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space FixedPoint DigitPacking EffectiveBoundedTask

variable {P : Type} [Primcodable P] {I : P → Type}

noncomputable section

set_option maxHeartbeats 1400000 in
/-- One computable emitter surrounds the native command with header preparation and
the loop. Its register bound is absolute. Arbitrary reserve guesses keep their actual peak. -/
theorem effectiveSweep (n : (p : P) → I p → ℕ) (valid : ∀ p i, Directory (n p i))
    (hn : ∀ p i, 2 ≤ n p i) (inv : Bool) (tick arena : P → ℕ → ℕ)
    (stage : Family (fun p (e : Input (n p) inv) => tick p (n p e.1))
      (fun p e => arena p (n p e.1))
      (fun _ e => .fork (send (seed inv e.2.1.val)) (framed e.2.2))
      (fun p e => framed (step (valid p e.1) inv e.2.2 e.2.1.val))) :
    Family (fun p (y : (i : I p) × Array (n p i)) => count (n p y.1)*tick p (n p y.1)+n p y.1)
      (fun p y => arena p (n p y.1)+n p y.1)
      (fun _ y => framed y.2) (fun p y => framed (outcome (valid p y.1) inv y.2)) := by
  let Y p := (i : I p) × Array (n p i)
  let atN (p : P) (y : Y p) := n p y.1
  let jobs p (y : Y p) := order (atN p y) inv
  let rows p (y : Y p) := seeds inv (tally (addressBits (atN p y)))
  let table p (y : Y p) (j : ℕ) := send ((rows p y).getD j default)
  let state p (y : Y p) (j : ℕ) := framed (current (valid p y.1) inv y.2 j)
  have rowLen p (y : Y p) : (rows p y).length = (jobs p y).length := by simp [rows,jobs,seeds_eq]
  have forest p (y : Y p) : Task.forest (table p y) (List.range (jobs p y).length) = send (rows p y) := by
    rw [← rowLen]; exact forest_of_list _ _
  let Vis p := (y : Y p) × Fin (jobs p y).length
  let pick p (z : Vis p) := (jobs p z.1)[z.2.val]
  let visit p (z : Vis p) : Input (n p) inv :=
    ⟨z.1.1,⟨pick p z,List.getElem_mem z.2.isLt⟩,current (valid p z.1.1) inv z.1.2 z.2.val⟩
  have ticket p (z : Vis p) : table p z.1 z.2.val = send (seed inv (pick p z)) := by
    have hi := z.2.isLt
    simp [table,rows,seeds_eq,List.getD,pick,jobs] at hi ⊢
  have advance p (z : Vis p) : framed (step (valid p z.1.1) inv (visit p z).2.2 (pick p z)) =
      state p z.1 (z.2.val+1) := by
    have hi := z.2.isLt
    change z.2.val < (order (n p z.1.1) inv).length at hi
    simp only [visit,pick,state,current,jobs,atN,List.take_succ_eq_append_getElem hi,List.foldl_append]
    rfl
  have one := (stage.on visit).conform (fun _ _ => rfl) (fun _ _ => rfl)
    (u' := fun p (z : Vis p) => .fork (table p z.1 z.2.val) (state p z.1 z.2.val))
    (fun p z => by rw [ticket]; rfl)
    (v' := fun p (z : Vis p) => state p z.1 (z.2.val+1)) advance
  obtain ⟨K,hK⟩ := FixedLayer.headerVolume (fun z : Sigma Y => atN z.1 z.2)
    (fun z => hn _ z.2.1) (seeds inv) (seeds_poly inv)
  let C := K+75000
  let V p (y : Y p) := C*(atN p y+1)
  have run := Family.indexedSweep (fun p y => (jobs p y).length) table state (fun p y => tick p (atN p y))
    V (fun p y => arena p (atN p y)) one
    (fun p y => by rw [forest]; exact (hK ⟨p,y⟩).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    (fun p y _ _ => (framed_size (hn p y.1) _).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  let T p (y : Y p) := count (atN p y)*tick p (atN p y)+atN p y
  let A p (y : Y p) := arena p (atN p y)+atN p y
  have charged := familyBound (t' := T) (s' := A) run (fun _ => C+2) (fun _ => C+2)
    (fun p y => by simp only [jobs,order_length]; exact spent C _ _) (fun _ _ => peak C _ _)
  have start := Family.joint (P := P) (I := Y) (t := atN) (s := atN)
    (u := fun _ y => framed y.2) (v := fun p y => .fork (send (rows p y)) (framed y.2))
    (FixedLayer.prepareHeader (fun z : Sigma Y => atN z.1 z.2) (fun z => hn _ z.2.1)
      (seeds inv) (seeds_poly inv) (fun z => z.2.2))
  apply (start.mono (t' := T) (s' := A) (fun _ _ => Nat.le_add_left ..) (fun _ _ => Nat.le_add_left ..)).sequence
  apply charged.conform (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p y
    rw [forest]
    rfl
  · intro p y
    simp [state,current,jobs,atN,fold_step]

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Space FixedPoint Matrix

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))

include sel in
/-- Physical terminal pass on the original array after discarding the
spectator padding. The command also covers the single-slot array. -/
theorem bounded :
    BoundedTask (time ∘ k) (volume ∘ k) (fun i => send ((tally (k i),tally (s i)),words (x i)))
      (fun i => send (words (finish (s i) (x i)))) := by
  apply dispatch k s sel x
  · intro i h
    have hf : s i % 2 ≠ 1 := of_decide_eq_false h
    simp [finish,hf]
  let Z := {i // Carry.parity (s i) = true}
  have modOne (z : Z) : s z.val % 2 = 1 := of_decide_eq_true z.property
  have hk (z : Z) : 1 ≤ k z.val := by have := sel z.val; have := modOne z; omega
  have dim (z : Z) : 2*2^(k z.val-1) = 2^k z.val := by
    rw [Nat.mul_comm,← pow_succ,show k z.val-1+1=k z.val by have := hk z; omega]
  let m (z : Z) := 2^(k z.val-1)
  have run := ButterflyTask.oddBitArrayBounded (fun z : Z => k z.val) m
    (fun z => x z.val ∘ pack (hk z)) dim
  have M (z : Z) : m z + 1 ≤ 2^k z.val := by
    have d : 2*m z = 2^k z.val := dim z
    have pos : 0 < m z := Nat.two_pow_pos _
    omega
  have run' := run.mono (fun z => Nat.mul_le_mul_right _ (M z)) (fun z => Nat.mul_le_mul_right _ (M z))
  apply run'.conform (fun _ => rfl) (fun _ => rfl)
  · intro z; rw [input_words]; rfl
  · intro z; rw [output_words]; simp [words,finish,hk z,modOne z]

/-- Use the sweep's natural-address representation on the input side. -/
theorem bounded_range (k s : I → ℕ) (hs : ∀ i, s i ≤ k i) (x : (i : I) → ℕ → Record (k i)) :
    BoundedTask (time ∘ k) (volume ∘ k)
      (fun i => send ((tally (k i),tally (s i)),(List.range (2^k i)).map (Dusk.mark ∘ x i)))
      (fun i => send (words (finish (s i) (fun j => x i j.val)))) := by
  simpa only [words_range] using bounded k s hs (fun i j => x i j.val)

end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective native-CRT stream passes with arbitrary reserve estimates -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code Space DigitPacking FixedPoint EffectiveBoundedTask

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type} {H : Type} [Codec H]

/-- Uniform film conversion preserves the actual emitted program of each guess. -/
theorem fromNativeFamily (n : (p : P) → I p → ℕ) (hn : ∀ p i, 2 ≤ n p i)
    (header : (p : P) → I p → H) (K : ℕ) (keySize : ∀ p i, size (header p i) ≤ K*(n p i+1))
    (x y : (p : P) → (i : I p) → Array (n p i))
    (t arena : (p : P) → I p → ℕ)
    (native : Family t arena (fun p i => .fork (send (header p i)) (clothRows (n p) (x p) i))
      (fun p => clothRows (n p) (y p))) :
    Family (fun p i => t p i+n p i) (fun p i => arena p i+n p i)
      (fun p i => .fork (send (header p i)) (framed (x p i))) (fun p i => framed (y p i)) := by
  let T p i := t p i+n p i
  let A p i := arena p i+n p i
  have pre := Family.joint (P := P) (I := I) (t := n) (s := n)
    (u := fun p i => .fork (send (header p i)) (framed (x p i)))
    (v := fun p i => .fork (send (tally (n p i))) (.fork (send (header p i)) (clothRows (n p) (x p) i)))
    (beginRows (fun z : Sigma I => n z.1 z.2) (fun z => hn _ z.2) (fun z => header _ z.2) K
      (fun z => keySize _ z.2) (fun z => x _ z.2))
  have post := Family.joint (P := P) (I := I) (t := n) (s := n)
    (u := fun p i => .fork (send (tally (n p i))) (clothRows (n p) (y p) i))
    (v := fun p i => framed (y p i))
    (endRows (fun z : Sigma I => n z.1 z.2) (fun z => hn _ z.2) (fun z => y _ z.2))
  have main := native.right (fun p i => send (tally (n p i)))
  have charged := familyBound (t' := T) (s' := A) main (fun _ => 4) (fun _ => 4)
    (fun p i => by change size (tally (n p i))+t p i+1 ≤ 4*(t p i+n p i+1); simp [size_tally]; omega)
    (fun p i => by change arena p i+size (tally (n p i))+1 ≤ 4*(arena p i+n p i+1); simp [size_tally]; omega)
  have ht p i : n p i ≤ T p i := Nat.le_add_left ..
  have ha p i : n p i ≤ A p i := Nat.le_add_left ..
  exact (pre.mono ht ha).sequence (charged.sequence (post.mono ht ha))

set_option maxHeartbeats 2000000 in
/-- Complete native families yield the original candidate's two framed stream passes,
with an absolute register bound even on reserve guesses whose arena grows too quickly. -/
theorem effectiveNativeSweep (n : (p : P) → I p → ℕ) (valid : ∀ p i, Directory (n p i))
    (hn : ∀ p i, 2 ≤ n p i) (inv : Bool) (tick arena : P → ℕ → ℕ)
    (native : Family (fun p (e : Input (n p) inv) => tick p (n p e.1))
      (fun p e => arena p (n p e.1))
      (fun p e => .fork (send (seed inv e.2.1.val))
        (packedRows (valid p e.1) e.2.1.val (pack (valid p e.1) e.2.1.val e.2.2)))
      (fun p e => packedRows (valid p e.1) e.2.1.val
        (Benes.scatter (packedSlot (valid p e.1) inv e.2.1.val) (pack (valid p e.1) e.2.1.val e.2.2)))) :
    Family (fun p (y : (i : I p) × Array (n p i)) => count (n p y.1)*(tick p (n p y.1)+n p y.1)+n p y.1)
      (fun p y => arena p (n p y.1)+n p y.1)
      (fun _ y => framed y.2) (fun p y => framed (outcome (valid p y.1) inv y.2)) := by
  let J p := Input (n p) inv
  let atN p (e : J p) := n p e.1
  let header p (e : J p) := seed inv e.2.1.val
  let after p (e : J p) := step (valid p e.1) inv e.2.2 e.2.1.val
  let joint (z : Sigma J) : Input (fun y : Sigma I => n y.1 y.2) inv :=
    ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  obtain ⟨K,hK⟩ := setupCap (n := fun z : Sigma J => atN z.1 z.2) (fun z => hn _ z.2.1) _
    ((seedSizeDom (fun y : Sigma I => n y.1 y.2) inv).map joint)
  have wrapped := fromNativeFamily atN (fun p e => hn p e.1) header K (fun p e => hK ⟨p,e⟩)
    (fun _ e => e.2.2) after (fun p e => tick p (atN p e)) (fun p e => arena p (atN p e))
    (native.conform (fun _ _ => rfl) (fun _ _ => rfl)
      (fun p e => by rw [packedRows_pack,clothRows_encode]) (fun p e => by rw [packedRows_scatter,clothRows_encode]))
  have run := effectiveSweep n valid hn inv (fun p u => tick p u+u) (fun p u => arena p u+u) wrapped
  exact familyBound run (fun _ => 1) (fun _ => 2) (fun _ _ => by simp) (fun _ _ => by omega)

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveHalfStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective CRT half-stage and full native sweep

The uniform emitter uses the batch command of its candidate for every entry of the
generated directory. Building that directory and traversing the packed array cost
linear overhead per half-stage. Each batch reuses the same scratch space.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint EffectiveBoundedTask
open NearSquareRoot.CRTTable

noncomputable section

variable {P : Type} [Primcodable P] {I : P → Type}

/-- Execute every prepared depth and half-stage on the fixed candidate's two
framed streams, charging all of the setup and retaining the per-candidate arena. -/
theorem fullSweep (n : (p : P) → I p → ℕ) (valid : ∀ p i, Directory (n p i))
    (hn : ∀ p i, 2 ≤ n p i) (hcap : ∀ p i, 0 < CRTDispatch.Cap (addressBits (n p i)))
    (inv : Bool) (tick arena : P → ℕ → ℕ)
    (kernel : Family (fun p (z : KernelIndex (n p) inv) => tick p (n p z.1.1))
      (fun p z => arena p (n p z.1.1)) (fun p => before (n p) (valid p) inv)
      (fun p => after (n p) (valid p) inv)) :
    Family (fun p (y : (i : I p) × Array (n p i)) => count (n p y.1) *
        (CRTBudget.batches (addressBits (n p y.1))*tick p (n p y.1) + n p y.1 + n p y.1) + n p y.1)
      (fun p y => arena p (n p y.1) + n p y.1 + n p y.1)
      (fun _ y => framed y.2) (fun p y => framed (outcome (valid p y.1) inv y.2)) :=
  effectiveNativeSweep n valid hn inv (fun p u => CRTBudget.batches (addressBits u)*tick p u+u)
    (fun p u => arena p u+u) (family n valid hn hcap inv tick arena kernel)

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

/-- Encode both rulers and both tables in the form consumed by the physical
forward, grouped Walsh, and reverse permutation composition. -/
theorem control_poly : Poly (fun mask : List Bool => GatherProgram.control (mask.count true) (perm mask)) := by
  have H := (((Easy.ruler (Easy.identity (X := List Bool))).poly.pair (poly_countWord true)).pair tables_poly)
  have E (mask : List Bool) : ruler mask = tally mask.length := by simp [ruler,tally]
  simpa only [E,id_eq,countWord_eq,GatherProgram.control] using H

/-- The concrete header generator has a clock and arena polynomial in
the mask length, including the time to emit both tables. -/
theorem control_bounded : ∃ d C : ℕ,
    let budget (mask : List Bool) := C*(mask.length+1)^d
    Space.BoundedTask budget budget send
      (fun mask => send (GatherProgram.control (mask.count true) (perm mask))) := by
  have width : Dom List.length (size (X := List Bool)) := by
    refine ⟨1,2,fun mask => ?_⟩
    rw [Bits.size_word,pow_one]
    omega
  obtain ⟨b,hb,cmd⟩ := control_poly.on (q := id) width
  obtain ⟨d,C,h⟩ := width.add hb
  refine ⟨d,C,(Space.BoundedTask.of_time cmd).mono (fun m => ?_) (fun m => h m)⟩
  exact (Nat.le_add_left (b m) (size m)).trans (h m)

/-- Even the total cost of constructing the controller fits the original
record volume, uniformly over all selected sets. -/
theorem control_volume : Space.BoundedTask (fun mask : List Bool => Odd.volume mask.length)
    (fun mask => Odd.volume mask.length) send
    (fun mask => send (GatherProgram.control (mask.count true) (perm mask))) := by
  obtain ⟨d,C,h⟩ := control_bounded
  obtain ⟨D,hD⟩ := polynomial_le_multiple_array_length d
  have b (mask : List Bool) : C*(mask.length+1)^d+1 ≤ (C*D+1)*(Odd.volume mask.length+1) := by
    have e := Nat.mul_le_mul_left C (hD mask.length)
    rw [← Nat.mul_assoc] at e
    have f : 2^mask.length ≤ Odd.volume mask.length := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have g := e.trans (Nat.mul_le_mul_left (C*D) f)
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_one]
    omega
  exact h.bound (C*D+1) (C*D+1) b b

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected Walsh pass on original ordered records

From a low-to-high Boolean selection mask, generate the gather and inverse
tables, execute the variable-depth rounded recursion and parity pass, and
restore every physical address. One machine processes all the represented
arrays in its input family. The final clock includes the output copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space KernelPass FixedPoint PhysicalWalshNode Filter Matrix

noncomputable section

/-- Fixed scanner which turns a compact mask into its complete routing packet. -/
noncomputable def maskCmd : Cmd := GatherMask.control_volume.choose

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedFixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands on the boundary of the grouped Walsh sweep

The six record operations use one command each across all widths, arities
and input arrays. The proofs instantiate each operation on its full input
type before specializing the resource bound to a caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint
open EffectiveBoundedTask (Runs)

noncomputable def oddCmd := (Odd.bounded_range GridInput.k GridInput.s GridInput.sel GridInput.row).choose

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective grouped selected-Walsh command

A single emitter attaches the grid width, pads the spectator rows, runs the supplied
even-piece command, restores the original length, and dispatches the terminal
parity branch. The varying parameters enter the padding interpreter as literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint KernelPass CommonRegisters GeneratorSyntax
open EffectiveBoundedTask KernelEffectiveFamily Filter Pieces

/-- Attach the fixed grid controller and execute the terminal parity butterfly. -/
noncomputable def groupedCmd (pad sweep : Cmd) : Cmd :=
  (makeWidthCmd.join (boundaryCmd pad sweep)).join oddCmd

/-- The emitter specializes the padding setup to the two outer parameters. -/
noncomputable def command (A W : ℕ) (sweep : Cmd) : Cmd :=
  groupedCmd (PaddingCommand.padCmd A W) sweep

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- The mask scan, forward permutation, grouped transformation and inverse permutation. -/
noncomputable def selectedCmd (router grouped : Cmd) : Cmd :=
  (leftCmd maskCmd).join (((((beginCmd.join (leftCmd router)).join middleCmd).join
    (leftCmd grouped)).join restoreCmd).join router)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlanCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitted selected-Walsh program in original record order

The source file combines the mask scanner, both position permutations, physical
padding, the agenda of even pieces and its odd-bit terminal branch. The two
source parameters are the position router and the recursive piece evaluator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code FixedPoint KernelPass PhysicalWalshNode Matrix
open CommonRegisters GeneratorSyntax

/-- Source of the entire masked pass, including all shape-dependent setup. -/
noncomputable def planCmd (A W : ℕ) (router piece : Cmd) : Cmd :=
  selectedCmd router (GroupedCommand.command A W (Pieces.sweepCmd A W piece))

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTJoint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Concrete CRT batches at the common computable acceptance threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Joint

open IntegerMultiplication Code Space DigitPacking FixedPoint Controlled CRTDispatch
open CandidateParameters EffectiveBoundedTask

noncomputable section

variable (degree : ℕ) (pos : 0 < degree) (rho : Guess → ℝ) (h₀ : ∀ p, 0 ≤ rho p) (h₁ : ∀ p, rho p ≤ 1)
variable (inv : Bool) (p : Guess)

theorem siteSizeDom :
    let allSites (x : Sigma (Job degree inv)) := site degree pos rho h₀ h₁ inv x.1 x.2
    Dom (fun x => (allSites x).actual.k) (fun x => size (allSites x).actual.seed) := by
  dsimp only
  let J := (p : Guess) × LargeInput (inputCut degree p)
  let width (i : J) := N degree i.1 i.2
  let z0 (x : Sigma (Job degree inv)) : Input width inv := ⟨⟨x.1,x.2.1.1⟩,x.2.1.2⟩
  let z1 (x : Sigma (Job degree inv)) : Fin (batchN (seed inv (z0 x).2.1.val)) :=
    ⟨x.2.2.1.val,by rw [countAt (valid degree x.1 x.2.1.1)]; exact x.2.2.1.isLt⟩
  have bound := (issueSizeDom width inv).map (fun x => ⟨z0 x,z1 x⟩)
  simpa only [Site.actual_k,Site.actual_seed,z0,z1,width,site,N,Site.k] using bound

set_option maxHeartbeats 1200000 in
/-- The candidate's accepted widths, including every reserve guess, use the same
real descriptor, record enumeration, and complete native stage program. -/
theorem effective (tick arena : Guess → ℕ → ℕ)
    (kernel : let f := site degree pos rho h₀ h₁ inv
      Family (fun p (z : Job degree inv p) => tick p (N degree p z.1.1))
        (fun p z => arena p (N degree p z.1.1))
        (fun p z => .fork (send (f p z).actual.seed) (CRTKernel.array Site.actual Site.u Site.f (f p z)))
        (fun p z => CRTKernel.result Site.actual Site.u Site.f (f p z))) :
    EffectiveCRTAt (inputCut degree) (peak arena) (clock tick) (fun p i => outcome (valid degree p i) inv) := by
  have raw := Half.fullSweep (N degree) (valid degree)
    (fun p i => (inputCut_ge_two _ _).trans i.property) (capPos degree) inv tick arena
  apply raw
  apply kernel.conform (fun _ _ => rfl) (fun _ _ => rfl)
  · intro p z; rw [Site.actual_seed,Site.array_eq]; rfl
  · intro p z; rw [Site.result_eq]; rfl

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerEffectiveSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The literal chronological Fourier sweep for a supplied row command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate ProductRecovery DigitPacking
open FixedPoint FixedLayerTickets ShortFourier.BatchWord GeneratorSyntax CommonRegisters
open EffectiveBoundedTask

noncomputable section

variable {I : Type} (n : I → ℕ) (hv : ∀ i, Directory (n i)) (dir : I → Bool)

set_option maxHeartbeats 2400000 in
/-- `runProgramAt` for the command that it builds. -/
theorem runProgramAt_run {row pre : Cmd} (area : I → ℕ) (fit : ∀ i, n i ≤ area i) (hn : ∀ i, 2 ≤ n i) (hk : ∀ i, 1 ≤ addressBits (n i))
    (F : ∀ i, Program (hv i))
    (len : ∀ i, steps (hv i) (F i) = (directedPlan (rowKey n dir i)).length)
    (ok : ∀ i, ForwardOK (hv i) (F i) ∨ InverseOK (hv i) (F i))
    (out : (i : I) → Fin (directedPlan (rowKey n dir i)).length → Array (n i) → Array (n i))
    (agree : ∀ i (j : Fin (directedPlan (rowKey n dir i)).length) u,
      nextArray (hv i) (F i) j.val u =
        out i ⟨(directedPlan (rowKey n dir i)).length-1-j.val, by omega⟩ u)
    (clock : ℕ → ℕ)
    (localRun : Runs row (fun e : RowInput n hv dir => clock (n e.instanceIndex))
      (fun e => area e.instanceIndex) (fun e => .fork (send (e.ticket n hv dir)) (framed e.payload))
      (fun e => framed (out e.instanceIndex e.position e.payload)))
    (prepare : Runs pre (fun e : Admitted n hv => n e.val.1) (fun e => n e.val.1)
      (fun e => framed e.val.2)
      (fun e => .fork (send (chronological (rowKey n dir e.val.1))) (framed e.val.2)))
    (K : ℕ) (vol : ∀ i, (send (chronological (rowKey n dir i))).count ≤ K*(n i+1)) :
    Runs (pre.join (sweepCmd row)) (fun e : Admitted n hv => 3*boxDepth (addressBits (n e.val.1))*clock (n e.val.1) + n e.val.1)
      (fun e => area e.val.1) (fun e => framed e.val.2) (fun e => framed (eval (hv e.val.1) (F e.val.1) e.val.2)) := by
  let rows (e : Admitted n hv) := chronological (rowKey n dir e.val.1)
  let st (e : Admitted n hv) (j : ℕ) := stateAfter (hv e.val.1) (F e.val.1) e.val.2 j
  have rl (e : Admitted n hv) : (rows e).length = steps (hv e.val.1) (F e.val.1) :=
    (chronological_length _).trans (len _).symm
  let typ := (e : Admitted n hv) × Fin (rows e).length
  have inside (s : typ) : s.2.val < (directedPlan (rowKey n dir s.1.val.1)).length :=
    Nat.lt_of_lt_of_eq s.2.isLt (chronological_length _)
  let input (s : typ) : RowInput n hv dir :=
    let q := s.1.val.1
    let aj : Fin (directedPlan (rowKey n dir q)).length := ⟨s.2.val, by
      exact inside s⟩
    ⟨q,⟨(directedPlan (rowKey n dir q)).length-1-aj.val, by omega⟩,st s.1 aj.val,
      prefix_working (hv q) (F q) (hk q) _ s.1.property (ok q) ((rl _).le.trans' s.2.isLt.le)⟩
  have stage := Runs.explicit_on localRun input
  have step : Runs row (fun s : typ => clock (n s.1.val.1)) (fun s => area s.1.val.1)
      (fun s => .fork (send ((rows s.1)[s.2.val])) (framed (st s.1 s.2.val)))
      (fun s => framed (st s.1 (s.2.val+1))) := by
    refine Runs.explicit_conform stage (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro s
      congr 2
      exact (chronological_at _ ⟨s.2.val, inside s⟩).symm
    · intro s
      apply congrArg framed
      exact (agree s.1.val.1 ⟨s.2.val,inside s⟩ _).symm.trans
        (prefix_succ _ _ _ _)
  let C := K+75000
  let V (e : Admitted n hv) := C*(n e.val.1+1)
  have H := sweep_run (cmd := row) (default : Ticket) rows (fun e j => framed (st e j))
    (fun e => clock (n e.val.1)) V (fun e => area e.val.1) step
    (fun e => (vol e.val.1).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    (fun e j _ => (framed_size (hn _) _).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  let t (e : Admitted n hv) := 3*boxDepth (addressBits (n e.val.1))*clock (n e.val.1) + n e.val.1
  have rlen (e : Admitted n hv) : (rows e).length = 3*boxDepth (addressBits (n e.val.1)) :=
    (chronological_length _).trans (directedPlan_length _ _)
  have main := Runs.explicit_bound H (time' := t) (space' := fun e => area e.val.1) (C+2) (C+2) (fun e => by
    rw [rlen]
    exact sweep_time_bound_p0 C _ _) (fun e => by
      apply le_trans _ (sweep_space_bound_p0 C (area e.val.1))
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ (fit e.val.1))) _) _)
  have boot := Runs.explicit_mono prepare (t' := t) (fun e => Nat.le_add_left ..) (fun e => fit e.val.1)
  refine Runs.sequence boot ?_
  refine Runs.explicit_conform main (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro e
    simp [rows,st,prefix_zero]
  · intro e
    rw [rl]
    rfl

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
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

theorem pad_eq (A W : ℕ) (s : Shape) (x : Data s) :
    Padding.padded (paddedSize A W s-length A W s) ((List.range (length A W s)).map x) =
      stream (paddedSize A W s) (extend A W s x) := by
  have enough := length_le A W s
  unfold Padding.padded stream
  apply List.ext_getElem
  · simp only [List.length_append,List.length_map,List.length_range,List.length_replicate]
    omega
  · intro i hi hj
    by_cases left : i<length A W s
    · have lt : i < (((List.range (length A W s)).map x).map Dusk.mark).length := by simpa using left
      simp only [List.getElem_append_left lt,List.getElem_map,List.getElem_range,Function.comp_apply,extend,ite_eq_left left]
    · have le : (((List.range (length A W s)).map x).map Dusk.mark).length ≤ i := by simpa using Nat.le_of_not_gt left
      simp only [List.getElem_append_right le,List.getElem_replicate,List.getElem_map,List.getElem_range,Function.comp_apply,extend,ite_eq_right left]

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

variable (kernel : BatchFamily degree pos rho h₀ h₁ inv tick arena)

include kernel in
/-- The compiled sweep implements the source and result arrays specified by
the selector in either CRT direction. -/
theorem sourceOfFamily : SourceRun degree (.crt inv) (peak arena) (clock tick) := by
  have run := effective degree pos rho h₀ h₁ inv tick arena kernel
  cases inv <;> exact run

/-- For an exact good-width profile, the batch estimates begin at the
tuple's cutoff and the command executes at every accepted input. -/
noncomputable def procedureOfProfile (need : ℕ → ℕ) (cut : Guess → ℕ)
    (profile : ∀ p, Enough need p → ∀ n ≥ cut p, arena p n = n ∧
      tick p n = max n (CRTBudget.batchClock (Generator.midExponent (exponent p)) (addressBits n) (CRTBudget.volume n))) :
    Procedure degree (.crt inv) :=
  procedure degree inv tick arena (sourceOfFamily degree pos rho h₀ h₁ inv tick arena kernel) need cut profile

end
end FixedCandidate.CRTStream.Joint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Generate a single uniformly register-bounded family from named native
requests and their two fixed physical adapters. No cost degree is used when
emitting the file. -/
theorem compile {J : Type} [Primcodable J] (b : J → ℕ) (hb : Computable b) (core : J → Cmd)
    (he : Effective ltr core) (R : ℕ) (hc : ∀ j, Within R (core j)) (pre post : Cmd)
    (ρ : J → ℝ) (D : J → ℕ) (nonneg : ∀ j, 0 ≤ ρ j)
    (saved issue reply : J → Packet → Tree)
    (decode : ∀ j, let S := Packet.mass (D j); let T x := time (ρ j) (S x) x.n
      ClosedRuns pre T S (fun x => .fork (.fork (send (tally (b j))) x.description) (IntegerMultiplication.Strip.stripe x.rows (send ∘ x.bits)))
        (fun x => .fork (saved j x) (issue j x)))
    (native : ∀ j, let S := Packet.mass (D j); let T x := time (ρ j) (S x) x.n
      ClosedRuns (core j) T S (issue j) (reply j))
    (encode : ∀ j, let S := Packet.mass (D j); let T x := time (ρ j) (S x) x.n
      ClosedRuns post T S (fun x => .fork (saved j x) (reply j x)) Packet.output) :
    ∃ M : ℕ, Effective ltr (fun j => command (b j) pre (core j) post) ∧
      ∀ j, Within M (command (b j) pre (core j) post) ∧ RectPhysical (command (b j) pre (core j) post) (ρ j) (D j) := by
  obtain ⟨M,hm,r,p,q⟩ := (Filter.eventually_ge_atTop 3 |>.and ((Filter.eventually_ge_atTop R).and
    ((RegisterSelect.within_eventually pre).and (RegisterSelect.within_eventually post)))).exists
  refine ⟨M,effective hb he pre post,fun j => ⟨within hm p (RegisterSelect.within_mono r _ (hc j)) q _,?_⟩⟩
  apply runs (b:=b j) _ (decode j) (native j) (encode j)
  intro x
  apply (Nat.cast_le (α:=ℝ)).mp
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
    (by exact_mod_cast Nat.le_add_left 1 x.n) (nonneg j))).trans (Nat.le_ceil _)

end InterchangeROMBinary.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinarySelectedCore
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native thick requests in a selected family of binary rectangle programs -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Selected

open IntegerMultiplication Code Strip
open InterchangeAddress Request PhysicalWalsh CommonRegisters GeneratorSyntax

/-- Attach a computed radix, pad, invoke the named native command and crop.
The exponent of the header allocation is common to the entire command family. -/
theorem compile {J : Type} [Primcodable J] (k : ℕ)
    (req : (x : Ticket) → Request x.b)
    (valid : ∀ p, 2 ≤ p → ∀ x : Ticket, Packed (fun z : ZMod p => InterchangeROMTable.numeral z.val) (req x) ∧ Thick k (req x))
    (volume : ∀ x, (req x).recordVolume = x.total*(Ticket.pad k x + x.w+1))
    (width : ∀ x, (req x).width = x.e)
    (t : ℕ) (pre post : Cmd)
    (decode : ClosedRuns pre (adapterMass t) (adapterMass t)
      (fun x => .fork (send x.compact) (stripe x.rows (send ∘ x.bits)))
      (fun x => .fork (send x.compact) ((job x.b).issue (req x))))
    (encode : ClosedRuns post (adapterMass t) (adapterMass t)
      (fun x => .fork (send x.compact) ((job x.b).reply (req x))) (fun x => x.toPacket.output))
    (b p : J → ℕ) (hb : Computable b) (large : ∀ j, Net.Shuttle.base ≤ b j) (primeSize : ∀ j, 2 ≤ p j)
    (ρ : J → ℝ) (rate : ∀ j, 0 ≤ ρ j) (c : J → Cmd) (eff : Effective ltr c)
    (R : ℕ) (reg : ∀ j, Within R (c j)) (native : ∀ j, Native (b j) (p j) k (ρ j) (c j)) :
    ∃ (D H : ℕ) (cmd : J → Cmd), Effective ltr cmd ∧
      ∀ j, Within H (cmd j) ∧ RectPhysical (cmd j) (ρ j) D := by
  let D := max t k
  let x (j : J) (a : Packet) : Ticket := ⟨a,b j,large j⟩
  let count (j : J) := Ticket.coefficient (b j) D
  let S := Packet.mass D
  let T (j : J) (a : Packet) := time (ρ j) (S a) a.n
  let save (j : J) (a : Packet) := send (x j a).compact
  let issue (j : J) (a : Packet) := (job (b j)).issue (req (x j a))
  let reply (j : J) (a : Packet) := (job (b j)).reply (req (x j a))
  have adapt (j : J) (a : Packet) : adapterMass t (x j a) ≤ count j*S a :=
    Ticket.adapter_budget t D (le_max_left ..) _
  have st (j : J) (a : Packet) : S a ≤ T j a := Ticket.mass_le_time D _ (rate j) (x j a)
  have grow (j : J) (a : Packet) : adapterMass t (x j a) ≤ count j*T j a :=
    (adapt j a).trans (Nat.mul_le_mul_left _ (st j a))
  have core (j : J) : ClosedRuns (c j) (T j) S (issue j) (reply j) := by
    let q (a : Packet) : ThickRequest (b:=b j)
        (Packed (fun z : ZMod (p j) => InterchangeROMTable.numeral z.val)) k :=
      ⟨req (x j a),valid _ (primeSize j) _⟩
    apply relax ((native j).on q) (count j)
    · intro a
      change ⌈((req (x j a)).recordVolume:ℝ)*((req (x j a)).width:ℝ)^(ρ j)⌉₊ ≤ _
      rw [volume,width]
      exact Ticket.native_time k D (le_max_right ..) _ (rate j) _
    · intro a
      change (req (x j a)).recordVolume ≤ _
      rw [volume]
      exact Ticket.native_budget k D (le_max_right ..) _
  obtain ⟨H,hc,good⟩ := Family.compile b hb c eff R reg pre post ρ (fun _ => D) rate save issue reply
    (fun j => relax (decode.on (x j)) (count j) (grow j) (adapt j)) core
    (fun j => relax (encode.on (x j)) (count j) (grow j) (adapt j))
  exact ⟨D,H,_,hc,good⟩

end InterchangeROMBinary.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinarySelected
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected binary rectangle commands for the interchange exponents -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace InterchangeROMBinary.Selected

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

/-- The same degree and the same register file serve all selected exponents. -/
theorem ofFamily {J : Type} [Primcodable J] (b p : J → ℕ) (hb : Computable b)
    (large : ∀ j, Net.Shuttle.base ≤ b j) (primeSize : ∀ j, 2 ≤ p j)
    (ρ : J → ℝ) (rate : ∀ j, 0 ≤ ρ j) (c : J → Cmd) (eff : Effective ltr c)
    (R : ℕ) (reg : ∀ j, Within R (c j)) (k : ℕ) (native : ∀ j, Native (b j) (p j) k (ρ j) (c j)) :
    ∃ (D H : ℕ) (cmd : J → Cmd), Effective ltr cmd ∧
      ∀ j, Within H (cmd j) ∧ RectPhysical (cmd j) (ρ j) D := by
  obtain ⟨t,pre,post,hpre,hpost⟩ := Ticket.parts k
  exact compile k (Ticket.request k) (fun _ h => Ticket.request_valid k h) (Ticket.request_volume k)
    (fun _ => rfl) t pre post hpre hpost b p hb large primeSize ρ rate c eff R reg native

/-- Instantiate the binary compiler at the selected field, radix and native
controller for each requested interchange exponent. -/
theorem ofNative (F : InterchangeROMFamily.NativeFamily) :
    ∃ (D R : ℕ) (cmd : ℕ → Cmd), Effective ltr cmd ∧
      ∀ j, Within R (cmd j) ∧ RectPhysical (cmd j) (Generator.targetExponent j) D := by
  let index (j : ℕ) : InterchangeROMFamily.Index := (j,Net.Shuttle.base)
  have ci : Computable index := Computable.id.pair (Computable.const _)
  let select (j : ℕ) := InterchangeROMFamily.selected (index j)
  have hs : Computable select := InterchangeROMFamily.computable_selected.comp ci
  exact ofFamily (fun j => (select j).b) (fun j => (select j).p)
    ((Interchange.Template.Data.primrec_header 1).to_comp.comp hs)
    (fun j => (InterchangeROMFamily.NativeFamily.geometry (index j)).2.2.2.le)
    (fun j => (InterchangeROMFamily.NativeFamily.geometry (index j)).2.1.le)
    Generator.targetExponent (fun j => by unfold Generator.targetExponent; positivity)
    (F.command ∘ index) (F.effective.comp ci) F.registers (fun j => F.within (index j)) F.degree
    (fun j => F.run (index j))

end InterchangeROMBinary.Selected

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateNativeFiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The midpoint rectangle and address-router files on the common arithmetic tuples -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code Adic Strip Loom GeneratorSyntax CommonRegisters Controlled
open PositionProgram Filter

/-- Apply the physical binary conversion to the actual native compiler, with
selector index `2*j+2` to share the signed kernel's midpoint exponent. -/
noncomputable def selectedFiles (F : InterchangeROMFamily.NativeFamily) : NativeFiles := Classical.choice <| by
  obtain ⟨D,R,c,eff,run⟩ := InterchangeROMBinary.Selected.ofNative F
  let ix (j : ℕ) := 2*j+2
  have hix : Primrec ix := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2)
  refine ⟨⟨D,R,fun j => c (ix j),eff.comp hix.to_comp,fun j => (run (ix j)).1,?_⟩⟩
  intro j
  exact (native_exponent (j,0,0,0)) ▸ (run (ix j)).2

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshTemplateAt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def walshSource (j : P) : Cmd :=
  planCmd ((dimensions (r j)).1+1) (dimensions (r j)).2 (router j) (piece j)

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One three-slot native command for all arities at a fixed exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileSwapRulers (World)
open PhysicalWalshCompileInteriorHeader (nativeRegime nativeP nativeL )
open PhysicalWalsh.XorThreshold

noncomputable def moved {a W : ℕ} (u : XorInput W) : Data u.shape :=
  extend (a+1) W u.shape u.row ∘ XorSweep.directedRead (L (a+1) u.shape) (S a u.shape)

/-- The native runtime on any specified set of admissible inputs. -/
noncomputable def NativeOn (a W : ℕ) (ρ : ℝ) (pred : Shape → Prop) (c : Cmd) : Prop :=
  ClosedRuns c (fun u : {t : XorInput W // pred t.shape} => extra a W ρ u.val.shape)
    (fun u => volume a W u.val.shape)
    (fun u => .fork (rawHeader a W u.val.shape) (send (padded (a:=a) u.val)))
    (fun u => send (stream (paddedSize (a+1) W u.val.shape) (moved (a:=a) u.val)))

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorEnds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Termination of the compiled interior pass for arbitrary native clocks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode Interior SwapPrefix
open PhysicalWalshCompileXorRoute PhysicalWalshCompile

/-- Unrestricted correctness at the padded native boundary. -/
noncomputable def NativeTotalOn (a W : ℕ) (pred : PhysicalWalshNode.Shape → Prop) (c : Cmd) : Prop :=
  Ends c (fun i : {t : XorInput W // pred t.shape} => .fork (rawHeader a W i.val.shape) (send (padded (a:=a) i.val)))
    (fun i => send (stream (paddedSize (a+1) W i.val.shape) (moved (a:=a) i.val)))

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNativeSquare
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named large-field XOR gates at a degree-independent threshold -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileInterior

open IntegerMultiplication Code PhysicalWalsh PhysicalWalshNode PhysicalWalsh.XorThreshold
open Controlled Interior GeneratorSyntax CommonRegisters

/-- The branch predicate is read from the descriptor and is independent of
the fixed native command's proof of a workspace bound. -/
noncomputable def SquareNative (ρ : ℝ) (cmd : Cmd) : Prop :=
  ∀ a W, 4 ≤ a → NativeOn a W ρ (FrontDispatch.squareFits a) cmd

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefixCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def marks (z : World) := cuts z.A z.W z.s
noncomputable def counts (z : World) := (desc z, marks z)

theorem counts_mint : Mint regime counts := by
  have input : regime.Has compactHeader := regime.self
  have hd : regime.Has desc := input.ez Easy.snd
  have batch : Realizes regime World.W := input.ez (Easy.fst.compose Easy.snd)
  have active : Realizes regime (fun z => grow z.A z.s.level) :=
    hd.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have pref : Figure regime (fun z => z.s.pref) :=
    ⟨_,hd.ez (Easy.snd.compose Easy.fst),fun z => Header.binary_value z.s.pref⟩
  have suff : Figure regime (fun z => z.s.suff) :=
    ⟨_,hd.ez (Easy.snd.compose Easy.snd),fun z => Header.binary_value z.s.suff⟩
  have groups := (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken batch))
  have row := ((Figure.natural 2).repeated active).multiplied suff
  have raw := groups.multiplied row
  have padded := ((Figure.natural 2).repeated groups.short_log).multiplied row
  exact (Mint.of_has hd).pair ((Mint.tally (padded.subtracted raw)).pair (Mint.tally raw))

noncomputable def extended (f : Frame) := stream (M f) (extend f.A f.W f.s f.x)

theorem countSize (d : ℕ) (f : Frame) : size (counts f.toWorld) ≤ 7*budget d f+4 := by
  have hd := wireSize d f
  have hn := n_le d f
  have hm : M f ≤ 2*N f := paddedSize_le f.A f.W f.s
  change size (desc f.toWorld)+(size (tally (M f-N f),tally (N f)))+1 ≤ _
  change size (desc f.toWorld)+(size (tally (M f-N f))+size (tally (N f))+1)+1 ≤ _
  simp only [size_tally,tally_length]; omega

theorem counted : ∃ d, ∀ (n : Frame → ℕ) (_hn : ∀ f, n f ≤ M f),
    BoundedTask (budget d) (budget d) (fun f => .fork (send (params f.toWorld)) (send (start n f)))
      (fun f => send (desc f.toWorld,(marks f.toWorld,row n f))) := by
  obtain ⟨d,C,mint⟩ := counts_mint.bounded
  refine ⟨d,fun n hn => ?_⟩
  let a (f : Frame) := (params f.toWorld,start n f)
  have first := PhysicalWalshGrid.easyWithin (budget d) (show Easy associate by unfold associate; fun_prop) a 22
    (fun f => by
      have md := metadata d f
      have rs := rowSize d f (n f) (hn f) f.x
      change size (params f.toWorld)+size (desc f.toWorld)+1 ≤ _ at md
      change size (params f.toWorld)+(size (desc f.toWorld)+size (stream (n f) f.x)+1)+1 ≤ _
      omega)
  have core := (mint.on Frame.toWorld).left (fun f => send (row n f))
  have middle : BoundedTask (budget d) (budget d)
      (fun f => send (compactHeader f.toWorld,row n f)) (fun f => send (counts f.toWorld,row n f)) := by
    apply core.bound (C+12) (C+30) <;> intro f
    all_goals
      have cs := countSize d f
      have rs := rowSize d f (n f) (hn f) f.x
      have compact : C*(regime.scale f.toWorld+1)^d ≤ C*budget d f :=
        Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    · change C*(regime.scale f.toWorld+1)^d+_+1 ≤ _
      rw [Nat.add_mul,Nat.mul_succ]; omega
    · change C*(regime.scale f.toWorld+1)^d+size (counts f.toWorld)+size (stream (n f) f.x)+1 ≤ _
      rw [Nat.add_mul,Nat.mul_succ]; omega
  have last := PhysicalWalshGrid.easyWithin (budget d) (show Easy separate by unfold separate; fun_prop)
    (fun f => (counts f.toWorld,row n f)) 30 (fun f => by
      have cs := countSize d f
      have rs := rowSize d f (n f) (hn f) f.x
      change size (counts f.toWorld)+size (stream (n f) f.x)+1 ≤ _; omega)
  exact FixedCandidate.sequence (FixedCandidate.sequence first middle) last

theorem padBody (d : ℕ) : BoundedTask (budget d) (budget d)
    (fun f => send (desc f.toWorld,(marks f.toWorld,row N f)))
    (fun f => send (desc f.toWorld,extended f)) := by
  let xs (f : Frame) := (List.range (N f)).map f.x
  have ne (f : Frame) : xs f ≠ [] := by
    intro h
    have bad := congrArg List.length h
    simp only [xs,List.length_nil,List.length_map,List.length_range] at bad
    exact (length_pos f.A f.W f.s).ne' bad
  have append := Padding.appendZeros (fun f : Frame => f.s.w) (fun f => M f-N f) xs ne
  simp only [xs,List.length_map,List.length_range,List.map_map] at append
  have eqn (f : Frame) : Padding.padded (M f-N f) ((List.range (N f)).map f.x) = extended f :=
    pad_eq f.A f.W f.s f.x
  simp only [eqn] at append
  have head : BoundedTask (budget d) (budget d)
      (fun f => send (desc f.toWorld,(marks f.toWorld,row N f)))
      (fun f => send (desc f.toWorld,tally (N f),extended f)) := by
    apply (append.right (fun f => send (desc f.toWorld))).bound 5 5 <;> intro f
    all_goals
      have wire := wireSize d f
      have cap := capacity' d f
      have nm : N f ≤ M f := length_le f.A f.W f.s
      have twice : M f ≤ 2*N f := paddedSize_le f.A f.W f.s
      have cost := Nat.mul_le_mul_right (f.s.w+1) (show N f+(M f-N f)+1 ≤ 2*(N f+1) by omega)
      rw [Nat.mul_assoc] at cost
    · change size (desc f.toWorld)+(N f+(M f-N f)+1)*(f.s.w+1)+1 ≤ _; omega
    · change (N f+(M f-N f)+1)*(f.s.w+1)+size (desc f.toWorld)+1 ≤ _; omega
  have last := PhysicalWalshGrid.easyWithin (budget d) (show Easy keep by unfold keep; fun_prop)
    (fun f => (desc f.toWorld,tally (N f),extended f)) 23 (fun f => by
      have wire := wireSize d f
      have n := n_le d f
      have rs := rowSize d f (M f) le_rfl (extend f.A f.W f.s f.x)
      change size (desc f.toWorld)+(size (tally (N f))+size (stream (M f) (extend f.A f.W f.s f.x))+1)+1 ≤ _
      simp only [size_tally,tally_length]; omega)
  exact FixedCandidate.sequence head last

theorem cropBody (d : ℕ) : BoundedTask (budget d) (budget d)
    (fun f => send (desc f.toWorld,(marks f.toWorld,row M f)))
    (fun f => send (row N f)) := by
  have easy : Easy cut := (easy_cut ((Easy.snd.compose (Easy.fst.compose Easy.snd)).pair
    (Easy.snd.compose Easy.snd))).compose Easy.fst
  have op := PhysicalWalshGrid.easyWithin (budget d) easy
    (fun f => (desc f.toWorld,(marks f.toWorld,row M f))) 30 (fun f => by
      have c := countSize d f
      have h := rowSize d f (M f) le_rfl f.x
      change size (desc f.toWorld)+size (marks f.toWorld)+1 ≤ _ at c
      change size (desc f.toWorld)+(size (marks f.toWorld)+size (stream (M f) f.x)+1)+1 ≤ _
      omega)
  have eqn (f : Frame) : cut (desc f.toWorld,marks f.toWorld,row M f) = row N f := by
    change ((List.range (M f)).map (Dusk.mark ∘ f.x)).take (tally (N f)).length = _
    rw [tally_length,← List.map_take,List.take_range,Nat.min_eq_left (show N f ≤ M f from length_le f.A f.W f.s)]
    rfl
  simpa only [eqn] using op

noncomputable def d₀ := counted.choose
noncomputable def dest (pad : Bool) (f : Frame) := if pad then send (desc f.toWorld,extended f) else send (row N f)
theorem interpreter (pad : Bool) : BoundedTask (budget d₀) (budget d₀)
    (fun f => .fork (send (params f.toWorld)) (source pad f)) (dest pad) := by
  cases pad
  · exact FixedCandidate.sequence (counted.choose_spec M (fun _ => le_rfl)) (cropBody d₀)
  · exact FixedCandidate.sequence (counted.choose_spec N (fun f => length_le f.A f.W f.s)) (padBody d₀)

noncomputable def command (pad : Bool) (p : ℕ × ℕ) := ParamLiterals.command p.1 p.2 (interpreter pad).choose
noncomputable def pre := command true
noncomputable def post := command false
noncomputable def degree := d₀+1

end PhysicalWalshNode.SwapPrefixCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileSwapUpper
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An effective upper-field rectangle on a compact Walsh lane

The runtime header sets the reserved suffix to the smaller of the slot width
and the squared logarithm of the compact input size. Every native rectangle
degree can use this single program, including on the finite small-width range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshCompileSwapUpper

open IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open PhysicalWalshCompileXorRoute (Flat)
open PhysicalWalshCompileXorSwap (Params)
open PhysicalWalshCompileSwapPadded (Padded RectOn)
open PhysicalWalshCompileSwapRulers (Control)
open CommonRegisters GeneratorSyntax Filter
open KernelPass.ComputableSyntax (Op Packed)

noncomputable def route (body : Cmd) (k : Control) :=
  (SwapPrefixCmd.pre (AW k)).join (body.join (SwapPrefixCmd.post (AW k)))

end PhysicalWalshCompileSwapUpper

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRectangleRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing the original Walsh record array with a named rectangular interchanger -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code FixedPoint Controlled Adic Strip
open CommonRegisters GeneratorSyntax

noncomputable section

/-- The same compact position program gathers and restores an arbitrary supplied bit mask.
Its small-width branch and both reserve coefficients are part of the emitted command. -/
noncomputable def rectangleRouter (low high : ℕ) (rectangle : Cmd) : Cmd :=
  positionCmd (PositionProgram.routeCmd low high rectangle)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRectangleFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Jointly compiling the same supplied rectangle source at arbitrary position reserves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

noncomputable section

noncomputable def guessedRouter (rect : ℕ → Cmd) (z : RouteGuess) :=
  rectangleRouter z.2.1 z.2.2 (rect z.1)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end


