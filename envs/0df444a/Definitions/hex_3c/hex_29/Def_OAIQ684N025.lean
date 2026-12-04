-- Prove2me | Definitions.hex_3c.hex_29.Def_OAIQ684N025
-- name    : OAIQ684N025
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:54:52.60904+00:00
-- url     : https://prove2.me/theorems/3c296453-442c-538a-bcc2-66db275e46ce
-- title:
--   Definitions bundle OAIQ684N025 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 91 declarations of OpenAI's Lean: 9 definitions, 1 inductive type or structure and 81 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Dune.curtainR`, `OAI.Computability.IntegerMultiplication.Dune.volume0`, `OAI.Computability.IntegerMultiplication.Lea.output_`, `OAI.Computability.NearSquareRoot.Controlled.Effective.BatchCmd.compile`, `OAI.Computability.NearSquareRoot.Controlled.PositionProgram.routeCmd`, `OAI.Computability.NearSquareRoot.FixedLayer.WalshSharpRelease`, `OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.middleCmd`, `OAI.Computability.NearSquareRoot.PhysicalWalshCompileInterior.padded`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefix.cuts`, `OAI.Computability.NearSquareRoot.PhysicalWalshNode.SwapPrefix.extend`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Bureau_Tour`, `IntegerMultiplication_Compass_Idle`, `IntegerMultiplication_Dune_Gate`, `IntegerMultiplication_Dune_Lace`, `IntegerMultiplication_Dune_Site`, `IntegerMultiplication_Foundation`, `IntegerMultiplication_Lea_Assembly`, `IntegerMultiplication_Olive_Axis`, `IntegerMultiplication_Olive_Market`, `IntegerMultiplication_Olive_Roll`, `IntegerMultiplication_Olive_Step`, `IntegerMultiplication_Wave_Frame`, `IntegerMultiplication_Wave_Reel`, `IntegerMultiplication_Wave_Ticket`, `NearSquareRoot_CRTPositionCommand`, `NearSquareRoot_CRTPositionFourCommandCutoff`, `NearSquareRoot_CRTPositionFourCommandLarge`, `NearSquareRoot_CRTPositionFourCommandRun`, `NearSquareRoot_CRTPositionFourCommandTotal`, `NearSquareRoot_CRTPositionRouter`, `NearSquareRoot_CRTPositionRowCommandLow`, `NearSquareRoot_CRTPositionRowCommandPackets`, `NearSquareRoot_CRTPositionRowCommandRaw`, `NearSquareRoot_CRTPositionRowCommandRun`, `NearSquareRoot_FixedCandidateCRTCloth`, `NearSquareRoot_FixedCandidateCRTDispatchCases`, `NearSquareRoot_FixedCandidateCRTEffectiveHalfStage`, `NearSquareRoot_FixedCandidateCRTHalfStage`, `NearSquareRoot_FixedCandidateCRTHalfStageBounds`, `NearSquareRoot_FixedCandidateCRTNative`, `NearSquareRoot_FixedCandidateFrame`, `NearSquareRoot_FixedLayerSetup`, `NearSquareRoot_FixedLayerWalshProfile`, `NearSquareRoot_InterchangeROMBinaryFamily`, `NearSquareRoot_PhysicalWalshCompileInteriorNative`, `NearSquareRoot_PhysicalWalshGatherMask`, `NearSquareRoot_PhysicalWalshGatherProgram`, `NearSquareRoot_PhysicalWalshSwapPrefix`, `NearSquareRoot_PrecisionButterflyFrame`, `NearSquareRoot_PrecisionGridTask`, `NearSquareRoot_ShortWord`, `NearSquareRoot_SynchronizedPermutationConjugateCommand`.
--
--   **Imports.** It imports the published bundles `Def_OAIIntMulTapeModel`, `Def_OAIQ684E000`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N022`, `OAIQ684N023` and `OAIQ684N024` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N027`, `OAIQ684N028`, `OAIQ684N034`, `OAIQ684N035`, `OAIQ684N036` and `OAIQ684N038`; the statements `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalshProfile` and `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalshProfile_q684`; the proofs of `OAI_Computability_NearSquareRoot_FixedCandidate_arenaFiles_of_rows`, `OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_compiledWalshRowsFor`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromBatchesAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromBatchesAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromPlacedBatchesAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_effectiveWalsh_of_selectedFamilyAt`, `OAI.Computability.NearSquareRoot.FixedLayer.effectiveWalsh_of_selectedFamilyAt_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_phaseRowBranch`, `OAI.Computability.NearSquareRoot.FixedLayer.phaseRowBranch_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawArgument_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawArgument_size_q684`, `OAI_Computability_NearSquareRoot_FixedLayer_walshRawReply_size`, `OAI.Computability.NearSquareRoot.FixedLayer.walshRawReply_size_q684`, `OAI_Computability_NearSquareRoot_FixedPoint_preparedSynchronizedPhasePass` and `OAI.Computability.NearSquareRoot.FixedPoint.preparedSynchronizedPhasePass_q684`.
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
import Definitions.hex_78.hex_4a.Def_OAIQ684N022
import Definitions.hex_bd.hex_06.Def_OAIQ684N023
import Definitions.hex_f6.hex_bd.Def_OAIQ684N024

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Tour
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Halo Scale Brief Strip Code Cap Echo Cone
open Moira Adic Dusk Axon Grid Phase Net
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
variable (x:(i:I)→Farm (n i))
variable {J A X : Type} [Fintype J] [DecidableEq J] [Fintype A] (d:Phase.Guild J A X Motif.sigma)
variable (v:Series A)

noncomputable section
include d h V v
theorem turning :
    Spun n (hue n) (LandN n h x)
      (LandN n h fun i=> umi (h i) (b i) (x i)) := by
  let w:=tide n h b x
  have E:= aims n h d v b x V
  have F:=inherit (grouping n h x) (color_p n)
  have G:=inherit (levee n h w) (color_p n)
  have P:= transport (transport F E) G
  let z:=toB n h b w
  have y:=transport P (cenotaph n h b V w)
  exact transport y (ascent n h b V z)
theorem yields (u:Bool):
    Spun n (hue n) (LandN n h x)
      (LandN n h fun i=>(opera (h i) (b i)).rite u (x i)) :=
  let z i:=Halo.skirt u (x i)
  let w i:= umi (h i) (b i) (z i)
  let v':=transport (inherit (liveR n h x u) (color_p n)) (turning n h b V z d v)
  transport v' (inherit (liveR n h w u) (color_p n))
end
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Step
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

set_option maxHeartbeats 400000
namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Dims Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:(i:I)→Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))
variable (b:(i:I)→Fin (axio n a i)→ Cone.G (n i))
variable (m:I→Rivulet.Menu) (f:List Morse.Seat × Rivulet.Menu→ List Morse.Seat)
variable (C:Standards n a σ b m f r)

noncomputable section
-- registered packet format correspondence
variable (x:(i:I)→Farm (n i))

include T A C
-- dossier per pass .compute. movement via Story transformation.
theorem lesson :
    Mid n r (boundG n) (LandN n h x) (LandN n h (grow n a σ b x)) := by
  let y:=grow n a σ b x
  have hX:= brief n T h a A (charter n x) (sedan n h x)
  have W:=weather n T h a A σ b m f C (sedan n h x)
  let d:Cue:=([],[],[])
  let φ:Story→ List Rivulet.Note:=fun q=> lock id ([]:Morse.Seat) d (f (q.1,q.2.1),q.2.2)
  have P:Easy φ := by unfold φ; have z:=C.proc; have j:=easy_lock id Easy.identity ([]:Morse.Seat) d; fun_prop
  let z:=leftG n h a
  let p:=LandN n h x
  rw [spine] at hX
  let ψ (i:I)(q:L n h a i):Story:=(List.ofFn (bill n h a x i q), wages n a b m i)
  have S : Mix n r p (stackRun z (fun i p=>send (ψ i p))) :=
    Strip.coalesce z _ _ hX W -- typo
  have Q : Mix n r p (send ∘ (fun i=> (z i).tab (ψ i))):=by
    unfold stackRun at S
    simp_rw [stripe_eq'] at S; exact S
  have E:= Q.chain (Carries.func Q.budget Q.out (List.map φ) P.mapping)
  let Y(i:I):= turnG n a i
  let X (i:I)(a0:L n h a i)(j:M n a i): Rivulet.Note := (bill n h a x i a0 (σ i j),coupon n a b i j)
  have eN {X:Type}{i:I}(f:Fin (axio n a i)→X):
      List.ofFn f=(Y i).tab f:= by change List.ofFn f=List.map _ (List.finRange _); simp [List.finRange,Function.comp_def]
  have e (i:I)(a0:L n h a i): φ (ψ i a0) =(Y i).tab (fun j=>X i a0 j) := by
    unfold φ ψ; change lock _ _ _ (f (_,m i),List.ofFn _)=_
    rw [C.tells,eN,eN,paired];rfl
  have eq :
      (fun i=> send (List.map φ ((z i).tab (ψ i))))=
        stackRun z (fun i a=>stripe (Y i) (fun j=> send (X i a j))) := by
    unfold stackRun; simp_rw [Series.map_tab,Function.comp_def,e,stripe_eq']
  change Mix n r p (fun i=> send (List.map φ ((z i).tab (ψ i)))) at E
  rw [eq] at E
  -- apply purse pointwise where i:Sigma × i-prefix × axio.
  let R := fun i=> L n h a i × M n a i
  let root(s:Sigma R):=s.1
  let Z(s:Sigma R):=rightG n h a s.1
  let w:=Scale.W ∘ n
  let k:=Scale.F ∘ n
  let b0(s:Sigma R):=b s.1 s.2.2
  let t0(s:Sigma R)(v:U n h a s.1):=loc_ n h a x s.1 s.2.1 (σ s.1 s.2.2) v
  let lab(i:I):=Moira.land z Y i
  let V(i:I):ℝ:=((rightG n h a i).count+1:ℝ)* Grid.cost w i
  let o(i:I)(p:L n h a i)(j:M n a i):=
    stripe (rightG n h a i) (fun v=>send (Dusk.mark (loc_ n h a y i p j v)))
  let P0(i:I)(s:R i):=send (X i s.1 s.2)
  have F:Carries (V ∘ (Sigma.fst:Sigma R→I)) (fun s:Sigma R=>P0 s.1 s.2) (fun s:Sigma R=>o s.1 s.2.1 s.2.2):= by
    have T:= purse Z (w ∘ root) (k ∘ root) t0 b0 (by
      intro s; change Scale.F _≤ Scale.W _+1; unfold Scale.F Scale.W; omega)
    unfold o y; simp_rw [stripe_eq', grow_r] -- grow unfolded prevents rewrite, unfold only y
    exact T
  have d1:= liftoff lab P0 (fun i s=>o i s.1 s.2) V F
  have G0(i:I):1≤ boundG n i:=by exact_mod_cast tax_pos ..
  let t:=grant n (boundG n)
  have v₁ (i:I): ((lab i).count:ℝ)*V i+1≤ 20000*t i := by
    let N:= Scale.W (n i)+1
    let B:ℕ:=ct z i*axio n a i
    let J:=ct (suffixL n h a) i
    have JT:(lab i).count=B:=by unfold lab land Y turnG mid_ B; simp only [Series.count_cart, Series.count_natural]
    rw [JT]; unfold V Grid.cost; change (B:ℝ)*((J+1)*((w i+1)*(boundG n i)))+1≤_
    have c:1≤J:= (passport n h a).p i
    have A :=IntegerMultiplication.Well.volume n h a i
    have q:(B:ℝ)*(J+1)*N≤ 2*8193*_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i:= by
      unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; exact_mod_cast (show B*(J+1)*N≤ 2*8193*ton n i from
        le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : J+1≤2*J)) (near_ _)) (by
          have e:B*J=load (n i):= A
          unfold ton; nlinarith))
    have K:=mul_le_mul_of_nonneg_right q (by linarith [G0 i]:0≤ boundG n i)
    have L:= mint_ n G0 i
    unfold N at K; push_cast at K ⊢
    unfold t grant w
    dsimp only [Function.comp_apply]; unfold grant at L
    nlinarith
  have D1 :Mid n r (boundG n) p (stackRun lab P0) :=
    Strip.flatten z Y (fun i (p:R i)=>P0 i p)
    (IntegerMultiplication.Well.launch G0 E)
  have H1:=D1.chain (d1.times D1.budget 20000 (fun i=>v₁ i))
  -- result upper rows = convert via flatten direct. raw s.
  let C0 (i:I) (p:R i) (t:U n h a i):= fctor n h a (charter n y) i p.1 p.2 t
  have U0:= Strip.flatten lab (rightG n h a) (fun i (w:R i×U n h a i)=>C0 i w.1 w.2) H1
  change Mid n r (boundG n) p (raw (prefixL n h a) (mid_ n a) (suffixL n h a) (fctor n h a (charter n y))) at U0
  rw [faith] at U0
  exact U0
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roll
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
include a T hf
set_option maxHeartbeats 500000 in
theorem circulate (k:Ticket n h N a f o) (x:(i:I)→Tr n i):
    Mid n r (fun i=> f i*(N i+1)) (fun i=>Rz n h i (x i)) (fun i=>Rz n h i
      (Dial.iter N (Score n N o) (Dial.start N ⟨i,x i⟩))) := by
  let V:=Ctx n N
  let y:=pivot n N
  let m:=n ∘ y
  let g:=f ∘ y
  let t : (i:V)→Season (m i):= fun i=>h (y i)
  let R := rctx n N a
  have T0:= slid T N a (Tr n) -- omit f arg?
  have e(i:V):= hf (y i)
  change ∀i:V,1≤g i at e
  let X (i:V):=i.1.value.1; let Y(i:V):=i.1.value.2
  let X':=formula n N o
  let w(i:V):Tr m i:= (X i,Y i)
  let b(i:V):=Rz m t i (w i)
  have s:=Well.launch e (IntegerMultiplication.Well.self T0 (value0 m t w))
  change Mid m R g b (together (LandN m t X) (LandN m t Y)) at s
  have p:=s.out
  let d:=Carries.dropRight s.budget (Volume.left p) (Volume.right p)
  let u:=Carries.dropLeft s.budget (Volume.left p) (Volume.right p)
  refine IntegerMultiplication.Well.sweep T hf N a (Tr n) (Rz n h) (Score n N o) x
    (value0 (n∘(Sigma.fst:Sigma (Tr n)→I)) (fun i=>h i.1) (fun i=>i.2)) ?_
  have E:=Well.pipe (s.chain d) k
  have M:= E.twice (s.chain u)
  have U := (flower m t X' Y).larger (allow_ m e)
  exact (s.chain d).twice (M.chain U)

-- sums value
omit T hf a

include T hf a
set_option maxHeartbeats 450000 in
theorem reserve (k:Ticket n h N a f o) (x:(i:I)→Fx n i) :
    Mid n r (fun i=>f i*(N i+1)) (LandN n h x)
      (LandN n h (fun i=> ∑ j:Fin (N i),o i j (x i))) := by
  let t(i:I): Tr n i := (x i,0)
  let y(i:I):= ∑ j:Fin (N i),o i j (x i)
  have e (i):
      Rz n h i (Dial.iter N (Score n N o) (Dial.start N ⟨i,t i⟩)) =
        Tree.fork (LandN n h x i) (LandN n h y i):= by
    unfold t; rw [comb n N o i (x i) 0,add_zero]
  have P:= circulate n T h N a f hf o k t
  have A(i:I):= one_le_mul_of_one_le_of_one_le (hf i) (by simp : (1:ℝ)≤ (N i)+1)
  have Z:= IntegerMultiplication.Well.self T (sedan n h x)
  have D:= Well.launch A (Z.twice (Z.chain (erase n h x)))
  change Mid _ _ _ (LandN n h x) (fun i=> Rz n h i (t i)) at D
  have L:= Well.pipe D P
  simp_rw [e] at L
  exact L.chain (Carries.dropLeft L.budget (Volume.left L.out) (Volume.right L.out))
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
variable (h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
noncomputable section

include A T B
theorem hand {D:I→ℕ} (W:Realizes r D)(L:∀i,D i ≤ modN n a i)
    (c:Realizes r (Radius ∘ D)):
    let K:= Radius ∘ D
    let V:= Ctx n K
    let p:= pivot n K
    let R:= rctx n K c
    let O:V→ℤ:= fun v:V=>shift (D (p v)) (Dial.focus K v)
    let y:=n ∘ p
    let E:=fun v:V=>a (p v)
    FigR y R E O (daughter n P p) := by
  let p:=pivot n (Radius ∘ D)
  let y:=n ∘ p
  let R:=rctx n (Radius ∘ D) c
  let E:=fun v=>a (p v)
  let X:=Tr n
  have T0:=slid T (Radius ∘ D) c X
  have S : Realizes R (fun i=> (a (p i)).val) := Well.smooth _ c X A
  refine ⟨T0,S,radius_ y T0 E S (D ∘ p) (Well.smooth (a:=fun i=>send (Code.tally (D i))) _ c X W) (fun x=>L _)
    (fun i=> Dial.focus (Radius ∘ D) i) (Well.spot _ c X),babies n P B (r':=R) (f:=p) (fun x h=> Well.smooth _ c X h)⟩
variable (x:(i:I)→Farm (n i))
set_option maxHeartbeats 1000000 in
theorem axisA :
    Mid n r (costS n) (LandN n h x) (LandN n h (fun i=>incA n h a P i (x i))) := by
  let k:=θA n
  let l(i:I):=Scale.L (n i)
  let A0 : Realizes r k:= ((Realizes.fix 2).times (T.toCalendar.lamp n)).plus (.fix 1)
  let t:=pivot n k
  let y:=n ∘ t
  let q(i):=a (t i)
  let H i: Season (y i):= h (t i)
  let o (i:Ctx n k):=shift (l (t i)) (Dial.focus k i)
  let L:=daughter n P t
  have v(i:I): l i ≤ modN n a i:=Nat.le_of_lt ((Nat.le_mul_of_pos_left (l i) (by decide:0<2)).trans_lt ((h i).grass (a i)).1)
  have E:= hand n T a A P B (T.toCalendar.lamp n) v A0
  have p:Ticket n h k A0 (boundG n) (ψA n h a P) :=
    lesson y E.orig H q E.who (seln y q o H) (strokeA y q L o)
      (menu0 y q o) _ (oracleA y E.orig q E.who L E.emp o E.obj H)
      (fun i=>i.1.value.1)
  have K1 := reserve n T h k A0 (boundG n) (fun i=>by exact_mod_cast tax_pos (Scale.W (n i))) (ψA n h a P) p x
  have w i: (∑ j:Fin (k i), ψA n h a P i j (x i))=incA n h a P i (x i) :=
    calc
     _ = ∑ j∈rad (l i),hotN_ n a P h (fun _=>j) x i:=(project (l i) _).symm
     _ = _:=visitA n a P h x i
  simp_rw [w] at K1; exact K1

set_option maxHeartbeats 1000000 in
theorem axisB (u:Bool):
    Mid n r (costB n) (LandN n h x) (LandN n h (fun i=>incB n h a P u i (x i))) := by
  let k:=θB n; let l(i:I):=briefL (n i)
  let A0: Realizes r k:=((Realizes.fix 2).times ((T.toCalendar.drills n).times (T.toCalendar.rate n))).plus (.fix 1)
  let t:=pivot n k
  let y:=n ∘ t
  let q(i):=a (t i)
  let H i: Season (y i):= h (t i)
  let o (i:Ctx n k):=shift (l (t i)) (Dial.focus k i)
  let L:=daughter n P t
  have v (i:I): l i≤ modN n a i:= Nat.le_of_lt ((Nat.le_mul_of_pos_left (l i) (by decide:0<2)).trans_lt ((h i).grass (a i)).2.1)
  have E:=hand n T a A P B ((T.toCalendar.drills n).times (T.toCalendar.rate n)) v A0
  have p:Ticket n h k A0 (boundG n) (ψB n h a P u) :=
    lesson y E.orig H q E.who (end_ y q o H) (strokeB y q L o u)
      (menu1 y q o H) _ (oracleB y E.orig q E.who L E.emp o E.obj H u)
      (fun i=>i.1.value.1)
  have K1:= reserve n T h k A0 (boundG n) (fun i=>by exact_mod_cast tax_pos (Scale.W (n i))) (ψB n h a P u) p x
  have w i : (∑ j:Fin (k i), ψB n h a P u i j (x i))=incB n h a P u i (x i):=
    calc
     _ = ∑ j∈rad (l i),pale n a P h u (fun _=>j) x i:= (project (l i) _).symm
     _ = _:= visitB n a P h x u i
  simp_rw [w] at K1; exact K1
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Market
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
variable (h:∀ i,Season (n i))
variable (P:Faculty n)(B:P.release n r)
noncomputable section

include T B h
variable (x:(i:I)→Farm (n i))

variable {f:I→ℝ}{p q:I→Tree}
set_option maxHeartbeats 750000 in
theorem serviceA :
    Mid n r (hue n) (LandN n h x) (LandN n h fun i=>callA n h P i (x i)) := by
  apply scored
  let k:=lanes ∘ n
  let j:Realizes r k:= T.toCalendar.royalty n
  let t:=Fx n
  let y:=Well.center k t
  let d:=n ∘ y
  let m (i:Well.PxB k t):= Dial.focus k i
  let v i:Season (d i):= h (y i)
  have T0:= Well.slid T k j t
  let L:= daughter n P y
  have U:= babies n P B (r':=S0 k j t) (f:=y) (fun x h=> Well.smooth _ j t h)
  let e i(z:Fx n i):=flat (h i) z
  have H:= Well.sweep T (fernP n) k j t e (teamA n h P) x
    (sedan (n ∘ (Sigma.fst:Sigma (Fx n)→I)) _ (fun i=>i.2))
    (bronze d (axisA d T0 v m (spot _ j _) L U (fun i=>i.val.value)) (uS d))
  simp_rw [Well.result k t (teamA n h P)] at H
  exact H
set_option maxHeartbeats 750000 in
theorem serviceB (u:Bool):
    Mid n r (hue n) (LandN n h x) (LandN n h fun i=>callB n h P u i (x i)) := by
  apply scored
  let k:=lanes ∘ n
  let j:Realizes r k:= T.toCalendar.royalty n
  let t:=Fx n
  let y:=Well.center k t
  let d:=n ∘ y
  let m (i:Well.PxB k t):= Dial.focus k i
  let v i:Season (d i):= h (y i)
  have T0:= Well.slid T k j t
  let L:= daughter n P y
  have U:= babies n P B (r':=S0 k j t) (f:=y) (fun x h=> Well.smooth _ j t h)
  let e i(z:Fx n i):=flat (h i) z
  have H:= Well.sweep T (fernP n) k j t e (teamB n h P u) x
    (sedan (n ∘ (Sigma.fst:Sigma (Fx n)→I)) _ (fun i=>i.2))
    (bronze d (axisB d T0 v m (spot _ j _) L U (fun i=>i.val.value) u) (uB d))
  simp_rw [Well.result k t (teamB n h P u)] at H
  exact H
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Compass_Idle
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Compass
open Scale Param Strip Code Halo Olive Echo Brief Bureau Cone Phase Net Dusk
open Well
variable {I:Type}(n:I→ℕ)
variable (h:∀ i,Season (n i))
variable (z:Faculty n)(p:z.release n (city n))
variable {J A X :Type}[Fintype J][DecidableEq J][Fintype A](d:Phase.Guild J A X Motif.sigma)(v:Series A)
variable (x y:(i:I)→Farm (n i))
noncomputable section
include d v p
theorem royal (u:Bool) :
    Spun n (hue n) (LandN n h x) (LandN n h (IntegerMultiplication.Compass.red n h z x u)) := by
  let T:=Origin.cityA h
  let a(i:I):=Olive.callA n h z i (x i)
  let b(i:I) := (IntegerMultiplication.Compass.organ n h z i).rite u (a i)
  have V:=serviceA n T h z p x
  have Y:=serviceB n T h z p b u
  have G:= yields n h z.bank p.C a d v u
  change Spun n _ _ _ at V
  exact transport (transport V G) Y

theorem realizes :
    Spun n (hue n) (together (V n h x) (V n h y)) (V n h (stream n h z x y)) := by
  have k := (sedan n h x).fork (sedan n h y) (chargep _)
  have U := inherit (me k) (color_p n)
  have s:=U.out
  have V := U.chain (Carries.dropRight U.budget (Volume.left s) (Volume.right s))
  have Y := U.chain (Carries.dropLeft U.budget (Volume.left s) (Volume.right s))
  let i0:=royal n h z p d v x false
  let j0:=royal n h z p d v y false
  let a:=IntegerMultiplication.Compass.red n h z x false
  let b:=IntegerMultiplication.Compass.red n h z y false
  have R:=
    transport ((transport V i0).twice (transport Y j0)) (point n h a b)
  exact transport R (royal n h z p d v (tip n a b) true)
-- capability exports
variable (P:z.quality n)
omit d v p
include P
theorem reveals
    (b c:(i:I)→ List_ (n i))
    (w:∀ i,array_ (n i) (x i)=edition (h i) (b i))
    (X:∀ i,array_ (n i) (y i)=edition (h i) (c i))
    (Y:∀ i j,b i j≤2^Scale.P (n i)) (Z:∀ i j,c i j≤2^Scale.P (n i))
    (U:∀ i j,Param.amount (n i)≤j.val→b i j=0)
    (V0:∀ i j,Param.amount (n i)≤j.val→c i j=0)
    (i:I)(k:Fin (Cap.space (modulus (n i)))):
    ‖Cone.array_ (n i) (stream n h z x y i) (contents (h i) k)- (Cap.tally (s:=modulus (n i)) (b i) (c i) k:ℂ)‖ <1/4 :=
  Cone.rounds n z P i (h i) (organ n h z i) (Halo.organ (h i) (z.bank i) (P.C i))
    (b i) (c i) (x i) (y i) (w _) (X _) (Y _) (Z _) (U _) (V0 _) k
end
end Compass

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Ticket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
noncomputable section
include h

include h
theorem cash (v:Bool):
    Carries (Per n a) (Packr n h a).header (fun x=> send (receipt n a v x.1 x.2)) := by
  let d:=joltB n a
  let c:=Packr n h a
  let p:= fun i:Sigma (α n a)=>i.1
  let g:=guideQ n a
  let V:=digitQ n a
  have w: Figure c (fun i=> ((X0 n a true i.1).index i.2).val) :=
    ⟨_,(onboard_hat (Signa n a) (evidence n h a).meter),imprint n a⟩
  have E:= driver n a (Signa n a) (evidence n h a) V g h (symB n a) (joltQ n a) (symbolV n h a) w
  have Y:Figure c (sZ n a ∘ p) := by
    obtain ⟨x,e,t⟩ := g.size_ n V
    exact ⟨x ∘ p,onboard_small (Signa n a) _ (send ∘ x) e,fun i=> t i.1⟩
  have H : Figure c (fun i=> offset n a i.1 i.2 v):= by
    cases v
    · exact E.modded Y
    exact (Y.subtracted (E.modded Y)).modded Y
  have M (i:I) : (sZ n a i:ℝ) ≤ Pprice n a i:=
    (show (sZ n a i:ℝ)≤ L0 n a i by exact_mod_cast Echo.pitch (h i) _).trans (costS n h a i)
  exact (binary_r n h a Y (fun x=>M x.1)).twice (binary_r n h a H (fun x=>
    (show (offset n a x.1 x.2 v:ℝ) ≤ sZ n a x.1 by exact_mod_cast
      (Nat.mod_lt _ (Nat.pos_of_neZero _)).le).trans (M x.1)))

variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=> (a i).val))
include T A
variable {p:I→Tree}(U:close n p)
include U
theorem issue (v:Bool):
    Mix n r p (stackRun (X0 n a true) (fun i p=>send (receipt n a v i p))) := by
  let s:=X0 n a true
  let N(i:I):=(s i).count
  have q:=evidence n h a
  obtain ⟨k,l⟩ := Rip.coalesce (s:=X0 n a true) (fun i _=> (joltB n a).header i) (Signa n a)
    (clones q.valid (fun _=>le_refl _) _ Regime.self) q.offer
  let d i (x:α n a i):=(Packr n h a).header ⟨i,x⟩
  change Carries _ _ (stackRun s d) at l
  obtain ⟨c,x⟩:= (per_cost n h a).2 k
  have L : ∀ i, mass (joltB n a) N (fun _=>0) k i ≤ c * _root_.OAI.Computability.IntegerMultiplication.Bureau.token n i := fun i=>by
    specialize x i; unfold mass; push_cast at *; rw [zero_add,← allot n h a i]
    change _≤ (c:ℝ)*(↑(N i)*Pprice n a i)
    rw [mul_left_comm]; gcongr
  have S:= Well.start T U (assembly n a T A)
  apply (S.chain (l.times (chargep n) c L)).chain
  have E:=liftoff s d (fun i p=>send (receipt n a v i p)) (Pprice n a) (cash n h a v)
  exact E.times (chargep n) 2 (fun i=>by
    change ((X0 n a true i).count:ℝ)*Pprice n a i+1≤_
    rw [allot n h a]
    push_cast <;> linarith [chargep n i])

end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Frame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=>(a i).val))
variable (x:(i:I)→ Cone.Farm (n i))
noncomputable section

include h
variable (v:Bool)

include A T
theorem stepped :
    Mix n r (Layout0 n x) (Layout0 n (curveV n h a x v)) := by
  have P : close n (Layout0 n x) := by rw [← primary n h]; exact sedan n h x
  have Q := toB n h a true T A _ (Well.self T P)
  have W:= issue n h a T A P v
  let s:=X0 n a true
  let H i(y:α n a i):= (receipt n a v i y,SpeakS n a true (markFarm n x) i y)
  have M:Mix n r (Layout0 n x) (stackRun s (fun i y=>send (H i y))):=
    coalesce s _ _ W Q
  have H₁ {X:Type}[Codec X](f:(i:I)→α n a i→X):
      stackRun s (fun i y=>send (f i y))=(fun i=>send ((s i).tab (f i))) := funext fun i=>stripe_eq' ..
  rw [H₁] at M
  have L:= M.chain (Carries.func M.budget M.out (List.map spin) spinE.mapping)
  apply toN n a true _
  unfold SpeakB
  rw [H₁]
  simp only [Series.map_tab,Function.comp_def,H,windN n h a x v] at L
  exact L
end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Reel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau
open Atoll
variable {I J : Type} (n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))
variable (k i:ℕ)
variable {A:Type}
variable {p q:I→Tree}
variable (u:Bool)
noncomputable section
variable (x:(i:I)→ Cone.Farm (n i))
include T h

-- loop frame, x on LandN, return
set_option maxHeartbeats 530000 in
theorem service :
    Well.Mid n r (hue n) (LandN n h x) (LandN n h (tell n h u x)):= by
  rw [primary n h,primary n h]
  let k:=Param.lanes ∘ n
  let V:= T.guide.spread n
  let t:=Fx n
  let v:=Well.center k t
  let m:=n ∘ v
  let R:= Well.S0 k V t
  let p (x:Well.PxB k (Fx n)):=Dial.focus k x
  let h':∀ i,Season (m i):=fun i=>h _
  let a(i:I)(j:Fin (k i)):Fin (k i):= if u then j else j.rev
  let g (i:I)(j:Fin (k i))(x:Fx n i) : Fx n i:=Atoll.present (pitch (h i)) u (a i j) x
  have gS:Realizes R (fun (i:Well.PxB k t)=> (a (v i) (p i)).val):= by
    have K:= Well.spot k V t
    cases u
    · have J:Realizes R (k ∘ v):= Well.smooth k V t V
      let y:=(K.plus (Realizes.fix 1))
      exact J.minused y
    exact K
  let f i (x:Fx n i):= stripe (T0 n true i) (send ∘ (Dusk.mark ∘ x))
  have e:= stepped m (Well.slid T k V t) h' (fun i=>a (v i) (p i)) gS (fun i=>i.val.value) u
  let S := Sigma (Fx n)
  have w:(close (n ∘ (Sigma.fst : S → I)) (fun i:S=>f i.1 i.2)):= by
    have M := sedan (n ∘ (Sigma.fst : S → I)) (fun i=>h _) (fun i:S=>i.2)
    change close _ (LandN _ _ _) at M
    rw [primary] at M
    · exact M
  let G (i:I):ℝ:=1
  have t₁:∀ i,1≤G i:=fun _=>le_rfl
  have H:= Well.sweep T t₁ k V t f g x w (Well.launch (show ∀ i,1≤ G (v i) from fun _=>le_rfl) e)
  unfold Well.Mid Bureau.grant at H
  have e₁ (i:I): (List.ofFn (id:Fin (k i)→Fin (k i))).foldr (g i) (x i)=(tell n h u x i) := fold_r (k i) (Atoll.present (pitch (h i)) u) (x i) u -- present .. fills x?
  simp only [Well.result,G,one_mul,e₁] at H
  exact fameW n H
end
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Site
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
omit T U h
include T U h
theorem banner : Well.Mid n r (hue n) p (Mask n fun i=> Atoll.flag (modulus (n i)) (criterion (n i))) := by
  let k:=lanes ∘ n
  let V:=T.guide.spread n
  let t:=markL n
  let v:=Well.center k t
  let R:=Well.S0 k V t
  let e i (x:t i):= stripe (bot (criterion (n i))) (send ∘ x)
  let m:=n ∘ v
  let S:=Sigma t
  let g:= assess n
  have W:=sizeM (n ∘ (Sigma.fst:S→I)) (fun i=>h _) (fun i:S=>i.2)
  have X:= award m (Well.slid T k V t) (fun i=>h _) (fun i=>Dial.focus k i) (Well.spot k V t) (fun i=>i.val.value)
  let f (i:I):ℝ:=1
  have Q:=Well.sweep T (show ∀i,1≤f i from fun _=>le_rfl) k V t e g (fun i _=>true) W (Well.launch (show ∀ x, 1≤ f (v x) from fun _=>le_rfl) X)
  have L(i:I):
      (List.ofFn (id:Fin (k i)→Fin (k i))).foldr (g i) (fun _=>true) =
        Atoll.flag (modulus (n i)) (criterion (n i)):= by
    funext j
    apply Bool.eq_iff_iff.mpr
    rw [memB]
    simp only [Atoll.flag, Echo.Valid]
    constructor
    · intro hh
      exact decide_eq_true (fun a => hh a (List.mem_ofFn.mpr ⟨a, rfl⟩))
    · intro hh a _
      exact (of_decide_eq_true hh) a
  simp only [Well.result,f,one_mul] at Q
  have K:=Well.pipe (Well.launch (color_p n) (baseM n T h U)) (Wave.fameW n Q)
  suffices E: (fun i=> e i ((List.ofFn id).foldr (g i) (fun _=>true))) = Mask n (fun i=>Atoll.flag (modulus (n i)) (criterion (n i))) by rw [← E];exact K
  funext i; exact congrArg (e i) (L i)
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Lace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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
omit U
-- deletion
variable {J:I→ℝ}
theorem splice :
    Well.Mid n r (hue n) (firstLayout n z) (pickS n h z):= by
  let s:= firstLayout n z
  let m:=pickS n h z
  have l:close n s:= light n h z
  have E:=banner n T h l
  have W:= Well.launch (color_p n) (Well.self T l)
  let Y i:= ((fullF n i).tab (interior n i), (fullF n i).tab (Wave.markFarm n z i))
  have V := E.twice W
  have H: Well.Mid n r (hue n) s (fun i=>send (Y i)):= by
    convert V using 1 <;> first | (with_reducible_and_instances rfl) | (funext i)
    exact congrArg₂ Tree.fork (burn n i).symm (bush n z i).symm
  have J:=H.chain (Carries.func H.budget H.out (release_ (([],[]):Dusk.Pair)) (releaseE _))
  have f i: release_ (([],[]):Dusk.Pair) (Y i) = ((fullF n i).explore.filter (interior n i)).map (Wave.markFarm n z i):=
    releaseV ..
  have D i: pickS n h z i=send (release_ (([],[]):Dusk.Pair) (Y i)) := (filterG n h z i).trans (congrArg send (f i).symm)
  rw [show pickS n h z=fun i=>send (release_ (([],[]):Dusk.Pair) (Y i)) from funext D]
  exact J
-- padding when z specified invalid values zero
theorem decorate (E:∀i j,interior n i j=false→z i j=0):
    Well.Mid n r (hue n) (pickS n h z) (Atoll.firstLayout n z):= by
  let s:= pickS n h z
  have l:close n s:=light_i n h z
  have x:=banner n T h l
  have y:= (Well.launch (color_p n) (Well.self T l)).twice (Well.launch (color_p n) (emptySite n T h l))
  let q:= fullF n
  let m:= interior n
  let k:= Wave.markFarm n z
  let b (i:I):Dusk.Pair:=Dusk.mark (0:Cone.G (n i))
  let Y i:=( (q i).tab (m i), ((q i).explore.filter (m i)).map (k i),(q i).tab (fun _=> b i))
  have V:=x.twice y
  have H: Well.Mid n r (hue n) s (fun i=>send (Y i)):=by
    convert V using 1 <;> first | (with_reducible_and_instances rfl) | (funext i)
    exact congrArg₂ Tree.fork (burn n i).symm (congrArg₂ Tree.fork (filterG n h z i).symm rfl)
  let o : Dusk.Pair:=([],[])
  have J:=H.chain (Carries.func H.budget H.out (gather_ o) (gatherE o))
  have e i: gather_ o (Y i)=(q i).tab (k i):= gatherV (q i) (m i) (k i) (fun _=>b i) o (by
    intro c h
    change Dusk.mark _=Dusk.mark (z i c)
    rw [E i c h])
  have d i:firstLayout n z i=send (gather_ o (Y i)) := (bush n z i).trans (congrArg send (e i).symm)
  exact funext d ▸ J -- direction?
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Gate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Compass Param Scale Halo Strip Code Cap Echo IntegerMultiplication.Fourier Atoll Wave Dusk Cone Phase Net Bureau Brief
variable {I J A L:Type}(n:I→ℕ)(h:∀ i,Season (n i))
variable [Fintype J][DecidableEq J][Fintype A](d:Guild J A L Motif.sigma)(v:Series A)

variable (z:Faculty n) (p:z.release n (city n)) (P:z.quality n)
variable (x y:(i:I)→GrainV (n i))
noncomputable section
include d v
theorem enter_ :
    Spun n (hue n) (Lexi n x) (LandN n h (acute n h x)):= by
  let T:=Well.Origin.cityA h
  let w:=entry_ n x
  have E := decorate n T h w (by
    intro i j q
    have z:¬Echo.Valid (modulus (n i)) j:=of_decide_eq_false q
    apply Echo.barren (pitch (h i))
    rintro ⟨b,rfl⟩; exact z (Echo.valid_ _ _))
  have G: pickS n h w=Lexi n x:=by
    funext i
    unfold pickS stackRun
    rw [stripe_eq' _ (fun p=> Dusk.mark (w i (patch (pitch (h i)) p)))]
    unfold w entry_; simp only [barter]
    exact congrArg send (Atoll.etd (modulus (n i)) (mark ∘ x i))
  exact transport (transport (G ▸ E) (Atoll.journey d v n h w)) (Wave.service n T h true w)

noncomputable abbrev volume0(i:I)(w:Farm (n i)):GrainV (n i) := fun j=>w (Cone.contents (h i) j)
variable (a:(i:I)→Farm (n i))
theorem retreat_ :
    Spun n (hue n) (LandN n h a) (Lexi n fun i=> volume0 n h i (a i)) := by
  let T:=Well.Origin.cityA h
  let w:=tell n h false a
  have Q:=transport (transport (Wave.service n T h false a) (Atoll.returns_ d v n h w)) (splice n T h w)
  suffices E : pickS n h w=Lexi n fun i=>volume0 n h i (a i) by rw [E] at Q; exact Q
  funext i
  let s:=modulus (n i)
  unfold pickS stackRun
  rw [stripe_eq' _ (fun p=>Dusk.mark (w i (patch (pitch (h i)) p)))]
  change send _=send _
  apply congrArg (send (X:=List Dusk.Pair))
  rw [← Atoll.etd s]
  apply congrArg (Series.tab (bot _)); funext b
  apply congrArg Dusk.mark
  let q:= pitch (h i)
  change w i (patch q b)= a i (patch q (caster (Cone.bars (h i)) ((rank s) b)))
  have R:= Atoll.gala q (Cone.bars (h i)) (a i) b
  change march.reverse.foldr (present q false) (a i) (patch q b)=_
  rw [R,caster,Equiv.trans_apply,Equiv.symm_apply_apply]

include h

noncomputable abbrev curtainR (i:I):=volume0 n h i (Compass.stream n h z (acute n h x) (acute n h y) i)

include p
theorem shuttle :
    Spun n (hue n) (together (Lexi n x) (Lexi n y)) (Lexi n (curtainR n h z x y)):= by
  have f:= small_ n h x; have b:= small_ n h y
  let g:= f.fork b (chargep _)
  have V0 : Spun n (hue n) (together (Lexi n x) (Lexi n y)) (Lexi n x) := inherit ((me g).chain
    (Carries.dropRight (chargep _) f b)) (color_p n)
  have V1 : Spun n (hue n) (together (Lexi n x) (Lexi n y)) (Lexi n y) := inherit ((me g).chain
    (Carries.dropLeft (chargep _) f b)) (color_p n)
  have V2:= (transport V0 (enter_ n h d v x)).twice (transport V1 (enter_ n h d v y))
  exact transport (transport V2 (Compass.realizes n h z p d v _ _)) (retreat_ n h d v _)
omit p d v
theorem theme_ (b:(i:I)→ List_ (n i))(H:∀ i j,look (n i) (x i j)=(b i j:ℂ))(W:∀ i, look (n i) (0:G (n i))=0) i:
    array_ (n i) (acute n h x i)=edition (h i) (b i) := by
  let q:=pitch (h i)
  let s:=modulus (n i)
  let t:=criterion (n i)
  have E : acute n h x i=Echo.shell (m:=t) ((x i ∘ rank s) ∘ (tune (Cone.bars (h i))).symm):= matinee q (Cone.bars (h i)) (x i ∘ rank s)
  rw [E]
  funext j
  by_cases v:j∈Set.range (patch q)
  · obtain ⟨j,rfl⟩:=v
    unfold array_ Function.comp edition
    rw [barter,barter,H]
    rfl
  unfold array_ Function.comp edition
  rw [barren q _ v,barren q _ v,W]

include P
theorem finishes (b c:(i:I)→List_ (n i))
    (B:∀ i j,look (n i) (x i j)=(b i j:ℂ)) (C:∀ i j,look (n i) (y i j)=(c i j:ℂ))
    (W:∀ i,look (n i) (0:G (n i))=0)
    (Y:∀ i j,b i j≤2^Scale.P (n i))(Z:∀ i j,c i j≤2^Scale.P (n i))
    (U:∀ i j,Param.amount (n i)≤j.val→b i j=0)(V:∀ i j,Param.amount (n i)≤j.val→c i j=0) i j:
    ‖look (n i) (curtainR n h z x y i j)-(Cap.tally (s:=modulus (n i)) (b i) (c i) j:ℂ)‖ <1/4 :=
  Compass.reveals n h z (acute n h x) (acute n h y) P b c (theme_ n h x b B W) (theme_ n h y c C W) Y Z U V i j
-- include P
end
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Assembly
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits
variable {I:Type} (n:I→ℕ)(h:∀i,Season (n i))(x y:I→Word)
variable (p:∀i,(x i).length=n i)(q:∀i,(y i).length=n i)

noncomputable section
-- specialized large all proxies
variable (z:Faculty n)(u : z.release n (city n))(H:z.quality n)
noncomputable abbrev output_ (i:I):GrainV (n i):=
  curtainR n h z (water n x) (water n y) i
include H h p q
theorem enables (i:I)(j:Hint (n i)):
    value (ear n (output_ n h x y z) i j)=
      Cap.tally (s:=modulus (n i)) (lot n x i) (lot n y i) j :=
  gleaned n _ _ _ _ (Dune.finishes n h z H (water n x) (water n y)
    (lot n x) (lot n y)
    (fun i j=> portrays (n i) _ (lotP n x i j))
    (fun i j=> portrays (n i) _ (lotP n y i j))
    (fun _i=>Cone.lookingZero _)
    (fun i j=>(lotP n x i j).le) (fun i j=>(lotP n y i j).le)
    (sparseR n h x p) (sparseR n h y q) i j)
theorem engage (i:I) :
    emit n (output_ n h x y z) i = answer (inputs x y i) := by
  let a:=output_ n h x y z; let j:=inputs x y i; let t:=n i
  have v:j.1.length=j.2.length:= (p i).trans (q i).symm
  apply List.reverse_injective
  unfold emit
  rw [List.reverse_reverse]
  apply word_inject
  · rw [sized_length,List.length_reverse,date_length]
    rw [show (inputs x y i).1.length=n i from p i]
  rw [sized_low,← endianness, savored (P (n i)) _ (ear n _ i) (layer_ok n _ i)]
  have W : (value ∘ ear n a i)=Cap.tally (s:=modulus t) (lot n x i) (lot n y i) := funext fun j=> enables n h x y p q z H i j
  change Cap.score (radix (P t)) (value ∘ ear n a i)%_=_
  rw [W, scoreboard _ _ _ (Param.amount t) (sparseR n h x p i) (sparseR n h y q i) (h i).enoughBits,scoreR n h x p,scoreR n h y q]
  change (bitValue j.1 * bitValue j.2)%_=bitValue (answer j)
  rw [value_answer v,show n i=j.1.length from (p i).symm,Nat.mod_eq_of_lt (value_ans v)] -- t
omit H
theorem large_ :
    Carries (goalB ∘ n) (words x y) (fun i=>send (answer (inputs x y i))) := by
  obtain ⟨z,H,u⟩:= Faculty.obtain_ n (Scale.birthday h)
  let s i:=send (x i); let t i:=send (y i)
  let g:=together s t
  have U:= sizeInput n x p
  have V:= sizeInput n y q
  have W:= me (U.fork V (chargep n))
  change Wood n g g at W
  have T := (combine (W.chain (Carries.dropRight (chargep n) U V)) (loomso n h x p)).twice
    (combine (W.chain (Carries.dropLeft (chargep n) U V)) (loomso n h y q))
  have Q:= Dune.shuttle n h Phase.order_ (Series.arbitrary _) z u (water n x) (water n y)
  have R:= transport (transport (inherit T (color_p n)) Q) (inherit (leaf n h (output_ n h x y z)) (color_p n))
  simp_rw [engage n h x y p q z H] at R
  have Y:=Brief.launch x y p q
  let f:=goalB ∘ n
  have P0 (i:I) : 1≤ reward (n i):= Real.one_le_rpow (by exact_mod_cast (show 1≤beta _ from Nat.le_max_left ..))
    (by norm_num)
  have P1(i:I): 1≤ (n i:ℝ):=by exact_mod_cast ((h i).large)
  have P2(i:I): (n i:ℝ)≤ f i := le_mul_of_one_le_right (by positivity) (P0 i)
  have P3(i:I): 1≤f i := (P1 i).trans (P2 i)
  have E : Carries f (words x y) (together (cell n) g) := Y.times P3 2 (fun i=>by
    unfold Brief.measure; push_cast <;> linarith [P3 i,P2 i])
  refine E.chain (R.times P3 (32*2^(36:ℕ)) (fun i=>?_))
  have m : _root_.OAI.Computability.IntegerMultiplication.Bureau.token n i ≤ 32*(n i:ℝ):= by
    unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton; exact_mod_cast (by rw [Nat.mul_comm (load _)]; exact (h i).wide : load (n i)*P (n i) ≤ _)
  have k := fund_gate (n i)
  apply le_trans (mul_le_mul m k (by linarith [fund1 (n i)]) (by positivity))
  unfold f goalB Function.comp; push_cast; ring_nf; exact le_rfl
end
end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Foundation
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- # Existence of a finite-alphabet multiplication TM with power saving. -/
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits Lea Interface
variable (k n:ℕ)
-- union
theorem runs_ :
    Sized budgetB inpSt outSt := by
  obtain ⟨k,G⟩:= Filter.eventually_atTop.mp Scale.season
  have Y : Task (fun i=>⌈budgetB i⌉₊)
      (fun i : Domain=>send (tags k i,v i)) outSt := by
    apply Task.control (f:=inpSt) (tags k)
    · let A:= longS k
      let w(i:A):=n0 i.val
      have q(x:A):Season (w x):=G _ (Nat.le_of_not_gt (of_decide_eq_false x.property))
      have E:= large_ w q (fun i=> (v i.val).1) (fun i=> (v i.val).2) (fun _=>rfl) (fun i=>l1 _)
      exact E.runs.release
    exact (winter k).release
  have U : Sized budgetB (fun i : Domain=>send (tags k i,v i)) outSt :=
    ⟨pos0,_,Y,3,fun i=>by
      have p:=pos0 i
      have s:=Nat.ceil_lt_add_one (by linarith :0≤budgetB i)
      push_cast <;> linarith⟩
  let f : Interface.Pair→Bool:=fun x=> Iter.small (x.1,Code.tally k)
  have f0:Easy f:= (Easy.fst.pair (Easy.const _)).compose Iter.small_easy
  have E:= f0.pair (Easy.identity (X:=Interface.Pair))
  have H:= (Carries.func (y:=v) pos0 ⟨8,roomW⟩ _ E).runs
  have s (i:Domain): f (v i)=tags k i:= by unfold f Iter.small; simp
  simp_rw [s] at H; exact H.chain U

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer products inside an array record

The P192 product is available above its top-level input/output driver. At this
interface a caller can park other records on the stacks. The multiplication
command returns the full product and restores the parked data.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortWord
open IntegerMultiplication

theorem productTask : Code.Task (fun i : Domain => clock (n0 i)) inpSt outSt := by
  obtain ⟨_, b, task, C, hb⟩ := runs_
  apply task.bound C
  intro i
  have hβ : (1 : ℝ) ≤ Param.beta (n0 i) := by
    exact_mod_cast (Nat.le_max_left 1 (Nat.clog 2 (n0 i)))
  have h := Real.rpow_le_self_of_one_le hβ
    (sub_le_self (1 : ℝ) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (182 : ℕ)))
  have hw : budgetB i ≤ (clock (n0 i) : ℝ) := by
    rw [clock, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have he : (b i : ℝ) + 1 ≤ (C : ℝ) * ((clock (n0 i) : ℝ) + 1) :=
    (hb i).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C))
  exact_mod_cast he

end ShortWord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tape cost of signed complex fixed-point multiplication

The physical short-word multiplier takes positive equal-width MSF inputs.
The P192 grid routines use LSF sign-and-magnitude words. Include the
padding, reversal, redundant output digits, sign handling and fixed-point
shifts in the cost of the record operation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace GridTask
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

variable {A B C D : Type} [Codec A] [Codec B] [Codec C] [Codec D]

/-- The full redundant LSF word used by P192, obtained by invoking its faster
equal-length multiplier under a return frame. -/
theorem wordProduct : Computes (fun x => recordCost (size x)) Bits.product := by
  apply adapt (fun x => Lea.answer (padded x)) (ShortWord.productTask.on domain)
  · exact fun x => (ShortWord.productSpec (domain x)).1
  · exact fun x => (ShortWord.productSpec (domain x)).2

theorem fastWordProduct : Fast Bits.product := by
  refine ⟨⟨4, fun x => ?_⟩, wordProduct⟩
  rw [size_prod, size_word, length_prod, size_word, size_word]
  omega

theorem fastSigned : Fast Grid.prod := by
  unfold Grid.prod
  have s := fromEasy (Easy.finite Grid.signX)
  have m := fastWordProduct
  fun_prop

theorem fastComplex : Fast Grid.timesG := by
  unfold Grid.timesG
  have p := fastSigned
  have a := fromEasy Grid.easy_plus
  have b := fromEasy Grid.easy_neg
  fun_prop

theorem fastAdjust : Fast Grid.adjust := by
  have w : Fast (fun x : Dusk.Pair × Grid.Orb => ruler x.1.1) := fromEasy (by fun_prop)
  have s := fromEasy Grid.spell_easy
  have f := fromEasy Grid.fit_easy
  have r := fromEasy Grid.rest_easy
  have d := fromEasy Grid.disp_easy
  have p := fastComplex
  unfold Grid.adjust
  fun_prop

/-- All four signed products and both fractional shifts operate on the record
itself. Parked stack data are restored by every call. -/
theorem adjustTask : Computes (fun x => recordCost (size x)) Grid.adjust := fastAdjust.run

end GridTask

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

theorem framed_size {n : ℕ} (hn : 2 ≤ n) (r : Array n) : (framed r).count ≤ 75000*(n+1) := by
  have h := ProductPass.streamSize (Dusk.mark ∘ r) (w := 384*addressBits n+23) (fun j =>
    (record_size _ _).le)
  change size (tally n, records r) ≤ _
  rw [size_prod, size_tally, tally_length]
  change size (List.ofFn (Dusk.mark ∘ r)) ≤ _ at h
  have hv := array_volume hn
  have hw : 384*addressBits n+23+1 ≤ 384*(addressBits n+1) := by omega
  have hb := Nat.mul_le_mul_left (capacity n+1) hw
  have he : (capacity n+1)*(384*(addressBits n+1)) = 384*((capacity n+1)*(addressBits n+1)) := by ring
  rw [he] at hb
  dsimp only [records, Prod.snd]
  omega

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem tag_runs : EffectiveBoundedTask.Runs tagCmd (size (X := GuardInput))
    (fun z => size z + size z) send (fun z => send (tag z)) :=
  EffectiveBoundedTask.Runs.of_time tag_easy.choose_spec

theorem cutoff_test {I : Type} (K : ℕ) (k T V : I → ℕ)
    (p : ∀ i, Equiv.Perm (Fin (k i))) (data : I → Tree) (room : ∀ i, V i ≤ T i)
    (C : ℕ) (count : ∀ i, (cutoffInput p data i).count ≤ C*(V i+1)) :
    EffectiveBoundedTask.Runs (PhysicalWalsh.ParamLiterals.command K 0 tagCmd) T V (cutoffInput p data)
      (fun i => .fork (.atom (decide (K < k i))) (cutoffInput p data i)) := by
  let raw (i : I) : GuardInput := ((tally K,tally 0),table (p i),data i)
  let overhead := (PhysicalWalsh.ParamLiterals.literal K 0).count
  let n i := overhead + (cutoffInput p data i).count + 1
  have run : EffectiveBoundedTask.Runs tagCmd n (fun i => n i+n i)
      (fun i => .fork (PhysicalWalsh.ParamLiterals.literal K 0) (cutoffInput p data i))
      (fun i => .fork (.atom (decide (K < k i))) (cutoffInput p data i)) := by
    have h := tag_runs.on raw
    have eq i : tag (raw i) = (decide (K < k i),table (p i),data i) := by
      simp only [tag, raw, Iter.small, tally_length, Reflections.table, List.length_ofFn]
    change EffectiveBoundedTask.Runs tagCmd n (fun i => n i+n i) _ (fun i => send (tag (raw i))) at h
    change EffectiveBoundedTask.Runs tagCmd n (fun i => n i+n i) (send ∘ raw)
      (fun i => send (decide (K < k i),table (p i),data i))
    simpa only [eq] using h
  have all := PhysicalWalsh.ParamLiterals.runs K 0 run (input := fun i => by dsimp [n]; omega)
  let D := overhead+C+2
  have sizeBound i : n i + 1 ≤ D*(V i+1) := by
    have := count i
    dsimp [n,D]
    have h := Nat.mul_le_mul_left overhead (Nat.succ_le_succ (Nat.zero_le (V i)))
    rw [Nat.mul_one] at h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
    omega
  apply all.bound D (2*D)
  · exact fun i => (sizeBound i).trans (Nat.mul_le_mul_left D (Nat.succ_le_succ (room i)))
  · intro i
    have h := Nat.mul_le_mul_left 2 (sizeBound i)
    rw [Nat.mul_assoc]
    omega

/-- Both branches are the specified commands and are required only on their
own ranges. The comparison and decoding fit in the same time and space. -/
theorem cutoff_runs {I : Type} (K : ℕ) (k T V : I → ℕ) (p : ∀ i, Equiv.Perm (Fin (k i)))
    (data output : I → Tree) (room : ∀ i, V i ≤ T i) (area : ∀ i, 2^(k i) ≤ V i)
    (C : ℕ) (volume : ∀ i, (data i).count ≤ C*(V i+1)) {big small : Cmd}
    (large : EffectiveBoundedTask.Runs big (fun i : {i // K < k i} => T i.val) (fun i => V i.val)
      (fun i => cutoffInput p data i.val) (fun i => output i.val))
    (short : EffectiveBoundedTask.Runs small (fun i : {i // k i ≤ K} => T i.val) (fun i => V i.val)
      (fun i => cutoffInput p data i.val) (fun i => output i.val)) :
    EffectiveBoundedTask.Runs (cutoffCmd K big small) T V (cutoffInput p data) output := by
  obtain ⟨M,hM⟩ := polynomial_le_multiple_array_length 2
  let D := 2*M+C+1
  have inputSize i : (cutoffInput p data i).count ≤ D*(V i+1) := by
    change size (table (p i)) + (data i).count + 1 ≤ _
    have h := (Reflections.table_size (p i)).trans (Nat.mul_le_mul_left 2
      ((hM (k i)).trans (Nat.mul_le_mul_left M (area i))))
    have v := volume i
    dsimp [D]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at *
    omega
  have yes (i : {i // decide (K < k i) = true}) : K < k i.val := of_decide_eq_true i.property
  have no (i : {i // decide (K < k i) = false}) : k i.val ≤ K :=
    Nat.le_of_not_gt (of_decide_eq_false i.property)
  have body := EffectiveBoundedTask.Runs.control (t := T) (s := V) (u := cutoffInput p data) (v := output)
    (fun i => decide (K < k i)) (short.on fun i => ⟨i.val,no i⟩) (large.on fun i => ⟨i.val,yes i⟩)
  exact (cutoff_test K k T V p data room D inputSize).sequence (body.bound 1 (D+1)
    (fun i => by simp) (fun i => by have h := inputSize i; rw [Nat.add_mul, Nat.one_mul]; omega))

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem pre_runs {Y : Type} (sel : Y → Window.Row) (low : ∀ y, payloadBits degree (sel y).1.k ≤ (sel y).1.lo) :
    EffectiveBoundedTask.Runs preCmd (rowVolume ∘ sel) (rowVolume ∘ sel)
      (input ∘ sel) (together saved middleInput ∘ sel) := by
  have cap (y : Y) : ((sel y).1.k+1)^degree ≤ 2^(sel y).1.lo*(sel y).1.w :=
    (payload_capacity degree (sel y).1.k (sel y).1.w (sel y).1.pos).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (low y)))
  have bound (y : Y) : preClock degree (sel y)+1 ≤ 2*(rowVolume (sel y)+1) := by
    unfold preClock rowVolume
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_le_mul_left (2^(sel y).1.mid) (cap y)
    omega
  exact (pre_runs_all.on sel).bound 2 2 bound bound

/-- The very same frame routes all rows when the middle command is correct;
the preparatory clock retains its polynomial header cost. -/
theorem frame_runs_all {Y : Type} (sel : Y → Window.Row) (core : Cmd) (t : Y → ℕ)
    (run : EffectiveTask.Runs core t (middleInput ∘ sel) (groupedOut ∘ sel)) :
    EffectiveTask.Runs (frameCmd core)
      (fun y => preClock degree (sel y) + ((saved (sel y)).count+t y) + rowVolume (sel y))
      (input ∘ sel) (output ∘ sel) :=
  ((timeOfRuns (pre_runs_all.on sel)).comp (park run (saved ∘ sel))).comp (timeOfRuns (post_runs sel))

/-- Only the saved length ruler is scanned around the call to the middle program. -/
theorem frame_runs {Y : Type} (sel : Y → Window.Row) (low : ∀ y, payloadBits degree (sel y).1.k ≤ (sel y).1.lo)
    (core : Cmd) (t : Y → ℕ) (run : EffectiveTask.Runs core t (middleInput ∘ sel) (groupedOut ∘ sel)) :
    EffectiveTask.Runs (frameCmd core) (fun y => t y + rowVolume (sel y)) (input ∘ sel) (output ∘ sel) := by
  have pre := timeOfRuns (pre_runs sel low)
  have body := park run (saved ∘ sel)
  have post := timeOfRuns (post_runs sel)
  apply ((pre.comp body).comp post).bound 9
  intro y
  have := saved_count (sel y)
  change rowVolume (sel y) + ((saved (sel y)).count + t y) + rowVolume (sel y) + 1 ≤ _
  omega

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

theorem commandRuns {Y : Type} (pick : Y → Window)
    (low : ∀ y, payloadBits degree (pick y).k ≤ (pick y).lo)
    (high : ∀ y, payloadBits degree (pick y).k ≤ (pick y).hi) :
    Runs preCmd (vol ∘ pick) (vol ∘ pick)
      ((fun x => Tree.fork (regime.header x) (flat x)) ∘ pick) (ins ∘ pick) ∧
    Runs postCmd (vol ∘ pick) (vol ∘ pick) (outs ∘ pick) (result ∘ pick) ∧
    (∀ y, (ins (pick y)).count ≤ capCoefficient*vol (pick y)) ∧
    (∀ y, (outs (pick y)).count ≤ capCoefficient*vol (pick y)) := by
  have caps' y := program.paid (pick y) (low y) (high y)
  have bounds y : cost (pick y) + 1 ≤ (capCoefficient+1)*(vol (pick y)+1) := by
    have h : cost (pick y) ≤ capCoefficient * vol (pick y) := (caps' y).1
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    omega
  exact ⟨(allRuns.1.on pick).bound _ _ bounds bounds, (allRuns.2.on pick).bound _ _ bounds bounds,
    fun y => (caps' y).2.1, fun y => (caps' y).2.2⟩

end
end Controlled.PositionRows.Window.Packets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Wrapping a generated table command in a linear-space row scan

The high-prefix packet preparation and the low-field shims are fixed commands.
The row callback is the only part of the resulting source file that depends on
the candidate. Its clock may use a candidate-dependent polynomial slack degree.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommand
open IntegerMultiplication Code Adic Strip Loom PositionProgram
open CommonRegisters GeneratorSyntax Filter Window.Packets
open NearSquareRoot.Space

noncomputable section

theorem windowRuns {ρ : ℝ} (positive : 0 ≤ ρ) (core : Cmd) (has : GroupedRuns core ρ) :
    ∃ D : ℕ, ∀ {I : Type} (pick : I → Window),
      (∀ i, payloadBits D (pick i).k ≤ (pick i).lo) →
      (∀ i, payloadBits D (pick i).k ≤ (pick i).hi) →
      (∀ i, positionFactor ρ (pick i).k ≤ 2^(pick i).hi) →
      EffectiveBoundedTask.Runs (command core) (fun i => vol (pick i)*(positionFactor ρ (pick i).k+1))
        (vol ∘ pick) ((fun x => .fork (Window.regime.header x) (flat x)) ∘ pick) (result ∘ pick) := by
  obtain ⟨d,hd⟩ := has
  let D := max Window.Packets.degree (max d RowCommandLow.degree)
  refine ⟨D,fun pick low high budget => ?_⟩
  have k₁ := fun i => cut_mono (le_max_left ..) (low i)
  have k₂ := fun i => cut_mono (le_max_left ..) (high i)
  obtain ⟨first,last,hi,ho⟩ := commandRuns pick k₁ k₂
  let highSeries i := line 2 (pick i).hi
  let z (i : Sigma (fun i => Block 2 (pick i).hi)) : Window.Row := ⟨pick i.1,i.2⟩
  let factor i := positionFactor ρ (pick i).k
  let W i := 2^(pick i).mid*(2^(pick i).lo*(pick i).w)
  have grouped := hd z (fun a => cut_mono ((le_max_left ..).trans (le_max_right ..)) (low a.1))
  have framed := RowCommandLow.frame_runs z (fun a => cut_mono ((le_max_right ..).trans (le_max_right ..))
    (low a.1)) core _ grouped
  have hr i : 1 ≤ factor i := by
    have p := positionFactor_pays (ρ := ρ) positive (le_refl (pick i).k)
    have h := one_le_positionRate positive (pick i).k
    change 1 ≤ positionFactor ρ (pick i).k
    exact_mod_cast (by linarith : (1:ℝ) ≤ positionFactor ρ (pick i).k)
  have cost := framed.bound (b := fun a => W a.1*factor a.1) 2 (fun a => by
    change W a.1*factor a.1+W a.1+1 ≤ 2 * (W a.1*factor a.1+1)
    have h := Nat.mul_le_mul_left (W a.1) (hr a.1)
    rw [Nat.mul_one] at h
    omega)
  have scan := RowCommandScan.seriesRows (RowCommandLow.frameCmd core) highSeries
    (fun i a => rowIn ⟨pick i,a⟩) (fun i a => rowOut ⟨pick i,a⟩) W (vol ∘ pick) factor
    cost capCoefficient hi ho (fun i => by
      dsimp only [highSeries,W,Function.comp_apply,vol]
      rw [lineSize,← Nat.mul_assoc,← Nat.mul_assoc,← pow_add,← pow_add]
      have := (pick i).fit
      rw [show (pick i).hi+(pick i).mid+(pick i).lo = (pick i).k by unfold Window.mid; omega])
    (fun i => by simpa only [highSeries,lineSize] using budget i)
  have run := PhysicalWalsh.AgendaOps.compose (PhysicalWalsh.AgendaOps.compose first scan) last
  exact run.bound 3 1 (fun i => by
    change vol (pick i)+vol (pick i)*(factor i+1)+vol (pick i)+1 ≤ 3*(vol (pick i)*(factor i+1)+1)
    rw [Nat.mul_succ]; omega) (fun i => by simp)

theorem tableMiddle {ρ : ℝ} (positive : 0 ≤ ρ) (core : Cmd) (has : GroupedRuns core ρ) :
    ∃ D : ℕ, ∀ {I : Type} (k lo hi : I → ℕ) (fit : ∀ i, lo i+hi i ≤ k i)
      {U : I → Type} (u : (i : I) → Series (U i)) (_pos : ∀ i, 0 < (u i).count)
      (q : (i : I) → Equiv.Perm (Fin (k i-lo i-hi i)))
      (f : (i : I) → Block 2 (k i) → U i → Bead),
      (∀ i, payloadBits D (k i) ≤ lo i) → (∀ i, payloadBits D (k i) ≤ hi i) →
      (∀ i, positionFactor ρ (k i) ≤ 2^(hi i)) →
      let V i := 2^(k i)*(u i).count
      EffectiveBoundedTask.Runs (command core) (fun i => V i*(positionFactor ρ (k i)+1)) V
        (fun i => .fork (send (tally (hi i),tally (k i-lo i-hi i),tally (lo i),Reflections.table (q i)))
          (cloth (fun i => line 2 (k i)) u f i))
        (cloth (fun i => line 2 (k i)) u (fun i a => f i (ReserveTile.lift (fit i) (flatBitPullback (q i)) a))) := by
  obtain ⟨D,run⟩ := windowRuns positive core has
  refine ⟨D,fun k lo hi fit U u pos q f low high factor => ?_⟩
  let pick i : Window := ⟨k i,lo i,hi i,(u i).count,pos i,fit i,q i,fun z j => f i z ((u i).follow j)⟩
  have h := run pick low high factor
  have cell (i) (a : Block 2 (k i)) : cells (pick i) a = strip (u i) (f i a) :=
    stripe_natural_follow (u i) (fun j => send (f i a j))
  refine PhysicalWalsh.AgendaOps.conform h (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro i
    exact congrArg (Tree.fork _) (congrArg (stripe _) (funext (cell i)))
  · intro i
    exact congrArg (stripe _) (funext (fun a => cell i ((pick i).routed a)))

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandRun
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

set_option maxHeartbeats 1200000 in
/-- Parameterized by the named compiled table schedule, the explicit command
reads all three widths and twelve stage keys from actual tape. -/
theorem reserve_runs {ρ : ℝ} (positive : 0 ≤ ρ) (core : Cmd) (hc : RowCommand.GroupedRuns core ρ) :
    ∃ D : ℕ, ∀ {I : Type} (k lo hi : I → ℕ)
    (_cap : ∀ i, lo i+hi i ≤ k i/2-2)
    {U : I → Type} (u : (i : I) → Series (U i)) (_pos : ∀ i, 0<(u i).count)
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i : I) → Block 2 (k i) → U i → Bead),
    (∀ i, payloadBits D (k i) ≤ lo i) → (∀ i, payloadBits D (k i) ≤ hi i) →
    (∀ i, positionFactor ρ (k i) ≤ 2^(hi i)) →
    let V i := 2^(k i)*(u i).count
    EffectiveBoundedTask.Runs (reserveCmd core)
      (fun i => (lo i+hi i+1)*V i + V i*(positionFactor ρ (k i)+1)) V
      (fun i => .fork (send (tally (lo i),tally (hi i),Reflections.table (p i)))
        (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  obtain ⟨D,mid⟩ := RowCommand.tableMiddle positive core hc
  refine ⟨D,fun k lo hi cap U u pos p f low high enough => ?_⟩
  let V i := 2^k i*(u i).count
  let W i := 5*V i
  let T i := (lo i+hi i+1)*W i + V i*(positionFactor ρ (k i)+1)
  let stages i := four (p i) (cap i)
  let s (j : Fin 4) i := ReserveProgram.atStage (p i) (cap i) j
  have fit i : lo i+hi i ≤ k i := by have := cap i; omega
  let m i (a : ReserveStage (k i) (lo i) (hi i)) := ReserveTile.lift (fit i) (flatBitPullback a.inner)
  let act i (n : ℕ) := flatReads ((stages i).take n) (m i)
  let current (j : Fin 5) i a := f i (act i j.val a)
  let file (j : Fin 5) := cloth (fun i => line 2 (k i)) u (current j)
  have wc (y : (i : _) → Block 2 (k i) → U i → Bead) i :
      (cloth (fun i => line 2 (k i)) u y i).count ≤ W i :=
    ReserveSmall.beadClothCap k (fun i => (u i).count) u y pos (fun _ => le_rfl) i
  have room i : W i ≤ T i := (Nat.le_mul_of_pos_left (W i) (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  let pick i : PreCase := ⟨k i,lo i,hi i,p i,cap i,W i,
    (Nat.le_mul_of_pos_right (2^k i) (pos i)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<5)),
    file 0 i,wc _ i⟩
  have step (j : Fin 4) : EffectiveBoundedTask.Runs (stageCmd (swapCmd false) (RowCommand.command core) (swapCmd true))
      T W (fun i => shell (s j i) (file j.castSucc i)) (file j.succ) := by
    have h (i) := four_bounds (p i) (cap i) (s j i) (ReserveProgram.atStage_mem (p i) (cap i) j)
    let y i := current j.castSucc i ∘ swapsFlat (s j i).moves
    let z i := y i ∘ (m i (s j i))
    have len i := (h i).1.trans (fit i)
    have fast i : ((s j i).moves.length+1)*W i ≤ T i :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h i).1)).trans (Nat.le_add_right _ _)
    have fwd := (swap_runs false k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (current j.castSucc i a)) (wc _)).mono fast (fun _ => le_rfl)
    have work := (mid k lo hi fit u pos (fun i => (s j i).inner) y low high enough).mono (t' := T) (s' := W)
      (fun i => Nat.le_add_left _ _) (fun i => Nat.le_mul_of_pos_left (V i) (by decide : 0<5))
    have back := (swap_runs true k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (z i a)) (wc _)).mono fast (fun _ => le_rfl)
    apply stage_runs (s j) room (keyBound_on pick j) fwd work
    apply PhysicalWalsh.AgendaOps.conform back (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro i
    apply congrArg (stripe (line 2 (k i)))
    funext a
    apply congrArg (strip (u i))
    apply congrArg (f i)
    change (act i j.val) ((s j i).flatRead (m i (s j i)) a) = act i (j.val+1) a
    exact (takeStep (stages i) (m i) (j := j.val) (by simp [stages]) a).symm
  have body := four_runs (s := s) file room (keyBound_on pick) step
  have prep := (prepare_runs.on pick).mono room (fun _ => le_rfl)
  have all := prep.sequence body
  apply PhysicalWalsh.AgendaOps.conform (all.bound (t' := fun i => (lo i+hi i+1)*V i + V i*(positionFactor ρ (k i)+1))
    (s' := V) 5 5 (fun i => ?_) (fun i => ?_))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intro i
    change stripe _ (fun a => strip (u i) (f i (flatReads ((stages i).take 4) (m i) a))) = _
    have len : (stages i).length = 4 := length_four _ _
    rw [← len,List.take_length,show flatReads (stages i) (m i) = flatBitPullback (p i) from four_canonicalReads _ _]
    rfl
  · dsimp only [T,W]
    nlinarith only [Nat.zero_le (V i*(positionFactor ρ (k i)+1))]
  · change 5*V i+1 ≤ 5*(V i+1)
    omega

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandLarge
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform large-width runs for explicit reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Loom
open IntegerMultiplication.Adic PositionProgram PositionRows EffectiveBoundedTask Filter
noncomputable section

/-- An externally supplied degree pair is valid whenever it pays the universal
row overhead and the chosen address widths fit. -/
theorem runs_from_fits {ρ : ℝ} (positive : 0 ≤ ρ) (core : Cmd) (hc : RowCommand.GroupedRuns core ρ) :
    ∃ D : ℕ, ∀ a b : ℕ, D ≤ a → D ≤ b → ⌈ρ⌉₊+2 ≤ b →
    ∀ {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (_pos : ∀ i, 0 < (u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead),
    (∀ i, 0 < k i) → (∀ i, payloadBits a (k i)+payloadBits b (k i) ≤ k i/2-2) →
    let V i := 2^(k i)*(u i).count
    Runs ((widthCmd a b).join (reserveCmd core)) (fun i => V i*(positionFactor ρ (k i)+1)) V
      (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  obtain ⟨D,inner⟩ := reserve_runs positive core hc
  refine ⟨D,?_⟩
  intro a b da db eb I k U u pos p f hk cap
  let V i := 2^(k i)*(u i).count
  let T i := V i*(positionFactor ρ (k i)+1)
  have work := inner k (fun i => payloadBits a (k i)) (fun i => payloadBits b (k i)) cap
    u pos p f (fun _ => Nat.mul_le_mul_right _ da) (fun _ => Nat.mul_le_mul_right _ db)
    (fun i => (positionFactor_high (hk i)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ eb)))
  have steps := work.bound (t' := T) (s' := V) (a+b+5) 1 (fun i => ?_) (fun i => by change V i+1 ≤ 1*(V i+1); simp)
  · have pre := width_runs a b k V p (fun i => Nat.le_mul_of_pos_right _ (pos i))
      (cloth (fun i => line 2 (k i)) u f) 5
      (ReserveSmall.beadClothCap k _ u f pos (fun _ => le_rfl))
    exact (pre.mono (fun i => Nat.le_mul_of_pos_right (V i) (Nat.succ_pos _)) (fun _ => le_rfl)).sequence steps
  · let Z := payloadBits a (k i)+payloadBits b (k i)+1
    let F := positionFactor ρ (k i)+1
    have eq := Nat.mul_le_mul_right (V i) (overhead positive a b (k i))
    change (Z+F)*V i ≤ (a+b+5)*F*V i at eq
    change Z*V i+V i*F+1 ≤ (a+b+5)*(V i*F+1)
    nlinarith only [eq,Nat.zero_le a,Nat.zero_le b]

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One position command for every address width

The command compares the length of the supplied permutation table with a
literal cutoff. Its small-width branch runs the elementary swaps. Its
large-width branch computes both reserve widths and runs the four-stage route.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom PositionProgram PositionRows
open CommonRegisters EffectiveBoundedTask GeneratorSyntax Filter

noncomputable section

theorem position_within (R : ℕ) :
    ∃ S : ℕ, 0 < S ∧ ∀ K a b c, Within R c → Within S (positionCmd K a b c) := by
  obtain ⟨B,hB,res⟩ := reserve_within R
  obtain ⟨S,hs,hcut,hw,hsmall⟩ := ((eventually_ge_atTop B).and
    (cutoff_within.and (width_within_eventually.and small_within))).exists
  exact ⟨S,by omega,fun K a b c hc => hcut _ _ _ ⟨hw _ _,RegisterSelect.within_mono hs _ (res c hc)⟩ hsmall⟩

theorem withSmall {ρ : ℝ} (K : ℕ) (big : Cmd) {I : Type} (k : I → ℕ)
    {U : I → Type} (u : (i : I) → Series (U i)) (pos : ∀ i, 0 < (u i).count)
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i : I) → Block 2 (k i) → U i → Bead)
    (large : PositionRuns big ρ (fun i : {i // K < k i} => k i.val)
      (fun i => u i.val) (fun i => p i.val) (fun i => f i.val)) :
    PositionRuns (cutoffCmd K big smallCmd) ρ k u p f := by
  let V i := 2^(k i)*(u i).count
  let T i := V i*(positionFactor ρ (k i)+1)
  let data := cloth (fun i => line 2 (k i)) u f
  let output := cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))
  have room i : V i ≤ T i := Nat.le_mul_of_pos_right _ (by omega)
  have area i : 2^(k i) ≤ V i := Nat.le_mul_of_pos_right _ (pos i)
  have size i : (data i).count ≤ 5*(V i+1) := (ReserveSmall.beadClothCap k _ u f pos
    (fun _ => le_rfl) i).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  apply cutoff_runs K k T V p data output room area 5 size
  · exact large
  · have small := small_cloth_runs (I := {i // k i ≤ K}) K (fun i => k i.val)
      (fun i => (u i.val).count) (fun i => u i.val) (fun i => p i.val) (fun i => f i.val)
      (fun i => i.property) (fun i => pos i.val) (fun _ => le_rfl)
    exact small.mono (fun i => room i.val) (fun _ => le_rfl)

/-- Explicit reserve and cutoff candidates produce an all-width command whenever
the two reserves fit beyond that cutoff. -/
theorem position_runs_from_cutoff {ρ : ℝ} (positive : 0 ≤ ρ) (core : Cmd)
    (hc : RowCommand.GroupedRuns core ρ) :
    ∃ D : ℕ, ∀ a b K : ℕ, D ≤ a → D ≤ b → ⌈ρ⌉₊+2 ≤ b →
      (∀ k : ℕ, K < k → payloadBits a k + payloadBits b k ≤ k/2-2) →
      ∀ {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
        (_pos : ∀ i, 0 < (u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
        (f : (i : I) → Block 2 (k i) → U i → Bead), PositionRuns (positionCmd K a b core) ρ k u p f := by
  obtain ⟨D,run⟩ := runs_from_fits positive core hc
  refine ⟨D,?_⟩
  intro a b K ha hb hρ fit I k U u pos p f
  apply withSmall K _ k u pos p f
  exact run a b ha hb hρ (I := {i // K < k i}) (fun i => k i.val) (fun i => u i.val) (fun i => pos i.val)
    (fun i => p i.val) (fun i => f i.val) (fun i => Nat.zero_lt_of_lt i.property)
    (fun i => fit _ i.property)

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

/-- The full window task terminates for every well-formed split, including
widths below either cutoff of the fast estimate. -/
theorem rawWindow (core : Cmd) (grouped : RawGroupedRuns core) :
    ∃ t s : Window → ℕ, EffectiveBoundedTask.Runs (command core) t s
      (fun x => .fork (Window.regime.header x) (flat x)) result := by
  obtain ⟨t,h⟩ := grouped
  have framed := RowCommandLow.frame_runs_all id core t h
  obtain ⟨clock,space,scan⟩ := rawScan (fun x : Window => line 2 x.hi)
    (fun x => by rw [lineSize]; exact Nat.two_pow_pos _) (fun x a => rowIn ⟨x,a⟩) (fun x a => rowOut ⟨x,a⟩)
    (RowCommandLow.frameCmd core) _ framed
  exact ⟨_,_,PhysicalWalsh.AgendaOps.compose (PhysicalWalsh.AgendaOps.compose allRuns.1 scan) allRuns.2⟩

/-- Restore an arbitrary native payload series at the public table interface.
The positive payload and the range split are the structural hypotheses. -/
theorem rawTableMiddle (core : Cmd) (grouped : RawGroupedRuns core) {I : Type}
    (k lo hi : I → ℕ) (fit : ∀ i, lo i+hi i ≤ k i)
    {U : I → Type} (u : (i : I) → Series (U i)) (pos : ∀ i, 0 < (u i).count)
    (q : (i : I) → Equiv.Perm (Fin (k i-lo i-hi i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead) :
    ∃ t s : I → ℕ, EffectiveBoundedTask.Runs (command core) t s
      (fun i => .fork (send (tally (hi i),tally (k i-lo i-hi i),tally (lo i),Reflections.table (q i)))
        (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i a => f i (ReserveTile.lift (fit i) (flatBitPullback (q i)) a))) := by
  obtain ⟨t,s,run⟩ := rawWindow core grouped
  let pick i : Window := ⟨k i,lo i,hi i,(u i).count,pos i,fit i,q i,fun z j => f i z ((u i).follow j)⟩
  have cell (i) (a : Block 2 (k i)) : cells (pick i) a = strip (u i) (f i a) :=
    stripe_natural_follow (u i) (fun j => send (f i a j))
  refine ⟨_,_,PhysicalWalsh.AgendaOps.conform (run.on pick) (fun _ => rfl) (fun _ => rfl) ?_ ?_⟩
  · intro i
    exact congrArg (Tree.fork _) (congrArg (stripe _) (funext (cell i)))
  · intro i
    exact congrArg (stripe _) (funext (fun a => cell i ((pick i).routed a)))

end
end Controlled.PositionRows.RowCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

/-- Numeric reserves may be too small for the fast clock while the same
emitted program still permutes every input record according to its table. -/
theorem large_raw_runs {core : Cmd} (grouped : RowCommand.RawGroupedRuns core)
    (a b : ℕ) {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (pos : ∀ i, 0<(u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (f : (i : I) → Block 2 (k i) → U i → Bead)
    (cap : ∀ i, payloadBits a (k i)+payloadBits b (k i) ≤ k i/2-2) :
    SomeTime ((widthCmd a b).join (reserveCmd core))
      (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  apply large_raw_of_middle _ a b k u pos p f cap
  intro J width low high fit W payload positive q data
  obtain ⟨t,s,h⟩ := RowCommand.rawTableMiddle core grouped width low high fit payload positive q data
  exact ⟨t,h.withoutSpace⟩

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed execution of the normalized odd-bit layer -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ButterflyTask

open IntegerMultiplication Code FixedPoint

variable {I : Type} (k : I → ℕ) (rows : (i : I) → List (Record (k i) × Record (k i)))

/-- A framed command retains the other callers' stacks, computes the shared
normalization coefficient, and reuses a single bounded arithmetic workspace. -/
theorem oddBitBoundedTask (dim : ∀ i, 2*(rows i).length = 2^(k i)) :
    Space.BoundedTask (fun i => ((rows i).length+1)*GridTask.recordCost (k i))
      (fun i => ((rows i).length+1)*(k i+1))
      (rawQuery k rows) (fun i => send (answers k rows (fun i => butterflyCoefficient (k i)) i)) := by
  obtain ⟨d, hd⟩ := GridTask.recordCost_scale 1200
  let c (i : I) := butterflyCoefficient (k i)
  let xs := cells k rows c
  let V := volume k rows
  let W (i : I) := (d+1)*GridTask.recordCost (k i)
  have cost (i : I) (z) (hz : z ∈ xs i) : GridTask.recordCost (size z) ≤ W i :=
    (hd _ _ (cells_width k rows c i z hz)).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let arg (j : (i : I) × Fin (xs i).length) := (xs j.1)[j.2.val]
  have call := (GridTask.adjustTask.on arg).mono (fun j => cost j.1 _ (List.getElem_mem _))
  have run := Space.BoundedTask.mapping xs Grid.adjust V W call (input_volume k rows c)
    (output_volume k rows c) (fun i z hz =>
      (Nat.le_succ (size z)).trans ((GridTask.width_le_recordCost _).trans (cost i z hz)))
  have full := (Space.BoundedTask.of_time (prepareComputed k rows dim)).compose run
  simp only [xs, answers_eq, cells_length] at full
  apply full.bound (8005+2*(d+1)) (8002+2*(d+1))
  · intro i
    have hwidth := GridTask.width_le_recordCost (k i)
    have hv := Nat.mul_le_mul_left ((rows i).length+1) hwidth
    change volume k rows i + (V i + 2*(rows i).length*(W i+1))+1 ≤ _
    unfold V volume W
    nlinarith
  · intro i
    let S := ((rows i).length+1)*(k i+1)
    have hq := raw_volume k rows i
    change _ ≤ 4000*S at hq
    have hk : k i+1 ≤ 2^(k i) := Nat.lt_two_pow_self
    have hlog := Nat.clog_le_of_le_pow (b := 2) hk
    have bound : GridTask.recordCost (k i) ≤ 2*S := by
      have cap : k i ≤ 2*(rows i).length := by rw [dim]; omega
      have h := Nat.mul_le_mul_left (k i+1) (show Nat.clog 2 (k i+1)+1 ≤ 2*((rows i).length+1) by omega)
      unfold GridTask.recordCost S
      nlinarith
    have hw := Nat.mul_le_mul_left (d+1) bound
    change max ((rawQuery k rows i).count + 4000*S) (4000*S + (d+1)*GridTask.recordCost (k i))+1 ≤
      (8002+2*(d+1))*(S+1)
    rcases le_total ((rawQuery k rows i).count + 4000*S)
        (4000*S + (d+1)*GridTask.recordCost (k i)) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- Input and output are the same ordered array layout, with just the
precision ruler appended to the input. -/
theorem oddBitArrayBounded (m : I → ℕ) (x : (i : I) → Fin (m i) × Bool → Record (k i))
    (dim : ∀ i, 2*m i = 2^k i) :
    Space.BoundedTask (fun i => (m i+1)*GridTask.recordCost (k i))
      (fun i => (m i+1)*(k i+1))
      (fun i => send (arrayWords (x i), tally (k i)))
      (fun i => send (arrayWords (arrayOutput (x i)))) := by
  have h := oddBitBoundedTask k (fun i => arrayRows (x i)) (by
    intro i; simpa only [arrayRows, List.length_map, List.length_finRange] using dim i)
  rw [funext (arrayQuery_eq k m x)] at h
  simp only [arrayAnswers_eq k m x] at h
  simpa only [arrayRows, List.length_map, List.length_finRange] using h

end ButterflyTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRouter
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The register-bounded native position-permutation source -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionProgram
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Strip
open IntegerMultiplication.Loom CommonRegisters GeneratorSyntax

/-- The only candidate-dependent child command is the rectangular interchanger.
The two reserve coefficients and their associated cutoff are literal integers. -/
noncomputable def routeCmd (low high : ℕ) (rectangle : Cmd) : Cmd :=
  PositionCmd.positionCmd (FixedCandidate.boxCutoff low high) low high (tableCmd (opcodeCmd rectangle))

theorem routeCmd_effective {P : Type} [Primcodable P] {a b : P → ℕ} {rect : P → Cmd}
    (ha : Computable a) (hb : Computable b) (ec : GeneratorSyntax.Effective ltr rect) :
    GeneratorSyntax.Effective ltr (fun j => routeCmd (a j) (b j) (rect j)) :=
  PositionCmd.position_effective (FixedCandidate.boxCutoff_primrec.to_comp.comp ha hb) ha hb (tableCmd_effective (opcodeCmd_effective ec))

theorem routeCmd_within (R : ℕ) :
    ∃ S, 0<S ∧ ∀ a b c, Within R c → Within S (routeCmd a b c) := by
  obtain ⟨r,_,op⟩ := opcodeCmd_within R
  obtain ⟨s,_,tab⟩ := tableCmd_within r
  obtain ⟨t,pos,top⟩ := PositionCmd.position_within s
  exact ⟨t,pos,fun a b c hc => top _ a b _ (tab _ (op c hc))⟩

/-- A single pair of sufficiently large reserve degrees serves all input
permutations and all positive-width arrays for the supplied rectangle program. -/
theorem routeCmd_runs {ρ : ℝ} {rect : Cmd} (positive : 0 ≤ ρ) (ready : Effective.rectContract rect ρ) :
    ∃ D : ℕ, ∀ a b, D ≤ a → D ≤ b → ⌈ρ⌉₊+2 ≤ b →
      ∀ {I : Type} (k : I → ℕ) {U : I → Type} (u : (i:I) → Series (U i)), (∀ i, 0 < (u i).count) →
        ∀ (p : (i:I) → Equiv.Perm (Fin (k i))) (f : (i:I) → Block 2 (k i) → U i → Bead),
          PositionCmd.PositionRuns (routeCmd a b rect) ρ k u p f := by
  have inner := tableCmd_grouped positive (opcodeCmd_runs positive ready)
  obtain ⟨D,go⟩ := PositionCmd.position_runs_from_cutoff positive _ inner
  exact ⟨D,fun a b ha hb bound => go a b _ ha hb bound (fun _ h => FixedCandidate.position_reserves_of_cutoff h.le)⟩

end Controlled.PositionProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Constructing a polynomial schedule from an operand-width ruler -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code Space FixedCandidate DigitPacking FixedPoint Brief

/-- One fixed command computes the selected header, while keeping all
array records and the original operand length together on the other stack. -/
theorem prepareHeader {I X : Type} [Codec X] (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (E : Tally → X) (poly : Poly E) (x : (i : I) → Array (n i)) :
    BoundedTask n n (fun i => framed (x i))
      (fun i => .fork (send (E (tally (addressBits (n i))))) (framed (x i))) := by
  let k i := addressBits (n i)
  have tiny : Dom k (fun i => size (tally (k i))) := ⟨1,3,by intro i; simp [size_tally]; omega⟩
  obtain ⟨b,hb,run⟩ := poly.on tiny
  obtain ⟨D,cap⟩ := setup_le_array hb
  have vol i : 2^k i ≤ 192*(n i+1) := by
    have v := array_volume (hn i)
    change (2^k i+1)*(k i+1) ≤ _ at v
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans
      (v.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  have price i : b i ≤ (D*192)*(n i+1) := by
    rw [Nat.mul_assoc]
    exact (cap i).trans (Nat.mul_le_mul_left _ (vol i))
  have header := (BoundedTask.of_time run).bound (time' := n) (space' := n)
    (D*192+1) (D*192+577) (fun i => by have := price i; rw [Nat.add_mul]; omega) (fun i => by
      have h := price i
      have g := array_volume (hn i)
      have w : k i+1 ≤ 192*n i := (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans g
      change size (tally (k i)) + b i + 1 ≤ _
      simp only [size_tally,tally_length,Nat.add_mul]
      omega)
  have raw := sequence (widthRuler n hn) header
  have paired := (raw.left (fun i => framed (x i))).bound (time' := n) (space' := n)
    1 75002 (fun _ => by simp) (fun i => by have := framed_size (hn i) (x i); omega)
  have duplicate := linearTree (fun a : Tally × List Dusk.Pair => (a.1,a))
    (Easy.fst.pair Easy.identity) (fun i => (tally (n i),records (x i))) 75000 (fun _ => le_rfl)
    (fun i => framed_size (hn i) (x i))
  exact sequence duplicate paired

end FixedLayer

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

theorem easy_middle : Easy middle := by unfold middle; fun_prop
noncomputable def middleCmd : Cmd := easy_middle.choose

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTCloth
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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

/-- Move the ruler outside the native call and serialise each fixed-width record once. -/
theorem beginRows (hn : ∀ i, 2 ≤ n i) (header : I → H) (K : ℕ)
    (keySize : ∀ i, size (header i) ≤ K*(n i+1)) (x : (i : I) → Array (n i)) :
    BoundedTask n n (fun i => .fork (send (header i)) (framed (x i)))
      (fun i => .fork (send (tally (n i))) (.fork (send (header i)) (clothRows n x i))) := by
  let inp i := (header i,tally (n i),records (x i))
  have run := easyAt n packFilm packFilm_easy inp (K+75001) (fun i => by
    have h := keySize i
    have g : size (tally (n i),records (x i)) ≤ 75000*(n i+1) := framed_size (hn i) _
    change size (header i)+size (tally (n i),records (x i))+1 ≤ _
    rw [Nat.add_mul]; omega)
  exact run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [clothRows_encode]; rfl)

/-- Split each row back into its signed component words, retaining the original ruler. -/
theorem endRows (hn : ∀ i, 2 ≤ n i) (y : (i : I) → Array (n i)) :
    BoundedTask n n (fun i => .fork (send (tally (n i))) (clothRows n y i))
      (fun i => framed (y i)) := by
  let films i := (tally (n i),(records (y i)).map Dusk.tie)
  have run := easyAt n unpackFilm unpackFilm_easy films 75000 (fun i => by
    have h : size (tally (n i),records (y i)) ≤ 75000*(n i+1) := framed_size (hn i) _
    have hh := ties_le (records (y i))
    simp only [films,size_prod] at h ⊢
    omega)
  apply run.conform (fun _ => rfl) (fun _ => rfl)
  · intro i; rw [clothRows_encode]; rfl
  · intro i
    change send (tally (n i),((records (y i)).map Dusk.tie).map untie) = send (tally (n i),records (y i))
    simp [records,Function.comp_def]

end
end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running complete CRT passes from native record-permutation kernels -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream
open IntegerMultiplication Code FixedPoint DigitPacking Space

variable {I : Type} (n : I → ℕ) (inv : Bool)

/-- The complete header reaching any one half-stage has size polynomial in address bits. -/
theorem seedSizeDom : Dom (fun p : Input n inv => addressBits (n p.1)) (fun p => size (seed inv p.2.1.val)) := by
  let bits (p : Input n inv) := addressBits (n p.1)
  have tiny : Dom bits (fun p => size (tally (bits p))) := ⟨1,3,by intro p; simp [size_tally]; omega⟩
  apply ((seeds_poly inv).length.map (fun p => tally (bits p)) |>.sub tiny).mono
  intro p
  apply elem_size_le
  simpa [bits,seeds_eq] using List.mem_map_of_mem (f := seed inv) p.2.1.property

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTDispatchCases
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

variable {box : List (ℕ × ℕ)} {k depth j β : ℕ}

variable {I : Type} (n : I → ℕ) (inv : Bool)

/-- From the physical stage query and a valid serialized batch counter, the complete
native header has a single polynomial bound independent of the original record payload. -/
theorem issueSizeDom :
    let Cases := (e : CRTStream.Input n inv) × Fin (batchN (CRTStream.seed inv e.2.1.val))
    Dom (fun p : Cases => DigitPacking.addressBits (n p.1.1))
      (fun p => size (issue low (CRTStream.seed inv p.1.2.1.val,tally p.2.val))) := by
  dsimp only
  let X := (e : CRTStream.Input n inv) × Fin (batchN (CRTStream.seed inv e.2.1.val))
  let seed (p : X) := CRTStream.seed inv p.1.2.1.val
  have bound := ((directory_poly low low_poly).length.map seed).sub ((CRTStream.seedSizeDom n inv).map Sigma.fst)
  apply bound.mono
  intro p
  apply contained
  rw [directory_eq]
  exact List.mem_ofFn.mpr ⟨p.2,rfl⟩

end FixedCandidate.CRTDispatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStageBounds
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem packedRows_size {u : ℕ} (hn : 2 ≤ u) (h : Directory u) (s : Switch u)
    (v : Packed u s → Record (addressBits u)) :
    (packedRows h s v).count ≤ 75000 * (u + 1) := by
  let r : Array u := v ∘ packing h s
  apply (ties_le (records r)).trans
  have bound := framed_size hn r
  change size (tally u, records r) ≤ _ at bound
  simp only [size_prod] at bound
  omega

end FixedCandidate.CRTStream

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTHalfStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One complete native CRT half-stage from its generated guarded batches -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CRTStream.Half
open IntegerMultiplication Code DigitPacking FixedPoint Space

noncomputable section
variable {I : Type} (n : I → ℕ) (hs : ∀ i, Directory (n i)) (inv : Bool) (hn : ∀ i, 2 ≤ n i)

include hs hn in
theorem forestCap :
    ∃ C : ℕ, ∀ x : Input n inv, (forest n inv x).count ≤ C*(n x.1+1) := by
  let dir := CRTDispatch.directory CRTDispatch.low
  have P := CRTDispatch.directory_poly _ CRTDispatch.low_poly
  obtain ⟨C,H⟩ := setupCap (n := fun x : Input n inv => n x.1) (fun x => hn x.1)
    (fun x => size (dir (seed inv x.2.1.val)))
    (((P.length.map (fun x : Input n inv => seed inv x.2.1.val))).sub (seedSizeDom n inv))
  exact ⟨C,fun x => (congrArg Tree.count (directory_forest (hs x.1) inv x.2.1.val CRTDispatch.low)).le.trans (H x)⟩

include hn in
/-- Expand the stage seed to its physical directory while leaving the packed
coefficient rows on the same tape. The temporary arena is linear in operand length. -/
theorem boot :
    BoundedTask (fun x : Input n inv => n x.1) (fun x => n x.1) (beforeStage n hs inv)
      (fun x => .fork (forest n inv x) (original n hs inv x)) := by
  let jobs := CRTDispatch.directory CRTDispatch.low
  have P := CRTDispatch.directory_poly _ CRTDispatch.low_poly
  have short := seedSizeDom n inv
  obtain ⟨t,sc,run⟩ := P.on short
  obtain ⟨T,ht⟩ := setupCap (n := fun x : Input n inv => n x.1) (fun x => hn x.1) _ sc
  obtain ⟨S,hS⟩ := setupCap (n := fun x : Input n inv => n x.1) (fun x => hn x.1) _ short
  have gen := (BoundedTask.of_time run).left (original n hs inv)
  refine (gen.bound (T+1) (T+S+75001) (fun x => ?_) (fun x => ?_)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun x => ?_)
  · have := ht x
    rw [Nat.add_mul]
    omega
  · have sizeH := hS x
    have timeH := ht x
    have dataH := packedRows_size (hn x.1) (hs x.1) x.2.1.val (pack (hs x.1) x.2.1.val x.2.2)
    change size (seed inv x.2.1.val) + t x + (original n hs inv x).count + 1 ≤ _
    change (original n hs inv x).count ≤ 75000*(n x.1+1) at dataH
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  · exact congrArg (fun v => Tree.fork v (original n hs inv x)) (directory_forest (hs x.1) inv x.2.1.val _).symm

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateCRTEffectiveHalfStage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- Compiles a complete packed Beneš half-stage, including the CRT directory
computed from the short input seed. The batch emitter may depend on the
candidate; its register bound applies to the full family. -/
theorem family (n : (p : P) → I p → ℕ) (valid : ∀ p i, Directory (n p i))
    (hn : ∀ p i, 2 ≤ n p i) (hcap : ∀ p i, 0 < CRTDispatch.Cap (addressBits (n p i)))
    (inv : Bool) (tick arena : P → ℕ → ℕ)
    (kernel : Family (fun p (z : KernelIndex (n p) inv) => tick p (n p z.1.1))
      (fun p z => arena p (n p z.1.1)) (fun p => before (n p) (valid p) inv)
      (fun p => after (n p) (valid p) inv)) :
    Family (fun p (x : Input (n p) inv) =>
        CRTBudget.batches (addressBits (n p x.1)) * tick p (n p x.1) + n p x.1)
      (fun p x => arena p (n p x.1) + n p x.1)
      (fun p => beforeStage (n p) (valid p) inv) (fun p => afterStage (n p) (valid p) inv) := by
  let X p := Input (n p) inv
  let N p (x : X p) := n p x.1
  let s p (x : X p) := x.2.1.val
  let B p (x : X p) := CRTBudget.batches (addressBits (N p x))
  let jointN (i : Sigma I) := n i.1 i.2
  let flatten (p : P) (x : X p) : Input jointN inv := ⟨⟨p,x.1⟩,x.2⟩
  obtain ⟨K,hK⟩ := forestCap jointN (fun i => valid i.1 i.2) inv (fun i => hn i.1 i.2)
  let V p (x : X p) := (K+75000)*(N p x+1)
  let tab p (x : X p) := key inv (s p x)
  let v p (x : X p) := pack (valid p x.1) (s p x) x.2.2
  let rows p (x : X p) := packedRows (valid p x.1) (s p x)
  have bootFamily := Family.joint (P := P) (I := X) (t := N) (s := N)
    (u := fun p => beforeStage (n p) (valid p) inv)
    (v := fun p x => .fork (Task.forest (tab p x) (List.range (B p x))) (rows p x (v p x)))
    ((boot jointN (fun i => valid i.1 i.2) inv (fun i => hn i.1 i.2)).on
      (fun z : Sigma X => flatten z.1 z.2))
  have sweep := PermutationSweep.halfStageFamily
    (fun p x => widths (s p x)) (fun p x => tables (valid p x.1) inv (s p x)) (fun p x => which (s p x))
    (fun p x => (s p x).2) B (fun p x => targetBatch_lt (hcap p x.1) (s p x))
    tab rows v (fun p x => tick p (N p x)) V (fun p x => arena p (N p x)) kernel
    (fun p x => (hK (flatten p x)).trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))
    (fun p x ψ => (packedRows_size (hn p x.1) _ _ _).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))
  let T p (x : X p) := B p x * tick p (N p x) + N p x
  let S p (x : X p) := arena p (N p x) + N p x
  have run := familyBound (t' := T) (s' := S) sweep (fun _ => K+75000+2) (fun _ => K+75000+2)
    (fun _ _ => enlarge _ _ _) (fun p x => by
      rw [Nat.add_comm (V p x) (arena p (N p x))]
      exact enlarge (K+75000) (arena p (N p x)) (N p x))
  exact (bootFamily.mono (t' := T) (s' := S)
    (fun _ _ => Nat.le_add_left ..) (fun _ _ => Nat.le_add_left ..)).sequence run

end
end FixedCandidate.CRTStream.Half

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

theorem ordinals_eq (mask : List Bool) : ordinals mask = (List.finRange mask.length).map (fun i => tally i.val) := by
  simp [ordinals,Iter.lineup,List.ofFn_eq_map]

theorem rank_value (mask : List Bool) (i : Fin mask.length) :
    rankWord (mask,tally i.val) = tally (if mask.get i then (mask.take i.val).count true
      else mask.count true + (mask.take i.val).count false) := by
  unfold rankWord
  rw [Iter.search _ _ _ i.isLt]
  simp only [cutLists,tally_length,countWord_eq,Strip.Dims.mergeTally]
  change (bif mask.get i then _ else _) = _
  cases mask.get i <;> rfl

theorem read_ordinals {K : Type} (mask : K → Bool) (address : K → Tally) (b : Bool) (l : List K) :
    Ribbon.read b (l.map (fun i => (mask i,address i))) = (l.filter (fun i => mask i == b)).map address := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : mask x <;> cases b <;> simpa [Ribbon.read,Ribbon.keep,h] using ih

theorem backward_partition (mask : List Bool) :
    backward mask = (((List.finRange mask.length).filter mask.get) ++
      ((List.finRange mask.length).filter (fun i => !(mask.get i)))).map (fun i => tally i.val) := by
  have restore : (List.finRange mask.length).map mask.get = mask := by rw [← List.ofFn_eq_map,List.ofFn_get]
  have zip := fair mask.get (fun i => tally i.val) (List.finRange mask.length) false ([] : Tally)
  rw [restore,← ordinals_eq] at zip
  simp [backward,zip,read_ordinals]
  rfl

theorem forward_eq (mask : List Bool) : forward mask = table (perm mask) := by
  rw [forward,polyPush,ordinals_eq,List.map_map,table,List.ofFn_eq_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,rank_value,forward_rank]

theorem backward_eq (mask : List Bool) : backward mask = table (perm mask).symm := by
  rw [backward_partition,table]
  exact (inverse_list mask (fun i => tally i.val)).symm

/-- Both exact, mutually inverse tables are physically computable from one
mask by a fixed polynomial-time program. -/
theorem tables_poly : Poly (fun mask : List Bool => (table (perm mask),table (perm mask).symm)) := by
  simpa only [forward_eq,backward_eq] using poly_forward.pair poly_backward

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2000000

/-! # Walsh row execution under a guessed machine cost

Each guess uses its compiled recursive piece and position router. Their
termination ensures finite physical costs on every operand. The fast bounds
for a correct guess recover the sparse clock and an operand-linear arena for
the very same program.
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

/-- The two physical subroutine estimates used to measure a successful guess.
The cutoff counts operand bits, while the position router counts address bits. -/
structure WalshSharpRelease {num den : ℕ} {r : Raw} (sel : Selected num den r)
    (router piece : Cmd) (ρ : ℝ) (cut : ℕ) where
  B : ℝ
  c : ℝ
  H : ℝ
  Q : ℝ
  L : ℕ → ℝ
  S : ℕ → ℝ
  q : ℕ
  K : ℕ
  positive : 0 < ρ
  cost : 0 ≤ B
  cells : 0 ≤ c
  logFactor : 0 ≤ H
  setupFactor : 0 ≤ Q
  setupNonneg : ∀ w,0 ≤ S w
  route : PositionRunsAt router ρ K
  raw : let hw : 0 < (dimensions r).2 := (show 0 < 2 by decide).trans_le sel.wide
    Runs piece (fun v : PhysicalWalshNode.Admitted hw sel.plan =>
      pieceTimeBound ((dimensions r).1+1) sel.plan.calls ρ B L S v.val.shape)
      (fun v => pieceSpaceBound ((dimensions r).1+1) c S v.val.shape)
      (rawInput hw sel.plan) (rawOutput hw sel.plan)
  large : ∀ w ≥ cut, walshTemplateCut K r ≤ addressBits w
  overhead : ∀ w ≥ cut,let k := addressBits w
    0 ≤ L (componentBits k) ∧ L (componentBits k) ≤ H*(1+Real.log (2+k))
  setup : ∀ w ≥ cut,let k := addressBits w
    S (componentBits k) ≤ Q*(k+1:ℝ)^q

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMBinaryFamily
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

theorem within {R : ℕ} {pre core post : Cmd} (r : 3 ≤ R)
    (hp : Within R pre) (hc : Within R core) (hq : Within R post) (b : ℕ) :
    Within R (command b pre core post) :=
  ⟨⟨⟨within_left (by omega) ⟨(RegisterWitness.prepare_within _).mpr (by omega),by exact (show 0 < R by omega)⟩,hp⟩,
    within_right r hc⟩,hq⟩

end InterchangeROMBinary.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSwapPrefix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def extend (A W : ℕ) (s : Shape) (x : Data s) : Data s := fun n =>
  if n < length A W s then x n else 0

noncomputable def cuts (A W : ℕ) (s : Shape) :=
  (tally (paddedSize A W s - length A W s),tally (length A W s))

end PhysicalWalshNode.SwapPrefix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshCompileInteriorNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

noncomputable def padded {a W : ℕ} (u : XorInput W) := stream (paddedSize (a+1) W u.shape) (extend (a+1) W u.shape u.row)

end PhysicalWalshCompileInterior

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationConjugateCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One emitted command for the three calls of a conjugated batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.Effective.BatchCmd

open IntegerMultiplication Code EffectiveBoundedTask KernelEffectiveFamily CommonRegisters GeneratorSyntax
open InterchangeROMAddress.Affine PositionProgram Filter

noncomputable section

/-- The two relocation calls share the router. The first reads the inverse table,
the last reads the forward table, and the middle command sees the original header. -/
noncomputable def compile (pre post : Cmd) (mid : Template) (a b : ℕ) (rect : Cmd) : Cmd :=
  (restoring ((leftCmd pre).join (routeCmd a b rect))).join
    ((restoring (mid.eval rect)).join ((leftCmd post).join (routeCmd a b rect)))

theorem effective {P : Type} [Primcodable P] (pre post : Cmd) (mid : Template)
    {a b : P → ℕ} {rect : P → Cmd} (ha : Computable a) (hb : Computable b)
    (hc : GeneratorSyntax.Effective ltr rect) :
    GeneratorSyntax.Effective ltr (fun p => compile pre post mid (a p) (b p) (rect p)) := by
  have route := routeCmd_effective ha hb hc
  exact (effective_restoring ((effective_const ltr (leftCmd pre)).join route)).join
    ((effective_restoring (mid.effective hc)).join ((effective_const ltr (leftCmd post)).join route))

theorem within (pre post : Cmd) (mid : Template) (R : ℕ) :
    ∃ B, 0 < B ∧ ∀ a b rect, Within R rect → Within B (compile pre post mid a b rect) := by
  obtain ⟨M,_,mask⟩ := mid.within R
  obtain ⟨N,_,route⟩ := routeCmd_within R
  obtain ⟨B,three,hM,hN,hpre,hpost⟩ :=
    ((eventually_ge_atTop (3:ℕ)).and ((eventually_ge_atTop M).and ((eventually_ge_atTop N).and
      ((RegisterSelect.within_eventually (leftCmd pre)).and (RegisterSelect.within_eventually (leftCmd post)))))).exists
  refine ⟨B,by omega,fun a b rect hr => ?_⟩
  have hroute := RegisterSelect.within_mono hN _ (route a b rect hr)
  exact ⟨within_restoring three ⟨hpre,hroute⟩,within_restoring three
    (RegisterSelect.within_mono hM _ (mask rect hr)),hpost,hroute⟩

variable {I : Type} {t s : I → ℕ} {h fwd rev u v w z : I → Tree}
  {pre post rect : Cmd} {mid : Template} {a b : ℕ}

/-- A common time and arena bound for the actual table calls, header projections
and mask suffices for the entire command. -/
theorem run (K : ℕ) (small : ∀ i, (h i).count ≤ K*(t i+1))
    (preRun : Runs pre t s h rev) (postRun : Runs post t s h fwd)
    (place : Runs (routeCmd a b rect) t s (fun i => .fork (rev i) (u i)) v)
    (mask : Runs (mid.eval rect) t s (fun i => .fork (h i) (v i)) w)
    (undo : Runs (routeCmd a b rect) t s (fun i => .fork (fwd i) (w i)) z) :
    Runs (compile pre post mid a b rect) t s (fun i => .fork (h i) (u i)) z :=
  (retain K small (projected preRun place)).sequence
    ((retain K small mask).sequence (projected postRun undo))

/-- Correctness at arbitrary reserve guesses follows on the very same file.
Each of the five calls may initially supply its own time and arena bounds. -/
theorem runsSome
    (preRun : ∃ t s, Runs pre t s h rev) (postRun : ∃ t s, Runs post t s h fwd)
    (place : ∃ t s, Runs (routeCmd a b rect) t s (fun i => .fork (rev i) (u i)) v)
    (mask : ∃ t s, Runs (mid.eval rect) t s (fun i => .fork (h i) (v i)) w)
    (undo : ∃ t s, Runs (routeCmd a b rect) t s (fun i => .fork (fwd i) (w i)) z) :
    ∃ t s, Runs (compile pre post mid a b rect) t s (fun i => .fork (h i) (u i)) z := by
  obtain ⟨ta,sa,ha⟩ := preRun
  obtain ⟨tb,sb,hb⟩ := postRun
  obtain ⟨tc,sc,hc⟩ := place
  obtain ⟨td,sd,hd⟩ := mask
  obtain ⟨te,se,he⟩ := undo
  let clock i := (h i).count+ta i+tb i+tc i+td i+te i
  let arena i := sa i+sb i+sc i+sd i+se i
  refine ⟨clock,arena,run 1 (fun i => by simp only [clock,Nat.one_mul]; omega)
    (ha.mono ?_ ?_) (hb.mono ?_ ?_) (hc.mono ?_ ?_) (hd.mono ?_ ?_) (he.mono ?_ ?_)⟩
  all_goals intro i; dsimp only [clock,arena]; omega

end
end Controlled.Effective.BatchCmd

end NearSquareRoot
end Computability
end OAI
end


