-- Prove2me | Definitions.hex_d0.hex_1a.Def_OAIQ684E013
-- name    : OAIQ684E013
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:38:56.99765+00:00
-- url     : https://prove2.me/theorems/d01a7185-aa8f-514f-8b0e-bcc9bd242bc7
-- title:
--   Definitions bundle OAIQ684E013 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 68 declarations of OpenAI's Lean: 14 definitions, 1 inductive type or structure and 53 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval`, `OAI.Computability.MultitapeWeakETH.NativeGrid.formulaSweep`, `OAI.Computability.MultitapeWeakETH.NativeGrid.gridParsers`, `OAI.Computability.MultitapeWeakETH.NativeGrid.hiddenQuery`, `OAI.Computability.MultitapeWeakETH.NativeGrid.hiddenRows`, `OAI.Computability.MultitapeWeakETH.NativeGrid.prepareJob`, `OAI.Computability.MultitapeWeakETH.OperandSpan.memory`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.metadata`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.publicWords`, `OAI.Computability.MultitapeWeakETH.ShrinkHidden.query`, `OAI.Computability.MultitapeWeakETH.SliceLookup.physical`, `OAI.Computability.VPVNP.CompressorRecords.GreedyVisit.params`, `OAI.Computability.VPVNP.PairSimulation.ShrinkRole.PackedHidden.Facts`, `OAI.Computability.VPVNP.PairSimulation.ShrinkRole.PackedHidden.arguments`, `OAI.Computability.VPVNP.PairSimulation.ShrinkRole.PackedHidden.zeroRows`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_DescriptorProgram`, `MultitapeWeakETH_EntryProgram`, `MultitapeWeakETH_ExternalMemoryProgram`, `MultitapeWeakETH_HistoryCapacity`, `MultitapeWeakETH_HistoryHidden`, `MultitapeWeakETH_HistoryIncidence`, `MultitapeWeakETH_HistoryLayout`, `MultitapeWeakETH_NativeScale`, `MultitapeWeakETH_OperandSpan`, `MultitapeWeakETH_PrivateCandidate`, `MultitapeWeakETH_ShrinkDemandAddress`, `MultitapeWeakETH_ShrinkHiddenCapacity`, `MultitapeWeakETH_ShrinkHiddenPackets`, `MultitapeWeakETH_ShrinkHiddenRecipe`, `MultitapeWeakETH_ShrinkHiddenScan`, `MultitapeWeakETH_ShrinkKernelReader`, `MultitapeWeakETH_SliceColumn`, `MultitapeWeakETH_SliceLookup`, `MultitapeWeakETH_SparseResidue`, `MultitapeWeakETH_TerminalContraction`, `MultitapeWeakETH_TerminalLayout`, `MultitapeWeakETH_WordExpression`, `VPVNP_CompressorCompiledResident`, `VPVNP_CompressorExecutionCalendar`, `VPVNP_CompressorGreedyVisitWalk`, `VPVNP_CompressorPrefixLevelScale`, `VPVNP_CompressorRecordRefreshLifetime`, `VPVNP_CompressorRefreshPayloadHistory`, `VPVNP_CompressorSelectedChildDirectory`, `VPVNP_CompressorSelectedPayloadHistory`, `VPVNP_CompressorShrinkAllocatedTables`, `VPVNP_CompressorShrinkOutputAllocation`, `VPVNP_CompressorShrinkReadbackTransfer`, `VPVNP_CompressorShrinkResidentFinal`, `VPVNP_CompressorShrinkResidentLayout`, `VPVNP_CompressorShrinkSliceSweep`, `VPVNP_CompressorSlotAddresses`, `VPVNP_PairShrinkHiddenWidth`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkPhysicalSourceBounds`, `VPVNP_PairShrinkResidentHeaderWords`, `VPVNP_PairShrinkRolePackedHidden`.
--
--   **Imports.** It imports the bundle `OAIQ684E033` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E018`, `OAIQ684E019` and `OAIQ684E036`; the statements `OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly` and `OAI.Computability.MultitapeWeakETH.NativeGrid.sparse_residue`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.factorEval_poly`, `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration` and `OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program`.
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
import Definitions.hex_69.hex_e0.Def_OAIQ684E033

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the address space for surviving slot records

The absolute arc record uses a mixed-radix word. Every address can be decoded
locally into an old arc, a role edge, a subdivision, and an absolute lane,
or into a dummy site and dummy number. Only thick–thick old arcs and subdivision
numbers outside their type's range leave holes in this space.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL) (pad : ℕ)

/-- Taking the quotient of the absolute genuine record address recovers its
relative integer key directly. -/
theorem address_div_lane (i : Id P.Motif subdiv) :
    (arcAddress P subdiv vertices tags lanes pad (.inl i)).val / nL =
      (relativeKey P subdiv vertices tags i).val := by
  rw [address_genuine_val, Nat.add_mul_div_left _ _ (by have := (lanes (P.sourceLane i.2.1)).isLt; omega),
    Nat.div_eq_of_lt (lanes (P.sourceLane i.2.1)).isLt, Nat.zero_add]

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceSweep
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the shrinking supply rows

Each dense term contributes four surviving rows. The width cells use the
absolute old CD arc number. The interval frames use the dense term number.
The total cell immediately precedes each row's private interval workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression SliceSchedule ShrinkSliceArrays

variable {w : ℕ}

variable {ι : Type*}


variable {n A : ℕ}

namespace Allocation

variable (D : Allocation w n A)

theorem row_vals (h : D.Fits) (i : Id n) :
    let r := D.row i
    r.term.val = D.termStart i.1 ∧ r.total.val = D.recordStart i ∧ r.bank.val = D.recordStart i+1 ∧
      r.dst.val = D.widthStart i ∧ r.count.val = D.subdiv i.2 := by
  have hs := D.sub_le i.2
  have hb := D.term_stop h i.1
  have h₁ := D.width_stop i
  have h₂ : D.widthBase ≤ D.widthStart i := Nat.le_add_right ..
  have h₃ : D.widthEnd ≤ D.last := Nat.le_add_right ..
  have h₄ := D.record_fit h i
  have h₅ := h.room
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt h₄,
    Nat.mod_eq_of_lt (D.width_lt h i),Nat.mod_eq_of_lt (by omega)⟩

theorem space (h : D.Fits) (i : Id n) :
    Workspace (D.row i).total (D.row i).dst (D.row i).bank 1 (D.row i).count.val := by
  obtain ⟨_,ht,hb,hd,hc⟩ := D.row_vals h i
  have hs := D.sub_le i.2
  have hw := D.width_stop i
  have hr := D.record_stop i
  have he : D.widthEnd ≤ D.recordStart i := Nat.le_add_right ..
  have hf := h.room
  have hl := D.local_stop i
  constructor
  · rw [hb,hc]; omega
  · rw [ht]; omega
  · rw [hd,hc]; omega
  · left; rw [ht,hb]
  · left; rw [hd,hb,hc]; omega

theorem outside_iff (h : D.Fits) (i : Id n) (x : ℕ) :
    (D.row i).Outside x ↔ (x < D.widthStart i ∨ D.widthStart i+D.subdiv i.2 ≤ x) ∧
      (x < D.recordStart i ∨ stop (D.recordStart i+1) 1 (D.subdiv i.2) ≤ x) := by
  obtain ⟨_,ht,hb,hd,hc⟩ := D.row_vals h i
  simp only [Row.Outside,ht,hb,hd,hc,stop,frameHead,one_mul]
  omega

/-- The two rectangles cover every address touched by any surviving row. -/
theorem rowOutside (h : D.Fits) (i : Id n) (x : ℕ) (hx : x < D.widthBase ∨ D.last ≤ x) :
    (D.row i).Outside x := by
  rw [D.outside_iff h i]
  have hw : D.widthBase ≤ D.widthStart i := Nat.le_add_right ..
  have hr : D.widthBase ≤ D.recordStart i := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have he : D.widthEnd ≤ D.last := Nat.le_add_right ..
  have h₁ := D.width_stop i
  have h₂ := D.sub_le i.2
  have h₃ := D.local_stop i
  have h₄ := D.record_stop i
  omega

end Allocation

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocation of a selected shrinking pass

Place the surviving width rectangle beyond the current role table, term
rows and retained directories. Dense interval records follow that rectangle.
The slot constructor then uses fresh consecutive heads for roles, cyclic
successors, subdivision counts and the ordered-slot workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

variable {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride role retained : ℕ)

theorem fits (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (wide : 10 ≤ stride)
    (room : stop (b := b) X term.val stride role retained < 2^w) :
    (splitBank (b := b) X F sel term stride role retained).Fits := by
  let h := slotHeads (b := b) X term.val stride role retained
  have hstop := scratch_le_finish (levelShape (b := b) X) h
  have he : h.scratch = h.role+8+sites (levelShape (b := b) X)+4 := rfl
  change finish _ h < 2^w at room
  refine ⟨wide,le_max_left ..,ready.count_pos,(slots_le_stop X term stride role retained).trans_lt room,?_⟩
  omega

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Workspace for the shrinking history's two resident directories

The absorbed-field records start after the chosen placement's child rows.
The map records follow them. Each stores one owner word and one ordered
row word per occurrence, and one counter per packed site.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentLayout

open BurstRAM Compression Compression.PackingData PrimedStackRAM
open PairSimulation.LocalHistory ShrinkHistoryRows
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

/-- No index is truncated when the next free address fits the word. -/
theorem frame (first : ℕ) (maps : Bool) (fit : (layout X first).endAddr < 2^w) :
    let L := layout X first
    let p := L.params a maps w
    RowRegions p ∧ (p 0).val = L.size maps ∧ (p 1).val = L.owner maps ∧
      (p 2).val = L.sites ∧ (p 3).val = L.counts maps ∧ (p 4).val = rowCapacity a maps ∧
      (p 5).val = L.rows maps := by
  intro L p
  change L.endAddr < 2^w at fit
  obtain ⟨_,hc,hr,hend⟩ := L.ranges maps
  have dim := size_eq_rows X first maps
  change L.size maps = L.sites*rowCapacity a maps at dim
  have hpos : 0 < L.sites := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have hcap := Nat.le_mul_of_pos_left (rowCapacity a maps) hpos
  have ok0 : (p 0).val = L.size maps := Nat.mod_eq_of_lt (by omega)
  have ok1 : (p 1).val = L.owner maps := Nat.mod_eq_of_lt (by omega)
  have ok2 : (p 2).val = L.sites := Nat.mod_eq_of_lt (by omega)
  have ok3 : (p 3).val = L.counts maps := Nat.mod_eq_of_lt (by omega)
  have ok4 : (p 4).val = rowCapacity a maps := Nat.mod_eq_of_lt (by omega)
  have ok5 : (p 5).val = L.rows maps := Nat.mod_eq_of_lt (by omega)
  exact ⟨⟨by rw [ok1,ok0,ok3,hc],by rw [ok3,ok2,ok5,hr],
    by rw [ok5,ok2,ok4,←dim]; exact hend.trans fit.le⟩,ok0,ok1,ok2,ok3,ok4,ok5⟩

end CompressorRecords.ShrinkResidentLayout

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorExecutionCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The block calendar of the actual mathematical compression execution

The initial cursor network undergoes shrinking at indices zero through
the last shrinking index, followed by one refresh, on every completed block.
Dependent bind and the intermediate degree casts preserve the chronological
order. The schedule also identifies the active pass before choosing a term,
which matters when that selector has no admitted term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ExecutionCalendar
open Compression
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {a b l d : ℕ} {μ : ℝ}

theorem block : ProcedureFollows (blockOrigins B f hf) (oneBlock S.steps) := by
  unfold blockOrigins oneBlock
  exact reindex (seq (reindex (prefix_order S.steps le_rfl)) refreshing)

theorem repeats (g T n : ℕ) (h : n = T * S.laneBits + g) (X : State (S.degreeExponent 0) n) :
    Follows ((B.procedure f hf).repeatExecution g T n h X) (repeatOrigins B f hf g T n h X) (blocks S.steps T) := by
  induction T generalizing n with
  | zero =>
    have hn : n = g := by simpa using h
    subst g
    rfl
  | succ t ih =>
    let E := (B.procedure f hf).run (t*S.laneBits+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact bind E _ _ _ (oneBlock S.steps) (blocks S.steps t) (block _ _ _ X) (fun z => ih _ rfl (E.finalState z))

/-- The selected compressor's mathematical tree follows precisely the
finite block program's repeating shrinking and refresh schedule. -/
theorem execute_follows (T : ℕ) {n : ℕ} (h : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n) :
    Follows (B.execute f hf T h X) (executeOrigins B f hf T h X) (blocks S.steps T) :=
  repeats _ _ _ _ _

end CompressorRecords.ExecutionCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshLifetime
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining an earlier refresh level for the history traversal

The old segment columns, dense demands and selected term descriptors occupy the interval
from the allocation start up to the selected-supply column. Agreement on this interval
transfers every refresh field required by a later depth-first traversal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
  {X : State a (a+g)} {E : RegularArcGraph (Fin (2^a)) dH} {hdH : 0 < dH}
  {conn : (arcSupportGraph E.multiplicity).Connected}
  {F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K'}
  {choice : DyadicRefreshChoice X E hdH conn F}
  {ties : Fin t ≃ Tie (2^a)} {start stride : ℕ} {m m' : Memory bits}

local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P bits
local notation "B" => Fintype.card X.Base * 2^g
local notation "S" => Fintype.card X.Base * 2^a * 2^g * 2^a
local notation "demandBase" => word (bits := bits) (Plan.demand P)
local notation "termBase" => word (bits := bits) (Plan.term P)

/-- A later memory contains the same segment rows, demands, grid and repetition
headers, and payload coordinates whenever it agrees on their allocated interval. -/
theorem Stored.transfer {fit : S ≤ 2^bits} (data : Stored X E hdH conn F choice ties start stride fit m)
    (wide : 2+2^a*dH ≤ stride) (room : (P).stop ≤ 2^bits)
    (same : ∀ addr, start ≤ addr → addr < (P).supply → m' addr = m addr) :
    Stored X E hdH conn F choice ties start stride fit m' := by
  have capPos : 0 < (P).capacity := by change 0 < Fintype.card X.Base*2^a*2^g*2^a₀; positivity
  have upto : (P).supply < 2^bits := by
    dsimp only [Plan.stop,Plan.next,Plan.reverseSlot,Plan.targetPort] at room; omega
  have h₀ : start ≤ (P).demand := Nat.le_add_right ..
  have h₁ : (P).demand+B*t = (P).term := rfl
  have h₂ : (P).term+B*stride = (P).supply := rfl
  have db : (demandBase).val = (P).demand := Nat.mod_eq_of_lt (by omega)
  have tb : (termBase).val = (P).term := Nat.mod_eq_of_lt (by omega)
  have terms (s : X.Base × BitWord g) :
      start ≤ (SupplyScan.recordBase X termBase stride s).val ∧
      (SupplyScan.recordBase X termBase stride s).val+stride ≤ (P).supply := by
    let i := (DemandScan.blocks X s).val
    have step := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (DemandScan.blocks X s).isLt)
    rw [Nat.succ_mul] at step
    have inside : (P).term+i*stride < 2^bits := by dsimp only [i]; omega
    have head : (SupplyScan.recordBase X termBase stride s).val = (P).term+i*stride := by
      rw [SupplyScan.recordBase,← DemandScan.blocks_val,Fin.val_add,Fin.val_mul,tb]
      change ((P).term + ((i % 2^bits * (stride % 2^bits)) % 2^bits)) % 2^bits = _
      rw [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.add_mod_mod,Nat.mod_eq_of_lt inside]
    rw [head]; dsimp only [i]; constructor <;> omega
  constructor
  · apply SegmentFields.transfer X Q data.segments
    intro c hc i hi
    obtain ⟨lower,upper⟩ := (P).scratch_interval (by omega : (P).demand ≤ 2^bits) c hc i hi
    exact same _ lower (by omega)
  · intro s
    funext e
    let i := (DemandScan.blocks X s).val
    have step := Nat.mul_le_mul_right t (Nat.succ_le_of_lt (DemandScan.blocks X s).isLt)
    rw [Nat.succ_mul] at step
    have inside : (P).demand+i*t < 2^bits := by dsimp only [i]; omega
    have head : (DemandScan.rowBase X t demandBase s).val = (P).demand+i*t := by
      rw [DemandScan.rowBase,Fin.val_add,db,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt inside]
    obtain ⟨j,rfl⟩ := ties.surjective e
    have fits := DemandScan.rowBase_fits X demandBase (by rw [db]; omega : (demandBase).val+B*t ≤ 2^bits) s
    have cell := DemandPreparation.demandAt_address ties (DemandScan.rowBase X t demandBase s) m fits j
    have cell' := DemandPreparation.demandAt_address ties (DemandScan.rowBase X t demandBase s) m' fits j
    rw [cell',same _ (by rw [head]; omega) (by rw [head]; dsimp only [i]; have := j.isLt; omega),← cell,data.demands]
  · refine ⟨data.terms.fits,fun s => ?_,fun s e => ?_⟩
    · obtain ⟨lo,hi⟩ := terms s
      rw [same _ (by omega) (by omega)]
      exact data.terms.repetitions s
    · obtain ⟨lo,hi⟩ := terms s
      have h := Nat.mul_le_mul_right dH e.1.isLt
      rw [Nat.succ_mul] at h
      have hk := e.2.isLt
      rw [same _ (by omega) (by omega)]
      exact data.terms.payload s e
  · intro s
    obtain ⟨lo,hi⟩ := terms s
    refine ⟨?_,?_,fun j => ?_⟩
    · rw [same _ lo (by omega)]; exact (data.readback s).1
    · rw [same _ (by omega) (by omega)]; exact (data.readback s).2.1
    · rw [same _ (by omega) (by have := j.isLt; omega)]; exact (data.readback s).2.2 j

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {data : Data (w := w) B f hf} {past : List (SelectedLevel B f hf)}
variable {m m' : Memory w} {v : SelectedLevel B f hf}

section Refresh

open Compression.Refresh Compression.DegreeRefresh SpectralGeometry PortRefresh PortRefresh.Allocation

variable {a a₀ g dH t i : ℕ} {K K' : ℝ} {X : State a (a+g)}
variable {E : RegularArcGraph (Fin (2^a)) dH} {hdH : 0 < dH}
variable {conn : (arcSupportGraph E.multiplicity).Connected}
variable {F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K'}
variable {choice : DyadicRefreshChoice X E hdH conn F} {ties : Fin t ≃ Tie (2^a)} {start stride : ℕ}

/-- Recover the native refresh builder's segment rows, term records and
dense demands from the historical snapshot of the selected occurrence. -/
theorem refresh_stored {fit : Fintype.card X.Base*2^a*2^g*2^a ≤ 2^w}
    (stored : PortRefresh.Build.Stored X E hdH conn F choice ties start stride fit m)
    (wide : 2+2^a*dH ≤ stride) (room : (plan X a₀ dH t stride start).stop ≤ 2^w)
    (lower : levelStart L i ≤ start)
    (upper : (plan X a₀ dH t stride start).supply ≤ levelStart L (i+1))
    (same : Agree (Cells L i) m m') :
    PortRefresh.Build.Stored X E hdH conn F choice ties start stride fit m' :=
  stored.transfer wide room (fun x lo hi => (same x (Or.inl ⟨lower.trans lo,hi.trans_le upper⟩)).symm)

end Refresh
end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native refresh records retained by the selected history

A refresh reads its selected demands and terms from its own level. The
successor contributes six incidence pointers and the packed graph itself.
The old header supplies the traversal arena and its frame stride.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshPayloadHistory

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh DescriptorSpace
open PortRefresh PortRefresh.Allocation SourceTransport
set_option maxHeartbeats 1600000

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (L : Layout) (i n : ℕ) (X : State S.portExponent (S.portExponent+g))
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) choice
local notation "s" => RefreshBlockPlan.shape B
local notation "start" => arrayBase L i
local notation "P" => plan X (S.degreeExponent 0) (LevelRecipe.Shape.dH s) (LevelRecipe.Shape.ties s) (LevelRecipe.Shape.stride s) start

variable {B L i n X choice}

/-- On a native block layout the selected records survive every later write
that agrees on the completed level and the successor's graph cells. -/
theorem Data.transfer {m out : Memory w} (data : Data B L i n X choice m)
    {base positions blocks : ℕ} (layout : L = BlockProgram.layout B base positions blocks)
    (live : i+1 < L.levels) (size : X.positions ≤ positions) (room : endAddress L < 2^w)
    (same : Agree (SelectedPayloadHistory.Cells L i) m out) : Data B L i n X choice out := by
  let cur : Fin L.levels := ⟨i,by omega⟩
  let nxt : Fin L.levels := ⟨i+1,live⟩
  have endpoint := (BlockLevelFit.refresh B base positions blocks cur layout X size room).1
  change BlockLevelFit.Endpoint w L i 0
    (plan X (S.degreeExponent 0) (s).dH (s).ties (s).stride (start+0*tableWords L)).stop at endpoint
  simp only [Nat.zero_mul,Nat.add_zero] at endpoint
  have before : (P).supply ≤ (P).stop := by
    unfold Plan.stop Plan.next Plan.reverseSlot Plan.targetPort
    omega
  have fields : L.shape.scalarFields = 54 := layout ▸ rfl
  have tables : L.shape.tables = 6 := layout ▸ rfl
  have span : levelStart L i+60 < levelStart L (i+1) := by
    simp only [levelStart,Nat.succ_mul,levelWords,levelHeaderWords,fields,tables]
    omega
  have oldEnd : start ≤ levelStart L (i+1) := by
    simp only [arrayBase,incidenceStart,levelStart,Nat.succ_mul,levelWords]
    omega
  have lower : levelStart L i ≤ start := by unfold arrayBase incidenceStart; omega
  have oldSize : X.positions*2^S.portExponent ≤ slotCapacity L := by
    rw [layout]
    exact Nat.mul_le_mul size (le_max_left ..)
  have outputSize := dyadicRefreshNext_positions X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) choice
  have nextDegree : 2^(S.degreeExponent 0) ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j) (Finset.mem_univ 0)).trans
      (le_max_right ..)
  have newSize : (Y).positions*2^(S.degreeExponent 0) ≤ slotCapacity L := by
    rw [layout]; exact Nat.mul_le_mul (outputSize.le.trans size) nextDegree
  refine ⟨data.fits,SelectedPayloadHistory.refresh_stored data.stored le_rfl endpoint.word.le lower (before.trans endpoint.next) same,
    keep_incidence cur X room oldSize data.old ?_,keep_incidence nxt Y room newSize data.new ?_,
    keep_geometry data.geometry ?_ ?_⟩
  · intro x lo hi
    exact (same x (Or.inl ⟨(Nat.le_add_right ..).trans lo,hi.trans_le oldEnd⟩)).symm
  · intro x lo hi
    apply (same x (Or.inr ⟨?_,hi⟩)).symm
    exact (by unfold incidenceStart levelHeaderWords; dsimp [nxt]; omega : _ ≤ incidenceStart L nxt).trans lo
  · intro j hj
    exact (same _ (Or.inl ⟨Nat.le_add_right ..,(Nat.add_le_add_left hj _).trans_lt span⟩)).symm
  · intro c
    apply (same _ (Or.inr ⟨?_,?_⟩)).symm
    · rw [fields]; exact Nat.le_add_right ..
    · unfold arrayBase incidenceStart levelHeaderWords
      rw [fields,tables]; have := c.isLt; omega

end CompressorRecords.RefreshPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGreedyVisitWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Six consecutive native visits that compute the shrinking directory

The tag projection and zero publication precede the color directory. Both
offset visits begin in the post-memory of the color reader. Each packet keeps
its exact native program, public parameters, cursor interval and choice tapes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyVisit

open BurstRAM PrivateRAM Compression BlockPlanner PhaseRecipe Greedy GreedyArena
open scoped Fin.CommRing

variable {w a g z : ℕ} {X : GreedyArena.ShrinkingState a g} {T : IncidenceDirectory w}
  {m : Memory w} (r : GreedyArena.Run X T z m)

/-- Concrete public operands of the installed worker, obtained from the greedy arena and its
incidence tables. -/
def params (shape : DescriptorSpace.Shape) (step : ℕ) (origin : Expr) (j : Stage) :
    Fin (visit shape step a origin j).worker.params → Word w :=
  match j with
  | .extract | .zero => project (X := X) (T := T) (z := z)
  | .colorPrepare => Relocated.publicWords (2^a) (L r) (colorTables T z (n (X := X)) a)
  | .colorRead | .tagRead => Fin.elim0
  | .tagPrepare => Relocated.publicWords (2^a) (K r) (tagTables T z (n (X := X)) a)

end CompressorRecords.GreedyVisit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedChildDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The seven child-scan operands at a selected level

The child decoder reads its old-level directory in one contiguous block
at scalar 14. The following six scalar words come from the pass metadata
packet. Its first word is the carried DFS base, supplied at traversal by
the chronological directory history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedChildDirectory

open BurstRAM Compression DescriptorSpace PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open BlockPlanner Schedule
open scoped Fin.CommRing

variable {w a g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (L : Layout) (i n : ℕ) (X : State a g) (m : Memory w)

local notation "head" => levelStart L i

variable {B L i n X m} {out : Memory w}

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildScan (field_address)

/-- Term, map, and later live scheduler writes preserve the child operands
when they preserve these seven actual cells. -/
theorem Stored.keep (d : Stored B L i n X m)
    (same : ∀ x, head+14 ≤ x → x ≤ head+20 → out x = m x) : Stored B L i n X out :=
  ⟨d.room,d.wide,fun older base => directory_retain
    (d.bank older ((same _ le_rfl (by omega)).symm.trans base)) d.room same⟩

theorem Stored.transfer (d : Stored B L i n X m)
    (same : SourceTransport.Agree (SelectedPayloadHistory.Cells L i) m out) : Stored B L i n X out := by
  apply d.keep
  intro x lo hi
  have edge : levelStart L (i+1) = head+levelWords L := by
    simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
  exact (same x (Or.inl ⟨by omega,by have := d.wide; omega⟩)).symm

end CompressorRecords.SelectedChildDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkAllocatedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Separate AB, surviving-width and ordered-slot tables in the physical block

The block calendar builds the AB intersections before its four surviving
role scans. Each table has its own advised base address. The incidence
directory, endpoint lists, and both kinds of interval descriptors are
readable in the same final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open BurstRAM PhaseRecipe ShrinkSliceSweep ShrinkBlockInputs SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ) (sel : SelectedScore.Selection B X)
variable (term stride abs : Word w) (T : IncidenceDirectory w) (start : ℕ)

local notation "role" => SelectedArena.roleBase X term stride
local notation "keepEnd" => SelectedFinish.stop X term stride

theorem old_bounds :
    term.val+motifCount X*stride.val ≤ keepEnd ∧ role+4*absoluteCount X ≤ keepEnd ∧
      SelectedArena.origin X term stride+2 < keepEnd := by
  have hc : motifCount X = SelectedArena.motifs X :=
    ((Fintype.card_congr (ShrinkMotifOrder.stateNumber X)).trans (Fintype.card_fin _)).symm
  unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart
    SelectedArena.endAddr SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin
  rw [hc]
  unfold absoluteCount
  omega

/-- The requested width-table base is used exactly when the preceding
resident fields fit below it. -/
theorem width_at_eq (width : ℕ) (low : keepEnd ≤ width) : widthBase X term.val stride.val role width = width := by
  have h := old_bounds i X term stride
  unfold widthBase
  rw [max_eq_right (h.2.1.trans low),max_eq_right (h.1.trans low)]

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkOldHalfAddresses
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Slots.incidentBaseEquiv_val _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Stored old half-wires at the four shrink demand endpoints

At A and B each demand coordinate uses the old wire and bit selected by
the common bundle ordering. At C and D it uses the original unsplit wire.
The incoming pointer is at the actual target and its incoming slot. All
four reads allow arbitrary independent child half-wire assignments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkOldHalves

open Compression Compression.PackingData LocalHistory NodeArguments BurstRAM DFS
open scoped Fin.CommRing

variable {a g w endAddr : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData


variable (layout : Bool)

variable {A : Arena} {nodes : X.network.Site → ℕ} {priv : Word w → Word w}

theorem read_C (m : (P).Motif)
    {x : (P).PlacedHalf X.packingWidth layout ((P).placement layout ((P).C m))}
    (h : PlacedPackets X layout A nodes priv _ x endAddr) (i : Fin (X.packingWidth m.1)) :
    priv ((address X A nodes m.1 (cDirection X m) + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w ((P).localCWord X.packingWidth layout m x i) := by
  by_cases thick : (P).thick (sourcePosition m.1)
  · simp [cDirection, localCWord, thick]
    simpa only [Nat.cast_add, halfWord, position] using
      read_placed X layout h m.1 true (by simp [C,thick,position]) i
  · simp [cDirection, localCWord, thick]
    simpa only [Nat.cast_add, halfWord, position] using
      read_placed X layout h m.1 false (by simp [C,thick,position]) i

end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPhysicalSourceBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical extents of a shrinking level's resident sources

Both the input and successor incidence banks fit the descriptor's slot
capacity. The selected term rows end before the AB table. The surviving
and ordered slot tables, and both resident directories, lie before the next
level header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkResidentSources

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.ShrinkBlockInputs ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks cur : ℕ)

local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "cut" => tableBase lay cur (0 : Fin 6)
local notation "first" => tableBase lay cur (1 : Fin 6)

variable (round : ℕ)

variable {B i X base positions blocks cur}
local notation "T" => packedIncidence lay w cur (DemandRAM.oldCount X)
local notation "Z" => ShrinkInput.plan X cut

/-- The three occupied incidence columns, the preliminary placement and the
classifier's rows and ranks all precede table one. A frame from the end of the
level header through that table boundary retains the old map-call inputs. -/
theorem Bounds.oldTables (h : Bounds B i X base positions blocks cur)
    {before out : Memory w} (old : ShrinkCallHeader.OldTables X before T cut)
    (frame : ∀ x, incidenceStart lay cur ≤ x → x < first → out x = before x) :
    ShrinkCallHeader.OldTables X out T cut := by
  let level : Fin (lay).levels := ⟨cur, (Nat.lt_succ_self _).trans h.nextLive⟩
  let n := DemandRAM.oldCount X
  have incRoom : incidenceStart lay cur + 6 * n < 2 ^ w :=
    packed_incidence_room lay h.room level h.oldCapacity
  have incEnd : incidenceStart lay cur + 6 * n ≤ cut := by
    have size := Nat.mul_le_mul_left 6 h.oldCapacity
    change incidenceStart lay cur + 6 * n ≤
      incidenceStart lay cur + 6 * slotCapacity lay + 0 * tableWords lay
    simpa only [Nat.zero_mul, Nat.add_zero] using Nat.add_le_add_left size _
  have range (c : Fin 6) :
      incidenceStart lay cur ≤ ((T).column c).val ∧
      ((T).column c).val + n ≤ incidenceStart lay cur + 6 * n := by
    rw [packed_column]
    have bound := Nat.mul_le_mul_right n c.isLt
    rw [Nat.succ_mul] at bound
    have fit : incidenceStart lay cur + c.val * n < 2 ^ w := by omega
    change incidenceStart lay cur ≤ (incidenceStart lay cur + c.val * n) % (2 ^ w) ∧
      (incidenceStart lay cur + c.val * n) % (2 ^ w) + n ≤ _
    rw [Nat.mod_eq_of_lt fit]
    exact ⟨Nat.le_add_right .., by omega⟩
  obtain ⟨placement, rank, widthEnd, inputEnd⟩ := ShrinkInput.range_bounds X cut
  have rankRoom : (Z).stop < 2 ^ w := by
    have room := h.termRoom
    unfold ShrinkInput.termEnd at room
    exact inputEnd.trans_lt (by omega)
  have start : incidenceStart lay cur ≤ cut := (Nat.le_add_right ..).trans incEnd
  have last : cut ≤ first := (placement.trans (rank.trans (widthEnd.trans inputEnd))).trans h.fresh
  apply old.transfer rankRoom (fun c ↦ ((range (c.natAdd 3)).2.trans_lt incRoom).le)
    (D := fun x ↦ incidenceStart lay cur ≤ x ∧ x < first) (fun x hx ↦ (frame x hx.1 hx.2).symm)
  · intro c z lo hi
    exact ⟨(range (c.natAdd 3)).1.trans lo, hi.trans_le ((range (c.natAdd 3)).2.trans
      (incEnd.trans last))⟩
  · intro z lo hi
    exact ⟨start.trans (placement.trans (rank.trans lo)), hi.trans_le (inputEnd.trans h.fresh)⟩
  · intro z lo hi
    exact ⟨start.trans (placement.trans lo), hi.trans_le (widthEnd.trans (inputEnd.trans h.fresh))⟩

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkReadbackTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shrinking slice readbacks after later memory writes

The AB endpoint lists, surviving interval descriptors and sparse subdivision
widths lie below the ordered-slot workspace. A subsequent pass that preserves those addresses can read them in its own
terminal memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression Compression.PackingData ShrinkBlockInputs ShrinkSliceSweep SlotLevel ShrinkSlots
open Compression.ShrinkMotif MotifBlocks MotifGrid
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (term stride : Word w)

local notation "sitesOrd" => Shrink.packedIndex (a := a i) (g := g) X.baseIndex
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

variable {B i X sel term stride}

/-- Transfer every AB frame and its two endpoint lists through a memory
frame covering the full bundle rectangle. -/
theorem abFields_transfer_interval {T : IncidenceDirectory w} {start first limit : ℕ} {before post : Memory w}
    (h : ABFields i X first before) {termStride : ℕ} (termRoom : ShrinkInput.termEnd X start termStride < 2^w)
    (fresh : ShrinkInput.stop X start ≤ first)
    (endBefore : first+(ShrinkInput.plan X start).B*IndexedStarts.capacity ns nt ≤ limit)
    (fitsLimit : limit < 2^w) (frame : ∀ x, first ≤ x → x < limit → post x = before x) : ABFields i X first post := by
  let layout := BlockSlices.ab_layout i X T start termRoom fresh (endBefore.trans_lt fitsLimit)
  intro bundle
  let ix := BundleLists.portIndex sitesOrd bundle
  let oldRow := ShrinkSliceArrays.thickWidths X.packingData X.shrinkOrder X.packingWidth bundle
  let newRow := ShrinkSliceArrays.abWidths X.packingData X.shrinkNumber X.packingWidth bundle
  have olen : oldRow.length = ns := List.length_ofFn
  have nlen : newRow.length = nt := List.length_ofFn
  apply (h bundle).transfer (input := ShrinkABSliceTable.columns (ShrinkInput.thickBank X T start)
    (ShrinkInput.piecesBank X T start) ix.val)
  · change IndexedStarts.Space _ _ oldRow.length newRow.length
    rw [olen,nlen]
    exact ShrinkABSliceTable.space layout ix
  · intro x hbase hx
    change x < (ShrinkABSliceTable.bank first ns nt ix.val : Word w).val+IndexedStarts.capacity oldRow.length newRow.length at hx
    have baseEq := ShrinkABSliceTable.bank_val layout ix
    change (ShrinkABSliceTable.bank first ns nt ix.val : Word w).val ≤ x at hbase
    rw [baseEq] at hbase
    rw [olen,nlen,baseEq] at hx
    have hi := Nat.mul_le_mul_right (IndexedStarts.capacity ns nt) ix.isLt
    rw [Nat.succ_mul] at hi
    change ix.val*IndexedStarts.capacity ns nt+IndexedStarts.capacity ns nt ≤
      (ShrinkInput.plan X start).B*IndexedStarts.capacity ns nt at hi
    exact frame x (by omega) (by omega)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentFinal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resident directories in the memory after publication of all six heads -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentRun

open BurstRAM Compression ShrinkResidentLayout ShrinkHistoryRows ShrinkResidentsPlan
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (first level : ℕ) (side : Bool)
local notation "L" => layout X first

/-- Every public count and ordered-ID read used by a local handler falls
inside the resident data allocation, including when several fields share one owner. -/
theorem directory_addresses (maps : Bool) (fit : (L).endAddr < 2^w) :
    let p := outputBank (w:=w) X first maps
    (∀ v, let x := (p 3).val+((packedOrder X).entries.symm v).val
      first≤x ∧ x<(L).endAddr) ∧
    (∀ v (j : Fin (residents (ShrinkResidentDirectory.oldOrder X maps) (ShrinkResidentDirectory.place X maps side) v).length),
      let x := (p 5).val+((packedOrder X).entries.symm v).val*(p 4).val+j.val
      first≤x ∧ x<(L).endAddr) := by
  dsimp only
  let p := outputBank (w:=w) X first maps
  obtain ⟨_,_,_,hn,hc,hcap,hr⟩ := ShrinkResidentLayout.frame X first maps fit
  change (p 2).val=(L).sites at hn
  change (p 3).val=(L).counts maps at hc
  change (p 4).val=rowCapacity a maps at hcap
  change (p 5).val=(L).rows maps at hr
  obtain ⟨lo,own,cnt,upper⟩ := (L).ranges maps
  change first ≤ (L).owner maps at lo
  have fits (v) : ((packedOrder X).entries.symm v).val < (L).sites := ((packedOrder X).entries.symm v).isLt
  constructor
  · intro v
    let addr := (p 3).val + ((packedOrder X).entries.symm v).val
    have range : first≤addr ∧ addr<(L).endAddr := by dsimp only [addr]; rw [hc]; have := fits v; omega
    exact range
  · intro v j
    let row := ((packedOrder X).entries.symm v).val
    let addr := (p 5).val+row*(p 4).val+j.val
    have rowSize := Nat.mul_le_mul_right (rowCapacity a maps) (fits v)
    change (row+1)*rowCapacity a maps ≤ (L).sites*rowCapacity a maps at rowSize
    rw [Nat.succ_mul,← size_eq_rows X first maps] at rowSize
    have col := j.isLt.trans_le (fiber_bound X side maps v)
    have range : first≤addr ∧ addr<(L).endAddr := by dsimp only [addr]; rw [hr,hcap]; omega
    exact range

/-- Counts and ordered resident IDs depend only on the allocated data rectangle. -/
theorem transfer (maps : Bool) {m m' : Memory w}
    (dir : Directory (ShrinkResidentDirectory.oldOrder X maps) (packedOrder X)
      (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) m)
    (fit : (L).endAddr < 2^w) (keep : ∀ x, first≤x → x<(L).endAddr → m' x=m x) :
    Directory (ShrinkResidentDirectory.oldOrder X maps) (packedOrder X)
      (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) m' := by
  obtain ⟨counts,ids⟩ := directory_addresses X first side maps fit
  constructor
  · intro v
    rw [keep _ (counts v).1 (counts v).2]; exact dir.count v
  · intro v j
    rw [keep _ (ids v j).1 (ids v j).2]; exact dir.idAt v j

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentHeaderWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological retention of a shrinking level's resident header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkResidentHeaders

open BurstRAM Compression CompressorRecords DescriptorSpace BlockPlanner SourceOnline ShrinkSlots
open SourceTransport ShrinkBlockInputs Schedule
open scoped Fin.CommRing

variable {K : Type*} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates)
variable (i : Fin S.steps) {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (sel : SelectedScore.Selection B X) (base : Word w) (positions blocks cur n : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "here" => levelStart L cur
local notation "next" => levelStart L (cur + 1)

variable {B i X sel base positions blocks cur n}
variable {m out : Memory w}

private noncomputable local instance instDecidableEqBase_rdf3410_1 : DecidableEq X.Base := Classical.decEq _
theorem head_cast (h j : ℕ) (fit : h + j < 2 ^ w) :
    (((h : Word w) + (j : Word w))).val = h + j := by
  rw [← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt fit]

theorem before_next : here + 66 ≤ next := by
  have sz : levelHeaderWords L = 66 := rfl
  simp only [levelStart, Nat.succ_mul, levelWords, sz]
  omega

open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalHeaders (HeadBank.keep_pointers)

/-- Transport the parser's old-header readbacks and all successor pointer
words from the producer snapshot along the actual selected history frame. -/
theorem Words.transfer (p : Words B i X sel base positions blocks cur n m)
    (same : Agree (SelectedPayloadHistory.Cells L cur) m out) :
    Words B i X sel base positions blocks cur n out := by
  have gap : here + 66 ≤ next := before_next
  have natAt (j : ℕ) (small : j < 66) : out (here + j) = m (here + j) :=
    (same _ (.inl ⟨Nat.le_add_right .., by omega⟩)).symm
  have takeWord (j : ℕ) (small : j < 66) (v : Word w)
      (word : m ((here : Word w) + (j : Word w)).val = v) :
      out ((here : Word w) + (j : Word w)).val = v := by
    have room := p.oldRoom
    rw [head_cast (here) j (by omega)] at *
    exact (natAt j small).trans word
  have kept := p.level
  refine ⟨?_, (natAt 17 (by decide)).trans p.length,
    fun j ↦ (natAt _ (by have := j.isLt; omega)).trans (p.residentHeads j), ?_, ?_,
    p.oldRoom, p.nextRoom⟩
  · rw [natAt 14 (by decide)]
    exact ⟨takeWord 0 (by decide) _ kept.vertices, takeWord 1 (by decide) _ kept.degree,
      takeWord 2 (by decide) _ kept.lanes, takeWord 3 (by decide) _ kept.residual,
      takeWord 14 (by decide) _ kept.oldLayer, takeWord 15 (by decide) _ kept.rowStride,
      takeWord 36 (by decide) _ kept.termHead, takeWord 37 (by decide) _ kept.termStride,
      takeWord 38 (by decide) _ kept.layout, takeWord 43 (by decide) _ kept.abBank,
      takeWord 44 (by decide) _ kept.owner, takeWord 45 (by decide) _ kept.rankHead,
      takeWord 46 (by decide) _ kept.ids, takeWord 47 (by decide) _ kept.demandHead,
      takeWord 57 (by decide) _ kept.actualOut, takeWord 58 (by decide) _ kept.actualIn,
      takeWord 59 (by decide) _ kept.width⟩
  · exact ⟨(natAt 39 (by decide)).trans p.supply.absolute,
      (natAt 40 (by decide)).trans p.supply.successor,
      (natAt 41 (by decide)).trans p.supply.inverse,
      (natAt 42 (by decide)).trans p.supply.interval⟩
  · apply HeadBank.keep_pointers p.successor
    intro j lo hi
    apply (same _ (.inr ?_)).symm
    exact ⟨Nat.add_le_add_left lo _, (Nat.add_lt_add_left hi _).trans_le (Nat.le_add_right ..)⟩

end PairSimulation.ShrinkResidentHeaders

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCompiledResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resident data from the two compiled compressor passes

The selected origin fixes the input state and the type of its choice.
A shrink stores its term, ranking and slot tables together with the
published party header words. A refresh stores its demand and term records,
input and output incidence, and traversal geometry. The chronological
level gives the addresses at which later site workers read these records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CompiledResident

open BurstRAM Compression DescriptorSpace PairSimulation PairSimulation.LocalHistory
open SelectedPayloadHistory
open scoped Fin.CommRing

variable {w : ℕ} {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable (workspace : Word w) (positions blocks n : ℕ)

theorem shrink_payload (cur : ℕ) (i : Fin S.steps) {g : ℕ}
    (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
    (sel : SelectedScore.Selection B X) (bits : List Bool) (m : Memory w) :
    payload B f hf workspace positions blocks n cur ⟨_,_,_,_,X,_,.shrink i rfl X,sel,bits⟩ m ↔
      ShrinkPayload B workspace positions blocks n cur i X sel m := Iff.rfl

theorem refresh_payload (cur : ℕ) {g : ℕ} (X : State S.portExponent (S.portExponent+g))
    (choice : Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
      (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (bits : List Bool) (m : Memory w) :
    payload B f hf workspace positions blocks n cur ⟨_,_,_,_,X,_,.refresh X,choice,bits⟩ m ↔
      RefreshPayload B workspace positions blocks n cur X choice m := Iff.rfl

end CompressorRecords.CompiledResident

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixLevelScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform size bounds along partial descriptor runs

The next graph is determined by the current selected term. Its width bound
holds as soon as that term has been chosen, even when a later selector has
no admissible terms. The remaining calendar length pays for the growth of
the field widths at every such boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds CursorNetwork Filter

variable {R : Type*} [CommRing R] {a g b l : ℕ} {X : State a g}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f}

theorem execute (T : ℕ) {lanes : ℕ} (h : T * S.laneBits ≤ lanes)
    (X : State (S.degreeExponent 0) lanes) {P M : ℕ} (positions : X.positions ≤ P)
    (width : B.growthConstant ^ T * (X.maxWireWidth + 1) ≤ M) :
    Within P M (B.execute f hf T h X) := by
  have bounded := (Procedure.repeat_recordBounds (B.recordBounds f hf) _ T lanes
    (Nat.add_sub_of_le h).symm X).1
  apply of_calendar (B.execute f hf T h X) (executeOrigins B f hf T h X) (B.records f hf T h X)
    (C := B.recordLimit) (le_max_left 1 _) bounded _ (ExecutionCalendar.execute_follows T h X)
    positions
  have count : (ExecutionCalendar.blocks S.steps T).length = (S.steps + 1) * T := by
    simp [ExecutionCalendar.blocks, ExecutionCalendar.oneBlock, Nat.mul_comm]
  rw [count, pow_mul]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right 2 _) T)).trans width

end CompressorRecords.PrefixLevelScale

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_NativeScale
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical descriptor passes for the formula graph at the sparse volume scale -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords CursorBounds DyadicBudget Filter
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

theorem within (f : B.Entry → R) (hf : B.IsSolution f) {s : ℕ} (hs : 1 ≤ s) :
    PrefixLevelScale.Within (source B s).positions (scale B s)
      (B.execute f hf s (lanes_fit B s) (source B s)) := by
  let u := stepSize B*s
  have pos : 1 ≤ u := Nat.mul_pos (step_pos B) hs
  have width := (source_shape B s).2
  apply PrefixLevelScale.execute s (lanes_fit B s) _ le_rfl
  have w : (source B s).maxWireWidth+1 ≤ 2^(u+3) := by
      change (source B s).maxWireWidth ≤ 2^(u+2) at width
      rw [show u+3=u+2+1 by omega,pow_succ]
      have := Nat.two_pow_pos (u+2)
      omega
  apply (Nat.mul_le_mul (growth B s) w).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by change u+(u+3) ≤ 16*u; omega)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_EntryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical initialization of the formula scheduler on a binary address -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace BurstRAM CursorBounds DyadicBudget
open IntegerMultiplication Code Carry Staff Strip CNFNetwork.InitialIncidence
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (schedulerMemory)
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.InitialIncidence (chooseEq)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open scoped Classical Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The grid index is supplied in unary and the random access address in
binary. One uniform polynomial-time tape program returns the exact native
word in the formula scheduler's starting memory. -/
theorem entry_program :
    ∃ read : MemoryQuery → Bits.Word, Poly read ∧ ∀ q,
      let s := q.1.length
      let u := stepSize B*s
      let n := scale B s
      Bits.value (read q) = (entryMemory B (3*u) u n s (wordBits 1 n) (Bits.value q.2)).val := by
  let ρ := memoryRegime
  let s (q : MemoryQuery) := q.1.length
  let u (q : MemoryQuery) := stepSize B*s q
  let g (q : MemoryQuery) := 3*u q
  let n (q : MemoryQuery) := scale B (s q)
  let w (q : MemoryQuery) := wordBits 1 (n q)
  let x (q : MemoryQuery) := Bits.value q.2
  let ar := Schedule.arity (BlockProgram.script B).catalog
  let D := S.degreeExponent 0
  let L (q : MemoryQuery) := BlockProgram.layout B 0 (source B (s q)).positions (s q)
  let nat := fun t => Figure.natural (r:=ρ) t
  have sz : Realizes ρ s := by
    change Poly (fun q : MemoryQuery => tally q.1.length)
    simpa only [recover_tally] using (Easy.fst (X:=Tally) (Y:=Bits.Word)).poly
  have un : Realizes ρ u := (Realizes.fix (stepSize B)).times sz
  have gn : Realizes ρ g := (Realizes.fix 3).times un
  have nn : Figure ρ n := (nat 2).repeated ((Realizes.fix 16).times un)
  let width := ((Realizes.fix 1).times nn.short_log).plus (Realizes.fix 10)
  have wn : Realizes ρ w := by
    convert (((width.times width).times width).times width) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    dsimp [w,CursorBounds.wordBits,addressBits,BurstRAM.addressWidth]
    ring
  let modsize := (nat 2).repeated wn
  have addr : Figure ρ x := ⟨Prod.snd,Easy.snd.poly,fun _ => rfl⟩
  have P : Figure ρ (fun q => (source B (s q)).positions) := by
    convert (((nat 8).multiplied (Figure.of_spoken un)).added (nat 4)).multiplied ((nat 2).repeated gn) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact (source_shape B (s q)).1
  have slots := P.multiplied (nat (slotDegree S))
  have arraySize : Figure ρ (fun q => tableWords (L q)) := slots.multiplied (nat (BlockProgram.fieldCount B))
  have stride : Figure ρ (fun q => levelWords (L q)) :=
    ((nat 66).added ((nat 6).multiplied slots)).added ((nat 6).multiplied arraySize)
  have levels : Figure ρ (fun q => (L q).levels) := (nat 1).added ((nat (S.steps+1)).multiplied (Figure.of_spoken sz))
  have rows : Figure ρ (fun q => directoryRows (L q)) := by
    convert (nat (BlockProgram.initial B).length).added
      ((Figure.of_spoken sz).multiplied (nat (BlockProgram.block B).length)) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact LevelFields.tight_rows ..
  have head : Figure ρ (fun q => levelStart (L q) 0) := by
    convert (nat (9+(ar+1)+1)).added (rows.multiplied (nat (ar+3))) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    simp only [levelStart,Nat.zero_mul,Nat.add_zero]
    rfl
  have start : Figure ρ (fun q => incidenceStart (L q) 0) := head.added (nat 66)
  have arrays : Figure ρ (fun q => arrayBase (L q) 0) := start.added ((nat 6).multiplied slots)
  have arena : Figure ρ (fun q => endAddress (L q)) := by
    convert head.added (levels.multiplied stride) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    simp only [endAddress,levelStart,Nat.zero_mul,Nat.add_zero]
  let tag := Schedule.Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size
  let old (q : MemoryQuery) := schedulerMemory ar (directoryRows (L q)) (levelWords (L q)) (LiveStageLink.tagWord (w q) tag)
  have bank := selectField (ρ:=ρ) (f:=fun c _ => bankNumber ar c) (fun q => Fin.ofNat 6 (x q))
    (addr.modded (nat 6)) (fun c => nat _)
  have inherited : Figure ρ (fun q => (old q (x q)).val) := by
    let setup := chooseEq addr (nat 6) (nat tag.val) (chooseEq addr (nat 7) (nat 4)
      (chooseEq addr (nat 8) rows (chooseEq addr (nat (10+ar)) stride (nat 0))))
    convert (bank.variant setup (addr.compare_ (nat 6))).modded modsize using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    dsimp only [old,schedulerMemory]
    split_ifs <;> first | rw [bank_values]; rfl | rfl
  exact level_program D gn un wn nn addr old inherited head start arena levels (nat 54) arrays arraySize

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ExternalMemoryProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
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

attribute [local irreducible] entryMemory scale

set_option maxHeartbeats 1200000 in
/-- The descriptor's actual external memory is available by a polynomial
tape callback after any sequence of writes. The width is read from the
address and the grid index selects the initial contents. -/
theorem descriptor_memory_program {k : Type} [Field k] {S : VPVNP.Compression.BlockSchedule k} (B : S.Templates) :
    ∃ read : (Tally × Bits.Word) × WriteBytes → Bits.Word, Poly read ∧ ∀ (s : ℕ),
      let u := DyadicBudget.stepSize B*s
      let n := scale B s
      let w := VPVNP.CursorBounds.wordBits 1 n
      let base := entryMemory B (3*u) u n s w
      ∀ (log : List (_root_.OAI.Computability.VPVNP.BurstRAM.Word w × _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),
        read ((tally s,wordBits a),writes log) = wordBits (memory base log a.val) := by
  obtain ⟨base,program,spec⟩ := entry_program B
  let fallback (q : Tally × Bits.Word) := Bits.resize (ruler q.2,base q)
  have cost : Poly fallback :=
    (((Easy.ruler Easy.snd).poly.pair program).compose (Bits.easy_resize Easy.identity).poly)
  refine ⟨fun q => lookup ((q.1.2,q.2),fallback q.1),
    ((((Easy.fst.compose Easy.snd).pair Easy.snd).poly.pair (Easy.fst.poly.compose cost)).compose lookup_poly),?_⟩
  intro s u n w m log a
  have val := spec (tally s,wordBits a)
  dsimp only at val
  rw [tally_length,value_native] at val
  have width : ruler (wordBits a) = tally w := by rw [← recover_tally (ruler _),ruler_length,length_wordBits]
  have initial : fallback (tally s,wordBits a) = wordBits (m a.val) := by
    change Bits.resize (ruler (wordBits a),base (tally s,wordBits a)) = _
    rw [width]
    exact resize_native (base (tally s,wordBits a)) (m a.val) val
  change lookup ((wordBits a,writes log),fallback (tally s,wordBits a)) = _
  rw [initial,lookup_spec]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DescriptorProgram
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The sparse formula descriptor program on the variable-count decision tapes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords BurstRAM
open DyadicBudget
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

theorem clocks :
    let s (q : Tally) := index (4*stepSize B) q.length
    let n (q : Tally) := scale B (s q)
    Realizes regime_p0 s ∧ Realizes regime_p0 (fun q => n q+24) ∧ Realizes regime_p0 (fun q => CursorBounds.wordBits 1 (n q)) := by
  intro s n
  let b := 4*stepSize B
  have ix : Realizes regime_p0 s := CNFNetwork.SyntaxProgram.index_program b
  have un := (Realizes.fix (stepSize B)).times ix
  have number : Figure regime_p0 n := (Figure.natural 2).repeated ((Realizes.fix 16).times un)
  have volume : Dom regime_p0.scale (fun q => q.length) := (Dom.base _).mono fun q => (duration q).le
  have sizeN : Dom regime_p0.scale n := by
    refine ((((Dom.const _ (2^b)).mul (volume.add (Dom.const _ 1))).pow 4)).mono ?_
    intro q
    by_cases h : 1 < q.length
    · exact (scale_polynomial B h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)
    have small : q.length=0 ∨ q.length=1 := by omega
    rcases small with e|e <;> simp [n,s,e,index,scale] <;> apply Nat.succ_le_of_lt <;> positivity
  have W := ((Realizes.fix 1).times number.short_log).plus (Realizes.fix 10)
  refine ⟨ix,(number.pay sizeN).plus (Realizes.fix 24),?_⟩
  convert (((W.times W).times W).times W) using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  dsimp only [CursorBounds.wordBits,CursorBounds.addressBits,BurstRAM.addressWidth]
  ring

attribute [local irreducible] BlockProgram.script OnlineWorkspace.table entryMemory scale

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The terminal directory on the sparse-volume grid -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open BurstRAM CursorBounds DyadicBudget DescriptorSpace PairSimulation
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (source_shape)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script source scale

/-- All earlier level headers use the same polynomially bounded base and stride.
The full allocation also gives a unary cap for reading child identifiers. -/
theorem layout_sizes :
    let s (q : Tally) := index (4*stepSize B) q.length
    let L (q : Tally) := BlockProgram.layout B 0 (source B (s q)).positions (s q)
    Realizes regime_p2 (fun q => (source B (s q)).positions) ∧
      Realizes regime_p2 (fun q => levelsBase (L q)) ∧ Realizes regime_p2 (fun q => levelWords (L q)) ∧
      Realizes regime_p2 (fun q => endAddress (L q)) := by
  intro s L
  let u (q : Tally) := stepSize B*s q
  obtain ⟨ix,fuel,_⟩ := clocks B
  let nat := fun t => Figure.natural (r:=regime_p2) t
  have un : Realizes regime_p2 u := (Realizes.fix (stepSize B)).times ix
  have P : Figure regime_p2 (fun q => (source B (s q)).positions) := by
    convert (((nat 8).multiplied (Figure.of_spoken un)).added (nat 4)).multiplied
      ((nat 2).repeated ((Realizes.fix 3).times un)) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact (source_shape B (s q)).1
  have full : Dom regime_p2.scale (fun q => (source B (s q)).positions) := by
    apply ((diameter _ fuel).add (Dom.const _ 4)).mono
    intro q
    by_cases hs : 1 ≤ s q
    · have le := source_positions B hs
      change _ ≤ scale B (s q)+24+4
      omega
    · have z : s q=0 := by omega
      rw [(source_shape B _).1,z]
      simp
  let P₀ := P.pay full
  let ar := Schedule.arity (BlockProgram.script B).catalog
  let slots := P₀.times (Realizes.fix (slotDegree S))
  have stride : Realizes regime_p2 (fun q => levelWords (L q)) :=
    ((Realizes.fix 66).plus ((Realizes.fix 6).times slots)).plus
      ((Realizes.fix 6).times (slots.times (Realizes.fix (BlockProgram.fieldCount B))))
  have rows : Realizes regime_p2 (fun q => directoryRows (L q)) := by
    convert (Realizes.fix (BlockProgram.initial B).length).plus
      (ix.times (Realizes.fix (BlockProgram.block B).length)) using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact LevelFields.tight_rows ..
  have head : Realizes regime_p2 (fun q => levelsBase (L q)) :=
    (Realizes.fix (9+(ar+1)+1)).plus (rows.times (Realizes.fix (ar+3)))
  have levels : Realizes regime_p2 (fun q => (L q).levels) :=
    (Realizes.fix 1).plus ((Realizes.fix (S.steps+1)).times ix)
  exact ⟨P₀,head,stride,head.plus (levels.times stride)⟩

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing addresses in any selected chronological pass -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression CompressorRecords
open DyadicBudget BurstRAM DescriptorSpace
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale

set_option maxHeartbeats 1200000 in
theorem historyHeader_poly : Poly (historyHeader B) := by
  obtain ⟨_,base,stride,_⟩ := layout_sizes B
  obtain ⟨_,_,width⟩ := clocks B
  have b : Realizes pointReg (fun q => levelsBase (gridLayout B q.1)) :=
    Easy.fst.poly.compose (show Poly (fun q => tally (levelsBase (gridLayout B q))) from base)
  have step : Realizes pointReg (fun q => levelWords (gridLayout B q.1)) :=
    Easy.fst.poly.compose (show Poly (fun q => tally (levelWords (gridLayout B q))) from stride)
  have i : Realizes pointReg (fun q => q.2.length) := by
    change Poly (fun q : Tally × Tally => tally q.2.length)
    simpa only [recover_tally] using (Easy.snd (X:=Tally) (Y:=Tally)).poly
  have w : Realizes pointReg (fun q => CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.1.length))) :=
    Easy.fst.poly.compose (show Poly (fun q : Tally => tally (CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.length)))) from width)
  have addr : Realizes pointReg (fun q => levelStart (gridLayout B q.1) q.2.length) := b.plus (i.times step)
  have bits : Poly (fun q : Tally × Tally => Bits.short (CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.1.length)))
      (levelStart (gridLayout B q.1) q.2.length)) := (Figure.of_spoken addr).write w
  convert bits using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  exact encoded_short _ _

theorem historyQuery_poly : Poly (historyQuery B) := by
  let X := (LogQuery × Tally) × Tally
  obtain ⟨ix,_,_⟩ := clocks B
  obtain ⟨_,_,_,size⟩ := layout_sizes B
  have volume : Poly (fun q : X => q.1.1.1) := by fun_prop
  have s := volume.compose (show Poly (fun q : Tally => tally (index (4*stepSize B) q.length)) from ix)
  have cap := volume.compose (show Poly (fun q : Tally => tally (endAddress (gridLayout B q))) from size)
  have head := (volume.pair (show Poly (fun q : X => q.1.2) by fun_prop)).compose (historyHeader_poly B)
  exact (((s.pair (show Poly (fun q : X => q.1.1.2) by fun_prop)).pair head).pair cap).pair Easy.snd.poly

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the input incidence and size of every selected pass -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DescriptorSpace DyadicBudget BurstRAM PairSimulation LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildScan (field_address)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

theorem within_levels {a g b l P M : ℕ} {X : State a g} (E : StateExecution R b l X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E) (z : E.Choices)
    (h : PrefixLevelScale.Within P M E) :
    ∀ v ∈ collectLevels B f hf E W r o z, v.input.positions ≤ P ∧ v.input.maxWireWidth ≤ M := by
  induction E with
  | done => simp [collectLevels]
  | more p next ih =>
    intro v member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨h.1,h.2.1⟩
    · exact ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) z.2 (h.2.2 z.1) v tail

theorem history_size {s : ℕ} (hs : 1 ≤ s)
    (z : (B.execute f hf s (lanes_fit B s) (source B s)).Choices)
    (v : SelectedLevel B f hf) (member : v ∈ executeLevels B f hf s (lanes_fit B s) (source B s) z) :
    v.input.positions ≤ (source B s).positions ∧ v.input.maxWireWidth ≤ scale B s :=
  within_levels _ _ _ _ z (within B f hf hs) v member

attribute [local irreducible] BlockProgram.script BlockProgram.layout

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The output states and private packets of retained descriptor passes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DyadicBudget PairSimulation LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

theorem outputs_within {a g b l P M : ℕ} {X : State a g} (E : StateExecution R b l X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E) (z : E.Choices)
    (h : PrefixLevelScale.Within P M E) :
    ∀ v ∈ collectLevels B f hf E W r o z, (v.pass.next v.term).positions ≤ P ∧
      (v.pass.next v.term).maxWireWidth ≤ M := by
  induction E with
  | done => simp [collectLevels]
  | more p next ih =>
    intro v member
    rcases List.mem_cons.mp member with rfl | tail
    · exact (h.2.2 z.1).current
    · exact ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) z.2 (h.2.2 z.1) v tail

theorem history_output_size {s : ℕ} (hs : 1 ≤ s)
    (z : (B.execute f hf s (lanes_fit B s) (source B s)).Choices)
    (v : SelectedLevel B f hf) (member : v ∈ executeLevels B f hf s (lanes_fit B s) (source B s) z) :
    (v.pass.next v.term).positions ≤ (source B s).positions ∧ (v.pass.next v.term).maxWireWidth ≤ scale B s :=
  outputs_within _ _ _ _ z (within B f hf hs) v member

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the width of a hidden shrinking field

A dense field identifier encodes a motif ordinal and one of four roles.
The reader looks up the motif's repetition count and the role's payload in
the layout opposite the surviving one. The resulting bit width is their
payload plus the selector bits for all repetitions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkHiddenWidth

open BurstRAM PrivateRAM CompressorRecords ShrinkSliceArrays NodeArguments.ChildScan
open scoped Fin.CommRing

variable {w p r k : ℕ}

variable {M : Machine w p r k} {pc : Fin 18 → Fin p} {reg : Fin 10 ↪ Fin r} {done : Fin p}

section Term

open Compression Compression.PackingData ShrinkSliceSweep Allocation SliceSchedule
open MotifBlocks MotifGrid MotifConversion MotifDemandPadding ShrinkMotif

variable {d c n N J nL : ℕ} {V H Tag L : Type}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (site : Site V Tag L ≃ Fin n)

local notation "count" => (n*d)*pieceCount d c
local notation "order" => ShrinkMotifOrder.number P cd site

variable (T : Allocation w ((n*d)*pieceCount d c) (Slots.oldBaseArcCount N J d c * nL))
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]
variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (old : Arc V H Tag L d c → ℕ) (choice : ∀ q : P.Motif, P.ShrinkChoice cd old F q)

/-- The term directory's chosen hidden width is precisely the native
readback for its corresponding dense ID. -/
theorem term_value_eq (m : Memory w) (terms : Terms P cd site T F old choice m)
    (allocation : T.Fits) (sel : T.selectors.val = F.selectorBits)
    (j : Fin count) (t : Fin 4) (id : Word w) (hid : id.val = j.val*4+t.val)
    (fit : P.termWidths F cd old choice ((order).symm j) (!T.layout) t < 2^w) :
    (supplyValue (supplyData (coordinate (T.layout.toNat : Word w) id) T.selectors 0)
      (rowBase (T.termBase : Word w) (T.termStride : Word w) id) m).val =
      P.termWidths F cd old choice ((order).symm j) (!T.layout) t := by
  have limit := T.term_stop allocation j
  have room : T.termStart j+10 ≤ 2^w :=
    limit.trans ((Nat.le_add_right .. : T.widthBase ≤ T.widthEnd).trans
      ((Nat.le_add_right .. : T.widthEnd ≤ T.last).trans allocation.room.le))
  apply value_eq m id T.selectors T.termBase T.termStride j.val T.layout t _ hid room _ fit
  have fields := terms j
  let i := supplyRoles.symm (!T.layout, t)
  have val := fields.2.2 i
  have rep := fields.2.1
  have hb : (Fin.ofNat (2^w) (T.termStart j)).val = T.termStart j :=
    (Fin.val_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  rw [hb, show i.val = (!T.layout).toNat*4+t.val from supplyRoles_index ..,
    show supplyRoles i = (!T.layout,t) from supplyRoles.apply_symm_apply _] at val
  rw [hb] at rep
  change (m (T.termStart j+2+((!T.layout).toNat*4+t.val))).val +
    (m (T.termStart j+1)).val * T.selectors.val = _
  rw [val,rep,sel]
  rfl

end Term
end PairSimulation.ShrinkHiddenWidth

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkRolePackedHidden
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking site's hidden arguments in the packed calendar

The compressor stores the count and identifier row for each owner. The same
level stores the selected term words and the five pointers used by the site's
hidden-field reader. A zero assignment supplies the parser with the exact
field lengths and identifiers for arbitrary later guesses.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkRole.PackedHidden

open BurstRAM Compression Compression.ShrinkMotif CompressorRecords DescriptorSpace
open ShrinkBlockInputs ShrinkSliceSweep ShrinkHistoryRows ShrinkHiddenGuess NetworkKernel
open scoped Fin.CommRing
set_option quotPrecheck false

variable {K : Type} [_root_.Field K] {S : BlockSchedule K} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
  (base : Word w) (positions blocks cur n : ℕ)

local notation "D" => BlockProgram.layout B base.val positions blocks
local notation "head" => levelStart D cur
local notation "tab" => (fun j : Fin 6 => tableBase D cur j)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "role" => SelectedArena.roleBase X term (10 : Word w)
local notation "side" => SelectedFinish.chosen B X sel
local notation "widths" => ShrinkHiddenRows.widths X B.shrink sel
local notation "L" => ShrinkResidentLayout.layout X (tab 5)
local notation "params" => (L).params (a i) false w
local notation "T" => ShrinkOutput.splitBank (b := b i) X B.shrink sel term 10 role (tab 2)
local notation "siteType" => MapResidentRows.Site X

/-- These words are obtained from the current level, the packed site ordinal,
and the argument frame at the actual vertex. -/
abbrev arguments (R : LeafArena.Regions) (v : siteType) : Args w :=
  ShrinkHiddenRows.args X T params v (ShrinkCallABI.hiddenBase R n) (n * n)

/-- The identifiers and lengths are independent of the guessed hidden values. -/
def zeroRows (v : siteType) : List Row :=
  ShrinkHiddenSlots.rows X side widths v (fun _ _ => ⟨0, Nat.two_pow_pos _⟩)

variable (R : LeafArena.Regions) (v : MapResidentRows.Site X)
local notation "arg" => arguments B i X sel base positions blocks cur n R v
local notation "seed" => zeroRows B i X sel v

/-- Inputs required by the physical hidden reader, for this exact packed site. -/
structure Facts (m : Memory w) : Prop where
  selectors : (arg).selectorBits = (B.shrink.selectorBits : Word w)
  rowStride : (arg).rowStride = ShrinkVertexImage.hiddenStride i
  headRoom : head + 38 < 2 ^ w
  headers : Header.Published arg head m
  countFit : (arg).countBase + (arg).owner < 2 ^ w
  count : (m ((arg).countBase + (arg).owner)).val = (seed).length
  valid : ValidRows arg m seed
  scratch : (arg).scratchBase = ShrinkCallABI.hiddenBase R n
  pitch : (arg).slotStride = n * n
  owner : (arg).owner = (MapResidentRows.siteIndex X v).val

end PairSimulation.ShrinkRole.PackedHidden

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Capacity of the shrinking hidden-field directory on the sparse grid -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open VPVNP Compression Compression.ShrinkMotif CompressorRecords DescriptorSpace
open PairSimulation ShrinkRole ShrinkHistoryRows ShrinkBlockInputs BurstRAM Filter
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
noncomputable section

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem limit_poly : PolynomiallyBounded (limit (S:=S)) := by
  exact ((PolynomiallyBounded.const regions.stackBase).add
    ((PolynomiallyBounded.const (Fintype.card LeafStartup.ScalarPort)).mul (PolynomiallyBounded.id.pow 40))).add
    (((PolynomiallyBounded.const 4).mul (PolynomiallyBounded.id.mul (.const (slotDegree S)))).mul
      (PolynomiallyBounded.id.mul PolynomiallyBounded.id))

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WordExpression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpreting descriptor address expressions directly on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.WordExpression

open IntegerMultiplication Code Carry Staff Strip VPVNP RAMTape BurstRAM PrivateRAM
open StackInterpreter CompressorRecords PhaseRecipe
noncomputable section

/-- Compile a fixed recipe from the public words, state pointer and an addressable
memory on tapes. Correctness is pointwise, so the memory may depend on the input. -/
theorem expression_program {X : Type} [Codec X] (e : Expr)
    (pub : Fin 5 → X → Bits.Word) (state : X → Bits.Word) (read : X × Bits.Word → Bits.Word)
    (pp : ∀ i, Poly (pub i)) (sp : Poly state) (rp : Poly read) :
    ∃ eval : X → Bits.Word, Poly eval ∧ ∀ (x : X) {w : ℕ}
      (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (s : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (m : Memory w),
      (∀ i, pub i x = wordBits (p i)) → state x = wordBits s →
      (∀ addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (x,wordBits addr) = wordBits (m addr.val)) →
      eval x = wordBits (e.eval p s m) := by
  induction e with
  | lit n =>
    refine ⟨_,sp.compose (literal n),?_⟩
    intro x w p s m _ hs _
    rw [hs,length_wordBits]
    apply Bits.word_inject
    · simp
    · simp [NativeGrid.value_native,Expr.eval]
  | publicWord i => exact ⟨pub i,pp i,fun x _ _ _ _ h _ _ => h i⟩
  | state => exact ⟨state,sp,fun _ _ _ _ _ _ h _ => h⟩
  | load e ih =>
    obtain ⟨v,cost,ev⟩ := ih
    refine ⟨_,(Poly.identity.pair cost).compose rp,?_⟩
    intro x w p s m hp hs hr
    exact (congrArg (fun z => read (x,z)) (ev x p s m hp hs hr)).trans (hr _)
  | binary op a b ih jh =>
    obtain ⟨v,vc,ev⟩ := ih
    obtain ⟨u,uc,eu⟩ := jh
    obtain ⟨operate,cc,ec⟩ := binary_program op
    refine ⟨_,(vc.pair uc).compose cc,?_⟩
    intro x w p s m hp hs hr
    rw [ev x p s m hp hs hr,eu x p s m hp hs hr,ec]
    rfl

end
end OAI.Computability.MultitapeWeakETH.WordExpression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the ID and bit width of an absorbed shrinking field -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM BurstRAM.PrivateRAM CompressorRecords
open PairSimulation ShrinkHiddenGuess PhaseRecipe NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

def publicWords {w : ℕ} (site index : ℕ) (j : Fin 5) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w :=
  if j = 0 then (site : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) else (index : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)

theorem recipe_readback {w : ℕ} (g : Args w) (head index selectors : ℕ) (m : Memory w)
    (header : Header.Published g head m) (room : head+38 < 2^w)
    (sel : g.selectorBits = (selectors : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (countFits : g.countBase + g.owner < 2^w) :
    let ev := fun e : Expr => e.eval (publicWords g.owner index) (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) m
    let id := m (((g.row + index : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val)
    ev countExpr = m (g.countBase + g.owner) ∧ ev (idExpr g.rowStride) = id ∧
      ev (widthExpr g.rowStride selectors) = g.width m id := by
  intro ev id
  have h (j : ℕ) (hj : j ≤ 38) : ev (.header j) = m (head+j) := by
    change m (((head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) + (j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val) = _
    rw [← Nat.cast_add,Fin.val_cast_of_lt (by omega)]
  have owner : ev (.publicWord 0) = (g.owner : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := rfl
  have ordinal : ev (.publicWord 1) = (index : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := rfl
  have idx : ev (idExpr g.rowStride) = id := by
    change m (ev (.header 32) + ev (.publicWord 0) * (g.rowStride : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) + ev (.publicWord 1)).val = _
    rw [h 32 (by decide),header.rows,owner,ordinal]
    simp only [id,Args.row,Nat.cast_add,Nat.cast_mul]
  refine ⟨?_,idx,?_⟩
  · change m (ev (.header 31) + ev (.publicWord 0)).val = _
    rw [h 31 (by decide),header.counts,owner,← Nat.cast_add,Fin.val_cast_of_lt countFits]
  · let base := ev (.header 36) + BinaryOp.div.eval (ev (idExpr g.rowStride)) 4 * ev (.header 37)
    let coord := (1 - ev (.header 38)) * 4 + BinaryOp.mod.eval (ev (idExpr g.rowStride)) 4
    change m (base+2+coord).val + m (base+1).val * (selectors : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = _
    dsimp only [base,coord]
    rw [idx,h 36 (by decide),header.term,h 37 (by decide),header.stride,h 38 (by decide),header.layout,← sel]
    rfl

def query {A : Type} {w : ℕ} (ctx : A) (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (cap owner : ℕ) : Query A :=
  (((ctx,wordBits head),tally cap),tally owner)

variable {A : Type} [Codec A] (read : A × Bits.Word → Bits.Word)

theorem expression (hr : Poly read) (e : Expr) :
    ∃ run : Indexed A → Bits.Word, Poly run ∧ ∀ {w : ℕ} (ctx : A) (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
      (cap owner index : ℕ) (m : Memory w), (∀ j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits j) = wordBits (m j.val)) →
      run (query ctx head cap owner,tally index) = wordBits (e.eval (publicWords owner index) head m) := by
  let head (x : Indexed A) := x.1.1.1.2
  let pub (j : Fin 5) (x : Indexed A) := ordinalWord (head x,if j=0 then x.1.2 else x.2)
  let mem (x : Indexed A × Bits.Word) := read (x.1.1.1.1.1,x.2)
  have hp : Poly head := by unfold head; fun_prop
  have pp (j : Fin 5) : Poly (pub j) := by
    by_cases hz : j=0
    · simpa only [pub,ite_eq_left hz] using (hp.pair (Easy.fst.compose Easy.snd).poly).compose ordinalWord_poly
    · simpa only [pub,ite_eq_right hz] using (hp.pair Easy.snd.poly).compose ordinalWord_poly
  have mp : Poly mem := (show Poly (fun x : Indexed A × Bits.Word => (x.1.1.1.1.1,x.2)) by fun_prop).compose hr
  obtain ⟨run,cost,ev⟩ := WordExpression.expression_program e pub head mem pp hp mp
  refine ⟨run,cost,?_⟩
  intro w ctx ptr cap owner index m rd
  apply ev _ _ ptr m _ rfl rd
  intro j
  by_cases hz : j=0 <;>
    simp only [pub,head,query,ordinalWord,length_wordBits,publicWords,hz,ite_true, if_true,ite_false, if_false,tally_length] <;>
    exact (encoded_short _ _).symm

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the ordered hidden fields of one shrinking site on bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP BurstRAM PairSimulation ShrinkHiddenGuess
open CompressorRecords PhaseRecipe NativeGrid TerminalWords
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] [Inhabited A] (read : A × Bits.Word → Bits.Word)

/-- Read the dense ID and actual selected width of every field in directory order.
The row stride bounds the count and the supplied unary cap bounds each decoded width. -/
theorem scan_program (hr : Poly read) (stride selectors : ℕ) :
    ∃ scan : Query A → List (Bits.Word × Tally), Poly scan ∧ ∀ {w : ℕ} (ctx : A)
      (head cap : ℕ) (m : Memory w) (g : Args w) (rows : List Row),
      (∀ j : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits j) = wordBits (m j.val)) →
      Header.Published g head m → head+38 < 2^w → g.selectorBits = (selectors : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) →
      g.rowStride = stride → g.countBase+g.owner < 2^w →
      (m (g.countBase+g.owner)).val = rows.length → rows.length ≤ stride →
      ValidRows g m rows → (∀ e ∈ rows, e.2.length ≤ cap) →
      scan (query ctx (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap g.owner) =
        rows.map (fun e => (wordBits (e.1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),tally e.2.length)) := by
  choose eval cost correct using expression read hr
  let count (q : Query A) := capped (eval countExpr (q,[]),tally stride)
  let field (q : Indexed A) := (eval (idExpr stride) q,capped (eval (widthExpr stride selectors) q,q.1.1.2))
  have cp : Poly count := (((Poly.identity.pair (Code.Poly.const ([] : Tally))).compose (cost countExpr)).pair
    (Code.Poly.const (tally stride))).compose capped_poly
  have fp : Poly field := (cost (idExpr stride)).pair (((cost (widthExpr stride selectors)).pair
    (show Poly (fun q : Indexed A => q.1.1.2) by fun_prop)).compose capped_poly)
  refine ⟨fun q => (Iter.lineup (count q)).map fun j => field (q,j),
    (Poly.identity.pair (cp.compose Iter.poly_line)).compose (Poly.push default [] fp),?_⟩
  intro w ctx head cap m g rows rd pub room sel pitch fits len limited valid bound
  let q := query ctx (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap g.owner
  have countOk : count q = tally rows.length := by
    have eqn := correct countExpr ctx (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap g.owner 0 m rd
    have h := (recipe_readback g head 0 selectors m pub room sel fits).1
    change tally (min (Bits.value (eval countExpr (q,tally 0))) (tally stride).length) = _
    rw [eqn.trans (congrArg wordBits h),value_native,len,tally_length,Nat.min_eq_left limited]
  have one (i : Fin rows.length) : field (q,tally i.val) =
      (wordBits (rows[i.val].1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w),tally rows[i.val].2.length) := by
    obtain ⟨_,id,width⟩ := recipe_readback g head i.val selectors m pub room sel fits
    rw [pitch] at id width
    have entry := valid i
    let key := m (((g.row+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val)
    change key.val = _ ∧ (g.width m key).val = _ ∧ _ at entry
    have word : key = (rows[i.val].1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := entry.1 ▸ (Fin.cast_val_eq_self _).symm
    have idCode := (correct (idExpr stride) ctx (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap g.owner i.val m rd).trans (congrArg wordBits id)
    have widthCode := (correct (widthExpr stride selectors) ctx (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap g.owner i.val m rd).trans (congrArg wordBits width)
    refine Prod.ext (idCode.trans (congrArg wordBits word)) (congrArg tally ?_)
    change min (Bits.value (eval (widthExpr stride selectors) (query ctx _ cap g.owner,tally i.val))) (tally cap).length = _
    rw [widthCode,value_native,tally_length]
    change min (g.width m key).val cap = _
    rw [entry.2.1,Nat.min_eq_left (bound _ (List.getElem_mem i.isLt))]
  change (Iter.lineup (count q)).map _ = _
  rw [countOk,Iter.lined,List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simpa only [List.getElem_ofFn,List.getElem_map,Function.comp_apply] using one ⟨i,by simpa using hi⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkHiddenPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the typed absorbed edges from their private bit prefix -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkHidden

open IntegerMultiplication Code VPVNP Compression Compression.ShrinkMotif NetworkKernel
open CompressorRecords PairSimulation ShrinkHiddenGuess ShrinkHiddenSlots NativeGrid
open scoped Fin.CommRing
noncomputable section

def metadata (w : ℕ) (rs : List Row) : Metadata :=
  rs.map fun e => (BurstRAM.wordBits (e.1 : BurstRAM.Word w),tally e.2.length)

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool)
  (widths : X.packingData.Motif → Bool × Fin 4 → ℕ) (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)

local notation "Rows" => ShrinkHiddenSlots.rows X layout widths v
local notation "Hidden" => Placed (X.packingData.shrinkInternalOwner layout) (internalLabel widths layout) v

set_option maxHeartbeats 1600000 in
/-- Starting from one placeholder row, the bit-stack parser accepts precisely the
encodings of actual assignments at this owner and preserves the entire suffix. -/
theorem parse_iff (w : ℕ) (seed : Hidden) (bits : Bits.Word) (ids fields : List Bits.Word) (tail : Bits.Word) :
    parse (metadata w (Rows seed),bits) = (ids,some (fields,tail)) ↔
      ∃ h : Hidden, ids = (Rows h).map (fun e => BurstRAM.wordBits (e.1 : BurstRAM.Word w)) ∧
        fields = (Rows h).map Prod.snd ∧ bits = stream (Rows h) ++ tail := by
  let sizes := ((Rows seed).map Prod.snd).map (tally ∘ List.length)
  let names := (Rows seed).map fun e => BurstRAM.wordBits (e.1 : BurstRAM.Word w)
  have shape (h : Hidden) : ((Rows h).map Prod.snd).map (tally ∘ List.length) = sizes ∧
      (Rows h).map (fun e => BurstRAM.wordBits (e.1 : BurstRAM.Word w)) = names := by
    simp only [sizes,names,ShrinkHiddenSlots.rows,List.map_ofFn,Function.comp_def,List.length_ofFn,and_self]
  have exactRead (h : Hidden) (rest : Bits.Word) (eqn : bits = stream (Rows h) ++ rest) :
      ChildScan.splitPackets (sizes,bits) = some ((Rows h).map Prod.snd,rest) :=
    (ChildScan.splitPackets_iff ..).mpr ⟨(shape h).1,by simpa only [stream,List.flatMap_def] using eqn⟩
  have program : parse (metadata w (Rows seed),bits) = (names,ChildScan.splitPackets (sizes,bits)) := by
    simp only [parse,metadata,names,sizes,List.map_map,Function.comp_def]
  rw [program,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,ok⟩
    have enough : (stream (Rows seed)).length ≤ bits.length := by
      have len : sizes.flatten.length = (stream (Rows seed)).length := by
        simp [sizes,stream,List.flatMap_def,List.length_flatten,List.map_map,Function.comp_def]
      rw [← len]
      by_contra! sm
      simp only [ChildScan.splitPackets,Iter.small,decide_eq_true sm,Bool.cond_true] at ok
      cases ok
    obtain ⟨h,_,part⟩ := decode_rows X layout widths v seed bits enough
    have same := Prod.mk.inj (Option.some.inj (ok.symm.trans (exactRead h _ part)))
    exact ⟨h,(shape h).2.symm,same.1,part.trans (congrArg _ same.2.symm)⟩
  · rintro ⟨h,rfl,rfl,part⟩
    exact ⟨(shape h).2.symm,exactRead h _ part⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryHidden
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordered hidden-field parser on actual chronological shrinking occurrences -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PairSimulation LocalHistory BurstRAM ShrinkBlockInputs
open TraversalRows TraversalRoles NetworkKernel DyadicBudget ShrinkRole Filter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

def hiddenQuery (q : HistorySite) : ShrinkHidden.Query LogQuery :=
  let n := scale B (index (4*stepSize B) q.1.1.1.length)
  (((historyQuery B q).1.1,tally (n*n)),q.2)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

theorem hiddenQuery_poly : Poly (hiddenQuery B) := by
  obtain ⟨_,fuel,_⟩ := clocks B
  have cap := fuel.minused (Realizes.fix 24)
  have square := cap.times cap
  change Poly (fun q : Tally => tally (((scale B (index (4*stepSize B) q.length)+24)-24)*
    ((scale B (index (4*stepSize B) q.length)+24)-24))) at square
  simp only [Nat.add_sub_cancel] at square
  exact ((historyQuery_poly B).fstCompose.fstCompose.pair
    ((show Poly (fun q : HistorySite => q.1.1.1) by fun_prop).compose square)).pair Easy.snd.poly

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_OperandSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading native operand ranges from packed node arguments -/

namespace OAI.Computability.MultitapeWeakETH.OperandSpan

open IntegerMultiplication Code VPVNP BurstRAM Compression PairSimulation NodeArguments
open NativeGrid TerminalWords CompressorRecords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Fin.CommRing
noncomputable section

def memory (bs : Bits.Word) {w : ℕ} (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) :=
  PrimedInputRAM.encodeBit w (cell (bs,wordBits addr))

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkDemandAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Old demand addresses for child packets indexed by site ordinal -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows NodeArguments
open scoped Classical Fin.CommRing
noncomputable section

variable {k : Type}
  [_root_.Field k]
  {S : BlockSchedule k}
  (B : S.Templates)
  (i : Fin S.steps)
  {g w : ℕ}
  (X : State (a i) (packingLaneBits (a i) g))
  (sel : SelectedScore.Selection B X)
  (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (positions blocks n cur : ℕ)
  (mem : Memory w)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "head" => levelStart L cur

variable (stored : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem)
  (v : Site X)
  (j : Fin (order X (SelectedFinish.chosen B X sel) v).length)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (owner : p 0 = ((siteIndex X v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (index : p 1 = (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))

include stored in
theorem packetStride_eval :
    packetStride.eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = ((2*n*n : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
  have bound := stored.words.oldRoom
  have size : (Expr.header 17).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = (n : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    change mem (((head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) + ((17 : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val) = _
    rw [← Nat.cast_add,Fin.val_cast_of_lt (by omega)]
    exact stored.words.length
  change 2 * (Expr.header 17).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem * (Expr.header 17).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = _
  rw [size]
  push_cast
  rfl

theorem encodedValue {w n : ℕ} {t : _root_.OAI.Computability.VPVNP.BurstRAM.Word w} (eqn : t = (n : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (small : n < 2^w) :
    t.val = n := by rw [eqn,Fin.val_cast_of_lt small]

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SliceLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pointwise simulation of an interval copy on the operand tapes -/

namespace OAI.Computability.MultitapeWeakETH.SliceLookup

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM PairSimulation NativeGrid
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

/-- Lookup agrees at each address with writing all the source bits by the
native private-memory convention. Empty slices leave every address untouched. -/
theorem locate_copy {w : ℕ} (row : ResidentColumn.Row) (read prior : Bits.Word → Bool)
    (src dst len : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
    (count : len.val = row.bits.length)
    (offsets : 0 < row.bits.length → src = ((row.source + row.sourceOffset : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ∧
      dst.val = row.destination + row.targetOffset)
    (room : 0 < row.bits.length → row.destination + row.targetOffset + row.bits.length ≤ 2^w)
    (reads : row.reads (fun k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w => PrivateFields.bitValue w (read (wordBits k)))) :
    PrivateFields.bitValue w ((locate (((wordBits src,wordBits dst),wordBits len),wordBits addr)).elim
      (prior (wordBits addr)) read) =
      row.write (fun k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w => PrivateFields.bitValue w (prior (wordBits k))) addr := by
  let start := row.destination + row.targetOffset
  by_cases pos : 0 < row.bits.length
  · obtain ⟨hs,hd⟩ := offsets pos
    have good := room pos
    simp only [locate,value_native,length_wordBits,count,hd]
    by_cases left : addr.val < start
    · rw [ite_eq_left left]
      exact (PrivateFields.storeBits_outside start row.bits (fun k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w => PrivateFields.bitValue w (prior (wordBits k))) addr good (Or.inl left)).symm
    rw [ite_eq_right left]
    by_cases inside : addr.val < start + row.bits.length
    · rw [ite_eq_left inside]
      let i : Fin row.bits.length := ⟨addr.val-start,by omega⟩
      have address : addr = ((start+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
        apply Fin.ext
        change addr.val = (start + (addr.val-start)) % (2^w)
        rw [Nat.add_sub_of_le (by omega : start ≤ addr.val),Nat.mod_eq_of_lt addr.isLt]
      have bits := PrivateFields.storeBits_read start row.bits
        (fun k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w => PrivateFields.bitValue w (prior (wordBits k))) good i
      have key : Bits.short w (src.val + i.val) = wordBits ((row.source + row.sourceOffset + i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
        rw [← encoded_short]
        apply congrArg wordBits
        change ((src.val + i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = _
        rw [Nat.cast_add,Nat.cast_add,Fin.cast_val_eq_self,hs]
      change PrivateFields.bitValue w (read (Bits.short w (src.val+i.val))) = _
      rw [key]
      rw [address]
      exact (reads i).trans bits.symm
    · rw [ite_eq_right inside]
      exact (PrivateFields.storeBits_outside start row.bits (fun k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w => PrivateFields.bitValue w (prior (wordBits k))) addr good (Or.inr (by omega))).symm
  · have empty : row.bits = [] := List.length_eq_zero_iff.mp (by omega)
    by_cases lt : addr.val < dst.val <;>
      simp [locate,value_native,count,empty,lt,ResidentColumn.Row.write,PrivateFields.storeBits]

end
end OAI.Computability.MultitapeWeakETH.SliceLookup
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SliceColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Evaluating the recorded slice frames of one shrinking column -/

namespace OAI.Computability.MultitapeWeakETH.SliceLookup

open IntegerMultiplication Code VPVNP BurstRAM BurstRAM.PrivateRAM PairSimulation NativeGrid
open CompressorRecords PhaseRecipe ResidentColumn
open scoped Fin.CommRing
noncomputable section

variable {D : Type} [Codec D] (eval : Expr → D → Bits.Word) (ep : ∀ e, Poly (eval e))
  (read prior : D × Bits.Word → Bool)

variable {w : ℕ}
  (ctx : D)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (state : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (m : Memory w)
variable (ev : ∀ e, eval e ctx = wordBits (e.eval p state m))
local notation "E" => Expr.eval p state m
def physical (f : D × Bits.Word → Bool) (a : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := PrivateFields.bitValue w (f (ctx,wordBits a))
local notation "view" => physical (w:=w) ctx

include ev in
omit [Codec D] in
theorem overlay_eq (s : Setup) (r : Row) (rec : r.Recorded s p state m)
    (reads : r.reads (view read))
    (room : 0 < r.bits.length → r.destination + r.targetOffset + r.bits.length ≤ 2^w) (addr : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) :
    view (overlay eval read prior s) addr = r.write (view prior) addr := by
  have frame (k : ℕ) (small : k ≤ 2) : E (frameWord s k) = m (r.frame+k) := by
    change m (E s.frame + (k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val = _
    rw [rec.frame,← Nat.cast_add,Fin.val_cast_of_lt (by have := rec.frameFit; omega)]
  have size : (E (frameWord s 2)).val = r.bits.length := by rw [frame _ le_rfl,rec.length]
  have offsets (nonempty : 0 < r.bits.length) :
      E (startExpr s) = ((r.source + r.sourceOffset : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ∧
        (E (targetExpr s)).val = r.destination + r.targetOffset := by
    obtain ⟨left,right⟩ := rec.offsets nonempty
    have word {x : _root_.OAI.Computability.VPVNP.BurstRAM.Word w} {n : ℕ} (v : x.val = n) : x = (n : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := v ▸ (Fin.cast_val_eq_self x).symm
    have endFit : r.destination + r.targetOffset < 2^w := by have := room nonempty; omega
    change E s.source + E (frameWord s _) = _ ∧ (E s.destination + E (frameWord s _)).val = _
    rw [rec.source,rec.destination]
    cases dir : s.reverse <;>
      simp only [dir,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] at left right ⊢ <;>
      rw [frame 0 (by decide),frame 1 (by decide)] <;>
      simp only [Nat.add_zero,word left,word right,← Nat.cast_add,Fin.val_cast_of_lt endFit,and_self]
  change PrivateFields.bitValue w ((hit eval s (ctx,wordBits addr)).elim _ _) = _
  simp only [hit,ev]
  exact locate_copy r (fun b => read (ctx,b)) (fun b => prior (ctx,b)) _ _ _ addr size offsets room reads

include ev in
omit [Codec D] in
theorem column_eq {N : ℕ} (setups : Fin N → Setup) (rows : Fin N → Row) (indices : List (Fin N))
    (record : ∀ i, (rows i).Recorded (setups i) p state m)
    (reads : ∀ i, (rows i).reads (view read))
    (room : ∀ i, 0 < (rows i).bits.length → (rows i).destination + (rows i).targetOffset + (rows i).bits.length ≤ 2^w) :
    view (column eval read prior setups indices) = _root_.OAI.Computability.VPVNP.PairSimulation.ResidentColumn.writes rows indices (view prior) := by
  induction indices generalizing prior with
  | nil => rfl
  | cons j js ih =>
    have step := funext (overlay_eq eval read prior ctx p state m ev (setups j) (rows j) (record j) (reads j) (room j))
    exact (ih (overlay eval read prior (setups j))).trans (congrArg (_root_.OAI.Computability.VPVNP.PairSimulation.ResidentColumn.writes rows js) step)

end
end OAI.Computability.MultitapeWeakETH.SliceLookup
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkKernelReader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the private kernel choice of a selected shrinking site -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif PairSimulation LocalHistory
open NetworkKernel CompressorRecords ShrinkBlockInputs ShrinkMap MotifConversion
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {i : Fin S.steps} {g : ℕ} (z : SiteArguments B i g)

def hiddenRows (h : HiddenAt z) := ShrinkHiddenSlots.rows z.state (SelectedFinish.chosen B z.state z.choice)
  (ShrinkPreparedCall.width B.shrink z.state z.choice) z.owner h

variable (number : (parameterData B.shrink).Entry → ℕ) (f : B.Entry → R) (hf : B.IsSolution f)
local notation "W" => B.shrinkPassWitnesses f hf i rfl z.state z.choice z.owner z.old z.parent

set_option maxHeartbeats 1100000 in
/-- At fixed child and parent arguments the complete ordered result is exactly
the coefficient sequence of a scheduled witness with the given hidden fields. -/
theorem assigned_labels (h : HiddenAt z) (labels : List Tally) :
    checked ((assign z h).results number) = some labels ↔ ∃ x : (W).Choice,
      x.1 = h ∧ labels = (ShrinkRole.MapWitness.emitted B f hf i z.state z.choice z.owner z.old z.parent x).map
        (tally ∘ number) := by
  let y := assign z h
  constructor
  · intro hit
    obtain ⟨x,same,_⟩ := (y.accepts_iff number f hf).mp (by rw [show checked (y.results number) = some labels from hit]; rfl)
    exact ⟨x,same,Option.some.inj (hit.symm.trans (y.labels number f hf x same))⟩
  · rintro ⟨x,same,rfl⟩
    exact y.labels number f hf x same

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PrivateCandidate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a terminal factor from a shared assignment and a padded private word -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NodeArguments WitnessWalk DyadicBudget NetworkKernel TerminalWords TerminalGatherGeometry
open _root_.OAI.Computability.MultitapeWeakETH.FrameProgram (zeros)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)

def prepareJob (q : SiteQuery) : VisitContext × Job :=
  let src := q.1.1
  let data := q.1.2
  let ordinal := q.2
  let degree := 2^S.degreeExponent 0
  let first := tally (ordinal.length * degree)
  let layer := tally (gridIndex B src.1*(S.steps+1))
  let ids := slots ((first,tally degree),data.1.2.2)
  ((src,data.1.1),((layer,ordinal),gather ((data.1.2.1,data.2),ids)))

def factorEval (hist : ℕ) (visit : Visit VisitContext) (q : FactorQuery) :=
  (siteEval B hist visit (prepareJob B q.1,q.2)).bind padding

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common denominator for all physical terminal products -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NetworkKernel DyadicBudget FactorizedCompression TemplateArithmetic
open scoped NumberField Classical
noncomputable section

variable {k K : Type} [_root_.Field k] [_root_.Field K] [NumberField K] {S : BlockSchedule k}
    (B : S.Templates) (f : B.Entry → K) (hf : B.IsSolution f) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (volume : Tally)

abbrev gridParsers (z : (gridExecution B f hf volume).Choices)
    (P : SiteParsers f (source B (gridIndex B volume)).network) :=
  let s := gridIndex B volume
  let X := source B s
  finalParsers ((gridExecution B f hf volume).termChain (B.records f hf s (lanes_fit B s) X) z)
    (selectedParsers B f hf s (lanes_fit B s) X z) P

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SparseResidue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A uniform modular count for a bounded-occurrence width-three input -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory Filter
open NetworkKernel TerminalWords TerminalGatherGeometry DyadicBudget TemplateArithmetic FactorizedCompression
open Algorithms.SubexponentialSAT SqrtLogSpace.DisjointReuse SparseDFSRefinement
open scoped Classical NumberField
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} {basis : Module.Basis (Fin m) ℤ R} (ops : ResidueOps basis)

variable {k K : Type} [_root_.Field k] [_root_.Field K] [NumberField K] {S : BlockSchedule k}
    (B : S.Templates) {hist : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → K) (hf : B.IsSolution f)
    (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (basis : Module.Basis (Fin m) ℤ (𝓞 K))

def formulaSweep (volume : Tally) (n w hint : ℕ) (body : Bits.Word) : Sweep :=
  let depth := searchWidth (2*(4*stepSize B)) volume
  (((volume,tally n,body),tally w,depth),Iter.lineup (tally (sites B (gridIndex B volume))),candidates (depth,tally hint))

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


