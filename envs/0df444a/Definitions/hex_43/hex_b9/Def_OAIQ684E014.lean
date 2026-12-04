-- Prove2me | Definitions.hex_43.hex_b9.Def_OAIQ684E014
-- name    : OAIQ684E014
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:36:20.042808+00:00
-- url     : https://prove2.me/theorems/43b9118d-a81a-506b-a273-735a55ccf17c
-- title:
--   Definitions bundle OAIQ684E014 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 29 declarations of OpenAI's Lean: 3 definitions, 1 inductive type or structure and 25 theorems. The definitions and types are `OAI.Computability.VPVNP.PairSimulation.ShrinkCD.members`, `OAI.Computability.VPVNP.PairSimulation.ShrinkCanonicalJob.Geometry`, `OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingBuffer.fill`, `OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingColumn.row`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_DemandCoordinates`, `MultitapeWeakETH_ShrinkMapEntry`, `MultitapeWeakETH_ShrinkSharedTape`, `VPVNP_CompressorShrinkBundleOperandSupport`, `VPVNP_CompressorShrinkLevelSpace`, `VPVNP_CompressorSlotNetwork`, `VPVNP_PairNodeChildSlots`, `VPVNP_PairShrinkABFrameAddress`, `VPVNP_PairShrinkCDFieldAddress`, `VPVNP_PairShrinkCallFields`, `VPVNP_PairShrinkCanonicalJob`, `VPVNP_PairShrinkHiddenParser`, `VPVNP_PairShrinkHiddenSlots`, `VPVNP_PairShrinkOldHalfAddresses`, `VPVNP_PairShrinkResidentSources`, `VPVNP_PairShrinkSurvivingAddress`, `VPVNP_PairShrinkSurvivingBuffer`, `VPVNP_PairShrinkSurvivingColumn`, `VPVNP_PairShrinkSurvivingFrames`, `VPVNP_PairShrinkSurvivingSelected`.
--
--   **Imports.** It imports the bundle `OAIQ684E034` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E018`, `OAIQ684E019` and `OAIQ684E036`; the statements `OAI.Computability.MultitapeWeakETH.NativeGrid.descriptor_replay`, `OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node` and `OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program`; the proofs of `OAI.Computability.MultitapeWeakETH.NativeGrid.private_enumeration`, `OAI.Computability.MultitapeWeakETH.NativeGrid.resident_node`, `OAI.Computability.MultitapeWeakETH.NativeGrid.shared_program` and `OAI.Computability.VPVNP.PairSimulation.LocalHistory.selectedSite_length_le`.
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
import Definitions.hex_45.hex_fd.Def_OAIQ684E034

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotNetwork
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem field_rank (layout : Bool) (i : ActualId P subdiv pad) (side : Fin 2) :
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
    Fintype.card {x // D.owner x = D.owner (i,side) ∧ D.address x < D.address (i,side)} =
      addressRank P subdiv vertices tags lanes layout (decide (side=1)) i := by
  intro D
  let s := actualEnd P subdiv tags layout (decide (side=1)) i
  let eqv : {x // D.owner x = D.owner (i,side) ∧ D.address x < D.address (i,side)} ≃
      {j // actualEnd P subdiv tags layout (decide (side=1)) j = s ∧
        arcAddress P subdiv vertices tags lanes pad j < arcAddress P subdiv vertices tags lanes pad i} := {
    toFun x := ⟨x.val.1, by
      rcases x with ⟨⟨j,t⟩, hx, hlt⟩
      obtain ⟨he, ht⟩ := (owner_iff P subdiv vertices tags lanes layout (j,t) s side).mp hx
      change t = side at ht; subst t
      exact ⟨he, (field_lt P subdiv vertices tags lanes j i side).mp hlt⟩⟩
    invFun x := ⟨(x.val,side), (owner_iff P subdiv vertices tags lanes layout _ _ _).mpr ⟨x.prop.1,rfl⟩,
      (field_lt P subdiv vertices tags lanes _ _ _).mpr x.prop.2⟩
    left_inv x := by
      rcases x with ⟨⟨j,t⟩, hx, hlt⟩
      have ht : t = side := ((owner_iff P subdiv vertices tags lanes layout _ s side).mp hx).2
      subst t; rfl
    right_inv _ := rfl }
  exact Fintype.card_congr eqv

open BurstRAM.PrivateRAM PrimedStackRAM

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkLevelSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear external address ranges of a selected shrinking level

Each coefficient uses the fixed input and output degree exponents. The areas
for demand slices, surviving slices, and sorted slots can be assigned their
own table heads. The bound for the contiguous construction starts the supply
and slot arrays after the selected child-preimage rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkLevelSpace

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open SlotLevel ShrinkSlots

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

theorem selected_motifs : SelectedArena.motifs X = ShrinkOutput.motifCount X :=
  (Fintype.card_congr (ShrinkMotifOrder.stateNumber X)).trans (Fintype.card_fin _)

end CompressorRecords.ShrinkLevelSpace

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleOperandSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "R" => Expr.ReadsFrom D pub s m

theorem visit_reads (F : Shape) (step a : ℕ) (origin : Expr)
    (vert : R (LevelFields.vertices step)) (degree : R (LevelFields.degree step))
    (lanes : R (LevelFields.lanes step)) (resid : R (LevelFields.residualLanes step))
    (inc : ∀ c : Fin 6, R (LevelFields.incidence F step c)) (base : R origin)
    (j : Scheduled.Stage) : HeaderOperands.Supported D pub s m (j.visit F step a origin) := by
  have sites : R (LevelFields.sites step) := ⟨vert,lanes⟩
  have slots : R (LevelFields.slots step) := ⟨sites,degree⟩
  have off : R (GreedyLevelPlan.offsetBase step a origin) := ⟨⟨base,vert⟩,vert,trivial⟩
  have shift : R (GreedyLevelPlan.shiftBase step a origin) := ⟨⟨off,vert⟩,vert,trivial⟩
  have pre : R (preliminary step a origin) := ⟨⟨shift,vert,degree⟩,trivial⟩
  have col (n : Fin 4) : R (placementColumn step a origin n) := ⟨pre,trivial,sites⟩
  have own : R (owner step a origin) := ⟨pre,trivial,sites⟩
  have keys : R (key step a origin) := ⟨own,slots⟩
  have cnt : R (counts step a origin) := ⟨own,trivial,slots⟩
  have b : R (bundles step a) := ⟨⟨vert,trivial,resid⟩,degree⟩
  have buckets : R (bucketCount step a) := ⟨trivial,b⟩
  have idHeads : R (ids step a origin) := ⟨cnt,buckets⟩
  have rect : R (rectangle step a) := ⟨buckets,trivial⟩
  have gather : R (gathered step a origin) := ⟨idHeads,rect⟩
  have rank : R (ranks step a origin) := ⟨gather,rect⟩
  have widths : R (sorted step a origin) := ⟨rank,slots⟩
  have block : R (blockSize step a) := ⟨b,trivial⟩
  have pref : R (prefixStart step a origin) := ⟨widths,trivial,block⟩
  have total : R (totalStart step a origin) := ⟨pref,trivial,block⟩
  have abHead : R (abStart step a origin) := ⟨total,buckets⟩
  cases j with
  | positions =>
    refine ⟨trivial,sites,?_⟩
    intro n; change Fin 14 at n; fin_cases n
    exacts [resid,trivial,degree,trivial,trivial,trivial,base,off,inc 0,inc 2,
      col 0,col 1,col 2,col 3]
  | clear => exact ⟨trivial,buckets,fun _ ↦ cnt⟩
  | classify =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 11 at n; fin_cases n
    exacts [degree,resid,trivial,trivial,b,inc 3,col 1,col 0,col 2,own,keys]
  | collect =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 6 at n; fin_cases n
    exacts [slots,own,buckets,cnt,trivial,idHeads]
  | gather =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 7 at n; fin_cases n
    exacts [trivial,trivial,b,trivial,idHeads,keys,gather]
  | rank =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 6 at n; fin_cases n
    exacts [own,keys,gather,trivial,cnt,rank]
  | scatter =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 5 at n; fin_cases n
    exacts [own,rank,inc 5,trivial,widths]
  | thickPrefix =>
    refine ⟨trivial,⟨b,trivial⟩,?_⟩
    intro n; change Fin 5 at n; fin_cases n
    exacts [trivial,trivial,widths,pref,total]
  | motifPrefix =>
    refine ⟨trivial,block,?_⟩
    intro n; change Fin 5 at n; fin_cases n
    exacts [trivial,trivial,⟨widths,block⟩,⟨pref,block⟩,⟨total,b⟩]
  | ab =>
    refine ⟨trivial,block,?_⟩
    intro n; change Fin 5 at n; fin_cases n
    exacts [trivial,trivial,total,abHead,⟨abHead,block⟩]
  | absolute =>
    refine ⟨trivial,slots,?_⟩
    intro n; change Fin 7 at n; fin_cases n
    exacts [own,rank,keys,trivial,gather,degree,resid]

end CompressorRecords.ShrinkBundlePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling all half-wire arguments of a child

A finite scan enters the width and guess block at each of the old site's
outgoing slots, then its incoming slots. The fixed slot ordinal is added
to the first physical port. The destination cursor advances by the width
actually read at that port. The scan consumes exactly the semantic child
payload and leaves it in one private interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildSlots

open BurstRAM BurstRAM.PrivateRAM Compression CompressorRecords LocalHistory
open scoped Fin.CommRing

variable {w p r k a g : ℕ}

theorem append_store (dst : ℕ) (xs ys : List Bool) (mem : Word w → Word w) :
    PrivateFields.storeBits dst (xs ++ ys) mem =
      PrivateFields.storeBits (dst+xs.length) ys (PrivateFields.storeBits dst xs mem) := by
  induction xs generalizing dst mem with
  | nil => simp [PrivateFields.storeBits]
  | cons x xs ih => simp [PrivateFields.storeBits, ih, Nat.add_assoc, Nat.add_comm 1]

end PairSimulation.NodeArguments.ChildSlots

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

theorem read_D (m : (P).Motif)
    {x : (P).PlacedHalf X.packingWidth layout ((P).roleD layout m)}
    (h : PlacedPackets X layout A nodes priv _ x endAddr) (i : Fin (X.packingWidth m.1)) :
    priv ((address X A nodes m.1 (!(cDirection X m)) + i.val : ℕ) : Word w) =
      PrivateFields.bitValue w ((P).localDWord X.packingWidth layout m x i) := by
  by_cases thick : (P).thick (sourcePosition m.1)
  · simp [cDirection, localDWord, thick]
    simpa only [Nat.cast_add, halfWord, position] using
      read_placed X layout h m.1 false (by simp [roleD,D,thick,position]) i
  · simp [cDirection, localDWord, thick]
    simpa only [Nat.cast_add, halfWord, position] using
      read_placed X layout h m.1 true (by simp [roleD,D,thick,position]) i


end PairSimulation.ShrinkOldHalves

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkABFrameAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical pointers for the AB operand copies

The resident map supplies its dense motif ordinal. Dividing this by the
number of AB pieces selects a thick-wire list, in the order actually written
by the preimage scan. Its old arc ID locates the independent child half. The
rank at that same ID selects the source-major slice frame in the bundle bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkAB.Physical

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists ShrinkSliceArrays
open scoped Fin.CommRing

variable {w a g : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "d" => 2 ^ a
local notation "c" => Shrink.colors a
local notation "arcs" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "arcCount" => Fintype.card X.Base * 2 ^ (packingLaneBits a g) * d
local notation "bundleCount" => (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * d
local notation "count" => 2 ^ c * d / 4
local notation "pieces" => pieceCount d c

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical.instDecidableEqBase
variable (h : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (q : Fin 6 → Word w) (s : Fin 5 → Word w) (first dest : ℕ)

variable {q s first dest}
variable (m : X.packingData.Motif) (stored : h.Stored X pub state mem q s first dest m)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
local notation "b" => X.packingData.bundle m
local notation "port" => portIndex sites b
local notation "fiber" => Subtype.mk m (Eq.refl b)

variable (i : Fin (2 ^ (Shrink.colors a) * 2 ^ a / 4))
local notation "t" => members X arcFit bucketFit b i

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)


variable {thick ab : Fin 5 → Word w}

local notation "bank" => ShrinkABSliceTable.bank (w := w) first count pieces (Fin.val port)

variable (arena : NodeArguments.Arena) (nodes : X.network.Site → ℕ) (layout dir : Bool)
variable (x : X.packingData.PlacedHalf X.packingWidth layout (ShrinkOldHalves.abSite X m dir))
local notation "data" => ShrinkOldHalves.abData X layout m dir x
local notation "slice" =>
  X.packingData.demandSlice X.shrinkNumber X.shrinkOrder X.packingWidth b t fiber

open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkAB (frame_fit)

set_option maxHeartbeats 1200000 in
-- Reconcile the concrete state numbering with both dependent bank arrays.
include stored pieceFit in
theorem recorded (T : IncidenceDirectory w) (older stride : ℕ)
    (hs : h.oldHalf.Stored T arena older stride pub state mem)
    (cols : T.ActualColumns X mem) (degreeFits : d < 2 ^ w)
    (reg : RowRegions q) (nrows : (q 2).val = bundleCount + bundleCount)
    (cap : count ≤ (q 4).val) (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth)
    (alloc : ShrinkABSliceTable.Layout thick ab bundleCount count pieces first)
    (image : ShrinkABSliceTable.Image bank (thickWidths (P) X.shrinkOrder X.packingWidth b)
      (abWidths (P) X.shrinkNumber X.packingWidth b) mem) :
    let ptr := fun u ↦ older + stride * PortRefresh.ArgumentAddress.siteOrdinal X u
    (row X m arcFit bucketFit i arena ptr layout dir x (first := first) (dest := dest)).Recorded
      (h.setup d count pieces dir i.val) pub state mem := by
  intro ptr
  have aid := old_id X h pub state mem m stored arcFit bucketFit pieceFit i reg nrows cap filled
  have word := ShrinkOldHalves.Physical.field_eq X h.oldHalf T arena older stride pub state mem
    hs cols arcFit degreeFits (t).1.1 (h.arc pieces i.val) aid dir
  have sp := ShrinkABSliceTable.space alloc port
  have oldSize : (thickWidths (P) X.shrinkOrder X.packingWidth b).length = count := List.length_ofFn
  have newSize : (abWidths (P) X.shrinkNumber X.packingWidth b).length = pieces := List.length_ofFn
  have sd := image.stored (input := ShrinkABSliceTable.columns thick ab (port).val)
    (by rw [oldSize, newSize]; exact sp)
  have words := frame_words (P) X.shrinkNumber X.shrinkOrder X.packingWidth fiber sd (t)
  have len : (ShrinkAB.copyBits (P) X.shrinkNumber X.shrinkOrder X.packingWidth
      fiber data (t)).length =
      (slice).length := List.length_ofFn
  exact ⟨word, stored.destination, frame_address X h pub state mem m stored arcFit bucketFit
    pieceFit i reg nrows cap filled ranked alloc,
    frame_fit (P) X.shrinkNumber X.shrinkOrder fiber bank (t) sp.fits,
    words.1.trans len.symm, fun pos ↦ words.2 (len ▸ pos)⟩


set_option maxHeartbeats 1200000 in
-- The physical and logical folds carry different dependent presentations of each wire.
/-- The final native column writes every coordinate of the selected resident
AB operand, although the original append order may differ from thick rank. -/
theorem writes_operand (priv : Word w → Word w)
    (room : dest + (P).abWidth X.shrinkNumber X.packingWidth m ≤ 2 ^ w)
    (j : Fin ((P).abWidth X.shrinkNumber X.packingWidth m)) :
    let rs := fun i ↦ row X m arcFit bucketFit i arena nodes layout dir x
      (first := first) (dest := dest)
    ResidentColumn.writes rs (List.finRange count) priv ((dest + j.val : ℕ) : Word w) =
      PrivateFields.bitValue w (ShrinkAB.operand (P) X.shrinkNumber X.shrinkOrder
        X.packingWidth fiber (State.two_le_packingColors a) (Nat.two_pow_pos a) data j) := by
  intro rs
  let o := members X arcFit bucketFit b
  have all (z : (P).ThickFiber b) : z ∈ (List.finRange count).map o := by
    exact List.mem_map.mpr ⟨o.symm z, List.mem_finRange _, o.apply_symm_apply z⟩
  have fill := ShrinkAB.fill_operand (P) X.shrinkNumber X.shrinkOrder X.packingWidth fiber
    (State.two_le_packingColors a) (Nat.two_pow_pos a) dest room data
    ((List.finRange count).map o) priv j (Or.inl (all _))
  rw [ShrinkAB.fill, List.foldl_map] at fill
  exact fill

end PairSimulation.ShrinkAB.Physical

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCDFieldAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Direct pointers to the two unsplit CD operands

The motif's rank is relative to its bundle. Its classified row contains old
arc IDs in append order. A fixed-size rank comparison retrieves the matching
original ID. The thickness column at its source chooses which of the two
private child halves belongs to C and which belongs to D.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCD

open Compression Compression.PackingData CompressorRecords CompressorRecords.PhaseRecipe
open BurstRAM BurstRAM.PrivateRAM BundleLists
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))
local notation "P" => X.packingData
local notation "d" => 2 ^ a
local notation "c" => Shrink.colors a
local notation "arcs" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "arcCount" => Fintype.card X.Base * 2 ^ (packingLaneBits a g) * d
local notation "bundles" => (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * d
local notation "pieces" => pieceCount d c

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkCD.instDecidableEqBase
/-- Each row index decodes to a different motif, and every motif in the
bundle occurs at one index. -/
noncomputable def members (arcFit : arcCount ≤ 2 ^ w) (bucketFit : bundles + bundles ≤ 2 ^ w)
    (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port X.Base (BitWord (Shrink.J a)) (BitWord g) d) : Fin pieces ≃ (P).MotifFiber b :=
  let size := arcList_length (P) arcs sites (State.two_le_packingColors a) arcFit bucketFit (.inr b)
  ((finCongr size.symm).trans (ordinalEquiv (P) arcs sites arcFit bucketFit (.inr b))).trans
    (motifEquiv (P) b)

variable (H : Header) (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable {q : Fin 6 → Word w} {s : Fin 5 → Word w} {first dest : ℕ}
variable (m : X.packingData.Motif) (stored : H.fields.Stored X pub state mem q s first dest m)
variable (arcFit : Fintype.card X.Base * 2 ^ (packingLaneBits a g) * 2 ^ a ≤ 2 ^ w)
variable (bucketFit : (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a ≤ 2 ^ w)
variable (pieceFit : pieceCount (2 ^ a) (Shrink.colors a) < 2 ^ w)
variable (twoFits : 2 < 2 ^ w)
variable (owners : H.owners.eval pub state mem = q 2)
variable (reg : RowRegions q) (nrows : (q 2).val =
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a +
  (Fintype.card X.Base * (2 ^ (Shrink.J a) * 2 ^ g)) * 2 ^ a)
variable (cap : pieceCount (2 ^ a) (Shrink.colors a) ≤ (q 4).val)
local notation "b" => X.packingData.bundle m
local notation "port" => portIndex sites b
local notation "fiber" => Subtype.mk m (Eq.refl b)
local notation "piece" => X.shrinkNumber b fiber
local notation "member" => members X arcFit bucketFit b

open _root_.OAI.Computability.VPVNP.CompressorRecords (row_fits)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkAB.Physical (actual_id)

include arcFit bucketFit owners nrows twoFits stored pieceFit reg cap in
theorem candidate_eq (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (i : Fin pieces) :
    (H.candidate pieces i.val).eval pub state mem =
      IncidenceDirectory.actualPort X (packingInputEdges X.Base a g (member i).1.1) := by
  let v : Word w := Fin.ofNat _ (bucketIndex sites (.inr b)).val
  have vw : v.val = (bucketIndex sites (.inr b)).val :=
    Nat.mod_eq_of_lt ((bucketIndex sites (.inr b)).isLt.trans_le bucketFit)
  have below : v < q 2 := by
    change v.val < (q 2).val
    rw [vw, nrows]; exact (bucketIndex sites (.inr b)).isLt
  have bundle := (ShrinkAB.Physical.coordinates X H.fields pub state mem m stored pieceFit).1
  have base := half_count X H pub state mem twoFits owners nrows
  have index : CursorRAM.encode w bundles + CursorRAM.encode w (port).val = v := by
    exact Fin.ext (Nat.add_mod ..).symm
  change mem ((H.fields.lists.eval pub state mem + ((H.owners.div (.lit 2)).eval pub state mem +
    (H.fields.bundle pieces).eval pub state mem) * H.fields.listStride.eval pub state mem) +
    (i.val : Word w)).val = _
  rw [stored.lists, stored.listStride, base, bundle, index]
  change mem ((rowAt q v) + (i.val : Word w)).val = _
  have endRow := row_fits reg below
  have valid : (rowAt q v).val + i.val < 2 ^ w := by have := i.isLt; omega
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod, Nat.mod_eq_of_lt valid]
  have size := arcList_length (P) arcs sites (State.two_le_packingColors a)
    arcFit bucketFit (.inr b)
  let j := Fin.cast size.symm i
  have read := (filled.rows v below).2 j
  have he := ordinalEquiv_id (P) arcs sites arcFit bucketFit (.inr b) j
  exact read.trans (he.trans (actual_id X (member i).1.1))

include arcFit bucketFit owners nrows twoFits stored pieceFit reg cap in
theorem arc_eq (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth) :
    (H.arc pieces).eval pub state mem =
      IncidenceDirectory.actualPort X (packingInputEdges X.Base a g m.1) := by
  let matchIndex := (member).symm fiber
  have candidate := candidate_eq X H pub state mem m stored arcFit bucketFit pieceFit
    twoFits owners reg nrows cap filled
  have rank (i : Fin pieces) :
      (Expr.load (H.fields.rankBase.add (H.candidate pieces i.val))).eval pub state mem =
        CursorRAM.encode w (X.shrinkNumber b (member i)).val := by
    change mem (H.fields.rankBase.eval pub state mem +
      (H.candidate pieces i.val).eval pub state mem).val = _
    rw [stored.rankBase, candidate, ← actual_id]
    have r := ranked.ranks (member i).1.1
    rw [BundleWidthScatter.rank_motif (P) X.shrinkNumber X.shrinkOrder (member i)] at r
    exact r
  have pieceWord := (ShrinkAB.Physical.coordinates X H.fields pub state mem m stored pieceFit).2
  have eqRank (i : Fin pieces) :
      CursorRAM.encode w (X.shrinkNumber b (member i)).val = CursorRAM.encode w (piece).val ↔
        i = matchIndex := by
    constructor
    · intro eqn
      have r := congrArg Fin.val eqn
      change (X.shrinkNumber b (member i)).val % _ = (piece).val % _ at r
      rw [Nat.mod_eq_of_lt ((X.shrinkNumber b (member i)).isLt.trans pieceFit),
        Nat.mod_eq_of_lt ((piece).isLt.trans pieceFit)] at r
      exact (member).injective (((X.shrinkNumber b).injective (Fin.ext r)).trans
        ((member).apply_symm_apply fiber).symm)
    · rintro rfl
      rw [Equiv.apply_symm_apply]
  have each (i : Fin pieces) : (H.select pieces i.val).eval pub state mem =
      if i = matchIndex then IncidenceDirectory.actualPort X (packingInputEdges X.Base a g m.1)
      else 0 := by
    change (equal _ _).eval pub state mem * (H.candidate pieces i.val).eval pub state mem = _
    rw [equal_eval, rank, pieceWord]
    by_cases hm : i = matchIndex
    · rw [ite_eq_left ((eqRank i).2 hm), one_mul, ite_eq_left hm, candidate, hm]
      simp only [matchIndex, Equiv.apply_symm_apply]
    · rw [ite_eq_right (fun h ↦ hm ((eqRank i).1 h)), zero_mul, ite_eq_right hm]
  rw [Header.arc, sum_eval, List.map_map, ← List.ofFn_id, List.map_ofFn]
  simp only [List.sum_ofFn, Function.comp_apply, id_eq, each, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, if_true]


include arcFit bucketFit owners nrows twoFits stored pieceFit reg cap in
theorem flag_eq (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth) (degreeFits : d < 2 ^ w) (p : Fin 14 → Word w) (layout : Bool)
    (column : ShrinkRAM.PlacementColumns X.slots X.baseIndex p layout mem)
    (thick : H.thickness.eval pub state mem = p 11) :
    (H.flag d pieces).eval pub state mem =
      CursorRAM.encode w (ShrinkOldHalves.cDirection X m).toNat := by
  have arc := arc_eq X H pub state mem m stored arcFit bucketFit pieceFit twoFits
    owners reg nrows cap filled ranked
  have num : ((H.arc pieces).eval pub state mem).val = (arcs m.1).val := by
    rw [arc, ← actual_id, Fin.val_ofNat, Nat.mod_eq_of_lt ((arcs m.1).isLt.trans_le arcFit)]
  have site := BundleRAM.site_quotient X (CursorRAM.encode w d)
    (Nat.mod_eq_of_lt degreeFits) m.1 _ num
  change mem (H.thickness.eval pub state mem +
    ShrinkRAM.div ((H.arc pieces).eval pub state mem) (CursorRAM.encode w d)).val = _
  rw [thick, site]
  apply Fin.ext
  have bits := congrArg (Prod.fst ∘ Prod.snd) (column.atSite (sourcePosition m.1))
  change (mem (p 11 + ShrinkRAM.word w
      (Shrink.oldNumber X.baseIndex (sourcePosition m.1))).val).val =
    (ShrinkOldHalves.cDirection X m).toNat at bits
  have small : (ShrinkOldHalves.cDirection X m).toNat < 2 ^ w := by
    have bound : ∀ bit : Bool, bit.toNat ≤ 1 := by decide
    exact (bound _).trans_lt (lt_trans (by decide : 1 < 2) twoFits)
  exact bits.trans (Nat.mod_eq_of_lt small).symm

include arcFit bucketFit owners nrows twoFits stored pieceFit reg cap in
theorem field_eq (filled : PreimagesAt q (wordOwner (P) arcs sites) mem arcCount)
    (ranked : BundleWidthScatter.RankedInput (P) X.shrinkNumber X.shrinkOrder arcs sites s mem
      X.packingWidth) (degreeFits : d < 2 ^ w) (p : Fin 14 → Word w) (layout : Bool)
    (column : ShrinkRAM.PlacementColumns X.slots X.baseIndex p layout mem)
    (thick : H.thickness.eval pub state mem = p 11)
    (T : IncidenceDirectory w) (A : NodeArguments.Arena) (older stride : ℕ)
    (hs : H.fields.oldHalf.Stored T A older stride pub state mem) (cols : T.ActualColumns X mem)
    (atD : Bool) :
    let nodes := fun u ↦ older + stride * PortRefresh.ArgumentAddress.siteOrdinal X u
    (H.field d pieces atD).eval pub state mem = CursorRAM.encode w
      (ShrinkOldHalves.address X A nodes m.1
        (if atD then !(ShrinkOldHalves.cDirection X m) else ShrinkOldHalves.cDirection X m)) := by
  intro nodes
  have arc := arc_eq X H pub state mem m stored arcFit bucketFit pieceFit twoFits
    owners reg nrows cap filled ranked
  have bit := flag_eq X H pub state mem m stored arcFit bucketFit pieceFit twoFits
    owners reg nrows cap filled ranked degreeFits p layout column thick
  have field (dir : Bool) := ShrinkOldHalves.Physical.field_eq X H.fields.oldHalf T A older stride
    pub state mem hs cols arcFit degreeFits m.1 (H.arc pieces) arc dir
  let dir := ShrinkOldHalves.cDirection X m
  have flagValue : (H.flag d pieces).eval pub state mem = if dir then 1 else 0 := by
    rw [bit]
    change CursorRAM.encode w dir.toNat = if dir then 1 else 0
    cases dir <;> rfl
  have f (d' : Bool) : (H.fields.oldHalf.field d (H.arc pieces) d').eval pub state mem =
      CursorRAM.encode w (ShrinkOldHalves.address X A nodes m.1 d') := field d'
  cases atD with
  | false =>
    change (H.flag d pieces).eval pub state mem * _ + (1 - (H.flag d pieces).eval pub state mem) *
      (H.fields.oldHalf.field d (H.arc pieces) false).eval pub state mem = _
    rw [flagValue, f false, f true]
    cases hv : ShrinkOldHalves.cDirection X m <;> simp [dir, hv]
  | true =>
    change (1 - (H.flag d pieces).eval pub state mem) * _ +
      (1 - (1 - (H.flag d pieces).eval pub state mem)) *
      (H.fields.oldHalf.field d (H.arc pieces) false).eval pub state mem = _
    rw [flagValue, f false, f true]
    cases hv : ShrinkOldHalves.cDirection X m <;> simp [dir, hv]


end PairSimulation.ShrinkCD

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCallFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The descriptor words of a resident six-party map

The selected term supplies its copy count and the eight payload widths.
The dense two-column demand array supplies AB and CD. Each absorbed role
reads its single shared private slot. The surviving roles read the buffers
assembled from subdivision frames. The CD endpoints read the stored old
half-wire directly, and AB reads its assembled bundle slice.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCallFields

open BurstRAM BurstRAM.PrivateRAM CompressorRecords CompressorRecords.PhaseRecipe
open Compression Compression.PackingData Compression.ShrinkMotif
open MotifGrid MotifBlocks MotifConversion
open scoped Fin.CommRing

variable {w a g : ℕ} (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (X : State a (packingLaneBits a g))
variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
    (realWidths demandMass) (realWidths supplyMass) (31 / 16) factor)
variable (selection : X.ShrinkSelection F) (m : X.packingData.Motif)
local notation "MIdx" => Fin.val (ShrinkMotifOrder.stateNumber X m)
local notation "BW" => X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth m
local notation "ev" => Expr.eval pub state mem

variable {pub state mem X F selection m}
variable (I : Inputs) (s : Scratch) (term dense : Word w) (step : ℕ) (layout : Bool) (cd : Bool → ℕ)
variable (h : Stored pub state mem X m I s term dense step layout cd)

include h in
open scoped Classical in
/-- Every word to be written into the native call descriptor is read from the
chosen term, the true CD/AB demand record, or its designated private region. -/
theorem fields_eval
    (pair : ShrinkTermInputs.statePairs X dense mem)
    (fields : TermRecordScan.Fields F ShrinkSliceArrays.supplyRoles demandMass_pos BW
      (selection m).val (ShrinkTermSelection.rowBase X term step m) mem)
    (dfit : dense.val + 2 * MIdx + 1 < 2 ^ w)
    (tfit : term.val + MIdx * step + 9 < 2 ^ w)
    (j : Fin 6) (arg : Arg) :
    ev (I.fields j arg) = values X F selection m s j layout cd arg := by
  let n := term.val + MIdx * step
  let row := ShrinkTermSelection.rowBase X term step m
  have hr : row.val = n := Nat.mod_eq_of_lt (by omega)
  have tr : ev I.term = (n : Word w) := by
    change ev (I.loadHead 36) + ev I.ordinal * ev (I.loadHead 37) = _
    rw [h.termBase, h.ordinal, h.termStride, ← cast_val term, ← Nat.cast_mul, ← Nat.cast_add]
  have copies : ev I.copies = ((repetitions F BW : ℕ) : Word w) := by
    change mem (ev I.term + 1).val = _
    rw [tr, ← Nat.cast_add_one, show ((n + 1 : ℕ) : Word w).val = n + 1 from
      Nat.mod_eq_of_lt (by omega)]
    exact word_of_val (hr ▸ fields.2.1)
  have dir : ev I.directory = (s.directory : Word w) := by
    change ev I.staging + 9 * ev I.stride = _
    rw [staging_eval I s term dense step layout cd h, h.stride]
    simp [Scratch.directory]
  have src : ev I.source = (s.source : Word w) := by
    change (ev I.directory + 16) + (Fintype.card Arg : Word w) = _
    rw [dir]
    simp [Scratch.source, Scratch.descriptor]
  cases arg with
  | base f => exact base_eval I s term dense step layout cd h j f
  | copies => exact copies
  | directory => exact dir
  | source => exact src
  | hist => exact h.hist
  | target =>
    change ev I.source + ev I.copies = _
    rw [src, copies, ← Nat.cast_add]
    rfl
  | payload e =>
    let i := ShrinkSliceArrays.supplyRoles.symm e
    have data := fields.2.2 i
    rw [Equiv.apply_symm_apply] at data
    change mem ((ev I.term + 2) + (i.val : Word w)).val = _
    have fit : n + 2 + i.val < 2 ^ w := by have := i.isLt; dsimp [n]; omega
    have cell : ((n : Word w) + 2 + (i.val : Word w)).val = n + 2 + i.val := by
      change ((n : Word w) + ((2 : ℕ) : Word w) + (i.val : Word w)).val = _
      rw [← Nat.cast_add, ← Nat.cast_add]
      exact Nat.mod_eq_of_lt fit
    rw [tr, cell]
    exact word_of_val (hr ▸ data)
  | demand e =>
    have pp := pair m
    change mem ((ev (I.loadHead 47) + 2 * ev I.ordinal) + (e.toNat : Word w)).val =
      ((BW e : ℕ) : Word w)
    rw [h.denseBase, h.ordinal, ← cast_val dense]
    change mem (((dense.val : Word w) + ((2 : ℕ) : Word w) * (MIdx : Word w)) +
      (e.toNat : Word w)).val = _
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    cases e
    · rw [Bool.toNat_false, Nat.add_zero, Fin.val_natCast,
        Nat.mod_eq_of_lt (show dense.val + 2 * MIdx < 2 ^ w by omega)]
      exact word_of_val pp.1
    · rw [Bool.toNat_true, Fin.val_natCast, Nat.mod_eq_of_lt dfit]
      exact word_of_val pp.2

end PairSimulation.ShrinkCallFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private fields for absorbed edges in a shrinking pass

Each absorbed edge receives one slot indexed by its dense motif and role
ordinal. The local history scans the restricted list of owners. The source
and target maps at that owner use the same private field.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open BurstRAM CompressorRecords ShrinkHistoryRows Compression LocalHistory
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

theorem id_injective : Function.Injective (id X) :=
  Fin.val_injective.comp (hiddenOrder X).entries.symm.injective

open _root_.OAI.Computability.VPVNP.Compression.PackingData (readSupplyEnd)
open _root_.OAI.Computability.VPVNP.Compression.ShrinkMotif (layoutCases_absorbed)

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying one resident surviving interval back into its supply operand

The descriptor bank contains one source field and one target per subdivision.
The reverse copy reads the subdivision at offset zero and deposits it at the
sum of the preceding subdivision widths in the unsplit operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingFrames

open BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkPayload
open CompressorRecords CompressorRecords.SliceSchedule CompressorRecords.ShrinkSliceArrays
open scoped Fin.CommRing

variable {w p r k : ℕ}

theorem descriptor {b q : ℕ} {row : ShrinkSliceSweep.Row w} {mem : Memory w}
    (image : ShrinkSliceSweep.Image row b mem) (count : row.count.val = q) (j : Fin q) :
    (mem (head row q j + 2)).val = splitWidth b q j ∧
      (0 < splitWidth b q j → (mem (head row q j + 1)).val = 0 ∧
        (mem (head row q j)).val = start b q j) := by
  obtain ⟨before, staged, stored, same⟩ := image.descriptors
  rw [count] at stored same
  have pos := Nat.zero_lt_of_lt j.isLt
  let h := head row q j
  have bank (a : ℕ) (ha : a ≤ 2) : mem (h + a) = staged (h + a) := by
    apply same
    · dsimp [h, head, frameHead]; omega
    · simp only [stop, one_mul, h, head]
      have := j.isLt
      omega
  obtain ⟨len, offsets⟩ := surviving_frame b q pos stored j
  refine ⟨(congrArg Fin.val (bank 2 le_rfl)).trans len, ?_⟩
  intro hp
  let zero : Fin (splitWidth b q j) := ⟨0, hp⟩
  obtain ⟨ht, hs⟩ := offsets zero
  rw [bit_position] at hs
  refine ⟨(congrArg Fin.val (bank 1 (by decide))).trans ht, ?_⟩
  simpa only [Nat.add_zero, zero] using (congrArg Fin.val (bank 0 (by decide))).trans
    (Nat.add_right_cancel hs)

end PairSimulation.ShrinkSurvivingFrames

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingBuffer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reassembling a surviving wire in private memory

Writing the numbered subdivisions at their frame offsets stores the entire
unsplit word, including when some subdivisions have width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingBuffer

open BurstRAM Compression Compression.ShrinkPayload ShrinkSurvivingFrames
open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildSlots (append_store)
open scoped Fin.CommRing

variable {w : ℕ}

/-- The scan deposits every subdivision at its own frame offset. -/
def fill (b q : ℕ) (pos : 0 < q) (word : Fin b → Bool) (dst : ℕ)
    (mem : Word w → Word w) : Word w → Word w :=
  (List.finRange q).foldl (fun m j ↦ PrivateFields.storeBits (dst + start b q j)
    (List.ofFn (sliceWords b q pos word j)) m) mem

/-- The private memory after the scan equals a single write of the unsplit word. -/
theorem fill_eq (b q : ℕ) (pos : 0 < q) (word : Fin b → Bool) (dst : ℕ)
    (mem : Word w → Word w) :
    fill b q pos word dst mem = PrivateFields.storeBits dst (List.ofFn word) mem := by
  let ws := List.ofFn (splitWidth b q)
  let bs := List.ofFn word
  let put (m : Word w → Word w) (j : Fin q) := PrivateFields.storeBits (dst + start b q j)
    (List.ofFn (sliceWords b q pos word j)) m
  have part (n : ℕ) (hn : n ≤ q) :
      ((List.finRange q).take n).foldl put mem =
        PrivateFields.storeBits dst (bs.take (ws.take n).sum) mem := by
    induction n with
    | zero => simp [PrivateFields.storeBits]
    | succ n ih =>
      let j : Fin q := ⟨n, hn⟩
      have hj : n < (List.finRange q).length := by simp; omega
      have hw : n < ws.length := by simp [ws]; omega
      rw [List.take_succ_eq_append_getElem hj, List.foldl_append, ih (by omega),
        List.sum_take_succ _ _ hw]
      simp only [List.foldl_cons, List.foldl_nil, List.getElem_finRange, ws, List.getElem_ofFn]
      change PrivateFields.storeBits (dst + start b q j) (List.ofFn (sliceWords b q pos word j))
        (PrivateFields.storeBits dst (bs.take (start b q j)) mem) =
        PrivateFields.storeBits dst (bs.take (start b q j + splitWidth b q j)) mem
      rw [List.take_add, append_store, slice_eq]
      have he := end_le b q pos j
      simp [bs, Nat.min_eq_left (show start b q j ≤ b by omega)]
  have tot : ws.sum = b := List.sum_ofFn.trans (sum_splitWidth b q pos)
  simpa [fill, put, List.take_of_length_le (show (List.finRange q).length ≤ q by simp),
    List.take_of_length_le (show ws.length ≤ q by simp [ws]), tot,
    List.take_of_length_le (show bs.length ≤ b by simp [bs]), bs] using part q le_rfl

end PairSimulation.ShrinkSurvivingBuffer

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Private argument addresses of surviving wire endpoints

A surviving row supplies the numerical port at its selected endpoint.
Division by the output degree recovers the site ordinal and remainder
recovers the slot. The private packet node is a separate runtime operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkSurvivingAddress

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData
open CompressorRecords CompressorRecords.PhaseRecipe CompressorRecords.PortRefresh.ArgumentAddress
open ShrinkOldHalves.Physical _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingOperands NodeArguments
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkOldHalves.Physical (unpack)
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkOldHalves.Physical (word_of_val)

variable {a b g w pad : ℕ} (X : State a (packingLaneBits a g)) (layout : Bool)
variable (subdiv : Fin 4 → ℕ) (width : X.packingData.Motif → Fin 4 → ℕ)
variable {next : Equiv.Perm (X.Base × BitWord (packingTagBits (2 ^ a)))}
variable (I : X.packingData.ShrinkIndex layout subdiv next (2 ^ b) pad)
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool) (j : Fin (subdiv t))
local notation "Y" => X.shrinkOutputState layout subdiv width I

/-- The computed address is exactly the source pointer of the reverse-copy
loop for this subdivision in the selected resident packet. -/
theorem field_eq (H : Header) (T : IncidenceDirectory w) (A : Arena)
    {layer stride : ℕ} {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}
    (stored : H.Stored T A layer stride pub state mem) (cols : T.ActualColumns (Y) mem)
    (capacity : Fintype.card (Y).Base * 2 ^ g * 2 ^ b ≤ 2 ^ w)
    (degreeFits : 2 ^ b < 2 ^ w) (node port : Expr) (nodeID : ℕ)
    (nodeEq : node.eval pub state mem = CursorRAM.encode w nodeID)
    (portEq : port.eval pub state mem = IncidenceDirectory.actualPort (Y)
      (site X layout m t dir, slot X layout subdiv width I m t dir j)) :
    (field (2 ^ b) H node dir port).eval pub state mem = CursorRAM.encode w
      (A.fieldAddress (Y) (site X layout m t dir) nodeID dir
        (slot X layout subdiv width I m t dir j)) := by
  let u := site X layout m t dir
  let k := slot X layout subdiv width I m t dir j
  let n := siteOrdinal (Y) u
  let args := { H.input (2 ^ b) port with node := node }
  have idFit := (IncidenceDirectory.actualOrder (Y) (u, k)).isLt.trans_le capacity
  have val : (port.eval pub state mem).val = n * 2 ^ b + k.val := by
    rw [portEq, IncidenceDirectory.actualPort_number]
    exact (Nat.mod_eq_of_lt idFit).trans (IncidenceDirectory.actualOrder_val (Y) (u, k))
  have dval : (CursorRAM.encode w (2 ^ b)).val = 2 ^ b := Nat.mod_eq_of_lt degreeFits
  have split := unpack (port.eval pub state mem) (CursorRAM.encode w (2 ^ b)) n k.val
    (by rw [dval]; exact val) (by rw [dval]; exact k.isLt)
  have rep : Represents pub state mem args (Y) u T A nodeID :=
    ⟨stored.arenaBase, stored.arenaStride, nodeEq, word_of_val split.1,
      stored.actualIn, stored.width⟩
  exact eval_field rep cols dir _ k degreeFits (word_of_val split.2)

end PairSimulation.ShrinkSurvivingAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingColumn
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

/-- Logical rows carry the actual native fields, including zero-length subdivisions. -/
noncomputable def row (j : Fin (subdiv t)) : ResidentColumn.Row :=
  ⟨A.fieldAddress (Y) (u) node dir (slt j), dst, head bank (subdiv t) j, 0,
    start (width m t) (subdiv t) j, List.ofFn (fieldBits (Y) (u) z dir (slt j))⟩

local notation "rows" => row X layout subdiv width I m t dir z A node dst bank

theorem row_length (hpos : ∀ t, 0 < subdiv t) (j : Fin (subdiv t)) :
    (rows j).bits.length = splitWidth (width m t) (subdiv t) j := by
  have hs := slot_bits X layout subdiv width I hpos m t dir z j
  exact (congrArg List.length hs).trans List.length_ofFn

end PairSimulation.ShrinkSurvivingColumn

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkSurvivingSelected
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (H : ShrinkSurvivingPointers.Inputs)
attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkSurvivingSelected.instDecidableEqBase
variable (m : X.packingData.Motif) (t : Fin 4) (dir : Bool)
variable (j : Fin ((levelShape (b := b) X).subdivisions t))
variable {pub : Fin 5 → Word w} {state : Word w} {mem : Memory w}

/-- Instantiate the runtime setup from the actual header cells. The only
variable private operands are the arena, the node and the job's destination. -/
theorem inputs_readback (heads : Heads) (absolute : Word w) (old next interval : ℕ)
    (inc : IncidenceDirectory w) (A : Arena) (layer pitch : ℕ)
    (header motif arena stride node dest : Expr)
    (headerWord : header.eval pub state mem = (old : Word w))
    (motifWord : motif.eval pub state mem = ((ShrinkMotifOrder.stateNumber X m).val : Word w))
    (arenaWord : arena.eval pub state mem = (A.start : Word w))
    (strideWord : stride.eval pub state mem = (A.stride : Word w))
    (oldFit : old + 42 < 2 ^ w) (nextFit : next + 59 < 2 ^ w)
    (vertices : mem (old + 0) = (Fintype.card X.Base : Word w))
    (laneWord : (mem (old + 3)).val = 2 ^ g)
    (absWord : mem (old + 39) = absolute) (nextWord : mem (old + 40) = (next : Word w))
    (inverseWord : mem (old + 41) = (SlotLevel.inverseHead s heads : Word w))
    (intervalWord : mem (old + 42) = (interval : Word w))
    (layerWord : mem (next + 14) = (layer : Word w))
    (pitchWord : mem (next + 15) = (pitch : Word w))
    (outWord : mem (next + 57) = inc.actualOut)
    (inWord : mem (next + 58) = inc.actualIn) (widthWord : mem (next + 59) = inc.width) :
    let K := inputs a header motif arena stride node dest
    Published X K.tables m heads absolute (b := b) (pub := pub) (state := state) (mem := mem) ∧
      K.half.Stored inc A layer pitch pub state mem ∧
      K.tables.intervalHead.eval pub state mem = (interval : Word w) := by
  intro K
  have oldAt (i : ℕ) (hi : i ≤ 42) := cell_eval header old i headerWord (by omega)
  have newWord := (oldAt 40 (by decide)).trans nextWord
  have newAt (i : ℕ) (hi : i ≤ 59) := cell_eval (cell header 40) next i newWord (by omega)
  refine ⟨⟨motifWord, (oldAt 39 (by decide)).trans absWord,
    (oldAt 41 (by decide)).trans inverseWord, ?_, ?_⟩,
    ⟨arenaWord, strideWord, (newAt 14 (by decide)).trans layerWord,
      (newAt 15 (by decide)).trans pitchWord, (newAt 57 (by decide)).trans outWord,
      (newAt 58 (by decide)).trans inWord, (newAt 59 (by decide)).trans widthWord⟩,
    (oldAt 42 le_rfl).trans intervalWord⟩
  · exact (congrArg Fin.val (oldAt 3 (by decide))).trans laneWord
  · change (cell header 0).eval pub state mem * _ = _
    rw [(oldAt 0 (by decide)).trans vertices]
    exact (Nat.cast_mul ..).symm

end PairSimulation.ShrinkSurvivingSelected

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentSources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source records of a selected shrinking level

The input incidence, old-port lists, sorted ranks, dense demand pairs, term
words, resident directories, slice banks and ordered-slot rectangles occupy
the producing level. The copied successor incidence occupies its own
canonical bank. All components here describe one selected branch at one
chronological level and one memory snapshot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkResidentSources

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.ShrinkBlockInputs Compression.ShrinkMotif ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2 ^ a i) (Shrink.colors (a i)) (2 ^ b i) δ)
variable (sel : SelectedScore.Selection B X) (base : Word w) (positions blocks cur : ℕ)

local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "cut" => tableBase lay cur (0 : Fin 6)
local notation "first" => tableBase lay cur (1 : Fin 6)
local notation "absHead" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X cut) w
local notation "shape" => levelShape (b := b i) X
local notation "nextInc" => packedIncidence lay w (cur + 1) (actualCount shape)

variable {B i X ready sel base positions blocks cur}
variable {before out : Memory w}

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkResidentSources.instDecidableEqBase
theorem successor_actual
    (bounds : Bounds B i X base positions blocks cur)
    (data : (nextInc).ActualColumns (X.shrinkNext B.shrink ready sel) before)
    (agree : SourceTransport.Agree (SelectedPayloadHistory.Cells lay cur) before out) :
    (nextInc).ActualColumns (X.shrinkNext B.shrink ready sel) out := by
  let Y := X.shrinkNext B.shrink ready sel
  let j : Fin (lay).levels := ⟨cur + 1, bounds.nextLive⟩
  have total : IncidenceDirectory.slotCount Y = actualCount shape :=
    (next_counts X B.shrink ready sel).2
  have read (c : Fin 6) (e : (Y.Base × BitWord g) × Fin (2 ^ b i)) :
      out ((nextInc).column c + IncidenceDirectory.actualPort Y e).val =
        before ((nextInc).column c + IncidenceDirectory.actualPort Y e).val := by
    have hi := (IncidenceDirectory.actualPort_lt Y e (w := w)).trans_eq total
    have range := CurrentGraph.column_range lay j _ bounds.nextCapacity bounds.room c _ hi
    apply (agree _ (.inr ⟨?_, range.2⟩)).symm
    apply le_trans _ range.1
    change levelStart lay (cur + 1) + 54 ≤ levelStart lay (cur + 1) + 66
    omega
  exact ⟨fun e ↦ (read 3 e).trans (data.actualOut e),
    fun e ↦ (read 4 e).trans (data.actualIn e), fun e ↦ (read 5 e).trans (data.width e)⟩

theorem absolute_transfer (bounds : Bounds B i X base positions blocks cur)
    (stored : MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absHead before)
    (keep : ∀ x, cut ≤ x → x < first → out x = before x) :
    MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber absHead out := by
  let Z := ShrinkInput.plan X cut
  have ranges := ShrinkInput.range_bounds X cut
  have room : ShrinkInput.stop X cut < 2 ^ w := by
    have tr := bounds.termRoom
    unfold ShrinkInput.termEnd at tr
    omega
  have fit := ranges.2.2.2.trans_lt room
  have rankBefore : Z.ranks ≤ ShrinkInput.widthBase X cut := Nat.le_add_right ..
  have eqn : Z.gathered + Z.B * Z.Q + Z.B * Z.Q = Z.ranks := by
    change _ = Z.gathered + (2 * Z.B) * Z.Q
    ring
  have raw : (absHead).val = Z.gathered + Z.B * Z.Q :=
    Nat.mod_eq_of_lt (show Z.gathered + Z.B * Z.Q < 2 ^ w by omega)
  have below : cut ≤ Z.gathered := by
    have lower := ranges.1.trans ranges.2.1
    change cut ≤ ShrinkInput.rankBase X cut + 2 * Z.A + 2 * Z.B + Z.rectangleSize
    omega
  intro j
  have hj : j.val < Z.B * Z.Q := j.isLt
  have upper := ranges.2.2.2.trans bounds.fresh
  rw [keep _ (by rw [raw]; omega) (by rw [raw]; omega)]
  exact stored j

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenParser
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The private hidden rows consumed by the selected shrinking kernel

At each site the hidden rows occur in the order of the native directory.
Their concatenated bit fields are the entire branch string consumed by the
kernel. The subsequent resident matrix checks contribute no choice bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenSlots

open Compression Compression.ShrinkMotif CompressorRecords ShrinkHistoryRows LocalHistory NetworkKernel
open scoped Classical

variable {a g : ℕ} (X : State a (packingLaneBits a g))

set_option maxHeartbeats 1500000 in
/-- The row for every absorbed edge at this site occurs in the scan. -/
theorem mem_rows (layout : Bool) (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
    (v : (X.Base × BitWord (Shrink.J a)) × BitWord g)
    (h : Placed (X.packingData.shrinkInternalOwner layout) (internalLabel widths layout) v)
    (e : X.packingData.Motif × Fin 4) (hv : v = X.packingData.shrinkInternalOwner layout e) :
    (id X e, List.ofFn (RAMSerialization.wordBits _ (h e hv))) ∈ rows X layout widths v h := by
  exact order_member (residents (hiddenOrder X) (X.packingData.shrinkInternalOwner layout) v)
    (fun u => (id X u.val, List.ofFn (RAMSerialization.wordBits _ (h u.val u.prop)))) ⟨e,hv⟩

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments (fiber_encode)

end PairSimulation.ShrinkHiddenSlots

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkCanonicalJob
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resident job at a physical shrinking substep

The old and new DFS layers determine the actual child and parent nodes.
The private arena and hidden scratch come from the terminal geometry. The
producing substep determines the three external table bases for term records,
AB intervals and surviving intervals.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.ShrinkCanonicalJob

open BurstRAM Compression Compression.ShrinkMotif CompressorRecords
open CompressorRecords.DescriptorSpace CompressorRecords.ShrinkBlockInputs
open CompressorRecords.ShrinkSlots CompressorRecords.ShrinkSliceSweep
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} {δ : ℝ} (X : State (a i) (packingLaneBits (a i) g))
variable (ready : Ready (2 ^ a i) (Shrink.colors (a i)) (2 ^ b i) δ)
variable (sel : SelectedScore.Selection B X) (m : X.packingData.Motif) (party : Fin 6)
variable (base : Word w) (positions blocks cur : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "width" => tableBase L cur (2 : Fin 6)
local notation "slots" => tableBase L cur (3 : Fin 6)
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "stride" => (10 : Word w)
local notation "shape" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "heads" => ShrinkOutput.heads shape role slots
local notation "Z" => ShrinkInput.plan X cut
local notation "absHead" => ShrinkBundlePlan.absoluteHead Z w
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "Y" => X.shrinkNext B.shrink ready sel
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)
local notation "idx" => Fin.val (ShrinkMotifOrder.stateNumber X m)
local notation "split" => ShrinkOutput.splitBank (b := b i) X B.shrink sel term
  (Fin.val stride) role width
local notation "bank" => selectedAllocation B.shrink X sel term 10 width
  (SlotLevel.Shape.subdivisions shape)

variable (sp : ShrinkResidentSources.Bounds B i X base positions blocks cur)

/-- Classical equality on input base vertices for the selected party's canonical allocation and
old-site ordinals. -/
noncomputable local instance instDecidableEqBase_r862368_1 : DecidableEq X.Base := Classical.decEq _
include sp in
theorem rank_room : (Z).stop < 2 ^ w := by
  have h := (ShrinkInput.range_bounds X cut).2.2.2
  exact h.trans_lt ((Nat.le_add_right ..).trans_lt
    ((Nat.le_add_right ..).trans_lt sp.termRoom))

/-- Runtime fit and the identity of the physical interval bank recorded by
the producing slot sweep. -/
structure Geometry : Prop where
  rank : (Z).stop < 2 ^ w
  ab : ShrinkABSliceTable.Layout (ShrinkInput.thickBank X T cut) (ShrinkInput.piecesBank X T cut)
    (Z).B ns nt first
  split_eq : split = bank
  allocation : (bank).Fits
  absolute : (absHead).val + idx < 2 ^ w
  slot : finish shape heads < 2 ^ w
  degree : 2 ^ b i < 2 ^ w
  two : 2 < 2 ^ w
  lanes : 2 ^ g < 2 ^ w
  capacity : Fintype.card (Y).Base * 2 ^ g * 2 ^ b i ≤ 2 ^ w
  termBefore : ShrinkInput.termEnd X cut 10 ≤ endAddress L
  absoluteBefore : (absHead).val + ShrinkTermInputs.motifCount X ≤ endAddress L
  intervalsBefore : (bank).last ≤ endAddress L

end PairSimulation.ShrinkCanonicalJob

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DemandCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four demand endpoints of the selected six-party input -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication VPVNP Compression Compression.ShrinkMotif NetworkKernel PairSimulation
open LocalHistory MapResidentRows MotifEntry
open _root_.OAI.Computability.VPVNP.PairSimulation.ShrinkCallDemandCells (input_bits)
open scoped Classical
noncomputable section

theorem input_word {n : ℕ} (bits : Fin n → Bool) :
    inputBits ((RAMSerialization.wordBits n).symm bits) = bits := funext (input_bits bits)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a selected resident shrinking map with its incident bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows
open StackInterpreter MotifGrid MotifBlocks MotifConversion LocalHistory NativeGrid TerminalWords
open scoped Classical Fin.CommRing
noncomputable section

theorem label_eq {w : ℕ} (v : Fin 6) (hw : 6 < 2^w) :
    label (wordBits (v.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) = ⟨v⟩ := by
  simp only [label,capped,value_native,Fin.val_cast_of_lt (v.isLt.trans hw),tally_length,
    Nat.min_eq_left v.isLt.le,Iter.entry]

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSharedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a selected shrinking map's shared hidden wire by its dense ID -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NativeGrid CompressorRecords ShrinkHistoryRows
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

theorem shared_room {w a g : ℕ} (X : State a (packingLaneBits a g)) (cut : ℕ)
    (fit : ShrinkInput.termEnd X cut 10 < 2^w) : (hiddenOrder X).length ≤ 2^w := by
  change ShrinkTermInputs.motifCount X * 4 ≤ _
  rw [ShrinkTermSelection.motifCount_eq]
  let M := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks a
  change ShrinkInput.stop X cut + 2*M + M*10 < 2^w at fit
  change M*4 ≤ _
  omega

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end


