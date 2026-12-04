-- Prove2me | Definitions.hex_e8.hex_7d.Def_OAIQ684E022
-- name    : OAIQ684E022
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:53:47.917357+00:00
-- url     : https://prove2.me/theorems/e87d4a4b-253d-5fcb-a2a9-2046164d01b4
-- title:
--   Definitions bundle OAIQ684E022 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 9 declarations of OpenAI's Lean: 3 definitions, 1 inductive type or structure and 5 theorems. The definitions and types are `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.SelectorSite.ofPacket`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.SelectorSite.ofPrepared`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.workerInput`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: [`MultitapeWeakETH_ShrinkMapEntry`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkMapEntry.lean), [`MultitapeWeakETH_ShrinkMapRecord`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkMapRecord.lean), [`MultitapeWeakETH_ShrinkSharedTape`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/MultitapeWeakETH/ShrinkSharedTape.lean), [`VPVNP_CompressorSelectorSitePacket`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorSelectorSitePacket.lean), [`VPVNP_CompressorShrinkPhysicalWorkerInput`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkPhysicalWorkerInput.lean), [`VPVNP_CompressorShrinkScheduledGeometry`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/CompressorShrinkScheduledGeometry.lean), [`VPVNP_PairShrinkPhysicalSourceBounds`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/PairShrinkPhysicalSourceBounds.lean).
--
--   **Imports.** It imports the bundles `OAIQ684E018`, `OAIQ684E019`, `OAIQ684E037` and `OAIQ684E020` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E025` and `OAIQ684E026`; the statements `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.sourceWorker`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result.prefix_rate` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.run`; the proofs of `OAI.Computability.VPVNP.CompressorRecords.RefreshSelector.mountBefore`, `OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.PassRun.ofPacketGroups`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.sourceWorker`, `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result.prefix_rate` and `OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.run`.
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
import Definitions.hex_a5.hex_ee.Def_OAIQ684E018
import Definitions.hex_b5.hex_12.Def_OAIQ684E019
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Definitions.hex_4c.hex_98.Def_OAIQ684E020

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkPhysicalSourceBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

variable (round : ℕ)
local notation "here" => (S.steps + 1) * round + i.val

/-- Derive the resident-source bounds from a live block in the actual schedule. -/
theorem bounds (live : round < blocks) (size : X.positions ≤ positions)
    (room : endAddress lay < 2 ^ w) : Bounds B i X base positions blocks here := by
  have next : here + 1 < (lay).levels := by
    change here + 1 < 1 + (S.steps + 1) * blocks
    have rounds := Nat.mul_le_mul_left (S.steps + 1) live
    rw [Nat.mul_succ] at rounds
    have stepBound := i.isLt
    omega
  let level : Fin (lay).levels := ⟨here, by omega⟩
  have oldSize : IncidenceDirectory.slotCount X ≤ slotCapacity lay := by
    have positionsEq : Fintype.card X.Base * 2 ^ packingLaneBits (a i) g = X.positions := by
      simp only [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv _),
        Fintype.card_fin]
    have degree : 2 ^ (a i) ≤ slotDegree S :=
      (Finset.le_sup (f := fun j : Fin (S.steps + 1) ↦ 2 ^ S.degreeExponent j)
        (Finset.mem_univ i.castSucc)).trans (le_max_right ..)
    change Fintype.card X.Base * 2 ^ packingLaneBits (a i) g * 2 ^ (a i) ≤ positions * slotDegree S
    rw [positionsEq]
    exact Nat.mul_le_mul size degree
  have space := ShrinkOutput.table_space B i X base positions blocks round live size room
  obtain ⟨_, newSize, _, _⟩ :=
    ShrinkSlotCalendar.physical_space B i X base.val positions blocks level rfl size room
  obtain ⟨_, termEnd, _, _, _, _, slotEnd, _, residentEnd⟩ :=
    BlockLevelFit.shrink B base.val positions blocks level rfl i X size room
  exact ⟨next, room, oldSize, newSize,
    termEnd.within.trans (tableEnd_le_tableBase lay here (show (0 : Fin 6) < 1 by decide)),
    space.termRoom, space.abAfter, space.fresh, space.widthAfter, space.slotAfter, space.packedRoom,
    space.slotRoom, residentEnd.next, slotEnd.next⟩

end PairSimulation.ShrinkResidentSources

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectorSitePacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing a native selector from its prepared source visit

The source worker carries the demand rows in the data suffix. The calendar
and launcher write their own fields below that suffix, so the worker can
use the actual prepared memory at this occurrence. Comparing the launch
with the evaluated recipe identifies all four public address parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace.SelectorSite

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open SelectedTerms BlockPlanner
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass R X b n}
    {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w}
    {cap small ordinal total : ℕ} {m raw : Memory w}

local notation "script" => BlockProgram.script B
local notation "pt" => Workspace.ports (arity (Script.catalog (BlockProgram.script B))) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (Script.size (BlockProgram.script B))
  (Script.size (BlockProgram.script B)))
local notation "H" => levelStart L 0

/-- A prepared recipe suffices even at a selector for which there is no
accepting term. No completed choice run is needed to install its table. -/
noncomputable def ofPrepared (I : WorkerInput o w) (pkt : SourceOnline.Packet script w)
    (worker : SourceWorker I L pkt) (prepared : SourceOnline.Prepared script L (pub 2) ordinal total pkt)
    (recipeClock : ((script).plan.recipes pkt.stage.phase).2.code.length+1+2*Online.N (script).size (script).size+5 ≤ small)
    (dataClock : pkt.stage.fuel+3+4*(((script).catalog pkt.stage.phase).params+1)+2*Online.N (script).size (script).size+5 ≤ small)
    (clock : small ≤ cap) (hg : arity (script).catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : H < 2^w) (count : ordinal < total) (room : total ≤ directoryRows L)
    (agree : Agree (H ≤ ·) pkt.input m) (htag : m (pt).tag.val = tag)
    (ord : (m (pt).ordinal.val).val = ordinal) (rows : (m (pt).rows.val).val = total)
    (stride : m ((pt).directory-1).val = (levelWords L : Word w)) : SelectorSite o L pub cap small m := by
  let j := pkt.stage.phase
  let physical := Directory.prepared (script).catalog pt (Online.rowInput (script).plan pt m j)
  have live : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord.symm ▸ rows.symm ▸ count)
  have atRow : (m (pt).ordinal.val).val < directoryRows L := ord.symm ▸ count.trans_le room
  have preserve : Agree (H ≤ ·) m physical := OnlineFootprint.prepared script L (pub 2) hg hb fit m j atRow
  let mounted := I.rebase physical H worker.readable (fun x hx => (worker.inputs x hx).trans ((agree x hx).trans (preserve x hx)))
  obtain ⟨phase,launch⟩ := prepared m agree ord rows htag stride
  have evaluated := SourceOnline.evaluated_launch script (pub 2) L hg hb fit m j pkt.stage.fuel pkt.stage.choices atRow live
  have start : (script).operand (pub 2) m j ((script).visit j).initial = 0 :=
    evaluated.start.symm.trans (launch.start.trans worker.start)
  have stop : ((script).operand (pub 2) m j ((script).visit j).stop).val = o.motifCount :=
    (congrArg Fin.val (evaluated.stop.symm.trans launch.stop)).trans worker.stop
  have args (z) : (script).operand (pub 2) m j (((script).visit j).params z) =
      TermWorker.catalogWords (grid o).block (grid o).demandOrder.entries (grid o).supplyOrder.entries
        (script).catalog j mounted.addr worker.code z :=
    (congrFun evaluated.params z).symm.trans ((congrFun launch.params z).trans (worker.params z))
  have fuel : mounted.fuel+3+4*(((script).catalog j).params+1)+2*Online.N (script).size (script).size+5 ≤ small :=
    worker.fuel ▸ dataClock
  let boundary := mounted.selectorStart script L (pub 2) hg hb fit m j worker.code worker.width
    worker.readable worker.writable start stop args (ord.symm ▸ phase) atRow live
    (recipeClock.trans clock) (fuel.trans clock) rfl
  refine ⟨mounted,j,boundary,worker.writable,?_,?_⟩
  · rw [boundary.phase]
    exact recipeClock
  · rw [boundary.fuel,boundary.worker]
    exact fuel

/-- Extract the recipe and the two instruction bounds from an actual
singleton packet group, and mount its worker on the supplied live boundary. -/
noncomputable def ofPacket (I : WorkerInput o w) (pkt : SourceOnline.Packet script w)
    (worker : SourceWorker I L pkt) (group : SourceOnline.Group script L (pub 2) small ordinal total raw [pkt])
    (clock : small ≤ cap) (hg : arity (script).catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : H < 2^w) (count : ordinal < total) (room : total ≤ directoryRows L)
    (agree : Agree (H ≤ ·) raw m) (htag : m (pt).tag.val = tag)
    (ord : (m (pt).ordinal.val).val = ordinal) (rows : (m (pt).rows.val).val = total)
    (stride : m ((pt).directory-1).val = (levelWords L : Word w)) : SelectorSite o L pub cap small m :=
  ofPrepared I pkt worker (by simpa using group.prepared 0)
    (group.checked pkt List.mem_cons_self).recipeClock (group.checked pkt List.mem_cons_self).dataClock
    clock hg hb fit count room (group.chronological.1.symm ▸ agree) htag ord rows stride

end CompressorRecords.ScheduledTrace.SelectorSite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking calendar through the selected geometry

The first twenty-one visits prepare the physical selector input. One visit
runs the prescribed selection. The following fourteen visits score its
terms and build the selected placement, role, and child directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledGeometry

open BurstRAM BlockPlanner DescriptorSpace Compression BlockHeaderRun SourceOnline SourceTransport
open ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {w : ℕ}

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
variable {g w : ℕ} (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
variable (sel : SelectedScore.Selection B X) (tape : List Bool) (base : Word w) (positions blocks t : ℕ)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (Schedule.arity (Script.catalog (BlockProgram.script B))) base
local notation "first" => (S.steps+1)*t
local notation "level" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "offset" => List.length (Script.initial prog)+t*List.length (Script.block prog)+List.length (BlockIndex.earlier B i)
local notation "total" => directoryRows L
local notation "Pkt" => SourceOnline.Packet prog w
variable (old new : Fin (BlockProgram.layout B base.val positions blocks).levels) (m : Memory w)
local notation "start" => tableBase L old (0 : Fin 6)
local notation "T" => packedIncidence L w old (DemandRAM.oldCount X)
local notation "initial" => finalMemory level L old new m
local notation "headers" => BlockHeaderRun.reports level L old new m
local notation "s" => levelShape (b := ShrinkBlockInputs.b i) X
local notation "rawHeader" => ShrinkHeaderReads.Header i X T start L first
local notation "headBank" => PortRefresh.TraversalHeaders.HeadBank L

set_option maxHeartbeats 1800000

/-- A scheduled execution of shrink geometry in 36 packets. The 21 prefix packets, selector and
14 suffix packets reproduce the branch events and leave the required headers and head banks
in memory before output. -/
structure Result (fuel : ℕ) (p : ShrinkBranch.Prefix X T start fuel initial)
    (v : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w) fuel initial p sel) (cap : ℕ) (pre : List Pkt) (selector : Pkt) (tail : List Pkt) : Prop where
  prefixGroup : Group prog L base cap offset total m pre
  prefixLength : pre.length = 21
  prefixEmpty : ∀ q ∈ pre, ∀ bs ∈ q.stage.choices, bs = []
  prefixReports : pre.flatMap SourceWalk.Packet.reports = headers++p.reports
  prefixPost : post m pre = p.beforeTerm
  selected : Group prog L base cap (offset+21) total p.beforeTerm [selector]
  selectInput : selector.input = p.beforeTerm
  selectStage : selector.stage = ShrinkTermOnline.globalVisit B i X T start sel fuel .select
  selectChoices : selector.stage.choices = List.ofFn (ShrinkTermSelection.tapes B.shrink X sel w)
  selectReports : selector.reports = v.terms
  selectOutput : selector.output = after p.beforeTerm (eventLog v.terms)
  suffix : Group prog L base cap (offset+22) total selector.output tail
  suffixLength : tail.length = 14
  suffixEmpty : ∀ q ∈ tail, ∀ bs ∈ q.stage.choices, bs = []
  suffixTapes : tail.flatMap (fun q => q.stage.choices) = List.replicate (SelectedTailPackets.selectedCalls X) []
  suffixEvents : eventLog (tail.flatMap SourceWalk.Packet.reports) = eventLog v.geometry.reports
  whole : Group prog L base cap offset total m (pre++selector::tail)
  length : (pre++selector::tail).length = 36
  events : eventLog ((pre++selector::tail).flatMap SourceWalk.Packet.reports) =
    eventLog ((headers++p.reports)++v.reports)
  final : post m (pre++selector::tail) = v.beforeOutput
  beforeHeader : rawHeader p.beforeTerm
  beforeRows : p.beforeTerm (pt).rows.val = (total : Word w)
  beforePitch : p.beforeTerm ((pt).directory-1).val = (levelWords L : Word w)
  header : rawHeader v.beforeOutput
  rows : v.beforeOutput (pt).rows.val = (total : Word w)
  pitch : v.beforeOutput ((pt).directory-1).val = (levelWords L : Word w)
  oldHeads : headBank old (DemandRAM.oldCount X) v.beforeOutput
  nextHeads : headBank new (actualCount s) v.beforeOutput
  frame : ∀ x, x < start ∨ levelStart L new ≤ x → v.beforeOutput x = initial x

end CompressorRecords.ShrinkScheduledGeometry

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPhysicalWorkerInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selector input at the actual shrinking branch

The AB and CD reads of the paired gather establish the exact demand
rows in its output memory. These rows and the packed term addresses
instantiate the physical worker input used by the reverse selector proof.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkCurrentBranch

open BurstRAM Compression SelectedTerms PairSimulation.LocalHistory
open scoped Classical Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
variable {g w : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
variable (T : IncidenceDirectory w) (start fuel : ℕ) {m : Memory w} (p : ShrinkBranch.Prefix X T start fuel m)
local notation "o" => (PassOrigin.shrink i rfl X : PassOrigin B f hf (B.shrinkPassAt f hf i rfl X))
local notation "dense" => ShrinkInput.demandHead (w := w) X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "thick" => ShrinkInput.thickBank X T start
local notation "cd" => ShrinkInput.cdBank X T start
local notation "ab" => ShrinkInput.piecesBank X T start

theorem pairs (space : ShrinkInput.termEnd X start 10 < 2^w) (cost : ShrinkDemandGather.cost < fuel) :
    ShrinkTermInputs.statePairs X dense p.beforeTerm := by
  let ref := after p.input.post (eventLog p.absolute)
  have fit : ShrinkInput.stop X start < 2^w := by unfold ShrinkInput.termEnd at space; omega
  have rows := (p.input.keepAbsoluteFrame fit p.absoluteRun.frame).stored
  obtain ⟨r,scan,data⟩ := ShrinkTermInputs.gather X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth
    X.shrinkNumber X.shrinkOrder thick cd ab dense ref rows (ShrinkInput.termLayout X T start 10 space).1 cost
  have eqn := Option.some.inj (scan.run.symm.trans p.gatherRun.run)
  subst r; exact data

set_option maxHeartbeats 1000000 in
/-- Build the motif term worker's input at the end of the actual gather prefix, with the stored
demand pairs, ten-word descriptor addresses and private-fuel bound. -/
def workerInput (fit : ShrinkBranch.PrefixFits B X T start (10 : Word w) fuel) : WorkerInput o w := by
  have ten : (10 : Word w).val = 10 := Nat.mod_eq_of_lt (fit.wide.trans_lt (10 : Word w).isLt)
  have space := fit.termRoom
  rw [ten] at space
  let bounds := ShrinkInput.termLayout X T start 10 space
  let sep := bounds.2.2.1
  let room := bounds.2.2.2
  let L := ShrinkTermInputs.termRows X dense term 10 le_rfl sep room
  have data := ShrinkTermInputs.inputs X dense term 10 le_rfl sep room p.beforeTerm (pairs i X T start fuel p space fit.gatherClock)
  exact ⟨L,ShrinkTermSelection.addr dense term 10,
    TermWorker.addresses_strided (dense).val (term).val 2 10 le_rfl le_rfl sep room,
    p.beforeTerm,data,fit.termWords,fuel,fit.termClock⟩

end CompressorRecords.ShrinkCurrentBranch

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapRecord
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Demand and payload records of a resident shrinking map -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open VPVNP BurstRAM BurstRAM.PrivateRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows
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
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "side" => SelectedFinish.chosen B X sel

set_option maxHeartbeats 1800000 in
/-- Read both demand widths, all eight payload widths and the repetition count from
the term belonging to this occurrence. -/
theorem item_fields (stored : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem)
    (v : Site X) (j : Fin (order X side v).length) (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
    (owner : p 0 = ((siteIndex X v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (index : p 1 = (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) :
    let ev := Expr.eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem
    let motif := (entry X side v j).1
    let demand := X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth motif
    (∀ d, ev ((inputs (a i)).demand d) = (demand d : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) ∧
      (∀ e, ev ((inputs (a i)).payload e) = ((sel motif).val e : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) ∧
      ev (inputs (a i)).copies = ((MotifConversion.repetitions B.shrink demand : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
  intro ev motif demand
  let term := ShrinkInput.termHead (w:=w) X cut
  let dense := ShrinkInput.demandHead (w:=w) X cut
  let scratch : ShrinkCallFields.Scratch := ⟨0,0,0,0⟩
  have id := (item_read B i X sel base positions blocks n cur mem stored v j p owner index).1
  have h : ShrinkCallFields.Stored p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem X motif (inputs (a i)) scratch term dense 10 side (fun _ => 0) :=
    ⟨id,rfl,rfl,rfl,rfl,stored.words.level.termHead,stored.words.level.termStride,stored.words.level.layout,
      stored.words.level.demandHead,fun _ => rfl⟩
  let M := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks (a i)
  have room := stored.bounds.termRoom
  change ShrinkInput.stop X cut + 2*M + M*10 < 2^w at room
  have mfit : (ShrinkMotifOrder.stateNumber X motif).val < M := (ShrinkMotifOrder.stateNumber X motif).isLt
  have tval : term.val = ShrinkInput.stop X cut + 2*M := Nat.mod_eq_of_lt (by omega)
  have dval : dense.val = ShrinkInput.stop X cut := Nat.mod_eq_of_lt (by omega)
  have result := ShrinkCallFields.fields_eval (inputs (a i)) scratch term dense 10 side (fun _ => 0) h
    stored.sources.pairs (stored.sources.terms motif) (by rw [dval]; omega) (by rw [tval]; omega) (0 : Fin 6)
  exact ⟨fun d => result (.demand d),fun e => result (.payload e),result .copies⟩

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkMapEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a selected resident shrinking map with its incident bit fields -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open CompressorRecords DescriptorSpace PhaseRecipe PairSimulation ShrinkBlockInputs MapResidentRows
open StackInterpreter MotifGrid MotifBlocks MotifConversion LocalHistory NativeGrid TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {A k : Type} [Codec A] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "Q" => ShrinkHidden.Indexed A
variable (read : A × Bits.Word → Bits.Word) (hr : Poly read)
variable (readD : Bool × Bool → ShrinkHidden.Indexed A × Tally → Bits.Word)
  (readS : Bool × (Bool × Fin 4) → ShrinkHidden.Indexed A × Tally → Bits.Word)

include hr in
set_option maxHeartbeats 1800000 in
/-- The selected occurrence's own demand and term rows supply the numerical parameters.
The four field equations concern only the endpoints incident to its actual party. -/
theorem entry_program (hd : ∀ d : Bool × Bool, Poly (readD d)) (hs : ∀ s : Bool × (Bool × Fin 4), Poly (readS s))
    (number : (parameterData B.shrink).Entry → ℕ) :
    ∃ run : Q → Option (List Tally), Poly run ∧ ∀ {w g : ℕ} (ctx : A)
      (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let L := BlockProgram.layout B base.val positions blocks
      let e := entry X (SelectedFinish.chosen B X sel) v j
      let q : Q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      ∀ I : EntryInput B.shrink,
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      I.party = e.2 → I.demand = X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth e.1 →
      I.payload = (sel e.1).val → X.maxWireWidth ≤ cap → fieldFactor B.shrink * (X.maxWireWidth+1) ≤ cap →
      cap < 2^w →
      (∀ d (h : I.party=demandSource d), readD (false,d) (q,tally (I.demand d)) =
        List.ofFn (MotifEntry.inputBits (I.demandBits.1 d h))) →
      (∀ d (h : I.party=demandTarget d), readD (true,d) (q,tally (I.demand d)) =
        List.ofFn (MotifEntry.inputBits (I.demandBits.2 d h))) →
      (∀ s (h : I.party=supply.src s), readS (false,s) (q,tally (supplyWidths B.shrink I.demand I.payload s)) =
        List.ofFn (MotifEntry.inputBits (I.supplyBits.1 s h))) →
      (∀ s (h : I.party=supply.dst s), readS (true,s) (q,tally (supplyWidths B.shrink I.demand I.payload s)) =
        List.ofFn (MotifEntry.inputBits (I.supplyBits.2 s h))) →
      run q = (ShrinkRole.MapWitness.names B I).map (List.map (tally ∘ number)) := by
  choose eval cost correct using ShrinkHidden.expression read hr
  let getParty (q : Q) := label (eval (party (a i)) q)
  let get (e : Expr) (q : Q) := capped (eval e q,q.1.1.2)
  let I₀ := inputs (a i)
  let make := MotifFields.bufferInput B.shrink getParty (fun d => get (I₀.demand d)) (fun e => get (I₀.payload e)) readD readS
  have costGet (e : Expr) : Poly (get e) := ((cost e).pair (show Poly (fun q : Q => q.1.1.2) by fun_prop)).compose capped_poly
  have cc : Poly make := MotifFields.bufferInput_poly _ _ _ _ _ _ ((cost (party _)).compose label_poly)
    (fun _ => costGet _) (fun _ => costGet _) hd hs
  obtain ⟨block,bc,run⟩ := MotifFields.fixed_program B.shrink demandMass_pos number
  refine ⟨fun q => block (make q),cc.compose bc,?_⟩
  intro w g ctx X sel base positions blocks n cur cap mem v j L e q I rd data pp dd ss dw pw limit outD inD outS inS
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let head := (levelStart L cur : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  have ev (op : Expr) : eval op q = wordBits (Expr.eval p head mem op) := correct op ctx head cap _ _ mem rd
  have partyEq := (item_read B i X sel base positions blocks n cur mem data v j p rfl rfl).2
  obtain ⟨demand,payload,_⟩ := item_fields B i X sel base positions blocks n cur mem data v j p rfl rfl
  have fit := data.words.oldRoom
  have who : getParty q = ⟨I.party⟩ := by
    unfold getParty
    rw [ev]
    exact (congrArg label (congrArg wordBits partyEq)).trans ((label_eq e.2 (by omega)).trans (congrArg Label.mk pp.symm))
  have sizes (op : Expr) (k : ℕ) (val : Expr.eval p head mem op = (k : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (ok : k ≤ cap) :
      get op q = tally k := by
    change tally (min (Bits.value (eval op q)) (tally cap).length) = _
    rw [ev,val,value_native,Fin.val_cast_of_lt (ok.trans_lt limit),tally_length,Nat.min_eq_left ok]
  have dwidth (d : Bool) : get (I₀.demand d) q = tally (I.demand d) := by
    rw [dd]
    exact sizes _ _ (demand d) ((X.packingData.shrinkDemandWidths_le (State.two_le_packingColors _)
      (Nat.two_pow_pos _) X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) e.1 d).trans dw)
  have pwidth (s : Bool × Fin 4) : get (I₀.payload s) q = tally (I.payload s) := by
    rw [ss]
    have h := X.packingData.shrinkTerm_bounds (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) B.shrink e.1 (sel e.1)
    exact sizes _ _ (payload s) ((h.2 s).1.trans pw)
  have sync : make q = MotifFields.fixedInput B.shrink I :=
    MotifFields.bufferInput_eq _ _ _ _ _ _ q I who dwidth pwidth outD inD outS inS
  exact (congrArg block sync).trans (run I)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSharedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a selected shrinking map's shared hidden wire by its dense ID -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NativeGrid CompressorRecords ShrinkHistoryRows
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open _root_.OAI.Computability.MultitapeWeakETH.ShrinkHidden (publicWords)
open scoped Classical Fin.CommRing
noncomputable section

variable {D k : Type} [Codec D] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  (read : D × Bits.Word → Bits.Word) (hr : Poly read) (bank : D → List Bits.Word × List Bits.Word) (hb : Poly bank)

include hr hb in
set_option maxHeartbeats 600000 in
/-- Both ends of each absorbed edge read the same ID and field, even if
the selected row lies at either end of a loop. -/
theorem shared_program (t : Fin 4) :
    ∃ run : ShrinkHidden.Indexed D → Bits.Word, Poly run ∧ ∀ {g w : ℕ} (ctx : D)
      (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
      (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (positions blocks n cur cap : ℕ) (mem : Memory w)
      (v : Site X) (j : Fin (order X (SelectedFinish.chosen B X sel) v).length),
      let side := SelectedFinish.chosen B X sel
      let m := rowMotif X side v j
      let L := BlockProgram.layout B base.val positions blocks
      let q := (ShrinkHidden.query ctx ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) cap (siteIndex X v).val,tally j.val)
      ∀ (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
        (h : Placed (X.packingData.shrinkInternalOwner side) (internalLabel widths side) v)
        (own : v = X.packingData.shrinkInternalOwner side (m,t)),
      let rows := ShrinkHiddenSlots.rows X side widths v h
      (∀ p : _root_.OAI.Computability.VPVNP.BurstRAM.Word w, read (ctx,wordBits p) = wordBits (mem p.val)) →
      CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem →
      bank ctx = (rows.map (fun r => wordBits (r.1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),rows.map Prod.snd) →
      run q = List.ofFn (RAMSerialization.wordBits _ (h (m,t) own)) := by
  obtain ⟨key,cost,correct⟩ := ShrinkHidden.expression read hr (sharedKey (a i) t)
  let run (q : ShrinkHidden.Indexed D) := ShrinkHidden.fetch (key q,bank q.1.1.1.1)
  have cp : Poly run := (cost.pair ((show Poly (fun q : ShrinkHidden.Indexed D => q.1.1.1.1) by fun_prop).compose hb)).compose ShrinkHidden.fetch_poly
  refine ⟨run,cp,?_⟩
  intro g w ctx X sel base positions blocks n cur cap mem v j side m L q widths h own rows rd data bk
  let p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w := publicWords (siteIndex X v).val j.val
  let head := ((levelStart L cur : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  have dense := (item_read B i X sel base positions blocks n cur mem data v j p rfl rfl).1
  have kword : (sharedKey (a i) t).eval p head mem = (ShrinkHiddenSlots.id X (m,t) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    change (ordinal (a i)).eval p head mem * 4 + (t.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = _
    rw [dense,ShrinkHiddenSlots.id_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have selected := (correct ctx head cap (siteIndex X v).val j.val mem rd).trans (congrArg wordBits kword)
  change ShrinkHidden.fetch (key q,bank ctx) = _
  rw [bk,selected]
  exact ShrinkHidden.hidden_field X side widths v (shared_room X _ data.bounds.termRoom) h (m,t) own

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end


