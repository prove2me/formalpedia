-- Prove2me | Definitions.hex_a5.hex_ee.Def_OAIQ684E018
-- name    : OAIQ684E018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T19:41:56.715637+00:00
-- url     : https://prove2.me/theorems/a5ee46fc-0802-5026-a6ac-0dbaef56c393
-- title:
--   Definitions bundle OAIQ684E018 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.MultitapeWeakETH.main_of_weakETH`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 20 declarations of OpenAI's Lean: 1 definition and 19 theorems. The definitions and types are `OAI.Computability.MultitapeWeakETH.ShrinkMap.SiteArguments.query`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/Algorithms, lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `MultitapeWeakETH_HistoryHidden`, `MultitapeWeakETH_HistoryShrinkBounds`, `MultitapeWeakETH_ShrinkDemandAddress`, `MultitapeWeakETH_ShrinkHiddenCapacity`, `MultitapeWeakETH_ShrinkMapRecord`, `MultitapeWeakETH_ShrinkSiteArguments`, `MultitapeWeakETH_SupplyPacket`, `VPVNP_CompressorCompiledResident`, `VPVNP_CompressorShrinkSelectedTailPackets`, `VPVNP_CompressorShrinkSliceInterval`, `VPVNP_PairShrinkCanonicalJob`, `VPVNP_PairShrinkHiddenRows`, `VPVNP_PairShrinkResidentSources`, `VPVNP_PairShrinkRolePackedHidden`, `VPVNP_PairSimulationMapResidentRows`.
--
--   **Imports.** It imports the bundles `OAIQ684E013`, `OAIQ684E014` and `OAIQ684E015` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684E021`, `OAIQ684E022` and `OAIQ684E023`; the proof of `OAI.Computability.VPVNP.CompressorRecords.SelectedTailPackets.selected_group`.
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
import Mathlib.Data.LawfulXor.Basic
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
import Definitions.hex_d0.hex_1a.Def_OAIQ684E013
import Definitions.hex_43.hex_b9.Def_OAIQ684E014
import Definitions.hex_02.hex_79.Def_OAIQ684E015

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedTailPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The four chronological placement, role and child-directory packets -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner PhaseRecipe SourceTransport DescriptorSpace SelectedArena
open ShrinkHistoryTrace
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (I : SelectedPlan.Inputs) (X : State a (packingLaneBits a g))
  (term : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)
local notation "stride" => (I.termStride : Word w)

variable (D : ℕ → Prop) (pub : Fin 5 → Word w) (st : Word w)

variable (L : DescriptorSpace.Layout)

theorem roleEnd_value (m : Memory w) (rd : SelectedPlan.Reads I X p₀ T term pub st m) :
    (SelectedPlan.roleEnd I).eval pub st m = SelectedFinish.counts X term stride := by
  change (SelectedPlan.roleBase I).eval pub st m + 4*I.oldSlots.eval pub st m = _
  rw [SelectedPlan.roles_head I X p₀ T term pub st m rd,rd.slots,DemandRAM.count_eq X]
  change (SelectedArena.roleBase X term stride : Word w)+4*(DemandRAM.absoluteCount X : Word w) =
    ((SelectedArena.roleBase X term stride+4*DemandRAM.absoluteCount X : ℕ) : Word w)
  push_cast; rfl

theorem rows_value (m : Memory w) (rd : SelectedPlan.Reads I X p₀ T term pub st m) :
    (SelectedPlan.childRows I).eval pub st m = SelectedFinish.rows X term stride := by
  change (SelectedPlan.roleEnd I).eval pub st m + I.newSites.eval pub st m = _
  rw [roleEnd_value I X term p₀ T pub st m rd,rd.nextSites]
  exact (Nat.cast_add ..).symm

end CompressorRecords.SelectedTailPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSliceInterval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shrinking tables survive writes to the descriptor header

The AB and CD interval lookups use cells between the first slice table and
the ordered-slot workspace. The forward and inverse slot lookups use cells
in the workspace. The two transfers only need agreement on those ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif MotifBlocks MotifGrid
open ShrinkBlockInputs ShrinkSliceSweep SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing

namespace ShrinkOutput

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {i : Fin S.steps}
variable {g w : ℕ} {X : State (a i) (packingLaneBits (a i) g)} {sel : SelectedScore.Selection B X}
variable {term stride : Word w} {first width slotStart : ℕ}

local notation "sh" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "alloc" => splitBank (b := b i) X B.shrink sel term stride.val role width
local notation "base" => widthBase X term.val stride.val role width
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

set_option maxHeartbeats 900000 in
/-- Slice-table readbacks require agreement only from the AB base through
the end of the CD tables. Earlier header or resident cells may be written. -/
theorem SliceReadbacks.transfer_interval {T : IncidenceDirectory w} {start : ℕ} {before post : Memory w} {δ : ℝ}
    (h : SliceReadbacks B i X sel term stride first width before)
    (ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ)
    (termRoom : ShrinkInput.termEnd X start stride.val < 2^w) (fresh : ShrinkInput.stop X start ≤ first)
    (widthAfter : first+(ShrinkInput.plan X start).B*IndexedStarts.capacity ns nt ≤ width)
    (slotAfter : (alloc).last ≤ slotStart) (slotRoom : slotStart < 2^w) (wide : 10 ≤ stride.val)
    (packedRoom : stop (b := b i) X term.val stride.val role width < 2^w)
    (frame : ∀ x, first ≤ x → x < slotStart → post x = before x) :
    SliceReadbacks B i X sel term stride first width post := by
  have fit := fits X B.shrink sel term stride.val role width ready wide packedRoom
  have room := (width_le_slots (b := b i) X term stride.val role width).trans slotAfter
  have abEnd := widthAfter.trans ((retained_room X term stride.val role width).trans room)
  have lo : first ≤ base := (Nat.le_add_right _ _).trans (widthAfter.trans (retained_room X term stride.val role width))
  refine ⟨abFields_transfer_interval (T := T) h.abFields termRoom fresh abEnd slotRoom frame,?_,?_⟩
  · intro j
    apply (h.intervals j).keep
    intro x hx
    have low : (alloc).widthBase ≤ x := le_of_not_gt fun below => hx ((alloc).rowOutside fit j x (.inl below))
    exact frame x (lo.trans low) (lt_of_not_ge fun beyond => hx ((alloc).rowOutside fit j x (.inr (slotAfter.trans beyond))))
  · intro j
    have bound := SlotWidthScan.splitOffset_lt X.packingData (sh).subdivisions X.baseIndex
      (bitWordFinEquiv (Shrink.J (a i))) (bitWordFinEquiv g) j
    have last : base+(absoluteCount X*4)*(∑ t,(sh).subdivisions t) ≤ slotStart := (Nat.le_add_right _ _).trans slotAfter
    rw [frame _ (lo.trans (Nat.le_add_right _ _)) ((Nat.add_lt_add_left bound base).trans_le last)]
    exact h.sparseWidths j

end ShrinkOutput

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentSources
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
local notation "resident" => tableBase lay cur (5 : Fin 6)
local notation "dense" => ShrinkInput.demandHead (w := w) X cut
local notation "side" => SelectedFinish.chosen B X sel
local notation "sourceInc" => packedIncidence lay w cur (DemandRAM.oldCount X)

variable {B i X ready sel base positions blocks cur}
variable {before out : Memory w}

attribute [local instance] OAI.Computability.VPVNP.PairSimulation.ShrinkResidentSources.instDecidableEqBase
/-- Transfer all typed inputs to the memory of a later parser call. Only
the producing level and the successor's pointer and incidence bank are
used, so writes to its scalar header and workspace are allowed. -/
theorem Data.transfer (d : Data B i X ready sel base positions blocks cur before)
    (bounds : Bounds B i X base positions blocks cur)
    (agree : SourceTransport.Agree (SelectedPayloadHistory.Cells lay cur) before out) :
    Data B i X ready sel base positions blocks cur out := by
  let next := levelStart lay (cur + 1)
  have keep (x : ℕ) (low : levelStart lay cur ≤ x) (high : x < next) : out x = before x :=
    (agree x (.inl ⟨low, high⟩)).symm
  have fit : next < 2 ^ w := (levelStart_mono lay bounds.nextLive.le).trans_lt bounds.room
  have header : levelStart lay cur + 66 ≤ next := by
    change levelsBase lay + cur * levelWords lay + 66 ≤ levelsBase lay + (cur + 1) * levelWords lay
    rw [Nat.succ_mul]
    have hw : 66 ≤ levelWords lay := by
      change 66 ≤ 66 + 6 * slotCapacity lay + 6 * tableWords lay
      omega
    omega
  have step : (10 : Word w).val = 10 := Nat.mod_eq_of_lt (show 10 < 2 ^ w by omega)
  have interval (x : ℕ) (lo : cut ≤ x) (hi : x < first) : out x = before x :=
    keep x ((table_range lay cur (0 : Fin 6)).1.trans lo)
      (hi.trans_le (table_range lay cur (1 : Fin 6)).2)
  have src := bounds.oldTables d.old fun x lo hi ↦
    keep x ((Nat.le_add_right ..).trans lo) (hi.trans_le (table_range lay cur (1 : Fin 6)).2)
  have denseRoom : ShrinkInput.stop X cut < 2 ^ w := by
    have tr := bounds.termRoom
    unfold ShrinkInput.termEnd at tr
    omega
  have cutBefore := ShrinkInput.range_bounds X cut
  have low : cut ≤ (dense).val := by
    change cut ≤ ShrinkInput.stop X cut % 2 ^ w
    rw [Nat.mod_eq_of_lt denseRoom]
    exact cutBefore.1.trans (cutBefore.2.1.trans (cutBefore.2.2.1.trans cutBefore.2.2.2))
  obtain ⟨pairs, terms⟩ := ShrinkTermInputs.capture_transfer B X cut 10 bounds.termRoom le_rfl
    d.pairs d.terms (fun x lo hi ↦ interval x (low.trans lo) (hi.trans_le bounds.termBefore))
  constructor
  · exact src
  · exact pairs
  · exact terms
  · intro maps
    exact ShrinkResidentRun.transfer X resident side maps (d.residents maps)
      (bounds.residentEnd.trans_lt fit) (fun x lo hi ↦
        keep x ((table_range lay cur (5 : Fin 6)).1.trans lo) (hi.trans_le bounds.residentEnd))
  · exact absolute_transfer bounds d.absolute interval
  · exact d.slices.transfer_interval (T := sourceInc) ready (step.symm ▸ bounds.termRoom)
      bounds.fresh bounds.widthAfter bounds.slotAfter
      ((table_range lay cur (3 : Fin 6)).2.trans_lt fit) step.ge bounds.packedRoom
      (fun x lo hi ↦ keep x ((table_range lay cur (1 : Fin 6)).1.trans lo)
        (hi.trans_le (table_range lay cur (3 : Fin 6)).2))
  · exact d.sorted.transfer_interval fun x lo hi ↦
      keep x ((table_range lay cur (3 : Fin 6)).1.trans lo) (hi.trans_le bounds.slotEnd)
  · exact successor_actual bounds d.successor agree

end PairSimulation.ShrinkResidentSources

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
local notation "L" => BlockProgram.layout B workspace.val positions blocks

variable {B f hf workspace positions blocks n}

/-- All fields read by either kind of site parser transfer from its
producing memory on the region retained for this particular occurrence. -/
theorem payload_transfer {cur : ℕ} {v : SelectedLevel B f hf} {m out : Memory w}
    (h : payload B f hf workspace positions blocks n cur v m) (same : SourceTransport.Agree (Cells L cur) m out) :
    payload B f hf workspace positions blocks n cur v out := by
  obtain ⟨a,g,b,l,X,p,o,c,bits⟩ := v
  cases o with
  | shrink i eq X =>
    subst eq
    have d := (shrink_payload ..).mp h
    exact (shrink_payload ..).mpr ⟨d.bounds,d.sources.transfer d.bounds same,d.words.transfer same,
      d.child.transfer same,d.termRun⟩
  | refresh X =>
    have d := (refresh_payload ..).mp h
    exact (refresh_payload ..).mpr ⟨d.live,d.size,d.fit,d.sources.transfer rfl d.live d.size d.fit same,
      d.child.transfer same⟩

/-- Recover the concrete native sources directly in the current memory. -/
theorem read {past : List (SelectedLevel B f hf)} {m : Memory w}
    (h : Past B f hf L (payload B f hf workspace positions blocks n) past m) (i : Fin past.length) :
    payload B f hf workspace positions blocks n i.val past[i] m :=
  h.atLevel i (fun _ d same => payload_transfer d same)

end CompressorRecords.CompiledResident

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkHiddenRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The native absorbed-field loop on a shrinking history

The owner's external count and ID row enumerate its hidden fields in the
kernel reader's order. Each ID addresses the actual chosen motif term and
the private interval reserved for that field. The loop consumes the bits
of each hidden word in little-endian order.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkHiddenRows

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open CompressorRecords ShrinkHistoryRows ShrinkSliceSweep LocalHistory NetworkKernel
open MotifBlocks MotifGrid MotifConversion
open scoped Classical Fin.CommRing

variable {a l W n A : ℕ} (X : State a (packingLaneBits a l))

/-- The resident directory allocation fits both the count probe and the full
exclusive row end, even at the last owner. -/
theorem directory_fit (T : Allocation W n A) (first : ℕ) (v : (X.Base × BitWord (Shrink.J a)) × BitWord l)
    (fit : (ShrinkResidentLayout.layout X first).endAddr < 2^W) (scratchBase slotStride : ℕ)
    (widths : X.packingData.Motif → Bool × Fin 4 → ℕ)
    (h : Placed (X.packingData.shrinkInternalOwner T.layout) (internalLabel widths T.layout) v) :
    let p := (ShrinkResidentLayout.layout X first).params a false W
    let g := args X T p v scratchBase slotStride
    g.countBase+g.owner < 2^W ∧ g.row+(ShrinkHiddenSlots.rows X T.layout widths v h).length < 2^W := by
  let L := ShrinkResidentLayout.layout X first
  let idx := ((packedOrder X).entries.symm v).val
  let cap := ShrinkResidentLayout.rowCapacity a false
  have hi : idx < L.sites := ((packedOrder X).entries.symm v).isLt
  have sz : L.size false = L.sites * cap := ShrinkResidentLayout.size_eq_rows X first false
  obtain ⟨_,_,_,_,hc,hs,hr⟩ := ShrinkResidentLayout.frame X first false fit
  have len : (ShrinkHiddenSlots.rows X T.layout widths v h).length = cap := by
    rw [ShrinkHiddenSlots.rows, List.length_ofFn]
    change Fintype.card {e : X.packingData.Motif × Fin 4 // v = X.packingData.shrinkInternalOwner T.layout e} = _
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans (hidden_count X T.layout v)
  change (L.params a false W 3).val+idx < 2^W ∧
    (L.params a false W 5).val+idx*(L.params a false W 4).val+(ShrinkHiddenSlots.rows X T.layout widths v h).length < 2^W
  rw [hc,hs,hr,len]
  have rend := (L.ranges false).2.2.2
  have cend := (L.ranges false).2.2.1
  have bound := Nat.mul_le_mul_right cap hi
  rw [Nat.succ_mul] at bound
  change L.endAddr < 2^W at fit
  change L.counts false+idx < 2^W ∧ L.rows false+idx*cap+cap < 2^W
  omega

section Term

set_option maxHeartbeats 2000000

variable {K : Type*} [_root_.Field K] {factor : ℝ}
variable (F : FixedBlock K demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F)

variable (T : TermAllocation (W := W) X) (p : Fin 6 → Word W) (m : Memory W)

/-- Every stored dense ID and native width agree with the chosen hidden
word, and each word fits its private slot. -/
theorem valid_rows (term : Terms X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) T F X.packingWidth sel m)
    (allocation : T.Fits) (selectors : T.selectors.val = F.selectorBits)
    (dir : Directory (hiddenOrder X) (packedOrder X) (X.packingData.shrinkInternalOwner T.layout) p m)
    (v : (X.Base × BitWord (Shrink.J a)) × BitWord l)
    (h : Placed (X.packingData.shrinkInternalOwner T.layout) (internalLabel (widths X F sel) T.layout) v)
    (scratchBase slotStride : ℕ)
    (slots : ∀ motif t, widths X F sel motif (!T.layout,t) ≤ slotStride)
    (space : scratchBase+(hiddenOrder X).length*slotStride < 2^W)
    (rowFit : (args X T p v scratchBase slotStride).row + (ShrinkHiddenSlots.rows X T.layout (widths X F sel) v h).length ≤ 2^W) :
    ShrinkHiddenGuess.ValidRows (args X T p v scratchBase slotStride) m (ShrinkHiddenSlots.rows X T.layout (widths X F sel) v h) := by
  let G := args X T p v scratchBase slotStride
  let row := ShrinkHiddenSlots.rows X T.layout (widths X F sel) v h
  let ord := residents (hiddenOrder X) (X.packingData.shrinkInternalOwner T.layout) v
  have hlen : row.length = ord.length := List.length_ofFn
  intro i
  let j : Fin ord.length := ⟨i.val, hlen ▸ i.isLt⟩
  let e := (ord.entries j).val
  let dense := ShrinkMotifOrder.stateNumber X e.1
  let fieldWidth := widths X F sel e.1 (!T.layout,e.2)
  let key := ShrinkHiddenSlots.id X e
  have hkey : key = dense.val*4+e.2.val := ShrinkHiddenSlots.id_eq X e.1 e.2
  have hslot := slots e.1 e.2
  have hkeyBound : key < (hiddenOrder X).length := ((hiddenOrder X).entries.symm e).isLt
  have slotBound : G.slot key + fieldWidth < 2^W := by
    have le := Nat.mul_le_mul_right slotStride hkeyBound
    rw [Nat.succ_mul] at le
    change scratchBase+key*slotStride+fieldWidth < 2^W
    omega
  have hwidth : fieldWidth < 2^W := by omega
  have hfitID : key < 2^W := by
    have room := T.term_stop allocation dense
    have hmul := Nat.mul_le_mul_left dense.val (show 4 ≤ T.termStride by have := allocation.termStride; omega)
    have hbase : T.widthBase ≤ T.widthEnd := Nat.le_add_right ..
    have hend : T.widthEnd ≤ T.last := Nat.le_add_right ..
    have fit := allocation.room
    have ht := e.2.isLt
    rw [hkey]
    unfold Allocation.termStart at room
    omega
  have pos : ((G.row+i.val : ℕ) : Word W).val = G.row+i.val := Fin.val_cast_of_lt ((Nat.add_lt_add_left i.isLt G.row).trans_le rowFit)
  have stored : m (G.row+i.val) = (key : Word W) := ShrinkHiddenSlots.directory_id X T.layout p m dir v j
  have ident : (m (G.row+i.val)).val = key := by rw [stored, Fin.val_cast_of_lt hfitID]
  have width : (G.width m (m (G.row+i.val))).val = fieldWidth := by
    have hdense : (ShrinkMotifOrder.stateNumber X).symm dense = e.1 := Equiv.symm_apply_apply ..
    have got := ShrinkHiddenWidth.term_value_eq X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex)
      T F X.packingWidth sel m term allocation selectors dense e.2 (m (G.row+i.val)) (ident.trans hkey)
      (by change X.packingData.termWidths F X.shrinkNumber X.packingWidth sel
              ((ShrinkMotifOrder.stateNumber X).symm dense) (!T.layout) e.2 < 2^W
          rw [hdense]; exact hwidth)
    change _ = X.packingData.termWidths F X.shrinkNumber X.packingWidth sel
      ((ShrinkMotifOrder.stateNumber X).symm dense) (!T.layout) e.2 at got
    rw [hdense] at got
    exact got
  have rowKey : row[i.val].1 = key := by simp only [row, ShrinkHiddenSlots.rows, List.getElem_ofFn]; rfl
  have rowWidth : row[i.val].2.length = fieldWidth := by
    simp only [row, ShrinkHiddenSlots.rows, List.getElem_ofFn, List.length_ofFn]
    rfl
  change ShrinkHiddenGuess.ValidAt G m (G.row+i.val) row[i.val]
  unfold ShrinkHiddenGuess.ValidAt
  rw [pos, rowKey, rowWidth]
  exact ⟨ident, width, slotBound⟩

end Term

end PairSimulation.ShrinkHiddenRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationMapResidentRows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading a shrinking map occurrence and its demand-grid point

The count and ID arrays published in the old level's header at offsets 34
and 35 are indexed by packed site. Each ID has the dense motif ordinal
as its quotient by six and the party as its remainder. The quotient indexes
the term table published at offsets 36 and 37, whose first word selects
the demand-grid point for that occurrence.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.MapResidentRows

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData CompressorRecords LocalHistory
open MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable {layout : Bool} {p : Fin 6 → Word w} {mem : Memory w}

/-- The physical arena bounds the count address and even the exclusive
end of the last packed site's map row. -/
theorem directory_fit (first : ℕ) (site : Site X)
    (fit : (ShrinkResidentLayout.layout X first).endAddr < 2^w) :
    let p := (ShrinkResidentLayout.layout X first).params a true w
    (p 3).val + (siteIndex X site).val < 2^w ∧
      (p 5).val + (siteIndex X site).val * capacity a + capacity a < 2^w := by
  let L := ShrinkResidentLayout.layout X first
  have hi : (siteIndex X site).val < L.sites := (siteIndex X site).isLt
  have size : L.size true = L.sites * capacity a := ShrinkResidentLayout.size_eq_rows X first true
  obtain ⟨_,_,_,_,hc,_,hr⟩ := ShrinkResidentLayout.frame X first true fit
  have cend := (L.ranges true).2.2.1
  have rend := (L.ranges true).2.2.2
  have bound := Nat.mul_le_mul_right (capacity a) hi
  rw [Nat.succ_mul] at bound
  change L.endAddr < 2^w at fit
  change (L.params a true w 3).val + (siteIndex X site).val < 2^w ∧
    (L.params a true w 5).val + (siteIndex X site).val * capacity a + capacity a < 2^w
  rw [hc, hr]
  change L.counts true + (siteIndex X site).val < 2^w ∧
    L.rows true + (siteIndex X site).val * capacity a + capacity a < 2^w
  rw [size] at rend
  constructor
  · exact (Nat.add_lt_add_left hi _).trans_le (cend.le.trans
      ((Nat.le_add_right ..).trans (rend.trans fit.le)))
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left bound _).trans_lt (rend.trans_lt fit)

set_option maxHeartbeats 900000 in
/-- Read the dense ID from the actual allocated map bank. -/
theorem allocated_id (first : ℕ) (fit : (ShrinkResidentLayout.layout X first).endAddr < 2^w)
    (rows : Directory X layout ((ShrinkResidentLayout.layout X first).params a true w) mem)
    (site : Site X) (r : Fin (order X layout site).length) :
    let p := (ShrinkResidentLayout.layout X first).params a true w
    (mem ((p 5).val + (siteIndex X site).val * capacity a + r.val)).val =
      (ordinal X (entry X layout site r).1).val * 6 + (entry X layout site r).2.val := by
  let L := ShrinkResidentLayout.layout X first
  let p := L.params a true w
  obtain ⟨_,ho,_,_,_,hc,_⟩ := ShrinkResidentLayout.frame X first true fit
  have oldFits : L.size true ≤ 2^w := ho.symm.le.trans (p 0).isLt.le
  exact id_read X (layout := layout) (p := p) (mem := mem) rows hc oldFits site r

end PairSimulation.MapResidentRows

end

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

variable (R : LeafArena.Regions) (v : MapResidentRows.Site X)
local notation "arg" => arguments B i X sel base positions blocks cur n R v

set_option maxHeartbeats 2000000 in
-- The selected split bank and packed owner order are dependent on the stage exponent.
/-- Recover every external input from the native compressor payload. The only
additional bounds here concern the post-stack private reservation and the
fixed selector literal. -/
theorem of_payload (m : Memory w)
    (payload : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel m)
    (selectors : B.shrink.selectorBits < 2 ^ w)
    (slots : ∀ motif t, widths motif (!side, t) ≤ n * n)
    (space : ShrinkCallABI.hiddenBase R n + (hiddenOrder X).length * (n * n) < 2 ^ w) :
    Facts B i X sel base positions blocks cur n R v m := by
  classical
  have room := payload.words.oldRoom
  have h10 : (10 : Word w).val = 10 := Nat.mod_eq_of_lt (show 10 < 2 ^ w by omega)
  have splitRoom := payload.bounds.packedRoom
  rw [h10] at splitRoom
  have allocation : (T).Fits := ShrinkOutput.fits X B.shrink sel term 10 role (tab 2)
    (S.shrink i) (by decide) splitRoom
  have residentFit : (L).endAddr < 2 ^ w :=
    payload.bounds.residentEnd.trans_lt
      ((levelStart_mono D payload.bounds.nextLive.le).trans_lt payload.bounds.room)
  have terms : Terms X.packingData X.shrinkNumber (Shrink.packedIndex X.baseIndex) T
      B.shrink X.packingWidth sel m := by
    intro idx
    let motif := (ShrinkMotifOrder.stateNumber X).symm idx
    have h := payload.sources.terms motif
    have e : ShrinkTermSelection.rowBase X term 10 motif =
        Fin.ofNat (2 ^ w) ((term).val + idx.val * 10) := by
      simp only [ShrinkTermSelection.rowBase, motif, Equiv.apply_symm_apply]
    rw [e] at h
    exact h
  have dir : Directory (hiddenOrder X) (packedOrder X) (X.packingData.shrinkInternalOwner side)
      params m := payload.sources.residents false
  have selected : (T).selectors.val = B.shrink.selectorBits := Nat.mod_eq_of_lt selectors
  let h : Placed (X.packingData.shrinkInternalOwner side) (internalLabel widths side) v :=
    fun _ _ => ⟨0, Nat.two_pow_pos _⟩
  obtain ⟨countFit, rowFit⟩ := ShrinkHiddenRows.directory_fit X T (tab 5) v residentFit
    (ShrinkCallABI.hiddenBase R n) (n * n) widths h
  obtain ⟨_, _, _, _, counts, stride, rows⟩ :=
    ShrinkResidentLayout.frame X (tab 5) false residentFit
  have headAt (j : ℕ) (hj : j ≤ 65) : ((head : Word w) + (j : Word w)).val = head + j := by
    rw [← Nat.cast_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hdr : Header.Published arg head m := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change m (head + 31) = (((params 3).val : ℕ) : Word w)
      rw [counts]
      exact payload.words.residentHeads 1
    · change m (head + 32) = (((params 5).val : ℕ) : Word w)
      rw [rows]
      exact payload.words.residentHeads 2
    · rw [← headAt 36 (by decide)]
      exact payload.words.level.termHead.trans (Fin.cast_val_eq_self _).symm
    · rw [← headAt 37 (by decide)]
      exact payload.words.level.termStride
    · rw [← headAt 38 (by decide)]
      exact payload.words.level.layout
  exact ⟨rfl, stride, by omega, hdr, countFit,
    ShrinkHiddenRows.count X T params m dir widths v h _ _,
    ShrinkHiddenRows.valid_rows X B.shrink sel T params m terms allocation selected dir v h
      _ _ slots space rowFit.le, rfl, rfl, rfl⟩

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

set_option maxHeartbeats 1500000 in
theorem eventually_facts :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin S.steps) {g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
      (sel : SelectedScore.Selection B X) (positions blocks cur : ℕ),
      let w := CursorBounds.wordBits 1 n
      ∀ (base : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (m : Memory w), CompiledResident.ShrinkPayload B base positions blocks n cur i X sel m →
      X.positions ≤ n → X.maxWireWidth ≤ n → 2^(a i) ≤ slotDegree S →
      ∀ v : MapResidentRows.Site X,
        PackedHidden.Facts B i X sel base positions blocks cur n regions v m ∧
          ∀ row ∈ PackedHidden.zeroRows B i X sel v, row.2.length ≤ n*n := by
  classical
  filter_upwards [CursorRAM.eventual_word_room 1 le_rfl (limit_poly (S:=S)),
    CursorRAM.eventual_word_room 1 le_rfl (.const B.shrink.selectorBits),
    eventually_ge_atTop (2*fieldFactor B.shrink), eventually_ge_atTop 1] with n room selector factor hn
  intro i g X sel positions blocks cur w base m stored pos maxW degree v
  let side := SelectedFinish.chosen B X sel
  have slots (motif : X.packingData.Motif) (t : Fin 4) :
      ShrinkHiddenRows.widths X B.shrink sel motif (!side,t) ≤ n*n := by
    have h := X.packingData.shrinkTerm_bounds (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) B.shrink motif (sel motif)
    calc
      _ ≤ fieldFactor B.shrink * (X.maxWireWidth+1) := (h.2 _).2
      _ ≤ fieldFactor B.shrink * (2*n) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*fieldFactor B.shrink)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right n factor
  constructor
  · apply PackedHidden.of_payload B i X sel base positions blocks cur n regions v m stored selector slots
    have count := (shrinkMotif_count X).trans (Nat.mul_le_mul pos degree)
    apply lt_of_le_of_lt (b:=limit (S:=S) n) _ room
    apply Nat.add_le_add_left
    change (ShrinkTermInputs.motifCount X * 4) * (n*n) ≤ 4*(n*slotDegree S)*(n*n)
    rw [Nat.mul_comm (ShrinkTermInputs.motifCount X) 4]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 count)
  · intro row hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    simpa only [List.length_ofFn] using slots _ _

end
end OAI.Computability.MultitapeWeakETH.ShrinkHidden
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryHidden
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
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

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
/-- Each shrinking stage has one fixed tape program. Past a common grid threshold, its
output at every retained occurrence identifies exactly the consumed typed hidden assignment. -/
theorem history_hidden (i : Fin S.steps) (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ run : HistorySite × Bits.Word → ShrinkHidden.Parsed, Poly run ∧ ∃ s₀ : ℕ, ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      s₀ ≤ s → ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        ∀ (j : Fin past.length) {g : ℕ} (Z : State (a i) (packingLaneBits (a i) g))
          (sel : SelectedScore.Selection B Z) (selector : List Bool),
          (past[j.val]'j.isLt) = shrinkLevel B f hf i Z sel selector →
          ∀ (v : MapResidentRows.Site Z) (bits : Bits.Word) (ids fields : List Bits.Word) (tail : Bits.Word),
            let side := SelectedFinish.chosen B Z sel
            let widths := ShrinkHiddenRows.widths Z B.shrink sel
            let site := (MapResidentRows.siteIndex Z v).val
            run (((((volume,writes log),tally j.val),tally site)),bits) = (ids,some (fields,tail)) ↔
              ∃ h : Placed (Z.packingData.shrinkInternalOwner side) (internalLabel widths side) v,
                let rows := ShrinkHiddenSlots.rows Z side widths v h
                ids = rows.map (fun e => wordBits (e.1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) ∧
                  fields = rows.map Prod.snd ∧ bits = ShrinkHiddenGuess.stream rows ++ tail := by
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  let rd (q : LogQuery × Bits.Word) := read ((q.1.1,q.2),q.1.2)
  have rp : Poly rd := (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)).poly.compose hr
  obtain ⟨scan,cost,exec⟩ := ShrinkHidden.scan_program rd rp (ShrinkVertexImage.hiddenStride i) B.shrink.selectorBits
  obtain ⟨N,late⟩ := eventually_atTop.mp (ShrinkHidden.eventually_facts B)
  refine ⟨fun q => ShrinkHidden.parse (scan (hiddenQuery B q.1),q.2),
    ((Easy.fst.poly.compose ((hiddenQuery_poly B).compose cost)).pair Easy.snd.poly).compose ShrinkHidden.parse_poly,
    max 1 N,?_⟩
  intro volume s n w u X initial L base E hs z log past m resident j g Z sel selector occurrence v bits ids fields tail side widths site
  let V := past[j.val]'j.isLt
  have member : V ∈ executeLevels B f hf s (lanes_fit B s) X z := List.getElem_mem j.isLt
  have hs₁ := (le_max_left 1 N).trans hs
  obtain ⟨pos,wide⟩ := history_size hs₁ z V member
  have degree := V.oldDegree_le
  have stored := CompiledResident.read resident.2 j
  change V = shrinkLevel B f hf i Z sel selector at occurrence
  change CompiledResident.payload B f hf (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) X.positions s n j.val V m at stored
  rw [occurrence] at stored pos wide degree
  have payload := (CompiledResident.shrink_payload ..).mp stored
  have facts := late n (((le_max_right 1 N).trans hs).trans (scale_ge B s)) i Z sel X.positions s j.val
    (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) m payload (pos.trans (source_positions B hs₁)) wide degree v
  let ctx : LogQuery := (tally s,writes log)
  let args := PackedHidden.arguments B i Z sel (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) X.positions s j.val n ShrinkHidden.regions v
  let seed := PackedHidden.zeroRows B i Z sel v
  have rowCount : seed.length = ShrinkVertexImage.hiddenStride i := ShrinkHiddenRows.rows_length ..
  have agree := exec ctx (levelStart L j.val) (n*n) m args seed (spec s log) facts.1.headers
    facts.1.headRoom facts.1.selectors facts.1.rowStride facts.1.countFit facts.1.count rowCount.le facts.1.valid facts.2
  have ptr : historyHeader B (volume,tally j.val) = wordBits ((levelStart L j.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    unfold historyHeader
    rw [tally_length]
  rw [facts.1.owner] at agree
  change ShrinkHidden.parse (scan (((ctx,historyHeader B (volume,tally j.val)),tally (n*n)),tally site),bits) = _ ↔ _
  rw [ptr]
  change ShrinkHidden.parse (scan (ShrinkHidden.query ctx _ _ site),bits) = _ ↔ _
  rw [agree]
  exact ShrinkHidden.parse_iff Z side widths v w _ bits ids fields tail

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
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
local notation "first" => tableBase L cur (5 : Fin 6)
local notation "side" => SelectedFinish.chosen B X sel

set_option maxHeartbeats 2000000 in
/-- Decode a row by its owner and local index, and identify both parts of its ID. -/
theorem item_read (stored : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem)
    (v : Site X) (j : Fin (order X side v).length) (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
    (owner : p 0 = ((siteIndex X v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) (index : p 1 = (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)) :
    let ev := Expr.eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem
    let e := entry X side v j
    ev (ordinal (a i)) = ((ShrinkMotifOrder.stateNumber X e.1).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ∧
      ev (party (a i)) = (e.2.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
  intro ev e
  let H := ShrinkResidentLayout.layout X first
  let t := H.params (a i) true w
  have fit : H.endAddr < 2^w := stored.bounds.residentEnd.trans_lt
    ((levelStart_mono L stored.bounds.nextLive.le).trans_lt stored.bounds.room)
  have headerRoom := stored.words.oldRoom
  have headCell : ev (.header 35) = (H.rows true : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    change mem (((head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) + ((35 : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)).val) = _
    rw [← Nat.cast_add,Fin.val_cast_of_lt (by omega)]
    exact stored.words.residentHeads 5
  have rows : MapResidentRows.Directory X side t mem := stored.sources.residents true
  let num := (ShrinkMotifOrder.stateNumber X e.1).val
  have rbase : (t 5).val = H.rows true := (ShrinkResidentLayout.frame X first true fit).2.2.2.2.2.2
  have endFit : (t 5).val + (siteIndex X v).val * capacity (a i) + capacity (a i) < 2^w :=
    (MapResidentRows.directory_fit X first v fit).2
  have localIdx : j.val < capacity (a i) := j.isLt.trans_eq (length_eq X side v)
  have posFit : (t 5).val + (siteIndex X v).val * capacity (a i) + j.val < 2^w := by omega
  have raw : (ev (key (a i))).val = num*6 + e.2.val := by
    change (mem (ev (.header 35) + p 0 * (capacity (a i) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) + p 1).val).val = _
    rw [headCell,← rbase,owner,index,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Fin.val_cast_of_lt posFit]
    exact allocated_id X first fit rows v j
  have six : (6 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val = 6 := Nat.mod_eq_of_lt (show 6 < 2^w by omega)
  have hj := e.2.isLt
  constructor
  · change Fin.ofNat _ ((ev (key (a i))).val/(6 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val) = _
    rw [six,raw,show (num*6+e.2.val)/6 = num by omega]
    rfl
  · change Fin.ofNat _ ((ev (key (a i))).val%(6 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w).val) = _
    rw [six,raw,show (num*6+e.2.val)%6 = e.2.val by omega]
    rfl

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkDemandAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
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
local notation "first" => tableBase L cur (1 : Fin 6)
local notation "cut" => tableBase L cur (0 : Fin 6)
local notation "side" => SelectedFinish.chosen B X sel
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "plan" => ShrinkInput.plan X cut
local notation "q" => ShrinkRankSpace.Shape.collectBank plan w
local notation "rank" => ShrinkWidthArena.scatterBank T q (ShrinkRankSpace.Shape.ranks plan : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) (ShrinkInput.widthBase X cut)
local notation "H" => demandHeader (a i)
local notation "A" => Arena.mk 0 (2*n*n)
local notation "d" => 2^(a i)
local notation "pieces" => Compression.PackingData.pieceCount d (Shrink.colors (a i))

variable (stored : CompiledResident.ShrinkPayload B base positions blocks n cur i X sel mem)
  (v : Site X)
  (j : Fin (order X (SelectedFinish.chosen B X sel) v).length)
  (p : Fin 5 → _root_.OAI.Computability.VPVNP.BurstRAM.Word w)
  (owner : p 0 = ((siteIndex X v).val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))
  (index : p 1 = (j.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))

local notation "motif" => rowMotif (g:=g) X side v j

include stored owner index in
set_option maxHeartbeats 600000 in
/-- Both the AB member scan and CD rank lookup use the external tables
written by this selected pass and the site-indexed private child frames. -/
theorem demand_heads :
    ShrinkAB.Physical.Header.Stored (a:=a i) (g:=g) X (H).fields p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem q rank first 0 motif ∧
    (H).fields.oldHalf.Stored T A 0 1 p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem ∧
    (H).owners.eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = (q) 2 ∧
    (H).thickness.eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = (ShrinkInput.placementBank X T cut) 11 ∧
    (plan).stop < 2^w := by
  have level := stored.words.level
  let M := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks (a i)
  have room := stored.bounds.termRoom
  change ShrinkInput.stop X cut + 2*M + M*10 < 2^w at room
  have small : (ShrinkMotifOrder.stateNumber X motif).val < M := (ShrinkMotifOrder.stateNumber X motif).isLt
  have id := (item_read B i X sel base positions blocks n cur mem stored v j p owner index).1
  have inWord : (ShrinkMotifOrder.stateNumber X motif).val < 2^w := small.trans_le (term_count_le room)
  have motifWord : ((ordinal (a i)).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem).val = (ShrinkMotifOrder.stateNumber X motif).val := by
    unfold rowMotif at inWord ⊢
    exact encodedValue (t:=(ordinal (a i)).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem) (n:=(ShrinkMotifOrder.stateNumber X (entry X side v j).1).val) id inWord
  have ab := ShrinkCD.Published.abHeader X p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem motif .state (ordinal (a i)) (.lit 0)
    packetStride (.lit 0) cut T first 0 motifWord level.ids level.rankHead level.abBank rfl
  obtain ⟨owners,thick⟩ := ShrinkCD.Published.geometry X p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem .state (ordinal (a i)) (.lit 0)
    packetStride (.lit 0) cut T level.vertices level.degree level.lanes level.owner level.ids
  refine ⟨⟨ab.motif,ab.lists,ab.listStride,ab.rankBase,ab.banks,ab.destination⟩,
    ⟨rfl,packetStride_eval B i X sel base positions blocks n cur mem stored p,rfl,rfl,
      level.actualOut,level.actualIn,level.width⟩,owners,thick,?_⟩
  exact (ShrinkInput.range_bounds X cut).2.2.2.trans_lt ((Nat.le_add_right ..).trans_lt ((Nat.le_add_right ..).trans_lt room))

include stored owner index in
set_option maxHeartbeats 450000 in
/-- Resolve either unsplit endpoint to the correct half and offset in a placed child's packet. -/
theorem cd_address (atD : Bool) :
    ((H).field d pieces atD).eval p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem = CursorRAM.encode w
      (ShrinkOldHalves.address (a:=a i) (g:=g) X A (PortRefresh.ArgumentAddress.siteOrdinal X) motif.1
        (if atD then !(ShrinkOldHalves.cDirection X motif) else ShrinkOldHalves.cDirection X motif)) := by
  obtain ⟨ab,child,owners,thick,space⟩ := demand_heads B i X sel base positions blocks n cur mem stored v j p owner index
  have G := ShrinkCallHeader.geometry X T cut space
  have enough := stored.words.oldRoom
  have addr := ShrinkCD.field_eq X H p (head : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) mem motif ab G.arcFit G.bucketFit G.piecesFit
    (by omega) owners G.regions G.nrows G.cap stored.sources.old.preimages stored.sources.old.ranked
    G.degreeFit (ShrinkInput.placementBank X T cut) false stored.sources.old.thickness thick T A 0 1 child
    stored.sources.old.incidence atD
  simpa only [Nat.one_mul,Nat.zero_add] using addr

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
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
local notation "term" => ShrinkInput.termHead (w := w) X cut
local notation "stride" => (10 : Word w)
local notation "shape" => levelShape (b := b i) X
local notation "role" => SelectedArena.roleBase X term stride
local notation "Z" => ShrinkInput.plan X cut
local notation "absHead" => ShrinkBundlePlan.absoluteHead Z w
local notation "T" => packedIncidence L w cur (DemandRAM.oldCount X)
local notation "Y" => X.shrinkNext B.shrink ready sel
local notation "idx" => Fin.val (ShrinkMotifOrder.stateNumber X m)
local notation "split" => ShrinkOutput.splitBank (b := b i) X B.shrink sel term
  (Fin.val stride) role width
local notation "bank" => selectedAllocation B.shrink X sel term 10 width
  (SlotLevel.Shape.subdivisions shape)

variable (sp : ShrinkResidentSources.Bounds B i X base positions blocks cur)

/-- Classical equality on input base vertices for the selected party's canonical allocation and
old-site ordinals. -/
noncomputable local instance instDecidableEqBase_rb2cd77_1 : DecidableEq X.Base := Classical.decEq _
include sp in
/-- Derive every fit from the physical source extents. In particular the
`max` in the producing sweep's allocator equals the address in table two. -/
theorem geometry : Geometry B i X ready sel m base positions blocks cur := by
  have nextEnd : levelStart L (cur + 1) ≤ endAddress L := levelStart_mono L sp.nextLive.le
  have table (j : Fin 6) : tableBase L cur j ≤ endAddress L :=
    (Nat.le_add_right ..).trans ((tableEnd_le_nextLevel L cur j).trans nextEnd)
  have headerEnd : levelStart L cur + 66 ≤ endAddress L := by
    apply le_trans _ nextEnd
    change levelStart L cur + levelHeaderWords L ≤ levelStart L (cur + 1)
    simp only [levelStart, Nat.succ_mul, levelWords]
    omega
  have ten : 10 < 2 ^ w := by have := sp.room; omega
  have stepVal : (10 : Word w).val = 10 := Nat.mod_eq_of_lt ten
  have termBefore := sp.termBefore.trans (table 1)
  have ab := BlockSlices.ab_layout i X T cut sp.termRoom sp.fresh
    (sp.widthAfter.trans_lt ((table 2).trans_lt sp.room))
  have widthAfter := (Nat.le_add_right first _).trans sp.widthAfter
  have low := sp.selectedBefore.trans widthAfter
  have weq := ShrinkOutput.width_at_eq i X term stride width low
  have bankEq : split = bank := by
    unfold ShrinkOutput.splitBank
    rw [weq, stepVal]
  have alloc := ShrinkOutput.fits (b := b i) X B.shrink sel term (Fin.val stride) role width
    ready stepVal.ge sp.packedRoom
  have last : (bank).last ≤ endAddress L := by
    rw [← bankEq, ShrinkOutput.splitBank_last]
    exact sp.slotAfter.trans (table 3)
  have rank := rank_room B i X base positions blocks cur sp
  have lane := (Z).scalarFits Fintype.card_pos rank
  have absEarly : (absHead).val + ShrinkTermInputs.motifCount X ≤ (Z).ranks := by
    rw [ShrinkTermSelection.motifCount_eq X]
    change ((Z).gathered + (Z).B * (Z).Q) % 2 ^ w + (Z).B * (Z).Q ≤ (Z).gathered + _
    have h := Nat.add_le_add_right (Nat.mod_le ((Z).gathered + (Z).B * (Z).Q) (2 ^ w))
      ((Z).B * (Z).Q)
    exact h.trans_eq (by change _ = (Z).gathered + (2 * (Z).B) * (Z).Q; ring)
  have rankBefore : (Z).ranks ≤ endAddress L :=
    (Nat.le_add_right ..).trans ((ShrinkInput.range_bounds X cut).2.2.2.trans
      (sp.fresh.trans (table 1)))
  have absBefore := absEarly.trans rankBefore
  have ordinal : idx < ShrinkTermInputs.motifCount X := ((ShrinkMotifOrder.entries X).symm m).isLt
  let next : Fin (L).levels := ⟨cur + 1, sp.nextLive⟩
  have nextFit := packed_incidence_room L sp.room next sp.nextCapacity
  have cap : Fintype.card (Y).Base * 2 ^ g * 2 ^ b i < 2 ^ w := by
    rw [(next_counts X B.shrink ready sel).2]
    omega
  have degreeFit := (Nat.le_mul_of_pos_left (2 ^ b i)
    (Nat.mul_pos (Fintype.card_pos (α := (Y).Base)) (Nat.two_pow_pos g))).trans_lt cap
  exact ⟨rank, ab, bankEq, bankEq ▸ alloc, (Nat.add_lt_add_left ordinal _).trans
    (absBefore.trans_lt sp.room), sp.slotRoom, degreeFit, by omega, lane.2.2.2.2.1, cap.le,
    termBefore, absBefore, last⟩

end PairSimulation.ShrinkCanonicalJob

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_SupplyPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The parent output packet as a physical source for reverse-copy frames -/

namespace OAI.Computability.MultitapeWeakETH.OperandSpan

open IntegerMultiplication Code VPVNP BurstRAM PairSimulation NodeArguments NativeGrid TerminalWords
open scoped Fin.CommRing
noncomputable section

/-- Place the output packet at address zero. Every bit is read from its
position on the supplied tape, with the native stack-memory encoding. -/
theorem packet_at_zero {w : ℕ} (bs : Bits.Word) (stride : ℕ)
    (fits : bs.length ≤ stride) (room : bs.length ≤ 2^w) :
    let A : Arena := ⟨0,stride⟩
    let P : Packet := ⟨0,bs⟩
    P.Fits A w 0 ∧ P.Stored A (DFS.scratch 0 (memory (w:=w) bs)) := by
  intro A P
  have base : A.base 0 = 0 := by simp [A,Arena.base]
  refine ⟨⟨Nat.zero_le _,fits,by simpa only [P,base,Nat.zero_add] using room⟩,?_⟩
  intro i
  have bound : i.val < bs.length := i.isLt
  change rawScratch (DFS.scratch 0 (memory bs)) ((A.base 0 + i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) =
    PrivateFields.bitValue w bs[i.val]
  rw [base,Nat.zero_add]
  change PrimedInputRAM.encodeBit w (cell (bs,wordBits (i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) = _
  simp only [cell,capped,value_native,Fin.val_cast_of_lt (bound.trans_le room),ruler_length,
    Nat.min_eq_left bound.le,Iter.search _ _ _ bound]
  rfl

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ShrinkSiteArguments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A selected resident's physical operand banks and typed local arguments -/

namespace OAI.Computability.MultitapeWeakETH.ShrinkMap

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif
open NetworkKernel PairSimulation LocalHistory NodeArguments NativeGrid CompressorRecords
open DescriptorSpace PhaseRecipe ShrinkBlockInputs MapResidentRows
open scoped Classical Fin.CommRing
noncomputable section

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

variable {B i} {g : ℕ} (z : SiteArguments B i g)

variable {w : ℕ} (d : Level w)

def SiteArguments.query {D : Type} (ctx : D) (j : z.Row) : ShrinkHidden.Indexed (Buffers D) :=
  (ShrinkHidden.query (z.buffers ctx w) (d.head B) (d.n*d.n) (siteIndex z.state z.owner).val,tally j.val)

end
end OAI.Computability.MultitapeWeakETH.ShrinkMap
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryShrinkBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform operand bounds for shrinking occurrences in the sparse history -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression Compression.ShrinkMotif BurstRAM CompressorRecords PairSimulation LocalHistory
open DyadicBudget ShrinkBlockInputs TraversalRows TraversalRoles ShrinkMap ShrinkRole Filter
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  (f : B.Entry → R) (hf : B.IsSolution f)

attribute [local irreducible] source scale executeLevels

/-- A single threshold for the grid suffices for every shrinking stage, site,
selection, and chronological occurrence, including both adjacent packet arenas. -/
theorem history_shrink_bounds : ∀ᶠ s : ℕ in atTop,
    let X := source B s
    let n := scale B s
    let w := CursorBounds.wordBits 1 n
    ∀ (path : (B.execute f hf s (lanes_fit B s) X).Choices) (i : Fin S.steps) {g : ℕ}
      (z : SiteArguments B i g) (selector : List Bool),
      shrinkLevel B f hf i z.state z.choice selector ∈ executeLevels B f hf s (lanes_fit B s) X path →
      ∀ (cur : ℕ) (m : Memory w),
        CompiledResident.ShrinkPayload B (0 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) X.positions s n cur i z.state z.choice m →
        z.Ready (⟨0,X.positions,s,n,cur,m⟩ : Level w) := by
  have cube : PolynomiallyBounded (fun n : ℕ => 2*n*n*n) :=
    (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).mul PolynomiallyBounded.id).mul PolynomiallyBounded.id
  obtain ⟨N,room⟩ := eventually_atTop.mp (CursorRAM.eventual_word_room 1 le_rfl cube)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (slotDegree S),
    eventually_ge_atTop (2*fieldFactor B.shrink),eventually_ge_atTop N] with s hs hd factor fit
  intro X n w path i g z selector member cur m stored
  let V := shrinkLevel B f hf i z.state z.choice selector
  obtain ⟨pos,wide⟩ := history_size hs path V member
  have next := (history_output_size hs path V member).2
  have size : s ≤ n := scale_ge B s
  have degree := V.oldDegree_le.trans (hd.trans size)
  have nextDegree := V.outputDegree_le.trans (hd.trans size)
  refine ⟨stored,pos.trans (source_positions B hs),degree,nextDegree,wide,next,?_,hs.trans size,room n (fit.trans size)⟩
  change fieldFactor B.shrink * (z.state.maxWireWidth+1) ≤ n*n
  change z.state.maxWireWidth ≤ n at wide
  calc
    _ ≤ fieldFactor B.shrink * (2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*fieldFactor B.shrink)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (factor.trans size)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end


