-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.scheduled_readbacks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:44.267752+00:00
-- url     : https://prove2.me/submissions/0aa9d656-3ebc-4727-a0cc-30280ffee6fb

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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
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
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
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
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_d8.hex_ad.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_Build_core_access
import Theorems.hex_16.hex_5c.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_mate_footprint

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

theorem LogAccess.mono {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (r : LogAccess rd wr rs) (reads : ∀ x, rd x → rd' x) (writes : ∀ x, wr x → wr' x) :
    LogAccess rd' wr' rs := ⟨fun a v h ↦ reads _ (r.1 a v h), fun a v h ↦ writes _ (r.2 a v h)⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the sorted width and field-start rectangles

The dense demand array and term records can be allocated beyond the old
width tables. Any scan that preserves the preceding addresses then keeps
the six width and field-start columns required by the interval kernels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandFrame

open Compression Compression.PackingData BurstRAM

variable {w B k q : ℕ}

private theorem cell_lt {base head stride : ℕ} (b : Fin B) (i : Fin k) (hs : k ≤ stride)
    (h : base+B*stride ≤ head) : base+b.val*stride+i.val < head := by
  have row := Nat.mul_le_mul_right stride b.isLt
  rw [Nat.succ_mul] at row
  have := i.isLt
  omega

variable {V H T L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable {P : PackingData V H T L d c} {site : Site V T L ≃ Fin n} {old : Arc V H T L d c → ℕ}
variable {dd : P.ThickNumbering} {cd : P.BundleNumbering} {thick cdRows ab : Fin 5 → BurstRAM.Word w}

/-- The six source columns still represent the same old widths and starts
after the dense demand and term phases. -/
theorem retain {mem out : Memory w} {head : ℕ}
    (stored : DemandWidths.Stored P site old dd cd thick cdRows ab mem)
    (earlier : Before (n*d) (2^c*d/4) (pieceCount d c) thick cdRows ab head)
    (keep : ∀ a < head, out a = mem a) :
    DemandWidths.Stored P site old dd cd thick cdRows ab out := by
  let idx := BundleLists.portIndex (d := d) site
  refine ⟨fun b i => ?_,fun b i => ?_,fun b x => ?_,fun b x => ?_,⟨fun b i => ?_,fun b i => ?_⟩⟩
  · rw [keep _ (cell_lt (idx b) i earlier.thickRanks earlier.thickWidths)]; exact stored.thickWidths b i
  · rw [keep _ (cell_lt (idx b) i earlier.cdRanks earlier.cdWidths)]; exact stored.cdWidths b i
  · rw [keep _ (cell_lt (idx b) (dd b x) earlier.thickRanks earlier.thickStarts)]; exact stored.thickStarts b x
  · rw [keep _ (cell_lt (idx b) (cd b x) earlier.cdRanks earlier.cdStarts)]; exact stored.cdStarts b x
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abWidths)]; exact stored.ab.widths b i
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abStarts)]; exact stored.ab.starts b i

end CompressorRecords.ShrinkDemandFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval tables of an admitted shrinking branch

The surviving sweep reads the physical term rows emitted by the fused term
verifier in precisely its dense bundle order. The source bits and rounded
pieces needed for AB slicing come from the other columns of that same
post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "M" => ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*PackingData.pieceCount (2^a) (Shrink.colors a)

/-- Extra calls between term selection and slicing may update the chosen-layout
cell and scores. Equality at the ten term words suffices for the width sweep. -/
theorem terms_after (term : Word w) (stride widthBase : ℕ) (subdiv : Fin 4 → ℕ)
    (s : X.ShrinkSelection F) (prior next : Memory w)
    (ht : Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s prior)
    (frame : ∀ i : Fin M, ∀ j < 10, let base := Fin.ofNat (2^w) (term.val+i.val*stride)
      next (base.val+j) = prior (base.val+j)) :
    Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s next := by
  intro i
  obtain ⟨grid,rep,payload⟩ := ht i
  let b := Fin.ofNat (2^w) (term.val+i.val*stride)
  have read (j : ℕ) (h : j < 10) : next (b.val+j) = prior (b.val+j) := frame i j h
  exact ⟨(read 0 (by decide)) ▸ grid,(read 1 (by decide)) ▸ rep,
    fun j => (show next (b.val+2+j.val) = prior (b.val+2+j.val) by
      simpa only [Nat.add_assoc] using read (2+j.val) (by have := j.isLt; omega)) ▸ payload j⟩

end CompressorRecords.ShrinkSliceSweep

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 7+i) (width p m i) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 12) :
    ∃ rs, trace p i visit regs m = some (events p m i, rs, after m (events p m i)) ∧ rs 0=i+1 := by
  rw [events_after]
  simp (config := {decide := true}) [visit,trace,Op.effect,Function.update,events,splitAddr,width,
    offset,keep,arc,row,divW,modW,BinaryOp.eval]
  repeat' apply And.intro
  all_goals rfl

theorem native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 43 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]; simp [hv]

private theorem div_val (x y : Word w) : (divW x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)
private theorem mod_val (x y : Word w) : (modW x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

private theorem keep_eq (p : Fin 8 → Word w) (a : Word w) (fit : a.val+1 < 2^w) :
    keep p a = if a.val < (p 4).val then 1 else 0 := by
  have h1 : (1 : Word w).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hs : (a+1).val=a.val+1 := by rw [Fin.val_add,h1,Nat.mod_eq_of_lt fit]
  change Fin.ofNat _ ((divW (p 4) (a+1)).val/(divW (p 4) (a+1)).val) = _
  rw [div_val,hs]
  by_cases h : a.val < (p 4).val
  · rw [ite_eq_left h,Nat.div_self (Nat.div_pos h (Nat.zero_lt_succ _))]; rfl
  · rw [ite_eq_right h,Nat.div_eq_of_lt (by omega : (p 4).val < a.val+1)]; rfl

theorem row_val (p : Fin 8 → Word w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    (row p i).val = (p 5).val+rowNumber (p 0).val i.val := by
  have htwo : (2 : Word w).val=2 := Nat.mod_eq_of_lt hw
  simp only [row,Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt hr

/-- A genuine field reads its old arc's split-width word. A dummy reads a
safe fixed address and supplies zero irrespective of that word. -/
theorem width_eq (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    let a := (m ((p 5).val+rowNumber (p 0).val i.val)).val/2
    let idx := splitNumber (p 1).val (p 2).val (p 3).val a
    (a < (p 4).val → (p 6).val+idx < 2^w) →
      (splitAddr p m i).val = (if a < (p 4).val then (p 6).val+idx else (p 6).val) ∧
      width p m i = if a < (p 4).val then m ((p 6).val+idx) else 0 := by
  intro a idx hf
  have htwo : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw
  have ha : (arc p m i).val = a := by rw [arc,div_val,htwo,row_val p i hw hr]
  have hab : a+1 < 2^w := by
    dsimp only [a]
    have := (m ((p 5).val+rowNumber (p 0).val i.val)).isLt
    omega
  have hk := keep_eq p (arc p m i) (ha ▸ hab)
  rw [ha] at hk
  by_cases h : a < (p 4).val
  · rw [ite_eq_left h] at hk
    have off : (offset p (arc p m i)).val = idx := by
      simp only [offset, Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mul_mod_mod,
        Nat.mod_add_mod,ha]
      exact Nat.mod_eq_of_lt (by have := hf h; omega : idx < 2^w)
    have hs : (splitAddr p m i).val = (p 6).val+idx := by
      rw [splitAddr,hk,one_mul,Fin.val_add,off,Nat.mod_eq_of_lt (hf h)]
    simp [width,hk,hs,h]
  · rw [ite_eq_right h] at hk
    simp [splitAddr,width,hk,h]

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidth
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Width lookup on the sorted shrinking output

The split array is indexed by original old arc (including its lane), role-edge
type, and local subdivision. The canonical outgoing array is indexed by the new
site and its local slot. The two lookups refer to the same selected motif.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM PrimedStackRAM

variable {V H Tag L : Type} {d c N J nL degree pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem SplitRows.congr_below {oldWidth : P.Motif → Fin 4 → ℕ} {base stop : ℕ} {m m' : Memory w}
    (split : SplitRows P subdiv vertices tags lanes oldWidth base m)
    (room : base+(oldBaseArcCount N J d c*nL)*4*(∑t,subdiv t) ≤ stop) (frame : ∀ a < stop, m' a=m a) :
    SplitRows P subdiv vertices tags lanes oldWidth base m' := by
  intro i
  rw [frame _ (by have := splitOffset_lt P subdiv vertices tags lanes i; omega)]
  exact split i

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected preimages below the output workspace

Each packed site's child ordinal is strictly below the common capacity
of a preimage row. Preserving memory through the end of the contiguous
count and row tables therefore preserves the full preimage directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

theorem preimages_retained {layout : Bool} {before after : Memory w}
    (h : ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) before)
    (frame : ∀ j < SelectedFinish.stop X term stride, after j = before j) :
    ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) after := by
  have length (v : Shrink.Packed X.Base a g) : (ShrinkPreimages.children X layout v).length = ShrinkPreimages.capacity a := by
    change Fintype.card {x : Shrink.Old X.Base a g // v = X.packingData.placement layout x} = _
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
      (X.packingData.card_placement (by omega) layout v)
  have hcount : (SelectedFinish.counts X term stride).val ≤ SelectedFinish.countStart X term stride := Nat.mod_le ..
  have hrow : (SelectedFinish.rows X term stride).val ≤ SelectedFinish.rowStart X term stride := Nat.mod_le ..
  constructor
  · intro v
    have idx : (Shrink.packedIndex X.baseIndex v).val < ShrinkPreimages.newCount X := (Shrink.packedIndex X.baseIndex v).isLt
    rw [frame]; exact h.count v
    unfold SelectedFinish.stop SelectedFinish.rowStart; omega
  · intro v j
    have hj := j.isLt.trans_le (length v).le
    have hi := Nat.mul_le_mul_right (ShrinkPreimages.capacity a) (Shrink.packedIndex X.baseIndex v).isLt
    rw [Nat.succ_mul] at hi
    change _ ≤ ShrinkPreimages.newCount X * ShrinkPreimages.capacity a at hi
    rw [← ShrinkPreimages.oldCount_eq X] at hi
    rw [frame]; exact h.child v j
    unfold SelectedFinish.stop; omega

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A shrinking pass on the represented RAM wire graph

The deterministic prefix ends at the actual term-chooser entry. Every admissible
term stream induces one chosen layout, its role and child lists, and a subsequent
width and slot construction. The last memory represents the precise next
compression state on the same branch. The computation retains the immediate
old-site preimages used by the backward history evaluator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : ShrinkMotif.Ready (2^a) (Shrink.colors a) (2^b) δ)
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) stride

private theorem absolute_room (room : ShrinkInput.termEnd X start stride.val < 2^w) :
    (ids).val + ShrinkOutput.motifCount X ≤ keepEnd := by
  have h₀ : (ids).val ≤ (Z).gathered+(Z).B*(Z).Q := Nat.mod_le ..
  have hr : (Z).gathered + (Z).B*(Z).Q + (Z).B*(Z).Q = (Z).ranks := by
    change _ = (Z).gathered+(2*(Z).B)*(Z).Q
    ring
  have hc : ShrinkOutput.motifCount X = (Z).B*(Z).Q := rfl
  have h₁ : (Z).ranks ≤ ShrinkInput.stop X start := by
    change (Z).ranks ≤ (Z).ranks+(Z).A + _ + _
    omega
  have h₂ : ShrinkInput.stop X start ≤ (term).val := by
    unfold ShrinkInput.termEnd at room
    change _ ≤ (_+_ : ℕ) % 2^w
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₃ : (term).val ≤ keepEnd := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr
      SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin
    omega
  rw [hc]
  omega

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOldFieldTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the old shrinking tables after later writes

The demand columns, motif IDs, ten term words, placement roles, selected bit
and preimage lists all lie in the interval from table zero's base through the
end of the preimage rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM ShrinkBlockInputs ShrinkSliceSweep ShrinkSlots
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch (absolute_room)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "step" => (10 : Word w)
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X term step
local notation "role" => SelectedArena.roleBase X term step

set_option maxHeartbeats 1200000 in
theorem Resident.below {width : ℕ} {m out : Memory w} (r : Resident B i X sel term step ids T start width m)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (ten : 10 < 2^w)
    (same : ∀ x < keepEnd, out x = m x) : Resident B i X sel term step ids T start width out := by
  have stepVal : (step).val = 10 := Nat.mod_eq_of_lt ten
  have stepRoom : ShrinkInput.termEnd X start (step).val < 2^w := stepVal ▸ room
  have lim := old_bounds i X term step
  have prior := ShrinkInput.termLayout X T start 10 room
  have termEarly : (term).val ≤ keepEnd := (Nat.le_add_right ..).trans lim.1
  have demandEarly : (ShrinkInput.demandHead (w := w) X start).val ≤ keepEnd :=
    ((Nat.le_add_right ..).trans prior.2.2.1).trans termEarly
  have idEnd := absolute_room X start step stepRoom
  have cell (arc) (j : ℕ) (hj : j<4) : out (role+4*(DemandRAM.absoluteIndex X arc).val+j) = m (role+4*(DemandRAM.absoluteIndex X arc).val+j) := by
    have hi : (DemandRAM.absoluteIndex X arc).val < absoluteCount X := (DemandRAM.absoluteIndex X arc).isLt
    exact same _ (by omega)
  refine ⟨ShrinkDemandFrame.retain r.demand prior.2.1 (fun x hx => same x (hx.trans_le demandEarly)),
    fun j => (congrArg Fin.val (same _ ((Nat.add_lt_add_left j.isLt _).trans_le idEnd))).trans (r.directory j),
    ?_,⟨fun arc => (congrArg Fin.val (cell arc 3 (by decide))).trans (r.roles.cd arc),
      fun arc e => (congrArg Fin.val (cell arc.val (SlotOwners.roleOffset e) (by cases e <;> decide))).trans (r.roles.packed arc e)⟩,
    (same _ lim.2.2).trans r.chosen,preimages_retained X term step r.preimages same⟩
  apply terms_after B.shrink X term (step).val _ (levelShape (b := b i) X).subdivisions sel m out r.terms
  intro j l hl ptr
  have baseBound : ptr.val ≤ (term).val+j.val*(step).val := Nat.mod_le ..
  have endBound := Nat.mul_le_mul_right (step).val j.isLt
  rw [Nat.succ_mul] at endBound
  change j.val*(step).val+(step).val ≤ motifCount X*(step).val at endBound
  exact same _ (by omega)

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkReadbackTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "role" => SelectedArena.roleBase X term stride
local notation "bankAt" => splitBank (b := b i) X B.shrink sel term stride.val role
local notation "ns" => ShrinkBundlePlan.thickCount (a i)
local notation "nt" => ShrinkBundlePlan.cap (a i)

variable {B i X sel term stride}

/-- The prefix-frame form used immediately after the slot construction. -/
theorem abFields_transfer {T : IncidenceDirectory w} {start first limit : ℕ} {before post : Memory w}
    (h : ABFields i X first before) {termStride : ℕ} (termRoom : ShrinkInput.termEnd X start termStride < 2^w)
    (fresh : ShrinkInput.stop X start ≤ first)
    (endBefore : first+(ShrinkInput.plan X start).B*IndexedStarts.capacity ns nt ≤ limit)
    (fitsLimit : limit < 2^w) (frame : ∀ x < limit, post x = before x) : ABFields i X first post :=
  abFields_transfer_interval (T := T) h termRoom fresh endBefore fitsLimit (fun x _ hx => frame x hx)

set_option maxHeartbeats 900000 in
/-- Transfer both kinds of interval tables and the sparse widths from an actual
three-table run through a later copy preserving the addresses before the
ordered-slot workspace. -/
theorem CompleteTables.slice_transfer {δ : ℝ} {ready : Ready (2^(a i)) (Shrink.colors (a i)) (2^(b i)) δ}
    {abs : Word w} {T : IncidenceDirectory w} {start : ℕ} {I : ShrinkABSliceRecipe.Inputs}
    {pub : Fin 5 → Word w} {state : Word w} {ref mem post : Memory w} {first width slotStart cap : ℕ} {r : TablesRun w}
    (h : CompleteTables B i X ready sel term stride abs start I pub state ref first width slotStart cap mem r)
    (termRoom : ShrinkInput.termEnd X start stride.val < 2^w) (fresh : ShrinkInput.stop X start ≤ first)
    (widthAfter : first+(ShrinkInput.plan X start).B*IndexedStarts.capacity ns nt ≤ width)
    (slotAfter : (bankAt width).last ≤ slotStart) (slotRoom : slotStart < 2^w) (wide : 10 ≤ stride.val)
    (packedRoom : stop (b := b i) X term.val stride.val role width < 2^w)
    (frame : ∀ x < slotStart, post x = r.final x) : SliceReadbacks B i X sel term stride first width post := by
  have fit := fits X B.shrink sel term stride.val role width ready wide packedRoom
  have widthRoom := (width_le_slots (b := b i) X term stride.val role width).trans slotAfter
  have abEnd := widthAfter.trans ((retained_room X term stride.val role width).trans widthRoom)
  have sparse := SlotWidthScan.SplitRows.congr_below _ _ _ _ _ h.remainder.construction.widths
    ((Nat.le_add_right _ _).trans slotAfter) frame
  refine ⟨abFields_transfer (T := T) h.abFields termRoom fresh abEnd slotRoom frame,?_,sparse⟩
  intro j
  apply (h.remainder.construction.intervals j).keep
  intro x hx
  exact frame x (lt_of_not_ge fun beyond => hx ((bankAt width).rowOutside fit j x (.inr (slotAfter.trans beyond))))

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScanFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External events of a dense native slot scan

Each successful call advances the cursor by one. A memory invariant can
retain initialized input columns while the scan fills its output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotEventBounds

open BurstRAM SourceTransport

variable {w : ℕ}

/-- Lift the address bounds of one empty-tape call to the entire ordinal scan. -/
theorem scan {Q : Type*} (P : Program w Q) (fuel n : ℕ)
    (events : Memory w → Word w → List (Event w)) (I : Memory w → Prop) (read write : ℕ → Prop)
    (native : ∀ m i, execute P fuel (P.start i) m [] = some ⟨events m i,some (i+1)⟩)
    (step : ∀ j < n, ∀ m, I m → let es := events m (Fin.ofNat (2^w) j)
      Reads read es ∧ Writes write es ∧ I (after m es))
    (m : Memory w) (rs : List (Report w)) (init : I m)
    (run : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    Reads read (eventLog rs) ∧ Writes write (eventLog rs) := by
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) n (fun _ ↦ I) read write _ 0 _ m rs (by simp) init run
  intro j hj m hm bits rep executed
  let i := Fin.ofNat (2^w) j
  have equal := (execute_prefix_unique (native m i)
    (show execute P fuel (P.start i) m ([]++bits) = some rep from executed)).2
  subst rep
  obtain ⟨rd,wr,inv⟩ := step j hj m hm
  refine ⟨congrArg some ?_,inv,rd,wr⟩
  apply Fin.ext; simp [i,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

end CompressorRecords.SlotEventBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of the shrinking width scan

The mask on the sparse width lookup bounds its offset even on arbitrary
initial row words. A dummy reads the first input word. A genuine identifier
decodes to a cell in the old-arc, edge-type and subdivision rectangle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Slots SlotLevel ShrinkSlots BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

private theorem splitNumber_lt {lanes sub old a : ℕ} (bound : a < (4*(old*sub))*lanes) :
    splitNumber lanes sub old a < old*lanes*4*sub := by
  have hl : 0 < lanes := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  have hs : 0 < sub := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  have ho : 0 < old := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  let key := a/lanes
  let pair := key/sub
  have ht : pair/old < 4 := by
    change a/lanes/sub/old < 4
    rw [Nat.div_lt_iff_lt_mul ho,Nat.div_lt_iff_lt_mul hs,Nat.div_lt_iff_lt_mul hl]
    simpa only [Nat.mul_assoc] using bound
  have hm := Nat.mul_le_mul_right lanes (Nat.succ_le_of_lt (Nat.mod_lt pair ho))
  rw [Nat.succ_mul] at hm
  have hx : pair%old*lanes+a%lanes < old*lanes := by have := Nat.mod_lt a hl; omega
  have hy := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at hy
  have hz : (pair%old*lanes+a%lanes)*4+pair/old < old*lanes*4 := by omega
  have hu := Nat.mul_le_mul_right sub (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hu
  change ((pair%old*lanes+a%lanes)*4+pair/old)*sub+key%sub < _
  have := Nat.mod_lt key hs; omega

private theorem rowNumber_lt {n d j : ℕ} (hj : j < n*d) : rowNumber d j < n*2*d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hq : j/d < n := (Nat.div_lt_iff_lt_mul hd).mpr hj
  have h := Nat.mul_le_mul_right d (show j/d*2+1 ≤ n*2 by omega)
  rw [Nat.succ_mul] at h
  have := Nat.mod_lt j hd
  unfold rowNumber; omega

/-- All reads lie in the initialized endpoint-row and split-width workspace.
The only writes are the canonical outgoing widths. -/
theorem run_footprint {w : ℕ} (s : SlotLevel.Shape) (h : Heads) (splitHead : ℕ) (m : Memory w)
    (rs : List (Report w)) (twoFits : 2 < 2^w) (degreeFits : s.newDegree < 2^w)
    (lanesFit : s.lanes < 2^w) (subFit : (∑ t, s.subdivisions t) < 2^w)
    (oldFit : oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w)
    (input : splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑ t,s.subdivisions t)
      ≤ h.scratch) (first : splitHead < widthHead s h) (fit : finish s h < 2^w) :
    let p := widthBank s h splitHead w
    let P := ((template visit 0).instantiate w p).program
    runSegment P 43 (some 0) m (List.replicate (actualCount s) []) = some rs →
      Reads (fun a ↦ min splitHead (rowsHead s h) ≤ a ∧ a < widthHead s h) (eventLog rs) ∧
      Writes (fun a ↦ widthHead s h ≤ a ∧ a < finish s h) (eventLog rs) := by
  intro p P run
  let old := oldBaseArcCount s.bases s.tags s.oldDegree s.colors
  let sub := ∑ t, s.subdivisions t
  have fend : h.scratch+fields s ≤ rowsHead s h := Nat.le_add_right _ _
  have rend : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have iend : inverseHead s h ≤ widthHead s h := by
    dsimp only [widthHead,inHead,outHead,inverseBaseHead,stopAddress,shiftsHead,targetsHead]; omega
  have endWidth : widthHead s h+actualCount s=finish s h := rfl
  have sizes := counts_add s
  have p0 : (p 0).val = s.newDegree := Nat.mod_eq_of_lt degreeFits
  have p1 : (p 1).val = s.lanes := Nat.mod_eq_of_lt lanesFit
  have p2 : (p 2).val = sub := Nat.mod_eq_of_lt subFit
  have p3 : (p 3).val = old := Nat.mod_eq_of_lt oldFit
  have p4 : (p 4).val = (4*(old*sub))*s.lanes := by
    change ((4*(old*sub))*s.lanes)%(2^w) = _
    change ((4*(old*sub))*s.lanes)*2+dummyCount s=fields s at sizes
    exact Nat.mod_eq_of_lt (by omega)
  have p5 : (p 5).val = rowsHead s h := Nat.mod_eq_of_lt (by omega : rowsHead s h < 2^w)
  have p6 : (p 6).val = splitHead := Nat.mod_eq_of_lt (by omega : splitHead < 2^w)
  have p7 : (p 7).val = widthHead s h := Nat.mod_eq_of_lt (by omega : widthHead s h < 2^w)
  apply SlotEventBounds.scan P 43 (actualCount s) (events p) (fun _ ↦ True) _ _ (native p) _ m rs trivial run
  intro j hj mem _
  let i := Fin.ofNat (2^w) j
  have hi : i.val = j := Nat.mod_eq_of_lt (by omega)
  have rr : rowNumber (p 0).val i.val < owners s*s.newDegree := by
    rw [p0,hi]; exact rowNumber_lt hj
  have hf : (p 5).val+rowNumber (p 0).val i.val < widthHead s h := by rw [p5]; omega
  have ra := row_val p i twoFits (hf.trans (by omega))
  have sa := width_eq p mem i twoFits (hf.trans (by omega))
  let a := (mem ((p 5).val+rowNumber (p 0).val i.val)).val/2
  have sf (hg : a < (p 4).val) :
      (p 6).val+splitNumber (p 1).val (p 2).val (p 3).val a < widthHead s h := by
    rw [p4] at hg
    have hidx := splitNumber_lt hg
    rw [p1,p2,p3,p6]
    change splitHead+old*s.lanes*4*sub ≤ h.scratch at input
    omega
  have haddr := (sa (fun hg ↦ (sf hg).trans (by omega))).1
  change (splitAddr p mem i).val = if a < (p 4).val then
    (p 6).val+splitNumber (p 1).val (p 2).val (p 3).val a else (p 6).val at haddr
  have lower := min_le_left splitHead (rowsHead s h)
  have lower' := min_le_right splitHead (rowsHead s h)
  have readRow : min splitHead (rowsHead s h) ≤ (row p i).val ∧ (row p i).val < widthHead s h := by
    rw [ra,p5]; rw [p5] at hf; omega
  have readSplit : min splitHead (rowsHead s h) ≤ (splitAddr p mem i).val ∧
      (splitAddr p mem i).val < widthHead s h := by
    by_cases hg : a < (p 4).val
    · rw [haddr,ite_eq_left hg,p6]; have hc := sf hg; rw [p6] at hc; omega
    · rw [haddr,ite_eq_right hg,p6]; exact ⟨lower,first⟩
  refine ⟨?_,?_,trivial⟩
  · intro x v he
    simp only [events,List.mem_append,List.mem_cons,List.mem_nil_iff,List.mem_replicate,
      Event.read.injEq,reduceCtorEq,and_false,or_false,false_or] at he
    rcases he with h|h <;> rw [h.1] <;> first | exact readRow | exact readSplit
  · intro x v he
    simp [events] at he
    change x = p 7+i ∧ _ at he
    rw [he.1,Fin.val_add,p7,hi,Nat.mod_eq_of_lt (by omega)]
    omega

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPostAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retained endpoint identifiers after all shrinking output scans

The native mate and width passes write beyond the rectangular row and inverse
field arrays. Both lookup directions remain available to the selector after
the completed incidence directory has been produced.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.instDecidableEqBase_p4
set_option maxHeartbeats 1000000 in
theorem post_access (h : Heads) (splitHead : ℕ) (m : Memory w) (r : Construction w) :
    let s := levelShape (b := b) X
    let side := selectedLayout X B sel
    Space s h splitHead w → DemandRAM.RoleColumns X side h.oldArc m → r.Native s h splitHead side m →
      LogAccess (readRegion s h splitHead) (writeRegion s h) r.passes.slots.all ∧
      LogAccess (readRegion s h splitHead) (writeRegion s h) (r.passes.mates.all++r.passes.widths) ∧
      OrderedTables X ready side h (r.final m) := by
  intro s side sp roles native
  let Y := X.shrinkNext B ready sel
  obtain ⟨core,forward,twoFits,oldFits,tables⟩ := Build.core_access X B ready sel h splitHead m r sp roles native
  have counts := next_counts X B ready sel
  change Fintype.card Y.Base*2^b=baseArcs s ∧ Fintype.card Y.Base*2^g*2^b=actualCount s at counts
  let m₁ := r.passes.slots.final (r.prepare.final m)
  let m₂ := r.passes.mates.final m₁
  have mate := mate_footprint Y s h m₁ r.passes.mates forward counts.1 counts.2 rfl rfl
    sp.degree sp.lanes sp.fit native.2.2.1
  have h0 := sp.old
  have h1 := sp.roles
  have h2 := sp.next
  have h3 := sp.subdiv
  have h4 := sp.split
  have hs : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  have hr : rowsHead s h ≤ targetsHead s h := by unfold targetsHead inverseHead; omega
  have ht : targetsHead s h ≤ inverseBaseHead s h := by unfold inverseBaseHead stopAddress shiftsHead; omega
  have hb : inverseBaseHead s h ≤ widthHead s h := by unfold widthHead inHead outHead; omega
  have hw : widthHead s h ≤ finish s h := Nat.le_add_right _ _
  have ws := SlotWidthScan.run_footprint s h splitHead m₂ r.passes.widths twoFits sp.degree sp.lanes sp.profile
    oldFits (h4.trans (by omega)) (by omega) sp.fit native.2.2.2
  let rd := readRegion s h splitHead
  let wr := writeRegion s h
  have lower := min_le_left h.oldArc splitHead
  have other := min_le_right h.oldArc splitHead
  have mate' : LogAccess rd wr r.passes.mates.all := LogAccess.mono mate
    (fun x hx ↦ by change min h.oldArc splitHead ≤ x ∧ x < finish s h; omega)
    (fun x hx ↦ by change h.role ≤ x ∧ x < finish s h; omega)
  have width' : LogAccess rd wr r.passes.widths := LogAccess.mono ws
    (fun x hx ↦ by change min h.oldArc splitHead ≤ x ∧ x < finish s h; omega)
    (fun x hx ↦ by change h.role ≤ x ∧ x < finish s h; omega)
  have keep (x : ℕ) (hx : x < targetsHead s h) : r.final m x = m₁ x := by
    have cm : m₂ = after m₁ (eventLog r.passes.mates.all) := by
      simp only [m₂,MateReports.final,MateReports.all,eventLog,List.flatMap_append,after,List.foldl_append]
    have hw := SourceTransport.after_outside m₂ ws.2 (show ¬ (widthHead s h ≤ x ∧ x < finish s h) by omega)
    have hm := SourceTransport.after_outside m₁ mate.2 (show ¬ (inverseBaseHead s h ≤ x ∧ x < widthHead s h) by omega)
    change after m₂ (eventLog r.passes.widths) x = m₁ x
    exact hw.trans (by rw [cm]; exact hm)
  have rect : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have extent : inverseHead s h+fields s=targetsHead s h := rfl
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let lanes := bitWordFinEquiv g
  let D := SlotSchedule.slotDirectory X.packingData s.subdivisions X.baseIndex tags lanes side (pad := pad s)
  let hD := fun v ↦ (SlotSchedule.slotDirectory_degree X.packingData s.subdivisions X.baseIndex tags lanes
    (two_le_packingColors a) side v).trans (Nat.add_sub_of_le ready.degree_budget)
  refine ⟨core,mate'.append width',⟨?_,?_⟩⟩
  · intro e
    apply (keep _ ?_).trans (tables.bySlot e)
    change rowsHead s h+(SlotSchedule.sortedFields D (2^b) hD e).val < targetsHead s h
    have index : (SlotSchedule.sortedFields D (2^b) hD e).val < owners s*s.newDegree :=
      (SlotSchedule.sortedFields D (2^b) hD e).isLt
    omega
  · intro e
    apply (keep _ ?_).trans (tables.byField e)
    change inverseHead s h+(D.address e).val < targetsHead s h
    have hi : (D.address e).val < fields s := (D.address e).isLt
    omega

/-- The canonical sorted-field and inverse-field arrays after all sixteen construction phases. -/
theorem retained_tables (h : Heads) (splitHead : ℕ) (m : Memory w) (r : Construction w) :
    let s := levelShape (b := b) X
    let side := selectedLayout X B sel
    Space s h splitHead w → DemandRAM.RoleColumns X side h.oldArc m → r.Native s h splitHead side m →
      OrderedTables X ready side h (r.final m) := by
  intro s side sp roles native
  exact (post_access X B ready sel h splitHead m r sp roles native).2.2

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopiedTables
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Persistence of sorted endpoint records in a distinct descriptor level

The canonical incidence copies write within the six live destination columns.
A distinct allocation retains every source and inverse endpoint record.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel BurstRAM

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget Compression.ShrinkMotif.supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.instDecidableEqBase_p1
set_option maxHeartbeats 1000000 in
/-- Any fitting slot workspace retains its rectangular lookup tables after the
six native incidence copies if their destination avoids those two tables. -/
theorem retained_after_copy (h : Heads) (out : Memory w) (r : Construction w) (L : DescriptorSpace.Layout)
    (level : Fin L.levels) (room : DescriptorSpace.endAddress L < 2^w) :
    let s := levelShape (b := b) X
    let side := selectedLayout X F sel
    let Y := X.shrinkNext F ready sel
    let U := DescriptorSpace.packedIncidence L w level (actualCount s)
    let T := directory s h w
    let start := DescriptorSpace.incidenceStart L level
    let m := after out (eventLog r.all)
    let copies := CopyIncidence.reports Y T U CopyIncidence.allColumns m
    finish s h < 2^w → actualCount s ≤ DescriptorSpace.slotCapacity L →
    OrderedTables X ready side h (r.final out) →
    (finish s h ≤ start ∨ start+6*actualCount s ≤ rowsHead s h) →
      OrderedTables X ready side h (after out (eventLog (r.all++copies))) := by
  intro s side Y U T start m copies fit cap sorted apart
  have hm : m = r.final out := (r.final_eq out).symm
  have hb := next_counts X F ready sel
  have source := CopyIncidence.shrink_column_bounds Y s h hb.1 hb.2 fit
  have dest := CopyIncidence.packed_column_bounds Y s L level hb.2 room cap
  have live := DescriptorSpace.packed_incidence_room L room level cap
  have copied := CopyIncidence.reports_run Y T U CopyIncidence.allColumns m
  have writes := (copied.footprint (fun c ↦ (source c).2.trans fit.le)
    (fun c ↦ (dest c).2.trans live.le)).2
  have finish : targetsHead s h ≤ ShrinkSlots.finish s h := by
    unfold ShrinkSlots.finish widthHead inHead outHead inverseBaseHead stopAddress shiftsHead; omega
  have keep (x) (first : rowsHead s h ≤ x) (end_ : x < targetsHead s h) :
      after out (eventLog (r.all++copies)) x = r.final out x := by
    have empty : ¬ CopyIncidence.ColumnCell Y U x := by
      rintro ⟨i,hi⟩
      have hd : (U.column i).val=start+i.val*actualCount s ∧
        (U.column i).val+CopyIncidence.rows Y i ≤ start+6*actualCount s := dest i
      omega
    have eq : after m (eventLog copies) x = r.final out x :=
      (SourceTransport.after_outside m writes empty).trans (congrFun hm x)
    simpa only [m,eventLog,List.flatMap_append,after,List.foldl_append] using eq
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let lanes := bitWordFinEquiv g
  let D := SlotSchedule.slotDirectory X.packingData (s).subdivisions X.baseIndex tags lanes side (pad := pad s)
  let degree := fun v ↦ (SlotSchedule.slotDirectory_degree X.packingData (s).subdivisions X.baseIndex tags lanes
    (State.two_le_packingColors a) side v).trans (Nat.add_sub_of_le ready.degree_budget)
  have rect : rowsHead s h+owners s*(s).newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have extent : inverseHead s h+fields s=targetsHead s h := rfl
  constructor
  · intro e
    have hi : (SlotSchedule.sortedFields D (2^b) degree e).val < owners s*(s).newDegree :=
      (SlotSchedule.sortedFields D (2^b) degree e).isLt
    exact (keep (rowsHead s h+(SlotSchedule.sortedFields D (2^b) degree e).val) (by omega) (by omega)).trans (sorted.bySlot e)
  · intro e
    have hi : (D.address e).val < fields s := (D.address e).isLt
    exact (keep (inverseHead s h+(D.address e).val) (by omega) (by omega)).trans (sorted.byField e)

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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
local notation "keepEnd" => SelectedFinish.stop X term step
local notation "sh" => levelShape (b := b i) X
local notation "h" => heads sh role (tab 3)
local notation "side" => SelectedFinish.chosen B X sel
local notation "Y" => X.shrinkNext B.shrink (S.shrink i) sel
local notation "dst" => packedIncidence L w nxt (actualCount sh)
local notation "pub" => Ports.data pt
local notation "P" => SourceOnline.Packet prog w

set_option maxHeartbeats 1800000 in
/-- A three-table run followed by its actual slot packets retains the current
level's selected tables and its two previously published resident directories. -/
theorem scheduled_readbacks_oai (T : IncidenceDirectory w) (I : ShrinkABSliceRecipe.Inputs)
    (ref m : Memory w) (cap : ℕ) (r : TablesRun w) (ps : List P)
    (live : t < blocks) (sites : X.positions ≤ positions) (room : endAddress L < 2^w)
    (resident : Resident B i X sel term step ids T (tab 0) (tab 2) m)
    (hidden : HiddenReadbacks B i X sel base positions blocks t m)
    (run : CompleteTables B i X (S.shrink i) sel term step ids (tab 0) I pub st ref
      (tab 1) (tab 2) (tab 3) cap m r)
    (logs : ps.flatMap SourceWalk.Packet.reports = r.remainder.slots.all ++
      CopyIncidence.reports Y (directory sh h w) dst CopyIncidence.allColumns
        (after r.remainder.postWidths (eventLog r.remainder.slots.all)))
    (incidence : (dst).Represents Y (post r.remainder.postWidths ps)) :
    ScheduledReadbacks B i X sel base positions blocks t T (post r.remainder.postWidths ps) := by
  have nextBound : nxt < (L).levels := by
    change (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
    have e := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at e
    have hi := i.isLt
    omega
  let level : Fin (L).levels := ⟨old,by omega⟩
  let next : Fin (L).levels := ⟨nxt,nextBound⟩
  have space := table_space B i X base positions blocks t live sites room
  obtain ⟨sp,count,_,width⟩ := ShrinkSlotCalendar.physical_space B i X base.val positions blocks level rfl sites room
  obtain ⟨_,endTerm,endSelected,_,_,_,endSlots,_,endResidents⟩ :=
    BlockLevelFit.shrink (w := w) B base.val positions blocks level rfl i X sites room
  have oldNext : level.val+1 = nxt := by dsimp [level]; omega
  have nextHead : levelStart L (level.val+1) ≤ incidenceStart L nxt :=
    oldNext ▸ Nat.le_add_right _ _
  have slotEnd := endSlots.next.trans nextHead
  have hiddenEnd := endResidents.next.trans nextHead
  have earlier (x : ℕ) (hx : x < incidenceStart L nxt) :=
    copy_frame B i X sel base positions blocks t next rfl r ps endSlots.word room count logs x (.inl hx)
  have oldFrame := scheduled_frame B i X sel base positions blocks t I ref m cap r ps live sites room run logs
  have ten : 10 < 2^w := by
    have hv : levelStart L old+66 ≤ tab 0 := by
      change levelStart L old+66 ≤ levelStart L old+66+6*slotCapacity L+0*tableWords L
      omega
    have htab : tab 0 < 2^w := tableStop_lt L level (0 : Fin 6) (Nat.zero_le _) room
    omega
  have stepVal : (step).val=10 := Nat.mod_eq_of_lt ten
  have termRoom : ShrinkInput.termEnd X (tab 0) (step).val < 2^w := stepVal ▸ endTerm.word
  have slotStartBound : tab 3 ≤ incidenceStart L nxt :=
    (Nat.le_add_right _ _).trans ((tableEnd_le_nextLevel L level (3 : Fin 6)).trans nextHead)
  have selectedKeep (x : ℕ) (hx : x<keepEnd) : post r.remainder.postWidths ps x = m x :=
    oldFrame x (.inl (hx.trans_le space.abAfter)) (.inl (hx.trans_le (endSelected.next.trans nextHead)))
  have packed := resident.below B i X sel T (tab 0) endTerm.word ten selectedKeep
  have sf := run.slice_transfer (T := T) termRoom space.fresh space.widthAfter space.slotAfter
    (tableStop_lt L level (3 : Fin 6) (Nat.zero_le _) room) stepVal.ge space.packedRoom
    (fun x hx => earlier x (hx.trans_le slotStartBound))
  rw [← width] at sp
  let native := run.remainder.construction
  have sorted := Build.retained_tables X B.shrink (S.shrink i) sel h _ r.remainder.postWidths r.remainder.slots
    sp native.inputRoles native.slots
  have kept := Build.retained_after_copy X B.shrink (S.shrink i) sel h r.remainder.postWidths r.remainder.slots L
    next room endSlots.word count sorted (.inl slotEnd)
  refine ⟨packed,sf,?_,⟨?_,?_⟩,incidence⟩
  · rw [post,logs]
    exact kept
  · intro j
    have start : levelStart L old+66 ≤ tab 1 := by
      change levelStart L old+66 ≤ levelStart L old+66+6*slotCapacity L+1*tableWords L
      omega
    have lo : levelStart L old+(30+j.val) < tab 1 := by have := j.isLt; omega
    have before := (Nat.le_add_right (tab 1) (tableWords L)).trans ((tableEnd_le_nextLevel L level (1 : Fin 6)).trans nextHead)
    exact (oldFrame _ (.inl lo) (.inl (lo.trans_le before))).trans (hidden.heads j)
  · intro maps
    apply ShrinkResidentRun.transfer X (tab 5) side maps (hidden.directories maps) endResidents.word
    intro x lo hi
    have slotBefore := endSlots.within.trans (tableEnd_le_tableBase L level (show (3 : Fin 6) < 5 by decide))
    exact oldFrame x (.inr (slotBefore.trans lo)) (.inl (hi.trans_le hiddenEnd))

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.scheduled_readbacks_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkOutput.scheduled_readbacks_oai.{u_1}
