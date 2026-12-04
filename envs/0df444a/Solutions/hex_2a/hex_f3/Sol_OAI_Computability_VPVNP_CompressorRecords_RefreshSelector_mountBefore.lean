-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshSelector.mountBefore
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:54:20.346149+00:00
-- url     : https://prove2.me/submissions/1d54c7ca-00a5-4248-a727-182fe5833dce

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
import Mathlib.Data.List.Count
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
import Mathlib.Data.Nat.ModEq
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
import Definitions.hex_e8.hex_7d.Def_OAIQ684E022
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native external descriptor construction from an old compressor state

The old outgoing slots index the width column directly. The old base table supplies a target
and a binary lane displacement per arc. Three scans with shared external memory gather the
actual widths, translate the base table into a bundle directory and write the two endpoint
segment tables. The resulting totals and segment rows refer to the same old state and the
same kernel intervals. The resource count includes all three scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh BurstRAM PrimedStackRAM RefreshRAM

variable {a g n bits : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)

variable (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth target shift : BurstRAM.Word bits)

include base in
/-- The source-bundle count is the physical position count of the input state. -/
theorem bundleCount_positions : n * 2^g = X.positions := by
  have hbase := Fintype.card_congr base
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hbase
  rw [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv (a+g)), Fintype.card_fin, ← hbase, pow_add]
  exact Nat.mul_assoc ..

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed allocation of one degree-refresh level

Seven equal-capacity segment columns are followed by dense demands, strided terms,
selected expander supplies, the two fixed expander columns, and the next state's six
incidence columns. The one-past-the-end word count bounds the complete allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

namespace Plan

variable (P : Plan)

theorem output_column (bits : ℕ) (c : Fin 6) :
    (P.output bits).column c = word (P.next+c.val*P.capacity) := by fin_cases c <;> rfl

end Plan

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

theorem Calendar.block_phase (A : Calendar d) (t : ℕ) (i : Fin A.block.length) :
    A.phase (A.initial.length + t*A.block.length+i.val) = A.initial.length+i.val ∧
    A.level (A.initial.length + t*A.block.length+i.val) = t := by
  have hi := i.isLt
  simp only [Calendar.phase, Calendar.level, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt hi]
  simp only [show ¬ A.initial.length+(t*A.block.length+i.val) < A.initial.length by omega, ↓reduceIte]
  rw [Nat.mul_comm t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  trivial

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

theorem eval_calendar_entry {d : ℕ} (A : Schedule.LevelCalendar.Calendar d) (pub : Fin 5 → Word w)
    (m : Memory w) (L : DescriptorSpace.Layout)
    (dir : pub 1 = ((directoryBase L) : Word w)) (pitch : A.rowPitch = L.shape.arity + 3)
    (total : m (pub 3).val = ((directoryRows L) : Word w))
    (strideEq : m (pub 1 - 1).val = ((levelWords L) : Word w)) :
    Entry L (A.levelsPerBlock*A.level (m (pub 2).val).val) pub
      (Schedule.LevelCalendar.header A pub m) m := by
  refine ⟨?_,strideEq⟩
  unfold Schedule.LevelCalendar.header
  rw [dir, pitch, total, ← dir, strideEq, dir]
  simp only [levelStart, levelsBase, Nat.cast_add, Nat.cast_mul]
  ring

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

namespace Script

variable (A : Script)

theorem calendar_total (t : ℕ) : (Schedule.Online.calendar A.plan).total t =
    A.initial.length+t*A.block.length := by
  simp [Schedule.Online.calendar, Schedule.LevelCalendar.recipeCalendar,
    Schedule.LevelCalendar.Calendar.total]

theorem block_phase (t : ℕ) (j : Fin A.block.length) :
    (Schedule.Online.calendar A.plan).phase (A.initial.length+t*A.block.length+j.val) =
      (j.natAdd A.initial.length).val ∧
    (Schedule.Online.calendar A.plan).level (A.initial.length+t*A.block.length+j.val) = t := by
  let K := Schedule.Online.calendar A.plan
  have hb : K.block.length = A.block.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  have hi : K.initial.length = A.initial.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  simpa only [hb,hi,Fin.val_cast,Fin.val_natAdd] using K.block_phase t (j.cast hb.symm)

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed planner operands for the motif worker

The four physical address formulas are supplied by the level planner. Every
remaining operand is the reduction of a fixed natural coefficient. The word
reader determines the width by doubling a one-bit mask until it vanishes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PhaseRecipe MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n t w : ℕ}

private theorem evalDemand (order : Fin d ≃ D) (p : D → ℚ) (scale : ℕ) (pub : Fin 5 → BurstRAM.Word w)
    (state : BurstRAM.Word w) (m : Memory w) (i : Fin (d+1)) :
    (demandLiterals order p scale i).eval pub state m = DemandPreparation.publicWords order p scale w i := by
  cases i using Fin.lastCases <;> simp [demandLiterals,DemandPreparation.publicWords,Expr.eval]

private theorem evalGrid (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) (i : Fin (t*d*3)) :
    (gridLiterals order p rows i).eval pub state m = GridRAM.coefficients order p rows i := by
  unfold gridLiterals GridRAM.coefficients
  dsimp only [Expr.eval]
  split <;> first | rfl | (split <;> rfl)

theorem eval_motifExprs (order : Fin d ≃ D) (supply : Fin n ≃ S) (head : Fin 4 → Expr)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) :
    (fun i => (motifExprs B order supply head i).eval pub state m) =
      motifData B order supply w (fun j => (head j).eval pub state m) := by
  funext i
  change ((Fin.append head (Fin.append (Fin.append (demandLiterals order p 1)
    (gridLiterals order p (DemandGridRAM.fixedRows B))) (Fin.append (demandLiterals order p B.scale)
      (fun i => Expr.lit (MotifAdmission.weight q (supply i) * B.radius.den^2))))) i).eval pub state m =
    (Fin.append (fun j => (head j).eval pub state m)
      (Fin.append (Fin.append (DemandPreparation.publicWords order p 1 w)
        (GridRAM.coefficients order p (DemandGridRAM.fixedRows B)))
        (Fin.append (DemandPreparation.publicWords order p B.scale w)
          (fun j => Fin.ofNat (2^w) (MotifAdmission.weight q (supply j) * B.radius.den^2))))) i
  cases i using Fin.addCases with
  | left i => simp
  | right i =>
    simp only [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      cases i using Fin.addCases <;> simp [evalDemand,evalGrid]
    | right i =>
      simp only [Fin.append_right]
      cases i using Fin.addCases <;> simp [evalDemand,Expr.eval]

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

variable {w g : ℕ} (C : Context w)

variable (X : State s.a (s.a+g)) (start : ℕ) (old : IncidenceDirectory w)
local notation "P" => Allocation.plan X s.a₀ s.dH s.ties s.stride start

private theorem eval_lit (n : ℕ) : C.eval (.lit n) = word n := rfl
private theorem eval_add (x y : Expr) : C.eval (x.add y) = C.eval x + C.eval y := rfl
private theorem eval_mul (x y : Expr) : C.eval (x.mul y) = C.eval x * C.eval y := rfl
private theorem word_add (x y : ℕ) : word x + word y = word (bits := w) (x+y) :=
  Fin.ext (Nat.add_mod x y _).symm
private theorem word_mul (x y : ℕ) : word x * word y = word (bits := w) (x*y) :=
  Fin.ext (Nat.mul_mod x y _).symm

theorem addresses (h : Describes I C X start old) : Addresses (s := s) I C P := by
  have hs : C.eval (sites s I) = word (P).sites := by
    simp only [sites,eval_mul,eval_lit,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have hb : C.eval (blocks I) = word (P).blocks := by
    simp only [blocks,eval_mul,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have seg : C.eval (segments s I) = word (P).segments := by
    simp only [segments,eval_mul,hs,eval_lit,word_mul]; rfl
  have cap : C.eval (capacity s I) = word (P).capacity := by
    simp only [capacity,eval_mul,hs,eval_lit,word_mul]; rfl
  have dem : C.eval (demandStart s I) = word (P).demand := by
    simp only [demandStart,eval_add,eval_mul,h.start_eq,eval_lit,seg,word_mul,word_add]; rfl
  have trm : C.eval (termStart s I) = word (P).term := by
    simp only [termStart,eval_add,eval_mul,dem,hb,eval_lit,word_mul,word_add]; rfl
  have sup : C.eval (supplyStart s I) = word (P).supply := by
    simp only [supplyStart,eval_add,eval_mul,trm,hb,eval_lit,word_mul,word_add]; rfl
  have tgt : C.eval (targetPort s I) = word (P).targetPort := by
    simp only [targetPort,eval_add,eval_mul,sup,hs,eval_lit,word_mul,word_add]; rfl
  have rev : C.eval (reverseSlot s I) = word (P).reverseSlot := by
    simp only [reverseSlot,eval_add,eval_mul,tgt,eval_lit,word_mul,word_add]; rfl
  have nxt : C.eval (outputStart s I) = word (P).next := by
    simp only [outputStart,eval_add,eval_mul,rev,eval_lit,word_mul,word_add]; rfl
  have stop : C.eval (allocationStop s I) = word (P).stop := by
    simp only [allocationStop,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]; rfl
  refine ⟨hs,hb,seg,cap,dem,trm,sup,tgt,rev,nxt,stop,fun i => ?_,fun i => ?_⟩
  · by_cases hi : i=0 <;> simp only [scratch,Allocation.Plan.scratch,hi,↓reduceIte,eval_add,eval_mul,
      eval_lit,h.start_eq,seg,word_mul,word_add] <;> rfl
  · rw [Allocation.Plan.output_column]
    simp only [column,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]

theorem counters (h : Describes I C X start old) (j : Stage s) :
    C.eval j.initial = word j.first ∧ C.eval (j.stop I) = word (j.limit X start) := by
  have ha := addresses I C X start old h
  cases j with
  | supply => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,ha.sites_eq,eval_lit,word_mul]⟩
  | base => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,eval_lit,h.vertices_eq,word_mul]⟩
  | gather | offsets => exact ⟨rfl,ha.segments_eq⟩
  | bundles | slot _ => exact ⟨rfl,ha.sites_eq⟩
  | demand _ | term => exact ⟨rfl,ha.blocks_eq⟩
  | rom _ => exact ⟨rfl,rfl⟩

theorem termHeads_eq (h : Describes I C X start old) :
    (fun i => C.eval (termHeads s I i)) = ![word (P).demand,word s.ties,word (P).term,word s.stride] := by
  have ha := addresses I C X start old h
  funext i
  fin_cases i <;> first | exact ha.demand_eq | exact ha.term_eq | rfl

variable (termWords : (Fin 4 → W w) → Fin termPorts → W w)

theorem banks (h : Describes I C X start old)
    (ht : (fun i => C.eval (termBank (termHeads s I) i)) = termWords (fun i => C.eval (termHeads s I i)))
    (j : Stage s) (i : Fin (j.arity termPorts)) :
    C.eval (j.bank I hd E tieOrder termBank i) = j.nativeBank hd E tieOrder X start old termWords i := by
  have ha := addresses I C X start old h
  cases j with
  | gather =>
    fin_cases i <;> first | exact ha.scratch_eq 0 | exact ha.scratch_eq 1 | exact h.lanes_eq | exact h.oldWidth_eq
  | bundles =>
    fin_cases i <;> first
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 3 | exact ha.scratch_eq 4
      | exact h.lanes_eq | exact h.oldOut_eq | exact h.oldShift_eq | rfl
  | offsets => exact ha.scratch_eq i
  | demand k =>
    have choice :
        C.eval (if (tieOrder k).1 then scratch s I 1 else scratch s I 7) =
          (if (tieOrder k).1 then (P).scratch w 1 else (P).scratch w 7) := by
      cases (tieOrder k).1 <;> first | exact ha.scratch_eq 1 | exact ha.scratch_eq 7
    fin_cases i <;> first | exact h.lanes_eq | exact choice | exact ha.demand_eq | rfl
  | term => exact (congrFun ht i).trans (congrFun (congrArg termWords (termHeads_eq I C X start old h)) i)
  | supply =>
    fin_cases i <;> first | exact h.lanes_eq | exact ha.term_eq | exact ha.supply_eq | rfl
  | rom _ =>
    fin_cases i <;> first | exact ha.target_eq | exact ha.reverse_eq | rfl
  | slot k =>
    fin_cases i <;> first
      | exact h.lanes_eq | exact ha.target_eq | exact ha.reverse_eq | exact ha.supply_eq
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 4 | exact ha.column_eq _ | rfl
  | base => fin_cases i <;> first | exact h.lanes_eq | exact ha.column_eq _ | rfl

include hd in
/-- Every stop cursor fits whenever the complete level allocation fits. The
proof includes the last expander ROM cursor and the lane-zero base pass. -/
theorem limit_fits (allocated : (P).stop ≤ 2^w) (j : Stage s) : j.limit X start < 2^w := by
  have capPos : 0 < (P).capacity := by
    change 0 < Fintype.card X.Base * 2^s.a * 2^g * 2^s.a₀
    positivity
  have capLt : (P).capacity < 2^w := by change (P).next+6*(P).capacity ≤ _ at allocated; omega
  have segLt : (P).segments < 2^w := by
    dsimp only [Allocation.Plan.stop,Allocation.Plan.next,Allocation.Plan.reverseSlot,
      Allocation.Plan.targetPort,Allocation.Plan.supply,Allocation.Plan.term,Allocation.Plan.demand] at allocated
    omega
  have siteLe : (P).sites ≤ (P).capacity := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have blockLe : (P).blocks ≤ (P).sites := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have supplyLe : (P).sites * s.dH ≤ (P).capacity := Nat.mul_le_mul_left _ (by omega : s.dH ≤ s.degree)
  have portLe : s.ports ≤ (P).sites := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
  cases j with
  | gather | offsets => exact segLt
  | bundles | slot _ => exact siteLe.trans_lt capLt
  | demand _ | term => exact (blockLe.trans siteLe).trans_lt capLt
  | supply => exact supplyLe.trans_lt capLt
  | rom i =>
    exact ((Nat.succ_le_of_lt i.isLt).trans (Nat.mul_le_mul_right _ portLe)).trans_lt (supplyLe.trans_lt capLt)
  | base =>
    exact (Nat.mul_le_mul_right s.degree
      (Nat.le_mul_of_pos_right (Fintype.card X.Base * s.ports) (Nat.two_pow_pos g))).trans_lt capLt

open MotifConversion

variable {k : Type*} [_root_.Field k] {K K' : ℝ} (hdH : 0 < s.dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) s.degree K K')

/-- The occurrence-indexed registry may assign the tag after enumerating the
stages. Its public operands still agree pointwise with the native proof for
the fused motif worker or the selected deterministic worker. -/
theorem motif_workerBank_eq (h : Describes I C X start old) (j : Stage s) :
    let term := TermWorker.motifPass F tieOrder (s.ports*s.dH)
    let terms := TermWorker.motifExprs F tieOrder finProdFinEquiv.symm
    ∀ i : Fin (j.worker hd term).params, C.eval (j.workerBank I hd E tieOrder term terms i) =
      j.nativeBank hd E tieOrder X start old (TermWorker.motifData F tieOrder finProdFinEquiv.symm w)
        (Fin.cast (j.worker_params hd term) i) := by
  intro term terms i
  exact banks I hd E tieOrder terms C X start old _ h
    (TermWorker.eval_motifExprs F tieOrder finProdFinEquiv.symm (termHeads s I) C.pub C.state C.memory) j _

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- Public field evaluation is all that a typed source stage needs to supply
to identify its computed runtime launch. -/
theorem launch_of_evaluation (L : Layout) (hg : g₀=L.shape.arity) (hb : base.val=L.base) (fit : levelStart L 0 < 2^w)
    (m : Memory w) (v : Visit A w) (room : (m (P₀).ordinal.val).val < directoryRows L)
    (active : m (P₀).ordinal.val < m (P₀).rows.val)
    (st : A.operand base m v.phase (A.visit v.phase).initial = v.start)
    (stop : A.operand base m v.phase (A.visit v.phase).stop = v.stop)
    (args : ∀ i, A.operand base m v.phase ((A.visit v.phase).params i) = v.params i) : v.Launch P₀ m := by
  have eq : evaluated A base m v.phase v.fuel v.choices = v := by
    cases v
    simp_all [evaluated]
    exact funext args
  exact eq ▸ evaluated_launch A base L hg hb fit m v.phase v.fuel v.choices room active

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory operands of the installed expander-refresh workers

The worker recipes only read the six inputs from the current level. The
admission grid and supply weights in the selected motif are fixed literals.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM PhaseRecipe

namespace TermWorker

open MotifGrid MotifBlocks MotifConversion MotifSelector
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (demandLiterals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridLiterals)

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

theorem motifExprs_reads {d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)
    (head : Fin 4 → Expr) (region : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w)
    (s : BurstRAM.Word w) (m : Memory w) (ok : ∀ i, (head i).ReadsFrom region pub s m)
    (i : Fin (motifPass B order n).params) :
    (motifExprs B order supply head i).ReadsFrom region pub s m := by
  have demand (scale : ℕ) (j : Fin (d+1)) :
      (demandLiterals order p scale j).ReadsFrom region pub s m := by
    cases j using Fin.lastCases <;> simp [demandLiterals,Expr.ReadsFrom]
  unfold motifExprs
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using ok i
  | right i =>
    rw [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial
    | right i =>
      rw [Fin.append_right]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial

end TermWorker

namespace PortRefresh.LevelRecipe

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w) (state : Word w) (m : Memory w)

open Compression
variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {I : Input} (h : InputReads D pub state m I)
local notation "R" => Expr.ReadsFrom D pub state m
local notation "s" => RefreshBlockPlan.shape B

include h in
theorem stage_supported (j : Stage s) :
    HeaderOperands.Supported D pub state m (RefreshBlockPlan.stage B I j) := by
  have ps : R (sites s I) := ⟨⟨h.vertices,trivial⟩,h.lanes⟩
  have bl : R (blocks I) := ⟨h.vertices,h.lanes⟩
  have sg : R (segments s I) := ⟨ps,trivial⟩
  have ca : R (capacity s I) := ⟨ps,trivial⟩
  have dm : R (demandStart s I) := ⟨h.start,trivial,sg⟩
  have tm : R (termStart s I) := ⟨dm,bl,trivial⟩
  have sp : R (supplyStart s I) := ⟨tm,bl,trivial⟩
  have tg : R (targetPort s I) := ⟨sp,ps,trivial⟩
  have rv : R (reverseSlot s I) := ⟨tg,trivial,trivial⟩
  have out : R (outputStart s I) := ⟨rv,trivial,trivial⟩
  have col (i : Fin 6) : R (column s I i) := ⟨out,trivial,ca⟩
  have sc (i : Fin 8) : R (scratch s I i) := by
    unfold scratch
    split
    · trivial
    · exact ⟨h.start,trivial,sg⟩
  have initial : R j.initial := by cases j <;> trivial
  have stop : R (j.stop I) := by
    cases j <;> first | exact sg | exact ps | exact bl | exact ⟨ps,trivial⟩
                        | exact ⟨⟨h.vertices,trivial⟩,trivial⟩ | trivial
  let bank := TermWorker.motifExprs B.refresh (RefreshBlockPlan.order B) finProdFinEquiv.symm
  have banks (k : Stage s) (z : Fin (k.arity (RefreshBlockPlan.term B).params)) :
      R (k.bank I S.degree_bounds.2 S.graph (RefreshBlockPlan.order B) bank z) := by
    cases k with
    | gather => fin_cases z; exacts [sc 0,h.lanes,h.oldWidth,sc 1]
    | bundles =>
      fin_cases z
      exacts [h.lanes,h.oldOut,sc 2,sc 3,sc 4,h.oldShift,True.intro,True.intro]
    | offsets => exact sc _
    | demand k =>
      have choose : R (if (RefreshBlockPlan.order B k).1 then scratch s I 1
          else scratch s I 7) := by
        split <;> exact sc _
      fin_cases z <;> first | exact h.lanes | exact choose | exact dm | trivial
    | term =>
      apply TermWorker.motifExprs_reads
      intro n
      fin_cases n <;> first | exact dm | exact tm | trivial
    | supply => fin_cases z <;> first | exact h.lanes | exact tm | exact sp | trivial
    | rom k => fin_cases z <;> first | exact tg | exact rv | trivial
    | slot k =>
      fin_cases z
      exacts [True.intro,True.intro,True.intro,h.lanes,True.intro,sc 2,sc 4,
        tg,rv,sp,col 3,col 4,col 5]
    | base => fin_cases z <;> first | exact h.lanes | exact col _ | trivial
  exact ⟨initial,stop,fun i ↦
    banks j (Fin.cast (j.worker_params S.degree_bounds.2 (RefreshBlockPlan.term B)) i)⟩

end PortRefresh.LevelRecipe
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Current header readback for the native refresh

The scalar publisher supplies the old vertex and residual lane counts. The
pointer publisher supplies the old incidence columns and the scratch origin.
These cells precede the first refresh array, so all stages of the native
refresh continue to read them at their original values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshCore

open BurstRAM Compression PhaseRecipe DescriptorSpace LevelFields PortRefresh NewSlots LevelRecipe
open scoped Fin.CommRing

variable {w : ℕ}

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

variable {L : Layout} {first step start g : ℕ} {C : Context w}
variable {s : LevelRecipe.Shape} {X : State s.a (s.a + g)} {old : IncidenceDirectory w}
variable {F : DescriptorSpace.Shape} (field : F.scalarFields = 54) (j : Fin F.tables)
    (zero : j.val = 0)

include field zero in
theorem Header.describes (e : Entry L first C.pub C.state C.memory)
    (h : Header (Fintype.card X.Base) g (levelStart L (first + step)) start old C.memory) :
    Describes (s := s) (RefreshBlockPlan.input F step j) C X start old := by
  let head := levelStart L (first + step)
  have read (n : ℕ) (hn : n ≤ 60) : C.eval (scalar step n) = C.memory (head + n) :=
    eval_scalar e step n ((Nat.add_le_add_left hn _).trans_lt h.room)
  have arr : C.eval (table F step j) = C.memory (head + 60) := by
    simpa only [table,field,zero,Nat.reduceAdd,Nat.add_zero] using read 60 le_rfl
  have inc (c : Fin 6) : C.eval (LevelFields.incidence F step c) = old.column c := by
    unfold LevelFields.incidence
    rw [field,read _ (by have := c.isLt; omega),← Nat.add_assoc]
    exact h.incidence c
  exact ⟨arr.trans h.scratch,(read 0 (by decide)).trans h.vertices_eq,
    (read 3 (by decide)).trans h.residual,inc 0,inc 2,inc 5⟩

include field zero in
/-- Operand support of the six physical level-header loads. -/
theorem Header.reads (e : Entry L first C.pub C.state C.memory) {D : ℕ → Prop}
    {V lanes : ℕ} (h : Header V lanes (levelStart L (first + step)) start old C.memory)
    (pitch : D (C.pub 1 - 1).val) (region : ∀ n ≤ 60, D (levelStart L (first + step) + n)) :
    InputReads D C.pub C.state C.memory (RefreshBlockPlan.input F step j) := by
  have read (n : ℕ) (hn : n ≤ 60) : (scalar step n).ReadsFrom D C.pub C.state C.memory :=
    GreedyVisit.scalar_support D L first step n e pitch (region n hn)
      ((Nat.add_le_add_left hn _).trans_lt h.room)
  refine ⟨?_,read 0 (by decide),read 3 (by decide),?_,?_,?_⟩
  all_goals
    simp only [RefreshBlockPlan.input,table,LevelFields.incidence,field,zero,Fin.val_zero,
      Nat.reduceAdd,Nat.add_zero]
    exact read _ (by decide)

end CompressorRecords.RefreshCore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceScanned
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using ordinal scan certificates in online source packets

An ordinal trace gives the scheduler's strict cursor test until the exclusive
stop and its closed test at the stop. Each source scan's access intervals are
included in the persistent level region. A single instruction cap can account
for every finite recipe and the frame overhead of every worker in the script.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

namespace SourceOnline

variable {w : ℕ} {A : Script} {L : Layout} {cap first N : ℕ}
variable {p : SourceWalk.Packet (SourceOnline.Visit A w) w}
local notation "dispatch" => Online.N A.size A.size

theorem scanCap_clocks (maxFuel : ℕ) (hp : p.stage.fuel ≤ maxFuel) (hc : scanCap A maxFuel ≤ cap) :
    (A.plan.recipes p.stage.phase).2.code.length+1+2*dispatch+5 ≤ cap ∧
    p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤ cap := by
  have hr := Finset.le_sup (f := fun i ↦ (A.plan.recipes i).2.code.length+1+2*dispatch+5)
    (Finset.mem_univ p.stage.phase)
  have ar := params_le_arity A.catalog p.stage.phase
  exact ⟨hr.trans ((le_max_left _ _).trans hc),
    (show p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤
      maxFuel+3+4*(Schedule.arity A.catalog+1)+2*dispatch+5 by omega).trans ((le_max_right _ _).trans hc)⟩

end SourceOnline
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing script-window packets from their source operands

During online planning the recipe sees the same persistent data and
level stride as the physical source computation. Its block-header state
is determined by the actual calendar ordinal. Structural read footprints
therefore suffice to replay each operand formula and to obtain the typed
worker launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BlockPlanner DescriptorSpace SourceTransport PhaseRecipe
open scoped Fin.CommRing

theorem PhaseRecipe.Expr.eval_eq_of_reads {w : ℕ} {data : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w}
    {m m' : Memory w} (e : Expr) (reads : e.ReadsFrom data pub s m) (h : Agree data m m') :
    e.eval pub s m = e.eval pub s m' := by
  induction e with
  | lit | publicWord | state => rfl
  | load a ih =>
    change m (a.eval pub s m).val = m' (a.eval pub s m').val
    exact (h _ reads.2).trans (congrArg (fun i : Word w ↦ m' i.val) (ih reads.1))
  | binary op a b ih₁ ih₂ => exact congrArg₂ op.eval (ih₁ reads.1) (ih₂ reads.2)

namespace BlockPlanner.Window

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

private theorem calendar_agree (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base)
    (fit : H < 2^w) (ref m : Memory w) (j : Fin A.size) (suffix : Agree (H ≤ ·) ref m)
    (rows : ref (pt).rows.val = m (pt).rows.val) (pitch : ref gap = m gap) :
    Agree (operandRegion A L base) ref (Online.calendarMemory (d := A.size) pt m j) := by
  obtain ⟨hdir,_,ht,_⟩ := port_bounds A L base hg hb fit
  have hd : directoryBase L ≤ H := by
    change directoryBase L ≤ levelsBase L + 0*levelWords L
    dsimp only [levelsBase]; omega
  have hf : base.val + (11 + arity A.catalog) < 2^w := by
    rw [hb,hg]; exact (by dsimp only [directoryBase,plannerTag,frameBase] at hd; omega)
  have hv := field_addresses (arity A.catalog) base hf
  have gapval : gap = directoryBase L - 1 := by
    rw [Fin.val_sub_one_of_ne_zero]
    · rw [hdir]
    · intro h
      have h₀ : directoryBase L = 0 := hdir.symm.trans (h ▸ rfl)
      simp [directoryBase,plannerTag,frameBase] at h₀
  intro x hx
  rcases hx with rfl | rfl | h
  · have hne : (pt).rows.val ≠ (pt).tag.val := by rw [hv.2.2.1,hv.1]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using rows
  · have hne : gap ≠ (pt).tag.val := by rw [gapval,ht]; dsimp only [directoryBase,plannerTag,frameBase]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using pitch
  · have hne : x ≠ (pt).tag.val := by
      rw [ht]; dsimp only [directoryBase,plannerTag,frameBase] at hd; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using suffix x h

/-- The same packet is launched in every scheduler memory satisfying the
actual ordinal, row count, pitch and persistent-data invariants. -/
theorem prepared (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (i : Fin visits.length) (t : ℕ) (p : SourceWalk.Packet (SourceOnline.Visit A w) w)
    (ref : Memory w) (raw : Agree (H ≤ ·) ref p.input)
    (total : ref (pt).rows.val = (directoryRows L : Word w)) (pitch : ref gap = (levelWords L : Word w))
    (live : A.initial.length+t*A.block.length+(W.position i).val < directoryRows L)
    (ev : Evaluated W L base i t ref p.stage) :
    SourceOnline.Prepared A L base (A.initial.length+t*A.block.length+(W.position i).val) (directoryRows L) p := by
  intro m suffix ord rows _ stride
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord ▸ rows ▸ live)
  have room := ord ▸ live
  have count : m (pt).rows.val = (directoryRows L : Word w) := by
    apply Fin.ext; rw [Fin.val_natCast,← rows,Nat.mod_eq_of_lt (m _).isLt]
  have phase := A.block_phase t (W.position i)
  have pc : p.stage.phase = (W.position i).natAdd A.initial.length := ev.index
  refine ⟨phase.1.trans (congrArg Fin.val pc.symm),?_⟩
  have hdir := (port_bounds A L base hg hb fit).1
  have dir : (pt).data 1 = (directoryBase L : Word w) := by
    change (pt).directory = _; apply Fin.ext; rw [Fin.val_natCast,← hdir,Nat.mod_eq_of_lt (pt).directory.isLt]
  have entry := LevelFields.eval_calendar_entry (Online.calendar A.plan) (pt).data m L dir
    (show (Online.calendar A.plan).rowPitch = L.shape.arity+3 from congrArg (·+3) hg) count stride
  have state : A.recipeState base m = (levelStart L (A.levelsPerBlock*t) : Word w) := by
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m = _
    have ptr := entry.pointer
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m =
      (levelStart L (A.levelsPerBlock*(Online.calendar A.plan).level (m (pt).ordinal.val).val) : Word w) at ptr
    rwa [ord,phase.2] at ptr
  have ag := calendar_agree L base hg hb fit ref m p.stage.phase
    (fun x h ↦ (raw x h).trans (suffix x h)) (total.trans count.symm) (pitch.trans stride.symm)
  have same (e : Expr) (r : e.ReadsFrom (operandRegion A L base) (pt).data (levelStart L (A.levelsPerBlock*t)) ref) :
      A.operand base m p.stage.phase e = e.eval (pt).data (levelStart L (A.levelsPerBlock*t)) ref := by
    unfold Script.operand
    rw [state]; exact (e.eval_eq_of_reads r ag).symm
  apply SourceOnline.launch_of_evaluation A base L hg hb fit m p.stage room active
  · exact (same _ ev.startReads).trans ev.start
  · exact (same _ ev.stopReads).trans ev.stop
  · intro j; exact (same _ (ev.paramReads j)).trans (ev.params j)

end BlockPlanner.Window
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online realization of the selected refresh's descriptor arrays

The graph at the old canonical incidence columns is the only graph read by
the source. Its size controls the packed allocation. The resulting packets
occupy exactly group one of the refresh calendar and retain both the
successor incidence and the chosen local motif records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos
    S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "s₀" => RefreshBlockPlan.shape B
local notation "P" => plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N

/-- The upper bound and origin of every old source column, with room for all
physical slots of the incoming graph before the first scratch cell. -/
theorem source_region (current : Fin (L).levels) (idx : current.val = cur)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w) (j : Fin 6) :
    levelStart L 0 ≤ ((old).column j).val ∧ ((old).column j).val + (P).segments ≤ start := by
  have degree : 2 ^ S.portExponent ≤ slotDegree S := le_max_left ..
  have capacity : N ≤ slotCapacity L := Nat.mul_le_mul size degree
  have room := packed_incidence_room L fit current capacity
  rw [idx] at room
  have hj := Nat.mul_le_mul_right (N) j.isLt
  rw [Nat.succ_mul] at hj
  have head : ((old).column j).val = incidenceStart L cur + j.val * (N) := by
    rw [packed_column]
    exact Nat.mod_eq_of_lt (by change incidenceStart L cur + j.val * (N) < 2 ^ w; omega)
  have seg : (P).segments = N := congrArg (· * 2 ^ S.portExponent)
    (bundleCount_positions X (IncidenceDirectory.baseOrder X))
  rw [head,seg]
  refine ⟨(levelStart_mono L (Nat.zero_le _)).trans ((Nat.le_add_right ..).trans
    (Nat.le_add_right ..)),?_⟩
  change incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * slotCapacity L
  exact (by omega : incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * (N)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 capacity) _)

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The actual term-worker input at a refresh boundary

The native preparation fills one demand row for each old base and residual lane.
Its physical order and term addresses give the input of the local-history
selector before any of its term bits are read.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh (termInputs)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Type*} [CommRing A] (f : B.Entry → A) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "sh" => RefreshBlockPlan.shape B
local notation "ord" => RefreshBlockPlan.order B
local notation "n" => Fintype.card X.Base * 2^g
local notation "d" => Shape.ties sh
local notation "stride" => Shape.stride sh
local notation "e" => (Shape.ports sh)*(Shape.dH sh)
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)

/-- Both the physical input and output of every block live above the current
controller area, even when the rows have different strides. -/
theorem workerRows {source dest : BurstRAM.Word w} (sep : source.val+n*d ≤ dest.val) (room : dest.val+n*stride < 2^w)
    (width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (clock : TermWorker.budget B.refresh d e w X.maxWireWidth ≤ cap) (m : Memory w)
    (data : ∀ s, DemandPreparation.demandAt ord (DemandScan.rowBase X d source s) m = demand s) :
    let W := workerInput B f hf X source dest sep room width cap clock m data
    ∀ i : Fin n, source.val ≤ (W.layout.source i).val ∧ dest.val ≤ (W.layout.base i).val := by
  intro W i
  have a := Nat.mul_le_mul_right d (Nat.le_of_lt i.isLt)
  have b := Nat.mul_le_mul_right stride (Nat.le_of_lt i.isLt)
  change source.val ≤ (source.val+i.val*d)%(2^w) ∧ dest.val ≤ (dest.val+i.val*stride)%(2^w)
  rw [Nat.mod_eq_of_lt (by omega : source.val+i.val*d<2^w),Nat.mod_eq_of_lt (by omega : dest.val+i.val*stride<2^w)]
  exact ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical selector packet at the degree-refresh cut

The fixed block index identifies the term worker following the gathered demand
rows. Its four address operands are computed from the live header. The same
packet is prepared at that ordinal in each repetition of the fixed script.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots BlockPlanner DescriptorSpace
open Schedule PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "O" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "sh" => RefreshBlockPlan.shape B
local notation "ord" => RefreshBlockPlan.order B
local notation "d" => LevelRecipe.Shape.ties sh
local notation "stride" => LevelRecipe.Shape.stride sh
local notation "scr" => BlockProgram.script B
local notation "inp" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)
local notation "V" => BlockIndex.refreshSelector B

theorem selector_position : Fin.val (Window.position (selectorWindow B) 0) = (BlockIndex.blockRefresh B).index.val := Nat.add_zero _

private theorem params_at {v v' : BlockPlanner.Visit} (h : v=v') (i : Fin v.worker.params) :
    v.params i = v'.params (Fin.cast (congrArg (fun q : BlockPlanner.Visit ↦ q.worker.params) h) i) := by subst v'; rfl

variable (old : IncidenceDirectory w) (start : ℕ)
local notation "p" => Allocation.plan X (LevelRecipe.Shape.a₀ sh) (LevelRecipe.Shape.dH sh) d stride start
local notation "source" => NewSlots.word (bits := w) (Allocation.Plan.demand p)
local notation "dest" => NewSlots.word (bits := w) (Allocation.Plan.term p)

private theorem selectorHeads : PortRefresh.termAddresses source dest stride d =
    ![source, NewSlots.word d, dest, NewSlots.word stride] := by
  funext i; fin_cases i <;> apply Fin.ext <;> simp [PortRefresh.termAddresses,NewSlots.word]

theorem termParams (C : Context w) (h : Describes (s := sh) inp C X start old)
    (i : Fin ((scr).catalog (selectorIndex B)).params) :
    let code : (scr).catalog (selectorIndex B) = TermWorker.motifPass (grid O).block (grid O).demandOrder.entries (grid O).e :=
      congrArg BlockPlanner.Visit.worker (selector_visit B)
    (((scr).visit (selectorIndex B)).params i).eval C.pub C.state C.memory =
      TermWorker.catalogWords (grid O).block (grid O).demandOrder.entries (grid O).supplyOrder.entries
        (scr).catalog (selectorIndex B) (PortRefresh.termAddresses source dest stride d) code i := by
  intro code
  have hv := selector_visit B
  let i' := Fin.cast (congrArg (fun q : BlockPlanner.Visit ↦ q.worker.params) hv) i
  have hi := params_at hv i
  let slot : Fin (RefreshBlockPlan.term B).params := i'
  have banks : C.eval ((V).params i') = _ := motif_workerBank_eq (s := sh) (w := w) (g := g) inp S.degree_bounds.2 S.graph ord C X start old (Nat.two_pow_pos _)
    (S.port_bound.connected_and_pos S.port_order).1 B.refresh h (.term : Stage sh) slot
  rw [hi]
  change C.eval ((V).params i') = _
  refine banks.trans ?_
  have orderEq : (grid O).supplyOrder.entries = finProdFinEquiv.symm := by ext j; rfl
  rw [TermWorker.catalogWords,orderEq,selectorHeads B X start]
  rfl

variable (L : DescriptorSpace.Layout) (base : BurstRAM.Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "firstLevel" => Script.levelsPerBlock scr*t
local notation "state" => (levelStart L firstLevel : BurstRAM.Word w)
local notation "H" => levelStart L 0
local notation "idx" => selectorIndex B
local notation "pos" => Fin.val (Window.position (selectorWindow B) 0)
local notation "atRow" => List.length (Script.initial scr) + t*List.length (Script.block scr) + pos

/-- The actual calendar launches this packet from every scheduler memory
agreeing with the prepared post-memory. No term selection enters this proof. -/
theorem prepared (m : Memory w) (fuel : ℕ) (tapes : List (List Bool)) (rs : List (Report w))
    (arityEq : arity (scr).catalog = L.shape.arity) (baseEq : base.val=L.base) (fit : H<2^w)
    (rows : m (pt).rows.val = (directoryRows L : BurstRAM.Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : BurstRAM.Word w))
    (live : atRow < directoryRows L)
    (head : RefreshCore.Header (Fintype.card X.Base) g (levelStart L (firstLevel+S.steps)) start old m) :
    SourceOnline.Prepared scr L base atRow (directoryRows L) (packet B ⟨pub,state,m⟩ fuel tapes rs) := by
  let C : Context w := ⟨pub,state,m⟩
  let D := Window.operandRegion scr L base
  have ent : LevelFields.Entry L firstLevel C.pub C.state C.memory := ⟨rfl,pitch⟩
  have supp : InputReads D C.pub C.state C.memory inp := RefreshCore.Header.reads (F := BlockProgram.geometry B)
    (step := S.steps) rfl (0 : Fin 6) rfl ent head (.inr (.inl rfl))
    (fun z _ ↦ .inr (.inr ((levelStart_mono L (Nat.zero_le _)).trans (Nat.le_add_right ..))))
  have stage := stage_supported D C.pub C.state C.memory B supp (.term : Stage sh)
  have h : HeaderOperands.Supported D C.pub C.state C.memory ((scr).visit idx) := (selector_visit B).symm ▸ stage
  exact (selectorWindow B).prepared L base arityEq baseEq fit 0 t (packet B C fuel tapes rs) m (fun _ _ ↦ rfl) rows pitch live
    ⟨rfl,rfl,rfl,fun _ ↦ rfl,h.initial,h.stop,h.params⟩

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSourceWorker
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing the refresh term worker at its actual calendar cut

Its demand rows are the output of the deterministic pre-selector workers. The
installed instruction table and the semantic decoder share the same finite
order, source and destination rows, field addresses and instruction budget.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe SelectedTerms NewSlots BlockPlanner DescriptorSpace
open Schedule PhaseRecipe SourceTransport ScheduledTrace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (X : State S.portExponent (S.portExponent+g)) (old : IncidenceDirectory w) (start : ℕ)
local notation "O" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "sh" => RefreshBlockPlan.shape B
local notation "ord" => RefreshBlockPlan.order B
local notation "d" => LevelRecipe.Shape.ties sh
local notation "stride" => LevelRecipe.Shape.stride sh
local notation "e" => (LevelRecipe.Shape.ports sh)*(LevelRecipe.Shape.dH sh)
local notation "scr" => BlockProgram.script B
local notation "inp" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)
local notation "p" => Allocation.plan X (LevelRecipe.Shape.a₀ sh) (LevelRecipe.Shape.dH sh) d stride start
local notation "source" => NewSlots.word (bits := w) (Allocation.Plan.demand p)
local notation "dest" => NewSlots.word (bits := w) (Allocation.Plan.term p)
local notation "ready" => Allocation.PrepareLayout X old (LevelRecipe.Shape.a₀ sh) (LevelRecipe.Shape.dH sh) d stride start

/-- The actual input and the explicit packet at the global selector index
satisfy every field needed for installation in the online controller. -/
theorem sourceWorker (L : DescriptorSpace.Layout) (C : Context w) (described : Describes (s := sh) inp C X start old)
    (r : ready) (low : levelStart L 0 ≤ start) (room : (p).stop < 2^w)
    (width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (clock : TermWorker.budget B.refresh d e w X.maxWireWidth ≤ cap)
    (data : ∀ s, DemandPreparation.demandAt ord (DemandScan.rowBase X d source s) C.memory = demand s)
    (tapes : List (List Bool)) (rs : List (Report w)) :
    let W := workerInput B f hf X source dest r.demandTerm r.termRoom width cap clock C.memory data
    SelectorSite.SourceWorker W L (packet B C cap tapes rs) := by
  intro W
  have hc := counters (s := sh) inp C X start old described (.term : Stage sh)
  have hv := selector_visit B
  have code := congrArg BlockPlanner.Visit.worker hv
  have fit := limit_fits (s := sh) (w := w) (g := g) S.degree_bounds.2 X start room.le (.term : Stage sh)
  have row := workerRows B f hf X r.demandTerm r.termRoom width cap clock C.memory data
  have natural : (source).val = (p).demand := Nat.mod_eq_of_lt (by
    dsimp only [Allocation.Plan.stop,Allocation.Plan.next,Allocation.Plan.reverseSlot,Allocation.Plan.targetPort,
      Allocation.Plan.supply,Allocation.Plan.term] at room
    omega)
  have hsrc : levelStart L 0 ≤ (source).val := by
    rw [natural]; exact low.trans (Nat.le_add_right start _)
  refine ⟨code,?_,?_,termParams B f hf X old start C described,rfl,width,fun i ↦ hsrc.trans (row i).1,
    fun i ↦ ?_,fun _ _ ↦ rfl⟩
  · change ((scr).visit (selectorIndex B)).initial.eval C.pub C.state C.memory = 0
    rw [hv]; exact hc.1
  · change (((scr).visit (selectorIndex B)).stop.eval C.pub C.state C.memory).val = (O).motifCount
    rw [hv]; exact (congrArg Fin.val hc.2).trans (Nat.mod_eq_of_lt fit)
  · exact (hsrc.trans ((Nat.le_add_right ..).trans r.demandTerm)).trans (row i).2

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorMount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mounting a refresh selector from its deterministic preparation

Every live scheduler boundary agreeing with the generated data suffix can
install the actual term selector. Its level header and planner pitch are
retained by the same refresh prefix that produces its demand coordinates.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshSelector

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe PortRefresh.Allocation SelectedTerms NewSlots BlockPlanner DescriptorSpace
open Schedule PhaseRecipe SourceTransport ScheduledTrace SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (pub : Fin 11 → BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent+g))
local notation "O" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "sh" => RefreshBlockPlan.shape B
local notation "d" => LevelRecipe.Shape.ties sh
local notation "stride" => LevelRecipe.Shape.stride sh
local notation "e" => (LevelRecipe.Shape.ports sh)*(LevelRecipe.Shape.dH sh)
local notation "scr" => BlockProgram.script B
local notation "base" => pub 2
local notation "layout" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "firstLevel" => Script.levelsPerBlock scr*t
local notation "cur" => firstLevel+S.steps
local notation "start" => arrayBase layout cur
local notation "old" => packedIncidence layout w cur ((State.positions X)*2^S.portExponent)
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "atRow" => List.length (Script.initial scr)+t*List.length (Script.block scr)+Fin.val (Window.position (selectorWindow B) 0)
local notation "H" => levelStart layout 0
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (Script.size scr) (Script.size scr))
local notation "inp" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)

/-- The prepared post-memory contains the selector's physical inputs. Any
matching live calendar at this ordinal installs that selector, before any
term tape or any succeeding level is chosen. -/
private theorem mount (termCap small cap : ℕ) (m : Memory w) (rs : List (Report w))
    (pre : RefreshPrepare.Prepared B base positions blocks t X m rs)
    (ht : t<blocks) (size : X.positions ≤ positions) (fit : endAddress layout < 2^w)
    (rows : after m (eventLog rs) (pt).rows.val = (directoryRows layout : BurstRAM.Word w))
    (pitch : after m (eventLog rs) ((pt).directory-1).val = (levelWords layout : BurstRAM.Word w))
    (header : RefreshCore.Header (Fintype.card X.Base) g (levelStart layout cur) start old (after m (eventLog rs)))
    (width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (fuel : TermWorker.budget B.refresh d e w X.maxWireWidth ≤ termCap)
    (scanClock : scanCap scr (max 64 termCap) ≤ small) (runtime : small ≤ cap) :
    ∀ mid : Memory w, Agree (H ≤ ·) (after m (eventLog rs)) mid → mid (pt).tag.val = tag →
      (mid (pt).ordinal.val).val = atRow → (mid (pt).rows.val).val = directoryRows layout →
      mid ((pt).directory-1).val = (levelWords layout : BurstRAM.Word w) → Nonempty (SelectorSite O layout pub cap small mid) := by
  let raw := after m (eventLog rs)
  have idx : cur < (layout).levels := by
    have bound := Nat.mul_le_mul_left (S.steps+1) ht
    rw [Nat.mul_succ] at bound
    change (S.steps+1)*t+S.steps < 1+(S.steps+1)*blocks
    omega
  let current : Fin (layout).levels := ⟨cur,idx⟩
  have src := RefreshCore.source_region B base positions blocks t X current rfl size fit
  have room := (BlockLevelFit.refresh B (base).val positions blocks current rfl X size fit).1.word
  change (plan X (S.degreeExponent 0) (sh).dH d stride (start+0*tableWords layout)).stop < 2^w at room
  simp only [Nat.zero_mul,Nat.add_zero] at room
  let alloc := prepare_layout X old (S.degreeExponent 0) (sh).dH d stride start (fun j ↦ (src j).2) room
  have Hfit := (levelStart_mono layout (Nat.zero_le _)).trans_lt fit
  have before : levelStart layout cur+60 < start := by
    change levelStart layout cur+60 < levelStart layout cur+66+6*slotCapacity layout
    omega
  have low : H ≤ start := (levelStart_mono layout (Nat.zero_le cur)).trans ((Nat.le_add_right ..).trans before.le)
  let C : Context w := ⟨(pt).data,(levelStart layout firstLevel : BurstRAM.Word w),raw⟩
  have entry : LevelFields.Entry layout firstLevel C.pub C.state C.memory := ⟨rfl,pitch⟩
  have describes : Describes (s := sh) inp C X start old := RefreshCore.Header.describes
    (F := BlockProgram.geometry B) (s := sh) (X := X) (step := S.steps) rfl (0 : Fin 6) rfl entry header
  have live : atRow < directoryRows layout := by
    rw [BlockProgram.directory_rows,(scr).calendar_total]
    have j := ((selectorWindow B).position 0).isLt
    have bound := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at bound
    omega
  let pkt := packet B C termCap [] []
  have worker := sourceWorker B f hf X old start layout C describes alloc low room width termCap fuel pre.demands [] []
  have preparedPacket := prepared B X old start layout base t raw termCap [] [] rfl rfl Hfit rows pitch live header
  have costs := scanCap_clocks (A := scr) (p := pkt) (max 64 termCap) (Nat.le_max_right ..) scanClock
  intro mid same htag hord hrows hstride
  exact ⟨SelectorSite.ofPrepared (B := B) (L := layout) (pub := pub) _ pkt worker preparedPacket
    costs.1 costs.2 runtime rfl rfl Hfit live le_rfl same htag hord hrows hstride⟩

/-- The choice-independent header and demand packets install the actual selector at
its ordinal in the repeated full block, on every matching live scheduler memory. -/
theorem mountBefore_oai (termCap small cap : ℕ) (m : Memory w) (hs ds : List (SourceOnline.Packet scr w))
    (h : RefreshBefore.Before B f hf base positions blocks t X small m hs ds)
    (ht : t<blocks) (size : X.positions ≤ positions) (fit : endAddress layout < 2^w)
    (width : SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (fuel : TermWorker.budget B.refresh d e w X.maxWireWidth ≤ termCap)
    (scanClock : scanCap scr (max 64 termCap) ≤ small) (runtime : small ≤ cap) :
    ∀ mid : Memory w, Agree (H ≤ ·) (post m (hs++ds)) mid → mid (pt).tag.val = tag →
      (mid (pt).ordinal.val).val = (scr).initial.length+t*(scr).block.length+(BlockIndex.blockRefresh B).index.val →
      (mid (pt).rows.val).val = directoryRows layout → mid ((pt).directory-1).val = (levelWords layout : BurstRAM.Word w) →
      Nonempty (SelectorSite O layout pub cap small mid) := by
  let mid := post m hs
  let rs := ds.flatMap SourceWalk.Packet.reports
  have eqn : post m (hs++ds) = after mid (eventLog rs) := post_append ..
  rw [eqn,← selector_position B]
  exact mount B f hf pub positions blocks t X termCap small cap mid rs h.data ht size fit
    (eqn ▸ h.rows) (eqn ▸ h.pitch) (eqn ▸ h.header) width fuel scanClock runtime

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshSelector.mountBefore_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshSelector.mountBefore_oai.{u_1, u_2}
