-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.eventually_locatedRuns_at
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:19:44.136137+00:00
-- url     : https://prove2.me/submissions/5c13711d-58fc-4745-a752-850899a65c58
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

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
import Mathlib.Data.Nat.Choose.Bounds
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
import Definitions.hex_bd.hex_93.Def_OAIQ684E021
import Definitions.hex_3b.hex_e9.Def_OAIQ684E026
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_49.hex_af.Thm_OAI_Computability_VPVNP_CompressorRecords_DetailedResident_transfer
import Theorems.hex_ae.hex_b8.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshEmit_build
import Theorems.hex_2a.hex_f3.Thm_OAI_Computability_VPVNP_CompressorRecords_RefreshSelector_mountBefore
import Theorems.hex_de.hex_a9.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_groupCost_split_selector
import Theorems.hex_91.hex_16.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_rawRate_le
import Theorems.hex_ee.hex_d9.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkCurrentBranch_eventually_build_at
import Theorems.hex_e0.hex_98.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkScheduledRun_ofSources
import Theorems.hex_96.hex_22.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkScheduledRun_run

section
-- module Solutions.OAIQ684.VPVNP_RAMBuckets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

end RAMBuckets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ n.log2 + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  cases n with
  | zero => simp
  | succ n => exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the routed network before compression

In §§11–12 of *VP and VNP differ over every field*, the virtual group uses the least
power-of-two site count that accommodates the pair parser's budget. One circuit of
cursor positions routes each message, with separate fields for each mask. These exact
choices give the position and maximum-width bounds needed in equation (12.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorBounds

open VPVNP.Compression

/-- At most two extra logarithmic terms in the virtual processor address length:
one for the word length `n`, one for its rounded binary logarithm. -/
theorem virtualBits_le (B n : ℕ) : virtualBits B n ≤ (B + 2) * Nat.clog 2 n := by
  let c := Nat.clog 2 n
  have hn : n ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two _
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  unfold virtualBits BurstRAM.virtualSiteExponent
  apply (Nat.sub_le _ _).trans
  apply Nat.clog_le_of_le_pow
  calc
    processorCount B n * n * c ≤ 2 ^ (B * c) * 2 ^ c * 2 ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ (B * c)) hn) hc
    _ = 2 ^ ((B + 2) * c) := by rw [← pow_add, ← pow_add]; ring_nf

end CursorBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PolynomialBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word space for initializing the cursor records

At fixed degree, the number of rows is polynomial in the input length and
independent of where the physical address is split into base and lane blocks.
The same word accommodates the initial width, the six arrays and a timestamp
for every probe of the scan. A polynomially bounded starting offset can be
chosen before the eventual length threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open CursorBounds Filter

/-- The number of actual cursor positions is polynomially bounded for fixed address exponent. -/
theorem bounded_positions (B : ℕ) : PolynomiallyBounded (initialPositions B) := by
  let upper := ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).pow (B+2)
  refine (upper.mul upper).of_eventually_le 1 fun n hn ↦ ?_
  have hlog : 2 ^ n.log2 ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp le_rfl
  have hc : 2 ^ Nat.clog 2 n ≤ 2*n := calc
    _ ≤ 2 ^ (n.log2 + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (BurstRAM.clog_le_log2_succ n)
    _ = 2 * 2 ^ n.log2 := pow_succ' ..
    _ ≤ _ := Nat.mul_le_mul_left _ hlog
  have hv : 2 ^ virtualBits B n ≤ (2*n) ^ (B+2) := calc
    _ ≤ 2 ^ ((B+2)*Nat.clog 2 n) := Nat.pow_le_pow_right Nat.zero_lt_two (virtualBits_le B n)
    _ = (2 ^ Nat.clog 2 n) ^ (B+2) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hc _
  exact Nat.mul_le_mul hv (Nat.lt_two_pow_self.le.trans hv)

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary size of the descriptor scans

At a shrinking level the motifs are a subset of the old actual arcs. At
a refresh level there is one motif per port block. Each consumes a fixed
number of checked coordinates whose bit length is logarithmic in the
largest incoming width. The estimates here sum the concrete selector
stream and the old site and slot lists along the actual execution branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open Compression CompressorRecords NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

variable {a b l d K : ℕ} {μ : ℝ}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)


section Concrete

open MotifGrid MotifBlocks MotifConversion MotifSelector ShrinkMotif Refresh DegreeRefresh

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

private theorem refreshMotif_count {a g : ℕ} (X : State a (a+g)) :
    Fintype.card X.Base * 2 ^ g ≤ X.positions := by
  have hc : ∀ n, Fintype.card (BitWord n) = 2 ^ n := fun n => (Fintype.card_congr (bitWordFinEquiv n)).trans (Fintype.card_fin _)
  rw [State.positions, Fintype.card_prod, hc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

end Concrete
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (refreshMotif_count)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

namespace PassOrigin

variable {a g b n : ℕ} {X : State a g} {p : StatePass R X b n}

theorem motifCount_le (o : PassOrigin B f hf p) : o.motifCount ≤ X.positions * 2^a := by
  cases o with
  | shrink i h X => subst h; exact shrinkMotif_count X
  | refresh X => exact (refreshMotif_count X).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end PassOrigin

namespace SelectedLevel

variable (v : SelectedLevel B f hf)

theorem outputSites_le : v.outputSites ≤ v.input.positions := v.origin.next_positions_le v.term

theorem outputSlots_le : v.outputSlots ≤ v.input.positions * slotDegree S :=
  Nat.mul_le_mul v.outputSites_le v.outputDegree_le

end SelectedLevel

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native online descriptor program

Stage zero launches the freshly constructed row. The data workers come
next, followed by the calendar and the row recipes. A data worker's
closing call returns to the calendar. A recipe's accepting call returns
to stage zero, which snapshots its actual output row. The calendar is the
only accepting terminal stage of the scheduled path.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {d initial phases w : ℕ} {C : Catalog d}

variable (plan : Config C initial phases)

local notation "q₀" => initial+phases

private theorem workerRows_cost (ports : Ports w) (i : Fin d) (pub : Fin (C i).params → Word w)
    (bound st : Word w) (m : Memory w) (rs : List (Report w))
    (h : ValidTrace C i ports pub bound st m rs) :
    RAMBuckets.cost Report.probes (workerRows C q₀ ports i m rs) =
      RAMBuckets.cost Report.probes rs + rs.length*((C i).params+2) := by
  induction rs generalizing m st with
  | nil => simp [workerRows,RAMBuckets.cost]
  | cons rep rs ih =>
    obtain ⟨_,_,s,hn,hv⟩ := h
    rw [workerRows,RAMBuckets.cost,RAMBuckets.cost,
      (active_effect (initial := initial) (phases := phases) ports i m rep hn (C := C)).2.2.1,
      ih s _ hv,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Total calls plus probes for one online phase, charged against the raw
worker calls and the native row expression's metadata reads. -/
theorem row_cost (ports : Ports w) (m : Memory w) (j : Fin q₀) (row : Directory.Row d w)
    (v : row.Valid C ports) :
    RAMBuckets.cost Report.probes (rowLog plan ports m j row) =
      RAMBuckets.cost Report.probes row.reports + row.reports.length*((C row.worker).params+2) +
        (plan.recipes j).2.reads + 3*arity C + (C row.worker).params + 26 := by
  have hp := workerRows_cost (initial := initial) (phases := phases) ports row.worker _ _ _ _ _ v.frame
  rw [rowLog, RAMBuckets.cost_append, RAMBuckets.cost_append,hp,preparation]
  simp only [RAMBuckets.cost, (calendar_effect plan ports m j).2.2.1,
    (recipe_effect plan ports j _ _).2.2.1, (launch_effect (C := C) (initial := initial) (phases := phases) ports _).2.2.1,
    (stop_effect (C := C) (initial := initial) (phases := phases) ports row.worker _).2.2.1]
  omega

end CompressorRecords.Schedule.Online

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transporting native source runs across scheduler writes

The online calendar changes its control cells between calls. If the
original reports read only data cells, the same worker produces exactly
the same reports in any memory agreeing on those cells. Every prefix of
the run preserves the data agreement. A separate write condition preserves
the scheduler's control cells throughout the source scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceTransport

open BurstRAM
variable {w : ℕ}

theorem Agree.update {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (e : Event w) :
    Agree data (update m e) (update m' e) := by
  intro i hi
  cases e <;> simp only [BurstRAM.update,writeMemory]
  all_goals first | exact h i hi | split <;> first | rfl | exact h i hi

theorem Agree.after {data : ℕ → Prop} {m m' : Memory w} (h : Agree data m m') (es : List (Event w)) :
    Agree data (after m es) (after m' es) := by
  induction es generalizing m m' with
  | nil => exact h
  | cons e es ih => exact ih (h.update e)

theorem Reads.tail {data : ℕ → Prop} {e : Event w} {es : List (Event w)} (h : Reads data (e::es)) :
    Reads data es := fun a v hv ↦ h a v (List.mem_cons_of_mem e hv)

theorem correct {data : ℕ → Prop} {m m' : Memory w} {es : List (Event w)}
    (agree : Agree data m m') (reads : Reads data es) (ok : Correct m es) : Correct m' es := by
  induction es generalizing m m' with
  | nil => trivial
  | cons e es ih =>
    have tail := reads.tail
    cases e with
    | read a v => exact ⟨ok.1.trans (agree _ (reads a v (List.mem_cons_self))), ih agree tail ok.2⟩
    | tick => exact ih (agree.update .tick) tail ok
    | choice b => exact ih (agree.update (.choice b)) tail ok
    | write a v => exact ih (agree.update (.write a v)) tail ok

/-- The sequence of native calls is identical under any changes to addresses
outside its read region. Private state resets and branch choices are included. -/
theorem segment {C : Type*} {P : Program w C} {fuel s m m' bs rs} {data : ℕ → Prop}
    (run : runSegment P fuel s m bs = some rs) (agree : Agree data m m') (reads : Reads data (eventLog rs)) :
    runSegment P fuel s m' bs = some rs ∧ Agree data (after m (eventLog rs)) (after m' (eventLog rs)) := by
  obtain ⟨calls,ok,choices⟩ := (runSegment_iff ..).mp run
  exact ⟨(runSegment_iff ..).mpr ⟨calls,correct agree reads ok,choices⟩,agree.after _⟩

end CompressorRecords.SourceTransport

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsOnlineRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological execution of the online descriptor program

Each selected phase contributes the actual branch stream of its worker.
The row input is computed by the recipe in the memory left by the
preceding phase. One final empty-choice calendar call accepts at the
exclusive ordinal bound. The total work bound uses the maximum number
of metadata reads among the fixed recipes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d}
variable (plan : Config C initial phases) (ports : Ports w)
local notation "q₀" => initial+phases

theorem reads_le (j : Fin q₀) : (plan.recipes j).2.reads ≤ maxReads plan :=
  Finset.le_sup (f := fun i ↦ (plan.recipes i).2.reads) (Finset.mem_univ j)

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineBranchCut
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native branch cuts of the fixed online descriptor table

The data bursts of a term row occur between three empty entering control
calls and one empty returning call. Every valid source tape selects a term,
and all terms use the same number of motifs. These facts distinguish the
terms even in the presence of arbitrary later native calls. The ordinary
descriptor rows are executed from the memory produced by each preceding row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM BranchSegments

variable {w d initial phases : ℕ} {C : Catalog d} (plan : Config C initial phases) (ports : Ports w)
local notation "q" => initial + phases
local notation "tag" => LiveStageLink.tagWord w (calendarIndex d q)

variable {cap : ℕ} {m : Memory w} {state : Word w}

theorem oneRow_memory (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (s : Step d q w) (h : s.Valid plan ports cap m) :
    (oneRow plan ports (state := state) bounds htag s h).memory = post C q ports s.row :=
  (row_effect plan ports m s.phase s.row h.input h.source state).1

theorem interval_memory (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (steps : List (Step d q w)) (h : Interval plan ports cap m steps) :
    (intervalSegment plan ports (state := state) bounds htag steps h).memory =
      finalMemory (C := C) ports m steps := by
  change after m (eventLog (intervalLog plan ports m steps)) = _
  induction steps generalizing m with
  | nil => rfl
  | cons s rest ih =>
    rw [intervalLog,SourceWalk.after_append,(row_effect plan ports m s.phase s.row h.1.input h.1.source state).1]
    exact ih (by simp [post,writeMemory]) h.2

theorem interval_state_zero (bounds : ControlBounds plan cap (w := w)) (htag : m ports.tag.val = tag)
    (steps : List (Step d q w)) (h : Interval plan ports cap m steps) :
    (intervalSegment plan ports (state := 0) bounds htag steps h).state = some 0 := by
  change endState (some 0) (intervalLog plan ports m steps) = _
  induction steps generalizing m with
  | nil => rfl
  | cons s rest ih =>
    rw [intervalLog,endState_append,(row_effect plan ports m s.phase s.row h.1.input h.1.source 0).2]
    exact ih (by simp [post,writeMemory]) h.2

/-- The entire native interval, including each row's control calls, uses
empty tapes whenever every scheduled source burst does. -/
theorem quietInterval (steps : List (Step d q w))
    (quiet : ∀ s ∈ steps, s.row.choices = List.replicate s.row.choices.length []) :
    intervalBits steps = List.replicate (intervalBits steps).length [] := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    have eq := quiet s List.mem_cons_self
    have tail := ih (fun r hr => quiet r (List.mem_cons_of_mem _ hr))
    change rowChoices s.row ++ intervalBits rest = List.replicate (rowChoices s.row ++ intervalBits rest).length []
    rw [List.length_append,List.replicate_add]
    have hr : rowChoices s.row = List.replicate (rowChoices s.row).length [] := by
      change [] :: [] :: [] :: (s.row.choices ++ [[]]) = _
      simp only [rowChoices,List.length_cons,List.length_append,List.replicate_succ]
      rw [List.replicate_add,← eq]
      rfl
    exact congrArg₂ List.append hr tail

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOnlineFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory agreement across online descriptor calls

The calendar, row recipe, launcher and closing worker call access the same
memory as the native source scans. Their writes end before the first level
header. In particular, a script can replay a source scan on the prepared
memory and carry its output into the next phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.OnlineFootprint

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "P₀" => Workspace.ports (arity (Script.catalog A)) base
local notation "H" => levelStart L 0

variable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : levelStart L 0 < 2^w)

include hg hb fit in
theorem worker_close (i : Fin A.size) (m : Memory w) :
    Agree (H ≤ ·) m (after m (Online.stopReport A.catalog A.size P₀ i m).events) := by
  rw [(Online.stop_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ i m).2.1]
  intro a ha
  have hn := ne_of_gt ((tag_before A L base hg hb fit).trans_le ha)
  simp [writeMemory,hn]

include hg hb fit in
/-- The worker's closing transfer passes its data output to the next calendar. -/
theorem post (row : Directory.Row A.size w) :
    Agree (H ≤ ·) (row.endMemory A.catalog P₀) (Online.post A.catalog A.size P₀ row) := by
  have h := worker_close A L base hg hb fit row.worker (row.endMemory A.catalog P₀)
  rw [(Online.stop_effect (C := A.catalog) (initial := A.initial.length)
    (phases := A.block.length) P₀ row.worker _).2.1] at h
  exact h

include hg hb fit in
/-- A source packet computed on its own input replays on the launched
worker's memory. Its output agrees with the memory of the next calendar. -/
theorem replay (raw m : Memory w) (j : Fin A.size) (row : Directory.Row A.size w)
    (active : (m (P₀).ordinal.val).val < directoryRows L)
    (input : row.input = Online.rowInput A.plan P₀ m j)
    (agree : Agree (H ≤ ·) raw m) (reads : Reads (H ≤ ·) (eventLog row.reports))
    (run : runSegment ((A.catalog row.worker).table.instantiate w
      (Directory.words A.catalog P₀ row.worker row.input)).program row.fuel
      (some (Directory.start A.catalog P₀ row.input)) raw row.choices = some row.reports) :
    runSegment ((A.catalog row.worker).table.instantiate w
      (Directory.words A.catalog P₀ row.worker row.input)).program row.fuel
      (some (Directory.start A.catalog P₀ row.input)) (row.dataMemory A.catalog P₀)
      row.choices = some row.reports ∧
      Agree (H ≤ ·) (after raw (eventLog row.reports)) (Online.post A.catalog A.size P₀ row) := by
  have entry : Agree (H ≤ ·) raw (row.dataMemory A.catalog P₀) := by
    rw [Directory.Row.dataMemory,input]
    exact fun a ha => (agree a ha).trans (prepared A L base hg hb fit m j active a ha)
  obtain ⟨run',out⟩ := SourceTransport.segment run entry reads
  exact ⟨run', fun a ha => (out a ha).trans (post A L base hg hb fit row a ha)⟩

end CompressorRecords.OnlineFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceOnline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lifting a physical source scan into the online block program

A visit identifies an occurrence of an actual finite worker, its operand
bank, initial and final cursors, and the complete branch tape. The launch
certificate reads those operands from the online recipe. The source trace
then replays on the prepared RAM. The scheduler's ordinal advances once
and the shared data for the next worker agrees with the raw source memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner SourceTransport DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

theorem Progress.guarded {d : ℕ} {C : Catalog d} {i : Fin d} {ports : Ports w}
    {pub : Fin (C i).params → Word w} {stop cursor : Word w} {m : Memory w} {rs : List (Report w)}
    {data : ℕ → Prop} (h : Progress stop cursor rs) (ready : Ready C i ports pub stop m)
    (writes : Writes data (eventLog rs)) (apart : ∀ x, OrdinalRun.ControlCell (C i).params ports x → ¬ data x) :
    ValidTrace C i ports pub stop cursor m rs := by
  induction h generalizing m with
  | done closed => exact ⟨ready,closed⟩
  | @next cursor next r rs active ret _ ih =>
    have wh : Writes data r.events := fun a v hv ↦ writes a v (List.mem_append_left _ hv)
    have wt : Writes data (eventLog rs) := fun a v hv ↦ writes a v (List.mem_append_right _ hv)
    have stable : OrdinalRun.Preserved (C i).params ports m (after m r.events) :=
      fun x hx ↦ after_outside m wh (apart x hx)
    exact ⟨ready,active,next,ret,ih (OrdinalRun.ready_of_preserved C i ports ready stable) wt⟩

variable (A : Script) (L : Layout) (base : Word w)
local notation "ports" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "D" => Online.N A.size A.size

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)

/-- Replay one genuine source packet into the live script, producing the
actual online step and the data and ordinal needed by the next packet. -/
theorem packet (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (v : Visit A w) (raw m : Memory w) (rs : List (Report w)) (cap : ℕ)
    (agree : Agree (H ≤ ·) raw m) (phase : (Online.calendar A.plan).phase (m (ports).ordinal.val).val = v.phase.val)
    (active : m (ports).ordinal.val < m (ports).rows.val) (room : (m (ports).ordinal.val).val < directoryRows L)
    (launch : v.Launch ports m) (fuel : 0 < v.fuel)
    (recipeClock : (A.plan.recipes v.phase).2.code.length+1+2*D+5 ≤ cap)
    (dataClock : v.fuel+3+4*((A.catalog v.phase).params+1)+2*D+5 ≤ cap)
    (run : v.Runs raw rs) (progress : Progress v.stop v.start rs)
    (read : Reads (H ≤ ·) (eventLog rs)) (write : Writes (H ≤ ·) (eventLog rs)) :
    let r := v.row ports m rs
    let post := Online.post A.catalog A.size ports r
    Online.Run.Step.Valid A.plan ports cap m ⟨v.phase,r⟩ ∧
      Agree (H ≤ ·) (after raw (eventLog rs)) post ∧
      (post (ports).ordinal.val).val = (m (ports).ordinal.val).val+1 ∧
      post (ports).rows.val = m (ports).rows.val := by
  intro r post
  have run' : runSegment ((A.catalog r.worker).table.instantiate w (Directory.words A.catalog ports r.worker r.input)).program
      r.fuel (some (Directory.start A.catalog ports r.input)) raw r.choices = some r.reports := by
    change runSegment ((A.catalog v.phase).table.instantiate w
      (Directory.words A.catalog ports v.phase (Online.rowInput A.plan ports m v.phase))).program v.fuel
      (some (Directory.start A.catalog ports (Online.rowInput A.plan ports m v.phase))) raw v.choices = some rs
    rw [launch.params,launch.start]; exact run
  obtain ⟨on,same⟩ := OnlineFootprint.replay A L base hg hb fit raw m v.phase r room rfl agree read run'
  have apart := fun x h ↦ not_le_of_gt (control_below A L base hg hb fit v.phase x h)
  have trace := progress.guarded launch.ready write apart
  have valid : r.Valid A.catalog ports := by
    refine ⟨launch.tag,?_,fuel,on,?_⟩
    · change (Online.rowInput A.plan ports m v.phase) (ports).ordinal.val < (Online.rowInput A.plan ports m v.phase) (ports).rows.val
      rw [launch.ordinal,launch.rows]; exact active
    · change ValidTrace A.catalog v.phase ports (Directory.words A.catalog ports v.phase (Online.rowInput A.plan ports m v.phase))
        (Directory.bound A.catalog ports (Online.rowInput A.plan ports m v.phase))
        (Directory.start A.catalog ports (Online.rowInput A.plan ports m v.phase)) _ rs
      rw [launch.params,launch.stop,launch.start]; exact trace
  have hout (x : ℕ) (hx : OrdinalRun.ControlCell (A.catalog v.phase).params ports x) :
      r.endMemory A.catalog ports x = r.dataMemory A.catalog ports x :=
    after_outside _ write (apart x hx)
  obtain ⟨_,ho,ht,_⟩ := port_bounds A L base hg hb fit
  have hOrd : (ports).ordinal.val ≠ (ports).tag.val := by omega
  have hRows : (ports).rows.val ≠ (ports).tag.val := by
    change (base+8).val ≠ (base+6).val
    have hpre : L.base+9 ≤ H := by
      simp only [levelStart,levelsBase,Nat.zero_mul,Nat.add_zero,directoryBase,plannerTag,frameBase]; omega
    have hs : L.base+8 < 2^w := (by omega : L.base+8 < H).trans fit
    change (base.val+(8 : Word w).val)%2^w ≠ (base.val+(6 : Word w).val)%2^w
    change (base.val+(8 % 2^w))%2^w ≠ (base.val+(6 % 2^w))%2^w
    rw [hb,Nat.mod_eq_of_lt (by omega : 8<2^w),Nat.mod_eq_of_lt (by omega : 6<2^w),
      Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨phase,active,rfl,valid,recipeClock,dataClock⟩,same,?_,?_⟩
  · change (writeMemory _ _ _ (ports).ordinal.val).val = _
    rw [writeMemory,ite_eq_right hOrd,hout _ (Or.inr (Or.inl rfl))]
    exact launch.nextOrdinal
  · change writeMemory _ _ _ (ports).rows.val = _
    rw [writeMemory,ite_eq_right hRows,hout _ (Or.inr (Or.inr (Or.inl rfl)))]
    exact launch.sameRows

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourcePitch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preservation of the online calendar's level stride -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM DescriptorSpace BlockPlanner Schedule SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "g" => arity A.catalog
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0

/-- The pitch word is strictly above the complete active frame and below
every directory row. A source packet writing in the data suffix also leaves
it untouched. All five parts of the actual packet preserve its value. -/
theorem pitch_packet (hg : g = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (v : Visit A w) (m : Memory w) (rs : List (Report w))
    (room : (m (pt).ordinal.val).val < directoryRows L) (writes : Writes (H ≤ ·) (eventLog rs)) :
    (Online.post A.catalog A.size pt (v.row pt m rs)) ((pt).directory-1).val = m ((pt).directory-1).val := by
  let gap := ((pt).directory-1).val
  have top : H = L.base+(11+g)+directoryRows L*(g+3) := by
    rw [hg]
    simp only [levelStart,levelsBase,directoryBase,plannerTag,frameBase,Nat.zero_mul,Nat.add_zero]
    omega
  have dirRoom : base.val+(11+g) < 2^w := by omega
  obtain ⟨tagAddr,ordAddr,_,dirAddr,frameAddr⟩ := field_addresses g base dirRoom
  have gapVal : gap = base.val+(10+g) := by
    have one : (1 : Word w).val = 1 := by
      change 1 % 2^w = 1
      exact Nat.mod_eq_of_lt (by omega)
    have lo : (1 : Word w) ≤ (pt).directory := Fin.le_def.mpr (by rw [one,dirAddr]; omega)
    rw [show gap = ((pt).directory-1).val from rfl, Fin.sub_val_of_le lo,dirAddr,one]
    omega
  have tagNe : gap ≠ (pt).tag.val := by omega
  have ordNe : gap ≠ (pt).ordinal.val := by omega
  have frameNe (i : Fin (g+1)) : gap ≠ ((pt).activeFrame+(i.val : Word w)).val := by
    have := frameAddr i
    have := i.isLt
    omega
  let j := v.phase
  let pre := Online.calendarMemory (d := A.size) pt m j
  have preGap : pre gap = m gap := ite_eq_right tagNe
  have preOrd : pre (pt).ordinal.val = m (pt).ordinal.val := ite_eq_right (by omega)
  have offset : (pt).directory.val+(pre (pt).ordinal.val).val*(g+3) < H := by
    rw [preOrd,top,dirAddr,hb]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right room (by omega)) _
  have rowVal := Directory.rowBase_val A.catalog pt pre (offset.trans fit)
  have before : gap < (Controller.rowBase g (pt).data pre).val := by
    change gap < (Directory.rowBase A.catalog pt pre).val
    rw [rowVal,dirAddr,gapVal]
    omega
  let s := LevelCalendar.header (Online.calendar A.plan) (pt).data m
  let R := (A.phase j).recipe
  have bound := OnlineFootprint.row_bound A L base hg hb fit pre (preOrd ▸ room)
  have preserved := RowRecipe.row_outside R (pt).data s pre
    (by rw [PhaseRecipe.recipe_address]; exact bound.trans fit.le) gap
    (.inl (by rw [PhaseRecipe.recipe_address]; exact before))
  rw [RowRecipe.after_row] at preserved
  have input : Online.rowInput A.plan pt m j gap = m gap := by
    change writeMemory (Greedy.writeRow pre (R.address (pt).data s pre) (R.words (pt).data s pre)) (pt).tag 0 gap = _
    rw [writeMemory,ite_eq_right tagNe,preserved,preGap]
  have prep : Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j) gap = m gap :=
    (Controller.after_row_outside g (pt).data _ gap ordNe tagNe frameNe).trans input
  have source := after_outside (Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j))
    writes (i := gap) (by omega)
  change writeMemory (after (Directory.prepared A.catalog pt (Online.rowInput A.plan pt m j)) (eventLog rs))
    (pt).tag _ gap = m gap
  rw [writeMemory,ite_eq_right tagNe,source,prep]

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceSequence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing a complete chronological sequence of native descriptor visits

The input is the sequence of original source packets and its memory
invariants. Each row recipe is evaluated at its own calendar ordinal in
any live memory that agrees with that packet's input data. The construction
threads the *actual* post-memory of the dispatcher through all packets,
preserving source reports and branch choices, and terminates at exhaustion.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "strideCell" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)
local notation "Pkt" => SourceWalk.Packet (Visit A w) w

private theorem fold_append (m : Memory w) (r s : List (Report w)) :
    after m (eventLog (r++s)) = after (after m (eventLog r)) (eventLog s) :=
  SourceWalk.after_append m r s

/-- A semantic source-packet sequence determines valid steps of the concrete
online program, with precisely the same worker reports and worker tapes. -/
theorem interval_stable (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (cap ordinal total : ℕ) (m raw : Memory w) (ps : List Pkt)
    (chron : SourceWalk.Chronological Visit.Runs raw ps)
    (checks : ∀ p ∈ ps, Checked A L cap p)
    (prepare : ∀ i : Fin ps.length, Prepared A L base (ordinal+i.val) total ps[i.val])
    (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (H ≤ ·) raw m) (ho : (m (pt).ordinal.val).val=ordinal) (ht : (m (pt).rows.val).val=total)
    (hTag : m (pt).tag.val = tag) (pitch : m strideCell = (levelWords L : Word w)) :
    ∃ steps : List (Online.Run.Step A.size A.size w),
      Online.Run.Interval A.plan pt cap m steps ∧
      steps.map Online.Run.Step.phase = ps.map (fun p ↦ p.stage.phase) ∧
      steps.map (fun s ↦ s.row.reports) = ps.map SourceWalk.Packet.reports ∧
      steps.map (fun s ↦ s.row.choices) = ps.map (fun p ↦ p.stage.choices) ∧
      Agree (H ≤ ·) (after raw (eventLog (ps.flatMap SourceWalk.Packet.reports)))
        (Online.Run.finalMemory (C := A.catalog) pt m steps) ∧
      ((Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).ordinal.val).val = ordinal+ps.length ∧
      (Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).rows.val = m (pt).rows.val ∧
      (Online.Run.finalMemory (C := A.catalog) pt m steps) strideCell = m strideCell ∧
      SourceBankFrame.Stable (base.val+6) m (Online.Run.intervalLog A.plan pt m steps) := by
  induction ps generalizing raw m ordinal with
  | nil =>
    exact ⟨[],trivial,rfl,rfl,rfl,agree,by simpa only [Online.Run.finalMemory,List.length_nil,Nat.add_zero] using ho,rfl,rfl,trivial⟩
  | cons p ps ih =>
    obtain ⟨rfl,run,rest⟩ := chron
    have lead : Prepared A L base ordinal total p := by simpa using prepare (0 : Fin (p::ps).length)
    have active : m (pt).ordinal.val < m (pt).rows.val := by
      apply Fin.lt_def.mpr; simp only [List.length_cons] at count; omega
    obtain ⟨phase,launch⟩ := lead m agree ho ht hTag pitch
    let r := p.stage.row pt m p.reports
    let s : Online.Run.Step A.size A.size w := ⟨p.stage.phase,r⟩
    let post := Online.post A.catalog A.size pt r
    have ck := checks p List.mem_cons_self
    obtain ⟨hv,ha,ho',ht'⟩ := packet A L base hg hb fit p.stage p.input m p.reports cap agree
      (ho ▸ phase) active ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) launch ck.positiveFuel
      ck.recipeClock ck.dataClock run ck.progress ck.read ck.write
    have prepTail (i : Fin ps.length) : Prepared A L base ((ordinal+1)+i.val) total ps[i.val] := by
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1 i.val] using prepare i.succ
    have postTag : post (pt).tag.val = tag := by simp [post,Online.post,writeMemory]
    have stride : post strideCell = m strideCell :=
      pitch_packet A L base hg hb fit p.stage m p.reports ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) ck.write
    obtain ⟨ss,hss,hp,hr,hc,hm,hl,htail,hstride,hstable⟩ := ih (ordinal := ordinal+1) (raw := p.output) (m := post) rest
      (fun q hq ↦ checks q (List.mem_cons_of_mem _ hq)) prepTail (by simp only [List.length_cons] at count; omega)
      ha (ho'.trans (congrArg (·+1) ho)) ((congrArg Fin.val ht').trans ht) postTag (stride.trans pitch)
    refine ⟨s::ss,⟨hv,hss⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact congrArg (p.stage.phase :: ·) hp
    · exact congrArg (p.reports :: ·) hr
    · exact congrArg (p.stage.choices :: ·) hc
    · simpa only [List.flatMap_cons,fold_append,Online.Run.finalMemory,SourceWalk.Packet.output,s,post] using hm
    · simpa only [Online.Run.finalMemory,List.length_cons,s,post,Nat.add_assoc,Nat.add_comm 1 ps.length] using hl
    · exact htail.trans ht'
    · exact hstride.trans stride
    · apply (SourceBankFrame.row_stable A L base hg hb fit m p.stage.phase r
        ((Fin.lt_def.mp active).trans_le (ht.le.trans room)) hv.input hv.source ck.write).append
      rw [(Online.row_effect A.plan pt m p.stage.phase r hv.input hv.source 0).1]
      exact hstable


end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGridStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing rounded-grid selection and outer term choice on demand records

The demand scanner and the fixed grid tests share a register file in one
compiled call. The call returns the first covering grid row. The term reader
computes its repetition count from the same demand records and chooses the
outer supply vector. The code uses the ordered grid fixed by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandPreparation

/-- The fixed motif's word requirement is eventually met by the Section 9.1
machine uniformly over every polynomial bound on intermediate demand widths. -/
theorem eventually_live_word_fits (B : ℕ) (hB : 0 < B) (K L C A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ M, M ≤ C * n^A →
      K + L * Nat.clog 2 (M+1) ≤ (BurstRAM.addressWidth B n + 10)^4 := by
  let c₀ := K + L * (C+1).size + L*A + 1
  filter_upwards [Filter.eventually_ge_atTop (2^c₀)] with n hn M hM
  let c := Nat.clog 2 n
  have hc : c₀ ≤ c := by simpa [c,Nat.clog_pow _ _ (by decide : 1 < 2)] using Nat.clog_mono_right 2 hn
  have hpos : 0 < n := (Nat.two_pow_pos c₀).trans_le hn
  have hbound : Nat.clog 2 (M+1) ≤ (C+1).size + A*c := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, Nat.mul_comm A c, pow_mul]
    have hi : M+1 ≤ (C+1)*n^A := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hM (pow_pos hpos _)
    exact hi.trans (Nat.mul_le_mul (Nat.lt_size_self (C+1)).le
      (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) A))
  have hC : K + L * (C+1).size ≤ c := (show K + L * (C+1).size ≤ c₀ by dsimp [c₀]; omega).trans hc
  have hA : L*A ≤ c := (show L*A ≤ c₀ by dsimp [c₀]; omega).trans hc
  have hR : c ≤ BurstRAM.addressWidth B n := Nat.le_mul_of_pos_left _ hB
  calc
    K + L*Nat.clog 2 (M+1) ≤ K + L*((C+1).size + A*c) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbound) K
    _ = (K + L * (C+1).size) + (L*A)*c := by ring
    _ ≤ c + c*c := Nat.add_le_add hC (Nat.mul_le_mul_right _ hA)
    _ ≤ (c+10)^2 := by nlinarith
    _ ≤ (BurstRAM.addressWidth B n+10)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right hR _) 2
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end CompressorRecords.DemandPreparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorInitialScriptPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Catalog indices and checked packets for the actual initial script -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.InitialScriptPackets

open BurstRAM BlockPlanner DescriptorSpace SourceOnline BlockInitialPackets

variable {w : ℕ}

theorem budget_fixed {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
    (base positions blocks a : ℕ) :
    budget (BlockProgram.script B) (BlockProgram.layout B base positions blocks) a =
      budget (BlockProgram.script B) (BlockProgram.layout B 0 0 0) a := rfl

end CompressorRecords.InitialScriptPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selector visits in the fixed chronological block

A shrinking selector follows its header, greedy, bundle and dense demand
passes. A refresh selector follows its header, three segment scans and all
tie demands. The ordinal formulas below locate the same native worker in
every repeated block and identify its compiled calendar phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockIndex

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem refresh_offset : (refresh B).before.length = 6+(RefreshBlockPlan.shape B).ties := by
  simp only [refresh,Focus.append,Focus.prepend,mapFocus,refreshStages,List.length_append,
    BlockHeaderPlan.substep_length, List.length_map, List.length_cons, List.length_nil,
      List.length_finRange]
  omega

theorem block_refresh_offset : (blockRefresh B).index.val =
    ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length +
      (6+(RefreshBlockPlan.shape B).ties) := by
  change (_ ++ (refresh B).before).length = _
  rw [List.length_append,refresh_offset]

end CompressorRecords.BlockIndex

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem refresh_offset (j : Fin 7) :
    (refresh B j).before.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length+
      ((refreshParts B).take j.val).flatten.length := List.length_append ..

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixWorkerFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Motif selector word and clock bounds at reachable boundaries

The shrinking and refresh selectors use different native tables. Both accept
a fixed clock determined by the input length and the templates. The refresh
bound also covers the width cells emitted by the chosen continuation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds Filter DescriptorSpace

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Uniform width and clock arithmetic used in the selected refresh run. -/
theorem eventually_refresh (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ n : ℕ in atTop,
    ∀ (R : Type*) [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f) {g : ℕ}
      (X : State S.portExponent (S.portExponent + g)),
      let p := Refresh.dyadicRefreshPass X S.graph (Nat.two_pow_pos _)
        (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
        (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2
      ∀ (choice : p.step.Choice), X.maxWireWidth ≤ n → (p.next choice).maxWireWidth ≤ n →
        let w := wordBits b n
        let s := RefreshBlockPlan.shape B
        refreshConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w ∧
          TermWorker.budget B.refresh s.ties (s.ports * s.dH) w X.maxWireWidth ≤
            SelectedTermWorker.clock B w ∧
          (p.next choice).maxWireWidth < 2 ^ w := by
  let K := max (refreshConstant B) (SelectedTermWorker.fitConstant B)
  filter_upwards [DemandPreparation.eventually_live_word_fits b hb K 4 1 1,
    CursorRAM.eventual_word_room b hb PolynomiallyBounded.id] with n hfit room
  intro R _ f hf g X p choice input output w s
  have hw : K + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w :=
    hfit _ (by simpa using input)
  have native := SelectedTermWorker.budget_le (.refresh X : PassOrigin B f hf p)
    ((Nat.add_le_add_right (le_max_right (refreshConstant B) _) _).trans hw)
  exact ⟨(Nat.add_le_add_right (le_max_left _ _) _).trans hw, native, output.trans_lt room⟩

end CompressorRecords.PrefixLevelScale

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A common clock for the fixed online descriptor program

A finite maximum covers the deterministic workers at every scheduled degree.
The motif workers add their bounds at the actual input length. A larger
outer machine clock gives the same controller, launcher, and source budgets.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockClock

open BurstRAM Compression CursorBounds Schedule SourceOnline Filter
open ShrinkSliceSweep

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

local notation "A" => BlockProgram.script B

theorem scan {b n fuel : ℕ} (h : fuel ≤ workerFuel B b n) :
    scanCap (A) fuel ≤ small B b n := by
  unfold small
  apply le_trans _ (Nat.le_add_left ..)
  unfold scanCap
  omega

theorem fixed (b n : ℕ) :
    scanCap (A) 95 ≤ small B b n ∧
    scanCap (A) (1 + SurvivingNative.ops.length) ≤ small B b n ∧
    scanCap (A) (refreshHeaders B) ≤ small B b n ∧
    ∀ i : Fin S.steps, scanCap (A) (ShrinkBundlePackets.maxFuel B i) ≤ small B b n := by
  have simple (j : ℕ) (hj : j ≤ fixedFuel B) := scan B (b := b) (n := n)
    (hj.trans (by unfold workerFuel; omega))
  refine ⟨simple 95 ?_, simple _ ?_, simple _ ?_, fun i ↦ simple _ ?_⟩
  · unfold fixedFuel; omega
  · unfold fixedFuel; omega
  · unfold fixedFuel; omega
  · exact (Finset.le_sup (f := ShrinkBundlePackets.maxFuel B) (Finset.mem_univ i)).trans
      (Nat.le_add_left ..)

theorem start (b n base positions blocks : ℕ) :
    InitialScriptPackets.budget (A) (BlockProgram.layout B base positions blocks)
        (S.degreeExponent 0) ≤ small B b n ∧
    ∀ i : Fin S.steps, ShrinkHeaderGreedyPackets.clock B i ≤ small B b n := by
  rw [InitialScriptPackets.budget_fixed B]
  unfold small fixedClock
  constructor
  · omega
  · intro i
    have := Finset.le_sup (f := ShrinkHeaderGreedyPackets.clock B) (Finset.mem_univ i)
    omega

theorem dynamic (b n : ℕ) :
    scanCap (A) (ShrinkBranch.prefixClock B b n) ≤ small B b n ∧
    scanCap (A) (max 64 (SelectedTermWorker.clock B (wordBits b n))) ≤ small B b n := by
  constructor
  · exact scan B (by unfold workerFuel; omega)
  · exact scan B (by unfold workerFuel fixedFuel; omega)

end CompressorRecords.BlockClock

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCanonicalWorkerFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform word bounds for the canonical dense term-worker input

Demand rows begin at zero and the strided term rows begin at the end of
the demand array. Both shrink and refresh grids have template-fixed row
widths. Their storage, including the two header words and the independent
stride operands, is polynomially bounded in the original cursor length.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.CanonicalWorker

open BurstRAM CursorBounds Compression Filter SelectedTerms PairSimulation.LocalHistory
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- Every origin of every selected execution satisfying the current position
and maximum-width bounds has the exact dense addresses, private operand
width and input word range required by the canonical worker. -/
theorem eventually_fit (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ len : ℕ in atTop,
    ∀ {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
      {a g b' n' : ℕ} {X : State a g} {p : StatePass R X b' n'} (o : PassOrigin B f hf p),
      X.positions ≤ initialPositions b len → X.maxWireWidth ≤ len →
      let G := grid o
      let w := wordBits b len
      o.motifCount*(G.d+(2+G.e))+max G.d (2+G.e)+2 < 2^w ∧
        SelectedTermWorker.fitConstant B+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w ∧ X.maxWireWidth < 2^w := by
  let width (G : Grid k) := G.d+(2+G.e)
  let K := max (width (shrinkGrid B)) (width (refreshGrid B))
  have bounded := ((((CursorRAM.bounded_positions b).mul (PolynomiallyBounded.const (slotDegree S))).mul
    (PolynomiallyBounded.const K)).add (PolynomiallyBounded.const K)).add (PolynomiallyBounded.const 2)
  filter_upwards [CursorRAM.eventual_word_room b hb bounded,CursorRAM.eventual_word_room b hb PolynomiallyBounded.id,
    DemandPreparation.eventually_live_word_fits b hb (SelectedTermWorker.fitConstant B) 4 1 1]
    with len room input bits
  intro R _ f hf a g b' n' X p o positions maxWidth G w
  have degree : 2^a ≤ slotDegree S := by
    cases o with
    | shrink i _ _ => exact (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j)
        (Finset.mem_univ i.castSucc)).trans (le_max_right ..)
    | refresh => exact le_max_left ..
  have dim : G.d+(2+G.e) ≤ K := by
    change width (grid o) ≤ K
    cases o <;> first | exact le_max_left .. | exact le_max_right ..
  have motifs := o.motifCount_le.trans (Nat.mul_le_mul positions degree)
  have stride : max G.d (2+G.e) ≤ K := (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans dim
  have scratch := Nat.add_le_add (Nat.mul_le_mul motifs dim) stride
  exact ⟨(Nat.add_le_add_right scratch 2).trans_lt room,bits _ (by simpa using maxWidth),maxWidth.trans_lt input⟩

end CompressorRecords.CanonicalWorker

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorIntervalCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probe costs of online descriptor intervals

Each row contributes its source worker reports and its share of the
calendar, recipe and launch costs. An interval ends at the boundary
immediately after its last row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.Online.Run

open BurstRAM

variable {d initial phases w : ℕ} {C : Catalog d}
local notation "q" => initial + phases

/-- Summing the source workers' costs gives the cost of their concatenated reports. -/
theorem sourceCost_eq_flatMap (steps : List (Step d q w)) :
    sourceCost steps = RAMBuckets.cost Report.probes (steps.flatMap fun s => s.row.reports) := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, RAMBuckets.cost_append, ← ih]
    rfl

/-- The dispatcher charges a fixed overhead per scheduled row of the interval. -/
theorem interval_cost_bound (plan : Config C initial phases) (ports : Ports w)
    (steps : List (Step d q w)) (m : Memory w) {cap : ℕ}
    (valid : Interval plan ports cap m steps) :
    RAMBuckets.cost Report.probes (intervalLog plan ports m steps) ≤
      sourceCost steps * (arity C + 3) + steps.length * (maxReads plan + 4 * arity C + 26) := by
  induction steps generalizing m with
  | nil => simp [intervalLog, RAMBuckets.cost, sourceCost]
  | cons s rest ih =>
    obtain ⟨row, tail⟩ := valid
    have tailCost := ih _ tail
    have count : s.row.reports.length ≤ RAMBuckets.cost Report.probes s.row.reports := by
      rw [RAMBuckets.cost_eq_length_add_probes]
      omega
    have params := params_le_arity C s.row.worker
    have overhead := Nat.mul_le_mul count (Nat.add_le_add_right params 2)
    have reads := reads_le plan s.phase
    rw [intervalLog, RAMBuckets.cost_append, row_cost plan ports m s.phase s.row row.source]
    change _ ≤ (RAMBuckets.cost Report.probes s.row.reports + sourceCost rest) * _ +
      (rest.length + 1) * _
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have workerCost : RAMBuckets.cost Report.probes s.row.reports * (arity C + 3) =
        RAMBuckets.cost Report.probes s.row.reports * (arity C + 2) +
          RAMBuckets.cost Report.probes s.row.reports := Nat.mul_succ ..
    omega

end CompressorRecords.Schedule.Online.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWorkspaceIntervals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framed descriptor intervals and the terminal calendar call -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BranchSegments BlockPlanner DescriptorSpace
open scoped Fin.CommRing

variable {w cap : ℕ}

namespace OnlineWorkspace

variable (A : Script) (pub : Fin 11 → Word w)
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
variable {m : Memory w} (bounds : Online.Run.ControlBounds A.plan cap (w := w))
variable (htag : m (Workspace.ports (arity A.catalog) (pub 2)).tag.val =
    LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)) (steps : List (Online.Run.Step A.size A.size w))
variable (valid : Online.Run.Interval A.plan (Workspace.ports (arity A.catalog) (pub 2)) cap m steps)
variable (stable : SourceBankFrame.Stable ((pub 2).val+6) m (Online.Run.intervalLog A.plan (Workspace.ports (arity A.catalog) (pub 2)) m steps))
variable (bank : Workspace.Installed (arity A.catalog) (pub 2) m)

@[simp] theorem intervalSegment_state :
    (intervalSegment A pub bounds htag steps valid stable bank).state = some 0 := by
  exact (framedSegment_state A.plan pub (Online.Run.intervalSegment A.plan pt bounds htag steps valid)
    (stable.banks bank)).trans (Online.Run.interval_state_zero A.plan pt bounds htag steps valid)

@[simp] theorem intervalSegment_memory :
    (intervalSegment A pub bounds htag steps valid stable bank).memory = Online.Run.finalMemory (C := A.catalog) pt m steps := by
  exact (framedSegment_memory A.plan pub (Online.Run.intervalSegment A.plan pt bounds htag steps valid)
    (stable.banks bank)).trans (Online.Run.interval_memory A.plan pt bounds htag steps valid)

theorem intervalSegment_stable :
    SourceBankFrame.Stable ((pub 2).val+6) m (intervalSegment A pub bounds htag steps valid stable bank).logs :=
  stable.framed _

theorem intervalSegment_bank :
    Workspace.Installed (arity A.catalog) (pub 2) (intervalSegment A pub bounds htag steps valid stable bank).memory := by
  let s := intervalSegment A pub bounds htag steps valid stable bank
  have h := (intervalSegment_stable A pub bounds htag steps valid stable bank).installed bank s.logs.length
  rw [List.take_length] at h
  exact h

theorem intervalSegment_quiet (quiet : ∀ s ∈ steps, s.row.choices = List.replicate s.row.choices.length []) :
    let segment := intervalSegment A pub bounds htag steps valid stable bank
    segment.bits = List.replicate segment.bits.length [] := Online.Run.quietInterval steps quiet

end OnlineWorkspace
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDeterministicGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a deterministic group of source packets

The scheduled interval uses the public pointer bank and starts in the
calendar state. Its private-clock reports come from the native scheduler.
They include the control calls surrounding each packet. At the return
boundary the live memory agrees with the source on every data address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w small cap ordinal total : ℕ} {A : Script} {L : Layout}
    {pub : Fin 11 → Word w} {m raw : Memory w} {ps : List (SourceOnline.Packet A w)}
local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)

private theorem interval_mono {steps : List (Online.Run.Step A.size A.size w)}
    (h : Online.Run.Interval A.plan pt small m steps) (le : small ≤ cap) :
    Online.Run.Interval A.plan pt cap m steps := by
  induction steps generalizing m with
  | nil => trivial
  | cons s ss ih =>
    obtain ⟨v, rest⟩ := h
    exact ⟨⟨v.phase,v.active,v.input,v.source,v.recipeCap.trans le,v.dataCap.trans le⟩, ih rest⟩

private theorem final_tag {steps : List (Online.Run.Step A.size A.size w)} (h : m (pt).tag.val = tag) :
    (Online.Run.finalMemory (C := A.catalog) pt m steps) (pt).tag.val = tag := by
  induction steps generalizing m with
  | nil => exact h
  | cons s ss ih => exact ih (by simp [Online.post,writeMemory])

/-- Run the packets under the smaller source clock, replay them at the
enclosing workspace clock, and recover all persistent boundary fields. -/
theorem deterministicGroup (group : SourceOnline.Group A L (pub 2) small ordinal total raw ps)
    (quiet : ∀ p ∈ ps, p.stage.choices = List.replicate p.stage.choices.length [])
    (clock : small ≤ cap) (bounds : Online.Run.ControlBounds A.plan small (w := w))
    (arityEq : arity A.catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m) (bank : Workspace.Installed (arity A.catalog) (pub 2) m)
    (htag : m (pt).tag.val = tag) (ord : (m (pt).ordinal.val).val = ordinal)
    (rows : (m (pt).rows.val).val = total) (stride : m ((pt).directory-1).val = (levelWords L : Word w)) :
    ∃ out : QuietInterval A pub cap small (some 0) m,
      Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw ps) out.segment.memory ∧
      Workspace.Installed (arity A.catalog) (pub 2) out.segment.memory ∧
      out.segment.memory (pt).tag.val = tag ∧
      (out.segment.memory (pt).ordinal.val).val = ordinal+ps.length ∧
      (out.segment.memory (pt).rows.val).val = total ∧
      out.segment.memory ((pt).directory-1).val = (levelWords L : Word w) ∧
      RAMBuckets.cost Report.probes out.source.logs ≤ groupCost A ps := by
  obtain ⟨steps,v,phases,reports,tapes,mem,ord',rows',stride',stable⟩ :=
    SourceOnline.interval_stable A L (pub 2) arityEq baseEq fit small ordinal total m raw ps
      group.chronological group.checked group.prepared count room agree ord rows htag stride
  have big : Online.Run.ControlBounds A.plan cap (w := w) :=
    ⟨bounds.tags,bounds.calendar.trans clock,bounds.launch.trans clock⟩
  have valid := interval_mono v clock
  let seg := OnlineWorkspace.intervalSegment A pub big htag steps valid stable bank
  let core : OnlineWorkspace.Core A pub seg small :=
    ⟨Online.Run.intervalLog A.plan pt m steps,(Online.Run.intervalSegment A.plan pt (state := 0) bounds htag steps v).run,rfl⟩
  have deterministic (s : Online.Run.Step A.size A.size w) (hs : s ∈ steps) :
      s.row.choices = List.replicate s.row.choices.length [] := by
    have seen := List.mem_map_of_mem (f := fun q : Online.Run.Step A.size A.size w => q.row.choices) hs
    rw [tapes] at seen
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp seen
    rw [← eq]
    exact quiet p hp
  let out : QuietInterval A pub cap small (some 0) m :=
    ⟨seg,OnlineWorkspace.intervalSegment_quiet A pub big htag steps valid stable bank deterministic,
      OnlineWorkspace.intervalSegment_stable A pub big htag steps valid stable bank,
      OnlineWorkspace.intervalSegment_state A pub big htag steps valid stable bank, core⟩
  have actual : out.segment.memory = Online.Run.finalMemory (C := A.catalog) pt m steps :=
    OnlineWorkspace.intervalSegment_memory A pub big htag steps valid stable bank
  refine ⟨out,actual.symm ▸ mem,OnlineWorkspace.intervalSegment_bank A pub big htag steps valid stable bank,
    actual.symm ▸ final_tag htag,actual.symm ▸ ord',actual.symm ▸ (congrArg Fin.val rows').trans rows,
    actual.symm ▸ stride'.trans stride,?_⟩
  have lengthEq : steps.length = ps.length := by simpa only [List.length_map] using congrArg List.length phases
  have logs : steps.flatMap (fun s => s.row.reports) = ps.flatMap SourceWalk.Packet.reports := by
    simpa only [List.flatMap_def] using congrArg List.flatten reports
  have cost := Online.Run.interval_cost_bound A.plan pt steps m v
  rw [Online.Run.sourceCost_eq_flatMap,logs,lengthEq] at cost
  exact cost

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorGroupBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring selected source records through a deterministic group

The output agrees with the source's actual post-memory throughout the
data arena. The directory guard, ordinal, stride and protected bank are
read from the same native endpoint, so the following pass can start in
that memory with the chosen mathematical history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport Compression
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
  {w small cap ordinal total : ℕ} {L : Layout} {pub : Fin 11 → Word w} {raw m : Memory w}
  {resident : Resident B f hf w} {a g : ℕ} {X : State a g} {past : List (SelectedLevel B f hf)}
local notation "A" => BlockProgram.script B
set_option quotPrecheck false in
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)
set_option quotPrecheck false in
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)

/-- A completed source-group derivation supplies all scheduler fields of a
pass boundary and the true cost of the small-clock reports. Only the
application's data-region preservation law is required for its resident
mathematical state. -/
theorem boundary_of_group {ps : List (SourceOnline.Packet (A) w)}
    (group : SourceOnline.Group (A) L (pub 2) small ordinal total raw ps)
    (quiet : ∀ p ∈ ps, p.stage.choices = List.replicate p.stage.choices.length [])
    (clock : small ≤ cap) (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal+ps.length ≤ total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (bank : Workspace.Installed (arity (A).catalog) (pub 2) m) (htag : m (pt).tag.val = tag)
    (ord : (m (pt).ordinal.val).val = ordinal) (rows : (m (pt).rows.val).val = total)
    (stride : m ((pt).directory-1).val = (levelWords L : Word w))
    (stored : resident past X (SourceOnline.post raw ps))
    (transfer : ∀ u v, Agree (levelStart L 0 ≤ ·) u v → resident past X u → resident past X v) :
    ∃ out : QuietInterval (A) pub cap small (some 0) m,
      Boundary resident pub (levelWords L : Word w) total (ordinal+ps.length) past X out.segment.memory ∧
      Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw ps) out.segment.memory ∧
      RAMBuckets.cost Report.probes out.source.logs ≤ groupCost (A) ps := by
  obtain ⟨out,agreement,bank',tag',ordinal',total',stride',cost⟩ :=
    deterministicGroup group quiet clock bounds arityEq baseEq fit count room agree bank htag ord rows stride
  exact ⟨out,⟨bank',tag',ordinal',total',stride',transfer _ _ agreement stored⟩,agreement,cost⟩

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkFieldCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.intervalSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.intervalSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word capacity of the selected shrinking arithmetic

The grid coefficients and degree transition determine all constant field
bounds before the input length is chosen. Residual lane count is at most
the old site count. On every selected cursor branch the incoming maximum
width is at most the input length. Together these discharge the arithmetic
fields of the shrinking output worker's actual word-format contract.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression ShrinkMotif CursorBounds CursorNetwork Filter BurstRAM

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

set_option maxHeartbeats 1500000 in
/-- At all sufficiently large input lengths the only remaining physical
capacity obligation for `FitsWords` is the end of the packed output arena. -/
theorem eventually_fitsWords (B : S.Templates) (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ n : ℕ in atTop,
    ∀ (i : Fin S.steps) {g : ℕ}
      (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g)),
      X.positions ≤ initialPositions b n → X.maxWireWidth ≤ n →
      ∀ (term : Word (wordBits b n)) (stride role retained : ℕ),
        stop (b := S.degreeExponent i.succ) X term.val stride role retained < 2^wordBits b n →
        FitsWords (b := S.degreeExponent i.succ) X B.shrink term stride role retained := by
  let K := B.shrink.selectorBits + fieldFactor B.shrink +
    Finset.univ.sup (transitionConstant S)
  have hfit := CursorRAM.eventual_word_room b hb ((PolynomiallyBounded.const K).mul PolynomiallyBounded.succ)
  filter_upwards [hfit,CursorRAM.eventual_word_room b hb (CursorRAM.bounded_positions b)] with n hi hP
  intro i g X hx hW term stride role retained hroom
  have hconst := (Nat.le_mul_of_pos_right K (Nat.succ_pos n)).trans_lt hi
  have hsum : transitionConstant S i ≤ Finset.univ.sup (transitionConstant S) := Finset.le_sup (Finset.mem_univ _)
  have hc : transitionConstant S i < 2^wordBits b n := hsum.trans_lt (by dsimp only [K] at hconst; omega)
  have hl : 2^g ≤ X.positions := by
    rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
    exact (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold packingLaneBits; omega)).trans
      (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  have hfield : fieldFactor B.shrink ≤ K := by dsimp [K]; omega
  refine ⟨hroom,?_,(Nat.mul_le_mul hfield (Nat.succ_le_succ hW)).trans_lt hi,hl.trans_lt (hx.trans_lt hP),?_,?_,?_⟩
  · dsimp only [K] at hconst; omega
  · let tags := 2^(packingTagBits (2^S.degreeExponent i.castSucc))
    let profile := ∑ j, subdivisions (2^S.degreeExponent i.castSucc) (2*2^S.degreeExponent i.castSucc+1) (2^S.degreeExponent i.succ) j
    let degree := 2^S.degreeExponent i.succ
    exact (Nat.le_add_right tags profile).trans_lt ((Nat.le_add_right (tags+profile) degree).trans_lt hc)
  · let tags := 2^(packingTagBits (2^S.degreeExponent i.castSucc))
    let profile := ∑ j, subdivisions (2^S.degreeExponent i.castSucc) (2*2^S.degreeExponent i.castSucc+1) (2^S.degreeExponent i.succ) j
    let degree := 2^S.degreeExponent i.succ
    exact (Nat.le_add_left profile tags).trans_lt ((Nat.le_add_right (tags+profile) degree).trans_lt hc)
  · exact (Nat.le_add_left (2^S.degreeExponent i.succ) _).trans_lt hc

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTablesPhysical
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocated tables for the AB, surviving-width and ordered-slot passes

At a live shrinking level the selected rows end in table zero. The interval
records and widths fit in the following two tables, and the native slot passes
end in table three. The calendar reads their starting addresses from the same
published header as the prefix. Scalar bounds hold uniformly on the selected
states once the input length reaches the word-capacity threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open BurstRAM Compression BlockPlanner DescriptorSpace ShrinkBlockInputs Schedule
open ShrinkSliceSweep CursorBounds Filter
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (base : Word w) (positions blocks round : ℕ)

theorem eventually_tableArithmetic (d : ℕ) (hd : 1 ≤ d) : ∀ᶠ n : ℕ in atTop,
    ∀ (i : Fin S.steps) {g : ℕ} (X : State (a i) (packingLaneBits (a i) g)),
      X.positions ≤ initialPositions d n → X.maxWireWidth ≤ n → TableArithmetic B i X (wordBits d n) := by
  let q := Finset.univ.sup fun j : Fin S.steps => ShrinkBundlePlan.cap (a j)
  filter_upwards [eventually_fitsWords B d hd,
    CursorRAM.eventual_word_room d hd ((PolynomiallyBounded.const q).mul PolynomiallyBounded.id)] with n fields product
  intro i g X sites wire
  have bound : ShrinkBundlePlan.cap (a i) ≤ q := Finset.le_sup
    (f := fun j : Fin S.steps => ShrinkBundlePlan.cap (a j)) (Finset.mem_univ i)
  exact ⟨(Nat.mul_le_mul bound wire).trans_lt product, fields i X sites wire⟩

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorNativePassRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Communication rates of the installed pass program

All source calls and probes are charged at their actual multiplicity. The
online controller charges a fixed amount per source call and a fixed recipe
overhead per source packet. The latter is bounded by the number of visits
in the single hardwired block. Neither charge uses the private burst clock.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner Schedule Compression PassTimeline

theorem groupCost_nativeRate {w : ℕ} (A : Script) (ps : List (SourceOnline.Packet A w))
    (raw positions : ℕ) (positive : 0 < positions) (visitBound : ps.length ≤ A.block.length)
    (work : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) ≤ raw*positions) :
    groupCost A ps ≤ nativePassRate A raw * positions := by
  let overhead := Online.Run.maxReads A.plan+4*arity A.catalog+26
  have h := Nat.mul_le_mul_right (arity A.catalog+3) work
  have tails : ps.length*overhead ≤ A.block.length*overhead*positions :=
    (Nat.mul_le_mul_right overhead visitBound).trans (Nat.le_mul_of_pos_right _ positive)
  simpa only [groupCost,nativePassRate,Nat.add_mul,Nat.mul_right_comm raw positions] using Nat.add_le_add h tails

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

/-- The full source cost for a shrinking substep or a refresh yields the
same uniform bound for the three physical parts used in the pass runner.
The absolute ordinal equation gives the number of actual worker visits. -/
theorem passCharges_le {a g w : ℕ} (X : State a g) (z : Located S.steps)
    (shrinking : Fin S.steps → ℕ) (refresh positions : ℕ) (hpos : X.positions ≤ positions)
    (pre : List (SourceOnline.Packet (BlockProgram.script B) w)) (selector : SourceOnline.Packet (BlockProgram.script B) w)
    (tail : List (SourceOnline.Packet (BlockProgram.script B) w))
    (len : z.first B + pre.length + 1 + tail.length = z.finish B)
    (raw : RAMBuckets.cost Report.probes ((pre++selector::tail).flatMap SourceWalk.Packet.reports) ≤
      rawPassRate z.pass shrinking refresh * X.positions) :
    groupCost (BlockProgram.script B) pre + groupCost (BlockProgram.script B) [selector] +
      groupCost (BlockProgram.script B) tail ≤ nativePassRate (BlockProgram.script B) (commonRawRate shrinking refresh)*positions := by
  have window := congrArg List.length (z.window B).block
  simp only [List.length_append] at window
  have length : (pre++selector::tail).length ≤ (BlockProgram.script B).block.length := by
    change z.first B+pre.length+1+tail.length = z.first B+(z.visits B).length at len
    simp only [List.length_append,List.length_cons]
    omega
  rw [← groupCost_split_selector]
  exact groupCost_nativeRate _ _ _ _ (X.positions_pos.trans_le hpos) length
    (raw.trans (Nat.mul_le_mul (rawRate_le ..) hpos))

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitCost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Communication cost of the entire refresh pass

The three header publications, the selected native core, six incidence copies,
and the traversal publications account for all source reports. Their combined
charge is linear in the number of positions of the old graph. Calendar costs
use the number of actual visits in the fixed block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.RefreshEmit

open BurstRAM BlockPlanner Schedule Compression DescriptorSpace SourceOnline ScheduledTrace
open PortRefresh PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "headerRate" => ScheduledRates.headerRate (BlockProgram.geometry B) role
local notation "coreRate" => Build.chargeFactor S.graph (Nat.two_pow_pos S.expanderExponent)
  (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh (LevelRecipe.Shape.ties (RefreshBlockPlan.shape B))
local notation "copyRate" => 18*2^(S.degreeExponent 0)+4

/-- Bound the actual combined source charge by the uniform per-position rate. -/
theorem raw_le {a g : ℕ} (X : State a g) {work : ℕ}
    (actual : work ≤ headerRate + coreRate*X.positions + X.positions*copyRate + 27) :
    work ≤ rawRate B * X.positions := by
  have hdr := Nat.le_mul_of_pos_right headerRate X.positions_pos
  have pub := Nat.le_mul_of_pos_right 27 X.positions_pos
  rw [rawRate,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  rw [Nat.mul_comm X.positions copyRate] at actual
  omega

end CompressorRecords.RefreshEmit

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectorGroupPost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Identifying the selected physical branch with its source packet

The packet's source run and recipe at the current ordinal produce one valid
online row. Its calendar, recipe, launcher, worker and closing calls consume
the selected branch's exact tapes. Determinism at the private clock identifies
the two logs and hence their post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w cap small ordinal total : ℕ} {A : Script} {L : Layout} {I : Type*}
variable {pub : Fin 11 → Word w} {m raw : Memory w} {state : Word w}

local notation "pt" => Workspace.ports (arity A.catalog) (pub 2)
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex A.size A.size)

/-- The memory and private communication charge of this particular choice
follow from its real source packet. -/
theorem selectorGroupPost (out : SelectorInterval A pub cap small (some state) m I) (i : I)
    (pkt : SourceOnline.Packet A w) (group : SourceOnline.Group A L (pub 2) small ordinal total raw [pkt])
    (bits : (out.cut.part i).bits = [] :: [] :: [] :: (pkt.stage.choices ++ [[]]))
    (bounds : Online.Run.ControlBounds A.plan small (w := w))
    (arityEq : arity A.catalog = L.shape.arity) (baseEq : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2^w) (count : ordinal < total) (room : total ≤ directoryRows L)
    (agree : Agree (levelStart L 0 ≤ ·) raw m) (bank : Workspace.Installed (arity A.catalog) (pub 2) m)
    (htag : m (pt).tag.val = tag) (ord : (m (pt).ordinal.val).val = ordinal)
    (rows : (m (pt).rows.val).val = total) (stride : m ((pt).directory-1).val = (levelWords L : Word w)) :
    let mem := (out.cut.part i).memory
    Agree (levelStart L 0 ≤ ·) pkt.output mem ∧
      Workspace.Installed (arity A.catalog) (pub 2) mem ∧ mem (pt).tag.val = tag ∧
      (mem (pt).ordinal.val).val = ordinal+1 ∧ (mem (pt).rows.val).val = total ∧
      mem ((pt).directory-1).val = (levelWords L : Word w) ∧
      RAMBuckets.cost Report.probes (out.source i).logs ≤ groupCost A [pkt] := by
  intro mem
  obtain ⟨input,run,_⟩ := group.chronological
  have matchData : Agree (levelStart L 0 ≤ ·) pkt.input m := input.symm ▸ agree
  have prepared : SourceOnline.Prepared A L (pub 2) ordinal total pkt := by simpa using group.prepared 0
  obtain ⟨phase,launch⟩ := prepared m matchData ord rows htag stride
  have checked := group.checked pkt List.mem_cons_self
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord.symm ▸ rows.symm ▸ count)
  have space : (m (pt).ordinal.val).val < directoryRows L := ord.symm ▸ count.trans_le room
  obtain ⟨valid,ag,position,bound⟩ := SourceOnline.packet A L (pub 2) arityEq baseEq fit pkt.stage pkt.input m
    pkt.reports small matchData (ord.symm ▸ phase) active space launch checked.positiveFuel
    checked.recipeClock checked.dataClock run checked.progress checked.read checked.write
  let step : Online.Run.Step A.size A.size w := ⟨pkt.stage.phase,pkt.stage.row pt m pkt.reports⟩
  let actual := Online.Run.oneRow A.plan pt (state := state) bounds htag step valid
  have sameBits : (out.cut.part i).bits = actual.bits := bits
  have physical := (out.source i).run
  rw [sameBits] at physical
  have sameLogs : (out.source i).logs = actual.logs := Option.some.inj (physical.symm.trans actual.run)
  have sameMemory : mem = Online.post A.catalog A.size pt step.row := by
    rw [show mem = after m (eventLog (out.source i).logs) from (out.source i).memory.symm,sameLogs]
    exact Online.Run.oneRow_memory A.plan pt (state := state) bounds htag step valid
  have installed := (out.frame.parts i).installed bank (out.cut.part i).logs.length
  rw [List.take_length] at installed
  have pitch := SourceOnline.pitch_packet A L (pub 2) arityEq baseEq fit pkt.stage m pkt.reports space checked.write
  refine ⟨sameMemory.symm ▸ ag,installed,?_,sameMemory.symm ▸ position.trans (congrArg (·+1) ord),
    sameMemory.symm ▸ (congrArg Fin.val bound).trans rows,sameMemory.symm ▸ pitch.trans stride,?_⟩
  · rw [sameMemory]
    simp [Online.post,writeMemory]
  · have cost := Online.Run.interval_cost_bound A.plan pt [step] m (cap := small) ⟨valid,trivial⟩
    rw [sameLogs]
    change RAMBuckets.cost Report.probes (Online.rowLog A.plan pt m step.phase step.row) ≤ _
    simpa only [Online.Run.intervalLog, List.append_nil, Online.Run.sourceCost_eq_flatMap,
      List.flatMap_cons, List.flatMap_nil, groupCost, List.length_cons, List.length_nil, step, SourceOnline.Visit.row] using cost

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationWorkspaceSelectorPost
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected term packet at its physical workspace boundary

The script's selector occurrence determines the native worker input and
the private clock. Its workspace interval consumes the term's worker tapes.
A source packet with those tapes therefore describes the memory and cost
of that particular branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression DescriptorSpace Schedule SourceTransport PairSimulation.LocalHistory
open scoped Fin.CommRing
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {A : Type*} [CommRing A] {f : B.Entry → A} {hf : B.IsSolution f}
    {a g b n w : ℕ} {X : State a g} {p : StatePass A X b n}

namespace SelectorSite

variable {o : PassOrigin B f hf p} {L : Layout} {pub : Fin 11 → Word w} {cap small : ℕ} {m : Memory w}

variable {script : BlockPlanner.Script}

variable (site : SelectorSite o L pub cap small m script)
    (bounds : Online.Run.ControlBounds script.plan cap (w := w))
    (smallBounds : Online.Run.ControlBounds script.plan small (w := w))
    (hg : arity script.catalog = L.shape.arity) (hb : (pub 2).val = L.base)
    (fit : levelStart L 0 < 2 ^ w) (bank : Workspace.Installed (arity script.catalog) (pub 2) m)
    (tag : m (Workspace.ports (arity script.catalog) (pub 2)).tag.val = LiveStageLink.tagWord w (Online.calendarIndex script.size script.size)) (live : m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val < m (Workspace.ports (arity script.catalog) (pub 2)).rows.val)
    (room : (m (Workspace.ports (arity script.catalog) (pub 2)).ordinal.val).val < directoryRows L)

local notation "out" => site.interval bounds smallBounds hg hb fit bank tag live room

/-- A physical branch consumes the entering control tapes, one worker tape per motif,
and the empty return tape. -/
theorem interval_bits (i : p.step.Choice) :
    ((out).cut.part i).bits = [] :: [] :: [] :: (List.ofFn (workerTapes o w i) ++ [[]]) := rfl

end SelectorSite
end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPacketPassRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing one mathematical pass from its actual packet groups

The prefix group runs independently of the existence of an admitted term.
At its actual output memory, the selector site installs the finite motif
worker. Each term's singleton source packet then identifies the exact live
post-memory from which its own deterministic suffix executes. The selected
history and current graph are transported from the raw source into that
specific final memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule SourceTransport PassTimeline PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {R : Type*} [CommRing R]
  {f : B.Entry → R} {hf : B.IsSolution f} {w small cap total rate : ℕ} {pub : Fin 11 → Word w}
  {L : Layout} {resident : Resident B f hf w} {loc : Located S.steps}
  {a g b n : ℕ} {X : State a g} {p : StatePass R X b n} {o : PassOrigin B f hf p}
  {encode : p.step.Choice → List Bool} {past : List (SelectedLevel B f hf)} {raw m : Memory w}
local notation "A" => BlockProgram.script B
set_option quotPrecheck false in
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)
set_option quotPrecheck false in
local notation "tag" => LiveStageLink.tagWord w (Online.calendarIndex (BlockProgram.script B).size (BlockProgram.script B).size)

/-- When the prefix already provides the descriptor's static operands, the
caller can mount the real selector directly in the reached live memory. -/
theorem PassRun.ofInstalledPacketGroups (pre : List (SourceOnline.Packet (A) w)) (term : p.step.Choice → SourceOnline.Packet (A) w)
    (tail : p.step.Choice → List (SourceOnline.Packet (A) w))
    (first : SourceOnline.Group (A) L (pub 2) small (loc.first B) total raw pre)
    (middle : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length) total
      (SourceOnline.post raw pre) [term i])
    (last : ∀ i, SourceOnline.Group (A) L (pub 2) small (loc.first B+pre.length+1) total (term i).output (tail i))
    (emptyPre : ∀ e ∈ pre, e.stage.choices = List.replicate e.stage.choices.length [])
    (emptyTail : ∀ i, ∀ e ∈ tail i, e.stage.choices = List.replicate e.stage.choices.length [])
    (termBits : ∀ i, (term i).stage.choices = List.ofFn (workerTapes o w i))
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (A).plan cap (w := w))
    (bounds : Online.Run.ControlBounds (A).plan small (w := w))
    (arityEq : arity (A).catalog = L.shape.arity) (baseEq : (pub 2).val = L.base) (fit : levelStart L 0 < 2^w)
    (preFits : loc.first B+pre.length < total) (endFits : loc.finish B ≤ total)
    (lengths : ∀ i, loc.first B+pre.length+1+(tail i).length = loc.finish B)
    (room : total ≤ directoryRows L) (agree : Agree (levelStart L 0 ≤ ·) raw m)
    (ready : Boundary resident pub (levelWords L : Word w) total (loc.first B) past X m)
    (install : ∀ mid : Memory w, Agree (levelStart L 0 ≤ ·) (SourceOnline.post raw pre) mid →
      Workspace.Installed (arity (A).catalog) (pub 2) mid → mid (pt).tag.val = tag →
      (mid (pt).ordinal.val).val = loc.first B+pre.length → (mid (pt).rows.val).val = total →
      mid ((pt).directory-1).val = (levelWords L : Word w) → Nonempty (SelectorSite o L pub cap small mid))
    (stored : ∀ i, resident (past++[level o encode i]) (p.next i) (SourceOnline.post (term i).output (tail i)))
    (transfer : ∀ i u v, Agree (levelStart L 0 ≤ ·) u v →
      resident (past++[level o encode i]) (p.next i) u → resident (past++[level o encode i]) (p.next i) v)
    (charges : ∀ i, groupCost (A) pre + groupCost (A) [term i] + groupCost (A) (tail i) ≤ rate) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small rate loc o encode past m) := by
  classical
  obtain ⟨before,agree',bank,tag',ord,rows,stride,charge₀⟩ := deterministicGroup first emptyPre clock bounds
    arityEq baseEq fit preFits.le room agree ready.bank ready.tag ready.ordinalValue ready.totalValue ready.stride
  let site := (install before.segment.memory agree' bank tag' ord rows stride).some
  have live : before.segment.memory (pt).ordinal.val < before.segment.memory (pt).rows.val :=
    Fin.lt_def.mpr (by rw [ord,rows]; exact preFits)
  have inside : (before.segment.memory (pt).ordinal.val).val < directoryRows L := ord ▸ preFits.trans_le room
  let selected := site.interval big bounds arityEq baseEq fit bank tag' live inside
  have mid i := selectorGroupPost selected i (term i) (middle i)
    (by rw [termBits]; exact site.interval_bits big bounds arityEq baseEq fit bank tag' live inside i)
    bounds arityEq baseEq fit preFits room agree' bank tag' ord rows stride
  have doneTail (i : p.step.Choice) : ∃ out : QuietInterval (A) pub cap small (some 0) (selected.cut.part i).memory,
      Boundary resident pub (levelWords L : Word w) total (loc.finish B) (past++[level o encode i])
        (p.next i) out.segment.memory ∧ RAMBuckets.cost Report.probes out.source.logs ≤ groupCost (A) (tail i) := by
    obtain ⟨data,inst,tag₂,ord₂,total₂,stride₂,_⟩ := mid i
    obtain ⟨out,next,_,charge⟩ := boundary_of_group (last i) (emptyTail i) clock bounds arityEq baseEq fit
      ((lengths i).le.trans endFits) room data inst tag₂ ord₂ total₂ stride₂ (stored i) (transfer i)
    exact ⟨out,lengths i ▸ next,charge⟩
  choose after next charge₂ using doneTail
  refine ⟨PassRun.ofIntervals before selected after (fun i => ?_) next⟩
  have charge₁ := (mid i).2.2.2.2.2.2
  exact (Nat.add_le_add (Nat.add_le_add charge₀ charge₁) (charge₂ i)).trans (charges i)

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPassCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The initial, selector and final ordinals of a refresh pass -/

namespace OAI
namespace Computability
namespace VPVNP

set_option quotPrecheck false

namespace CompressorRecords.RefreshPass

open BurstRAM Compression DescriptorSpace BlockPlanner PassTimeline

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}
variable (B : S.Templates) (t : ℕ)
local notation "loc" => Located.mk (steps := S.steps) t .refresh
local notation "scr" => BlockProgram.script B

theorem first_eq : (loc).first B =
    (scr).initial.length + t * (scr).block.length + (RefreshHeaders.window B).before.length := by
  change _ = _ + (BlockGroups.refresh B 0).before.length
  rw [BlockGroups.refresh_offset]
  change _ = _ + (((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length + 0)
  rw [Nat.add_zero]
  rfl

theorem finish_eq : (loc).finish B = (scr).initial.length + (t + 1) * (scr).block.length := by
  change (scr).initial.length + t * (scr).block.length +
    ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length +
    (BlockProgram.refresh B).length = _
  have h : (scr).block.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length +
      (BlockProgram.refresh B).length := List.length_append ..
  rw [Nat.add_mul, one_mul]
  omega

theorem finish_le_total (base positions blocks : ℕ) (ht : t < blocks) :
    (loc).finish B ≤ directoryRows (BlockProgram.layout B base positions blocks) := by
  rw [finish_eq, BlockProgram.directory_rows,(scr).calendar_total]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _

end CompressorRecords.RefreshPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshSelectorMount
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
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
local notation "sh" => RefreshBlockPlan.shape B
local notation "scr" => BlockProgram.script B
local notation "base" => pub 2

/-- The header and preparation occupy exactly the ordinals preceding the fixed
term worker in a full repeated block. -/
theorem before_offset {small : ℕ} {m : Memory w} {hs ds : List (SourceOnline.Packet scr w)}
    (h : RefreshBefore.Before B f hf base positions blocks t X small m hs ds) :
    (RefreshHeaders.window B).before.length+(hs++ds).length = (BlockIndex.blockRefresh B).index.val := by
  have counts := congrArg List.length h.phases
  simp only [List.length_map,List.length_append,Window.indices,List.length_ofFn] at counts
  have headers : (RefreshHeaders.window B).before.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length := by
    change (BlockGroups.refresh B 0).before.length = _
    rw [BlockGroups.refresh_offset]
    rfl
  have dataLen : (RefreshPrepare.stages B).length = 3+(sh).ties := by
    simp [RefreshPrepare.stages]; omega
  have hk : hs.length+ds.length = 3+(RefreshPrepare.stages B).length := by
    simpa only [BlockHeaderPlan.substep_length] using counts
  rw [headers,BlockIndex.block_refresh_offset,List.length_append,hk,dataLen]
  omega

end CompressorRecords.RefreshSelector

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPassSegments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected refresh in the physical pass calendar

The concrete header and demand packets fix one common prefix. The incoming
graph and the selected payload history are transferred to the returning
memory, with the cost charged to the fixed catalog over all visited rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshPass

open BurstRAM Compression DescriptorSpace BlockPlanner PassTimeline Schedule SourceTransport
open PairSimulation.LocalHistory PairSimulation.TraversalRoles ScheduledTrace
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {g w : ℕ}
variable (pub : Fin 11 → Word w) (positions blocks t n : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
local notation "script" => BlockProgram.script B
local notation "L" => BlockProgram.layout B (pub 2).val positions blocks
local notation "loc" => (⟨t, .refresh⟩ : Located S.steps)
local notation "o" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "pass" => Refresh.dyadicRefreshPass X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
  (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2
local notation "Choice" => (pass).step.Choice
local notation "cur" => Script.levelsPerBlock script * t + S.steps
local notation "total" => directoryRows L
local notation "pkt" => SourceOnline.Packet script w

variable (initial : TaggedLayer) (initialFrame : Fin 8 → Word w)
local notation "resident" =>
  CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame

private theorem next_slots (size : X.positions ≤ positions)
    (encode : Choice → List Bool) (c : Choice) :
    IncidenceDirectory.slotCount ((pass).next c) ≤ slotCapacity L := by
  let v := ScheduledTrace.level o encode c
  have slots : v.outputSlots = IncidenceDirectory.slotCount (v.pass.next v.term) := by
    rw [SelectedLevel.outputSlots, SelectedLevel.outputSites, State.positions, Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv _), Fintype.card_fin]
  change IncidenceDirectory.slotCount (v.pass.next v.term) ≤ positions * slotDegree S
  rw [← slots]
  exact v.outputSlots_le.trans (Nat.mul_le_mul_right _ size)

/-- Consume the actual common preparation and the verified raw suffix
returned for each selected term. The output retains the current graph and
every previous parser payload in the physical live memory. -/
theorem ofSources {small cap : ℕ} (shrinking : Fin S.steps → ℕ)
    (m : Memory w) (past : List (SelectedLevel B f hf)) (encode : Choice → List Bool)
    (ready : Boundary resident pub (levelWords L : Word w) total ((loc).first B) past X m)
    (ht : t < blocks) (depth : past.length = cur)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w)
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (script).plan cap (w := w))
    (bounds : Online.Run.ControlBounds (script).plan small (w := w))
    (hs ds : List pkt) (term : Choice → pkt) (tail : Choice → List pkt)
    (src : RefreshEmit.Sources B f hf (pub 2) positions blocks t small n initial initialFrame
      past X encode m hs ds term tail)
    (termCap : ℕ)
    (width : SelectedTermWorker.fitConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (fuel : TermWorker.budget B.refresh (RefreshBlockPlan.shape B).ties
      ((RefreshBlockPlan.shape B).ports * (RefreshBlockPlan.shape B).dH) w X.maxWireWidth ≤ termCap)
    (scanClock : SourceOnline.scanCap script (max 64 termCap) ≤ small) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small
      (nativePassRate script (commonRawRate shrinking (RefreshEmit.rawRate B)) * positions)
      loc o encode past m) := by
  have selector : (loc).first B + (hs ++ ds).length =
      (script).initial.length + t * (script).block.length +
        (BlockIndex.blockRefresh B).index.val := by
    rw [first_eq, Nat.add_assoc,
      RefreshSelector.before_offset B f hf pub positions blocks t X src.before]
  have endFit := finish_le_total B t (pub 2).val positions blocks ht
  have preFit : (loc).first B + (hs ++ ds).length < total := by
    rw [selector]
    have inBlock : (BlockIndex.blockRefresh B).index.val < (script).block.length :=
      (BlockIndex.blockRefresh B).index.isLt
    apply lt_of_lt_of_le _ endFit
    rw [finish_eq, Nat.add_mul, one_mul]
    change _ < (script).initial.length + (t * (script).block.length + (script).block.length)
    omega
  have dataStart : levelStart L 0 < 2 ^ w := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  apply PassRun.ofInstalledPacketGroups (hs ++ ds) term tail src.first src.middle src.last
    src.before.quiet src.emptyTail src.termBits clock big bounds rfl rfl dataStart preFit endFit
    src.lengths le_rfl (fun _ _ => rfl) ready
  · intro mid agree _ htag ord rows stride
    exact RefreshSelector.mountBefore B f hf pub positions blocks t X termCap small cap m hs ds
      src.before ht size fit width fuel scanClock clock mid agree htag (ord.trans selector)
      rows stride
  · exact src.stored
  · intro c u v agree h
    have nextIndex : (past ++ [level o encode c]).length < (L).levels := by
      simpa only [List.length_append, List.length_singleton, depth, Nat.add_assoc] using
        src.before.newLive
    exact DetailedResident.transfer h nextIndex fit (by change 14 ≤ 54; decide)
      (next_slots B f hf pub positions blocks X size encode c) agree
  · intro c
    exact passCharges_le B X loc shrinking (RefreshEmit.rawRate B) positions size
      (hs ++ ds) (term c) (tail c) (src.lengths c) (RefreshEmit.raw_le B X (src.rawCharge c))

end CompressorRecords.RefreshPass

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPassRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing every native packet of the refresh pass -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshPass

open BurstRAM Compression DescriptorSpace BlockPlanner PassTimeline Schedule SourceTransport
open PairSimulation.LocalHistory PairSimulation.TraversalRoles ScheduledTrace
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {g w : ℕ}
variable (pub : Fin 11 → Word w) (positions blocks t n : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
local notation "script" => BlockProgram.script B
local notation "L" => BlockProgram.layout B (pub 2).val positions blocks
local notation "loc" => (⟨t, .refresh⟩ : Located S.steps)
local notation "o" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "pass" => Refresh.dyadicRefreshPass X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh S.port_order S.degree_bounds.2
  (f ∘ Sum.inr) ((B.solution_iff f).mp hf).2
local notation "Choice" => (pass).step.Choice
local notation "pt" => Workspace.ports (arity (Script.catalog script)) (pub 2)
local notation "cur" => Script.levelsPerBlock script * t + S.steps
local notation "total" => directoryRows L

variable (initial : TaggedLayer) (initialFrame : Fin 8 → Word w)
local notation "resident" =>
  CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame
local notation "shape" => RefreshBlockPlan.shape B
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent

/-- Execute the common header and demand workers, the selected term worker,
and all succeeding copy and publication workers in the scheduled refresh. -/
theorem realize (termCap cap small : ℕ) (shrinking : Fin S.steps → ℕ)
    (encode : Choice → List Bool) (past : List (SelectedLevel B f hf)) (m : Memory w)
    (ht : t < blocks) (depth : past.length = cur)
    (size : X.positions ≤ positions) (room : endAddress L < 2 ^ w)
    (clock : small ≤ cap) (big : Online.Run.ControlBounds (script).plan cap (w := w))
    (little : Online.Run.ControlBounds (script).plan small (w := w))
    (ready : Boundary resident pub (levelWords L : Word w) total ((loc).first B) past X m)
    (headerClock : SourceOnline.scanCap script
      (ScheduledRates.headerCap (BlockProgram.geometry B) role) ≤ small)
    (termClock : SourceOnline.scanCap script (max 64 termCap) ≤ small)
    (sitesWord : X.positions < 2 ^ w) (degreeWord : slotDegree S < 2 ^ w)
    (portWidth : 2 ^ S.portExponent * X.maxWireWidth < 2 ^ w)
    (selectorWidth : SelectedTermWorker.fitConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (nativeWidth : PrefixLevelScale.refreshConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (fuel : TermWorker.budget B.refresh (shape).ties ((shape).ports * (shape).dH)
      w X.maxWireWidth ≤ termCap)
    (positive : 0 < termCap) (outputWidth : ∀ c : Choice, ((pass).next c).maxWireWidth < 2 ^ w) :
    Nonempty (PassRun resident pub (levelWords L : Word w) total cap small
      (nativePassRate script (commonRawRate shrinking (RefreshEmit.rawRate B)) * positions)
      loc o encode past m) := by
  have rows : m (pt).rows.val = (total : Word w) := Fin.ext (ready.totalValue.trans
    (Nat.mod_eq_of_lt (ready.totalValue ▸ (m (pt).rows.val).isLt)).symm)
  obtain ⟨hs, ds, term, tail, src⟩ := RefreshEmit.build B f hf (pub 2) positions blocks t small n
    initial initialFrame past X encode m termCap depth ht size room rows ready.stride
    headerClock termClock sitesWord degreeWord portWidth nativeWidth outputWidth fuel positive
    ready.stored
  exact ofSources B f hf pub positions blocks t n X initial initialFrame shrinking m past encode
    ready ht depth size room clock big little hs ds term tail src termCap selectorWidth
    fuel termClock

end CompressorRecords.RefreshPass

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledPassCases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two concrete source constructors of the descriptor calendar

The semantic origin fixes the input graph and the precise shrinking index
or refresh pass. Equality with the physical window index identifies the
native worker in the finite script. The remaining bounds are available for
the input graph and every immediate selected successor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace
open Compression PassTimeline
attribute [local irreducible] BlockProgram.script

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
variable {w cap small rate total T P M : ℕ} {pub : Fin 11 → BurstRAM.Word w} {pitch : BurstRAM.Word w}
variable {resident : Resident B f hf w}

/-- These two local constructors suffice for the actual iterated program.
Only valid shrinking indices occur, and the identity cast of the lane count
makes the shrinking input exactly the packing state expected by its worker. -/
theorem locatedRuns_of_passes
    (shrink : ∀ (i : Fin S.steps) (g t : ℕ) (X : State (S.degreeExponent i.castSucc)
      (packingLaneBits (S.degreeExponent i.castSucc) g)),
      EmitAt resident pub pitch total cap small rate T P M (PassOrigin.shrink i rfl X) ⟨t,.shrink i⟩)
    (refresh : ∀ (g t : ℕ) (X : State S.portExponent (S.portExponent+g)),
      EmitAt resident pub pitch total cap small rate T P M (PassOrigin.refresh X) ⟨t,.refresh⟩) :
    LocatedRuns resident pub pitch total cap small rate T P M := by
  intro a g b n X p o encode loc past m hphase
  obtain ⟨t,s⟩ := loc
  cases o with
  | shrink i h Y =>
    subst h
    cases s with
    | shrink j =>
      have eq : i = j := Fin.ext (ExecutionCalendar.Phase.shrink.inj hphase)
      subst j
      exact shrink i _ t _ encode past m
    | refresh => contradiction
  | refresh Y =>
    cases s with
    | shrink i => contradiction
    | refresh => exact refresh _ t Y encode past m

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshEmitter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A uniform native refresh emitter for the advised field

One input-length threshold suffices for every current graph, its true
partial history, every term, the coefficient interpretation, and the live
memory. The incoming and all selected outgoing widths satisfy the bounds
carried by the iterated compression. The emitted pass charges the actual
compiled refresh worker rate.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshPass

open Compression BlockPlanner DescriptorSpace Schedule CursorBounds Filter
open BurstRAM PairSimulation.TraversalRoles PairSimulation.LocalHistory ScheduledTrace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

set_option maxHeartbeats 1400000 in
-- The port-motif choice and the scheduled pass share a dependent finite index.
theorem eventually_emitAt_capacity (factor : ℕ) (hb : 1 ≤ factor) : ∀ᶠ n : ℕ in atTop,
    ∀ positions ≤ initialPositions factor n, ∀ {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
      {g : ℕ} (X : State S.portExponent (S.portExponent + g))
      (pub : Fin 11 → Word (wordBits factor n)) (blocks round cap : ℕ)
      (shrinking : Fin S.steps → ℕ) (initial : TaggedLayer)
      (initialFrame : Fin 8 → Word (wordBits factor n)),
      let A := BlockProgram.script B
      let L := BlockProgram.layout B (pub 2).val positions blocks
      let small := BlockClock.small B factor n
      let rate := nativePassRate A (commonRawRate shrinking (RefreshEmit.rawRate B)) * positions
      let resident :=
        CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame
      endAddress L < 2 ^ (wordBits factor n) → small ≤ cap →
      Online.Run.ControlBounds A.plan small (w := wordBits factor n) →
      EmitAt resident pub (levelWords L : Word (wordBits factor n)) (directoryRows L)
        cap small rate blocks positions n (PassOrigin.refresh X) ⟨round,.refresh⟩ := by
  have sizes := CursorRAM.eventual_word_room factor hb (CursorRAM.bounded_positions factor)
  have degrees := CursorRAM.eventual_word_room factor hb (PolynomiallyBounded.const (slotDegree S))
  have widths := CursorRAM.eventual_word_room factor hb
    ((PolynomiallyBounded.const (2 ^ S.portExponent)).mul PolynomiallyBounded.id)
  filter_upwards [sizes,degrees,widths,CanonicalWorker.eventually_fit B factor hb,
    PrefixLevelScale.eventually_refresh B factor hb] with n hpos hdeg hport hterm hnat
  intro positions available R _ f hf g X pub blocks round cap shrinking initial initialFrame A L small rate
    resident room clock little encode past m live index size width outputs ready
  let w := wordBits factor n
  let o := PassOrigin.refresh (B := B) (f := f) (hf := hf) X
  let termCap := SelectedTermWorker.clock B w
  let first := defaultSelection o
  have nativeFit := hnat R f hf X first width (outputs first).2
  have positive : 0 < termCap := by
    change 0 < (SelectedTerms.stepConstant B + 7) * (2 * w + 1)
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have big : Online.Run.ControlBounds A.plan cap (w := w) :=
    ⟨little.tags,little.calendar.trans clock,little.launch.trans clock⟩
  have depth : past.length = A.levelsPerBlock * round + S.steps := by
    rw [show A.levelsPerBlock = S.steps + 1 from rfl]
    simpa only [PassTimeline.Located.depth,Nat.mul_comm round] using index
  have fixed := BlockClock.fixed B factor n
  exact realize B f hf pub positions blocks round n X initial initialFrame termCap cap small
    shrinking encode past m live depth size room clock big little ready fixed.2.2.1
    (BlockClock.dynamic B factor n).2 ((size.trans available).trans_lt hpos) hdeg
    ((Nat.mul_le_mul_left (2 ^ S.portExponent) width).trans_lt hport)
    (hterm o (size.trans available) width).2.1 nativeFit.1 nativeFit.2.1 positive
    (fun c ↦ (hnat R f hf X c width (outputs c).2).2.2)

end CompressorRecords.RefreshPass

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running every shrinking visit from the common native selection state

At each reachable level the deterministic prefix leads to one fixed term
input memory. For any admitted selection the following native packet and all
of its deterministic continuations build and publish the actual output graph.
The full suffix has exactly the length prescribed by this script's window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledRun

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open ShrinkOutput
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable (start positions blocks round : ℕ) (live : round < blocks)

variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
variable {g w : ℕ} (X : GreedyArena.ShrinkingState (a i) g) (base : Word w) (m : Memory w)
variable (fuel cap : ℕ)
local notation "src" => old B i (Fin.val base) positions blocks round live
local notation "L" => BlockProgram.layout B (Fin.val base) positions blocks
local notation "inc" => packedIncidence L w src (DemandRAM.oldCount X)

/-- Every real column used by a pass lies in the descriptor data suffix. -/
theorem column_lower (sites : X.positions ≤ positions) (room : endAddress L < 2^w) (c : Fin 6) :
    levelStart L 0 ≤ ((inc).column c).val := by
  have positionsEq : Fintype.card X.Base*2^(packingLaneBits (a i) g) = X.positions := by
    simp only [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  have deg : 2^(a i) ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j)
      (Finset.mem_univ i.castSucc)).trans (le_max_right ..)
  have size : DemandRAM.oldCount X ≤ slotCapacity L := by
    change Fintype.card X.Base*2^(packingLaneBits (a i) g)*2^(a i) ≤ positions*slotDegree S
    rw [positionsEq]; exact Nat.mul_le_mul sites deg
  have endFit := packed_incidence_room L room src size
  have mul := Nat.mul_le_mul_right (DemandRAM.oldCount X) c.isLt.le
  have address : incidenceBase L src (DemandRAM.oldCount X) c < 2^w :=
    (Nat.add_le_add_left mul _).trans_lt endFit
  rw [packed_column]
  change levelStart L 0 ≤ incidenceBase L src (DemandRAM.oldCount X) c % 2^w
  rw [Nat.mod_eq_of_lt address]
  exact (levelStart_mono L (Nat.zero_le _)).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPassRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running the native shrinking pass from a reachable graph -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledRun

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace SourceOnline
open PairSimulation.LocalHistory PairSimulation.TraversalRows PairSimulation.TraversalRoles
open ShrinkOutput ScheduledTrace PassTimeline Schedule
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
  (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
  {g w : ℕ} (X : GreedyArena.ShrinkingState (a i) g) (pub : Fin 11 → Word w)
  (positions blocks round n : ℕ) (live : round < blocks)
  (initial : TaggedLayer) (initialFrame : Fin 8 → Word w)
  (fuel cap small refreshRate : ℕ) (past : List (SelectedLevel B f hf)) (m : Memory w)
  (encode : SelectedScore.Selection B X → List Bool)
set_option quotPrecheck false
local notation "base" => pub 2
local notation "layout" => BlockProgram.layout B (Fin.val (pub 2)) positions blocks
local notation "script" => BlockProgram.script B
local notation "loc" => (⟨round, .shrink i⟩ : Located S.steps)
local notation "o" => (PassOrigin.shrink i rfl X : PassOrigin B f hf (B.shrinkPassAt f hf i rfl X))
local notation "src" => old B i (Fin.val (pub 2)) positions blocks round live
local notation "dst" => next B i (Fin.val (pub 2)) positions blocks round live
local notation "inc" => packedIncidence layout w src (DemandRAM.oldCount X)
local notation "begin" => tableBase layout src (0 : Fin 6)
local notation "total" => directoryRows layout
local notation "resident" =>
  CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame
local notation "rawRate" => commonRawRate (fixedRate B) refreshRate
local notation "rate" => nativePassRate (BlockProgram.script B) rawRate * positions
local notation "pt" => Workspace.ports (arity (BlockProgram.script B).catalog) (pub 2)

set_option maxHeartbeats 900000 in
-- Checking the ten packet families also checks their dependent native run certificates.
/-- Run the true geometry, selection, incidence and publication workers at each admitted term. -/
theorem realize (common : ShrinkCurrentBranch.Common B f hf i X (Fin.val (pub 2))
      positions blocks src dst m fuel)
    (fits : ShrinkBranch.PrefixFits B X inc begin (10 : Word w) fuel)
    (index : past.length = (src).val) (size : X.positions ≤ positions)
    (room : endAddress layout < 2 ^ w) (arith : TableArithmetic B i X w)
    (width : SelectedTermWorker.fitConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (h₁ : ShrinkHeaderGreedyPackets.clock B i ≤ small)
    (h₂ : scanCap script (ShrinkBundlePackets.maxFuel B i) ≤ small)
    (h₃ : scanCap script fuel ≤ small) (h₄ : scanCap script 95 ≤ small)
    (clock : small ≤ cap) (large : Online.Run.ControlBounds (script).plan cap (w := w))
    (little : Online.Run.ControlBounds (script).plan small (w := w))
    (ready : ScheduledTrace.Boundary resident pub (levelWords layout : Word w)
      total ((loc).first B) past X m) :
    Nonempty (ScheduledTrace.PassRun resident pub (levelWords layout : Word w) total cap small rate
      loc o encode past m) := by
  have current : CurrentGraph.Current layout (src).val X n m := index ▸ ready.stored.1.2.1
  have headLow := column_lower B i positions blocks round live X base size room
  have rows : m (pt).rows.val = (total : Word w) := Fin.ext (ready.totalValue.trans
    (Nat.mod_eq_of_lt (ready.totalValue ▸ (m (pt).rows.val).isLt)).symm)
  have build (s : SelectedScore.Selection B X) :=
    run B i positions blocks round live f hf X base m fuel small common s (encode s) fits
      current.heads headLow size room rows ready.stride arith h₁ h₂ h₃ h₄
  choose pre marker geom p₅ p₆ p₇ p₈ ms tail tables result using build
  exact ofSources B f hf i X pub positions blocks round n live initial initialFrame fuel cap small
    refreshRate past m encode common fits index size room width clock large little ready pre marker
    geom p₅ p₆ p₇ p₈ ms tail tables result

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkEmitter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common eventual shrinking emitter for every advised field

The arithmetic fitting threshold is selected before the old graph, model,
history, base address and branch. The resident supplies its native graph
representation. The single descriptor workspace bound covers the concrete
tables of every selected substep at this length.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ShrinkScheduledRun

open Compression BlockPlanner DescriptorSpace Schedule CursorBounds Filter
open BurstRAM PairSimulation.TraversalRoles PairSimulation.LocalHistory ScheduledTrace
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

set_option maxHeartbeats 1800000 in
-- The proof specializes the worker and table bounds at each dependent pass input.
set_option maxRecDepth 6000 in
theorem eventually_emitAt_capacity (factor : ℕ) (hb : 1 ≤ factor) : ∀ᶠ n : ℕ in atTop,
    ∀ positions ≤ initialPositions factor n, ∀ {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
      (i : Fin S.steps) {g : ℕ} (X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g)
      (pub : Fin 11 → Word (wordBits factor n)) (blocks round cap refreshRate : ℕ)
      (initial : TaggedLayer) (initialFrame : Fin 8 → Word (wordBits factor n)),
      let A := BlockProgram.script B
      let L := BlockProgram.layout B (pub 2).val positions blocks
      let small := BlockClock.small B factor n
      let rate := nativePassRate A (commonRawRate (fixedRate B) refreshRate) * positions
      let resident :=
        CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame
      endAddress L < 2 ^ (wordBits factor n) → small ≤ cap →
      Online.Run.ControlBounds A.plan small (w := wordBits factor n) →
      EmitAt resident pub (levelWords L : Word (wordBits factor n)) (directoryRows L) cap small rate
        blocks positions n
        (PassOrigin.shrink i rfl X) ⟨round, .shrink i⟩ := by
  filter_upwards [ShrinkCurrentBranch.eventually_build_at B factor hb,
    CanonicalWorker.eventually_fit B factor hb,
    ShrinkOutput.eventually_tableArithmetic B factor hb] with n build fitted arith
  intro positions available R _ f hf i g X pub blocks round cap refreshRate initial initialFrame A L
    small rate resident room clock little encode past m live index size width _ ready
  let src := old B i (pub 2).val positions blocks round live
  let dst := next B i (pub 2).val positions blocks round live
  let fuel := ShrinkBranch.prefixClock B factor n
  let o := (PassOrigin.shrink i rfl X : PassOrigin B f hf (B.shrinkPassAt f hf i rfl X))
  have ix : past.length = src.val := by
    simpa only [src, old, PassTimeline.Located.depth, Nat.mul_comm round] using index
  have current : CurrentGraph.Current L src.val X n m := ix ▸ ready.stored.1.2.1
  obtain ⟨prefixFit, ⟨common⟩⟩ := build positions available f hf i X size width
    (pub 2).val blocks src dst m fuel current rfl room le_rfl
  have large : Online.Run.ControlBounds A.plan cap (w := wordBits factor n) :=
    ⟨little.tags, little.calendar.trans clock, little.launch.trans clock⟩
  have hfuel := (BlockClock.dynamic B factor n).1
  obtain ⟨fixed, _, _, dense⟩ := BlockClock.fixed B factor n
  exact realize B f hf i X pub positions blocks round n live initial initialFrame
    fuel cap small refreshRate past m encode common prefixFit ix size room
    (arith i X (size.trans available) width) (fitted o (size.trans available) width).2.1
    ((BlockClock.start B factor n (pub 2).val positions blocks).2 i) (dense i) hfuel fixed clock
    large little ready

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorNativeLocatedRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete two-case descriptor compiler at a common length

The finite calendar always selects either its specific shrinking worker or
the expander refresh worker. Both act on the actual selected graph and its
previously published records. The shared cost coefficient depends only on
the fixed templates. The threshold precedes the coefficient algebra,
workspace contents, selected graph and term choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ScheduledTrace

open Compression BurstRAM DescriptorSpace CursorBounds PairSimulation.TraversalRoles Filter
open scoped Fin.CommRing

universe u v

variable {k : Type u} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout BlockClock.small

/-- Above one length threshold, the actual selected pass runs in its allocated window over any coefficient ring. -/
theorem eventually_locatedRuns_at_oai (factor : ℕ) (hb : 1 ≤ factor) : ∀ᶠ n : ℕ in atTop,
    ∀ pos ≤ initialPositions factor n, ∀ {R : Type v} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)
      (pub : Fin 11 → Word (wordBits factor n)) (blocks cap : ℕ) (initial : TaggedLayer)
      (frame : Fin 8 → Word (wordBits factor n)),
      let L := BlockProgram.layout B (pub 2).val pos blocks
      let small := BlockClock.small B factor n
      let A := BlockProgram.script B
      endAddress L < 2^wordBits factor n → small ≤ cap →
      Schedule.Online.Run.ControlBounds A.plan small (w := wordBits factor n) →
      LocatedRuns (CompiledResident.resident B f hf (pub 2) pos blocks n initial frame) pub (levelWords L)
        (directoryRows L) cap small (nativePassRate A (descriptorRate B)*pos) blocks pos n := by
  filter_upwards [ShrinkScheduledRun.eventually_emitAt_capacity.{u,v} B factor hb,RefreshPass.eventually_emitAt_capacity.{u,v} B factor hb]
    with n shrink refresh
  intro pos available R inst f hf pub blocks cap initial frame L small A room clock control
  apply locatedRuns_of_passes
  · intro i g t X
    exact shrink pos available f hf i X pub blocks t cap (RefreshEmit.rawRate B) initial frame room clock control
  · intro g t X
    exact refresh pos available f hf X pub blocks t cap (ShrinkScheduledRun.fixedRate B) initial frame room clock control

end CompressorRecords.ScheduledTrace

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u, v} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.eventually_locatedRuns_at_oai.{u, v} := @OAI.Computability.VPVNP.CompressorRecords.ScheduledTrace.eventually_locatedRuns_at_oai.{u, v}
