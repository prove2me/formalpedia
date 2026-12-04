-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:31:58.204507+00:00
-- url     : https://prove2.me/submissions/c840fdc1-99cb-45d7-96bf-8565d8b269c1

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
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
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
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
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
import Definitions.hex_61.hex_fe.Def_OAIQ684E009
import Definitions.hex_81.hex_88.Def_OAIQ684E012
import Theorems.hex_88.hex_fb.Thm_OAI_Computability_VPVNP_PairSimulation_LocalHistory_selectedSite_length_le

section
-- module Solutions.OAIQ684.VPVNP_Compression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterating the wire energy estimate

Equation (7.4) of *VP and VNP differ over every field* follows from the
energy estimate for one block and the geometric decrease in the number of
positions. The bound below gives the constant multiplying the initial
position count explicitly.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open scoped BigOperators

/-- With positive wire masses of total one, the energy controls total width. -/
theorem widthSum_le_sqrtEnergy {Wire : Type*} [Fintype Wire]
    (width mass : Wire → ℝ) (hpos : ∀ e, 0 < mass e) (htotal : ∑ e, mass e = 1) :
    ∑ e, width e ≤ Real.sqrt (∑ e, width e ^ 2 / mass e) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ width (fun i _ => hpos i)
  simpa only [htotal, div_one] using h

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree and lane states of the compressor

A state retains the actual slots, their binary displacements and the width
of every individual wire. A substep specifies one such output per admitted
term of its local tensor identity. These types let Section 7.4 compose the
shrinking and degree-refresh identities even when the next topology depends
on all term choices made so far.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open NetworkKernel

variable {a b g n : ℕ}

namespace State

theorem energy_nonneg (X : State a g) : 0 ≤ X.energy := by unfold energy; positivity

theorem totalWidth_le_sqrt (X : State a g) : (X.totalWidth : ℝ) ≤ Real.sqrt X.energy := by
  let m := 1 / ((X.positions : ℝ) * (2 ^ a : ℕ))
  have hm : 0 < m := by dsimp [m]; positivity [X.positions_pos]
  have hsum : ∑ _e : (X.Base × Fin (2 ^ a)) × BitWord g, m = 1 := by
    have hc : Fintype.card ((X.Base × Fin (2 ^ a)) × BitWord g) = X.positions * 2 ^ a := by
      simp only [positions, Fintype.card_prod, Fintype.card_fin]
      ac_rfl
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_mul]
    exact mul_one_div_cancel (mul_pos (Nat.cast_pos.mpr X.positions_pos)
      (Nat.cast_pos.mpr (Nat.two_pow_pos a))).ne'
  simpa only [totalWidth, Nat.cast_sum, energy] using
    widthSum_le_sqrtEnergy (fun e => (X.width e : ℝ)) (fun _ => m) (fun _ => hm) hsum

end State

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing one fixed compression block

Section 7.4 chooses the number of shrinking steps before their output
degrees. The refresh multiplier depends only on the common expander bound,
the expander degree and the fixed initial degree. Each subsequent power of
two can therefore be chosen large enough to represent the four supply masses,
and the last one can be an order of the common expander family.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open SpectralGeometry

variable {k : Type*} [Field k]

namespace BlockSchedule

variable (S : BlockSchedule k)

theorem positionFactor_gt_two : 2 < S.positionFactor := by
  let i : Fin S.steps := ⟨0, S.steps_pos⟩
  apply (two_lt_packingFactor (S.degreeExponent i.castSucc)).trans_le
  exact Finset.single_le_prod' (fun j _ ↦ (two_lt_packingFactor (S.degreeExponent j.castSucc)).le.trans'
    (by decide : 1 ≤ 2)) (Finset.mem_univ i)

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBlock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEntry _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.instFiniteEquationIndex _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing one block of scheduled compression

The shrinking steps are composed in their chosen order. Each step retains
its execution tree for every branch of the preceding exact kernel. The final
refresh restores the initial degree. The procedure consumes the sum of the
scheduled lane lengths, divides the number of positions by their packing
product, and multiplies the leading energy coefficient by the quarter-bound
factor of Section 7.4.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

variable {R : Type*} [CommSemiring R]

namespace BlockSchedule

variable {k : Type*} [Field k] (S : BlockSchedule k)

variable {R' : Type*} [CommSemiring R']

private theorem shrinkPrefix_error_congr (s : S.ShrinkProcedures R) (s' : S.ShrinkProcedures R')
    (hs : ∀ i, (s i).error = (s' i).error) (j : ℕ) (hj : j ≤ S.steps) :
    (S.shrinkPrefix s j hj).error = (S.shrinkPrefix s' j hj).error := by
  induction j with
  | zero =>
    rw [shrinkPrefix, shrinkPrefix]
    erw [Procedure.error_reindex]
  | succ j ih =>
    simp only [shrinkPrefix, Procedure.error_reindex, Procedure.seq, ih (Nat.le_of_succ_le hj), hs]

/-- When the constituent numerical bounds agree, the additive error of
the whole block agrees across coefficient rings and parameter assignments. -/
theorem assembleBlock_error_congr (s : S.ShrinkProcedures R) (s' : S.ShrinkProcedures R')
    (r : S.RefreshProcedure R) (r' : S.RefreshProcedure R')
    (hs : ∀ i, (s i).error = (s' i).error) (hr : r.error = r'.error) :
    (S.assembleBlock s r).error = (S.assembleBlock s' r').error := by
  unfold assembleBlock
  erw [Procedure.error_reindex, Procedure.error_reindex]
  simp only [Procedure.seq, Procedure.error_reindex, S.shrinkPrefix_error_congr s s' hs, hr]

end BlockSchedule
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.NetworkKernel.History.branchChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.History.stopChoice_exponents _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_output _root_.OAI.Computability.VPVNP.NetworkKernel.Step.reindexInput_term_output _root_.OAI.Computability.VPVNP.NetworkKernel.Term.pushChoice_exponents _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local histories of placed wire kernels

A term of (7.1) sends each complete old vertex to one new vertex. At a fixed
new vertex the recursive expansion visits precisely this placement fiber and
its local maps and fields. For a selected sequence of terms, Theorem 7.1 bounds
both the occurrence count and the largest field or individual map-entry degree
by exponentiating a constant per compressor block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace NetworkKernel

open scoped Classical

variable {k : Type*} {N Y : Network}

theorem Term.pushHistorySize_le (t : Term k N) (rec : t.output.Site → SiteRecords)
    (previous : N.Site → ℕ) {M : ℕ} (hM : 1 ≤ M) (hp : ∀ u, previous u ≤ M)
    (v : t.output.Site) : t.pushHistorySize rec previous v ≤
      ((rec v).count + Fintype.card (t.Preimage v)) * M := by
  rw [Nat.add_mul]
  apply Nat.add_le_add (Nat.le_mul_of_pos_right _ hM)
  calc
    _ ≤ ∑ _ : t.Preimage v, M := Finset.sum_le_sum fun u _ => hp u.val
    _ = _ := by simp

namespace TermChain

theorem le_peak (chain : TermChain k N Y) (W : ℕ) : W ≤ chain.peak W := by
  cases chain with
  | done => exact le_rfl
  | more => exact le_max_left _ _

theorem allRecordsLe_of_peak (chain : TermChain k N Y) {W B : ℕ} (h : chain.peak W ≤ B) :
    chain.AllRecordsLe B := by
  induction chain generalizing W with
  | done => trivial
  | more t rec tail ih =>
    have ht : tail.peak (largest rec) ≤ B := (le_max_right _ _).trans h
    have hl (v : t.output.Site) : (rec v).largest ≤ B :=
      (Finset.le_sup (f := fun u => (rec u).largest) (Finset.mem_univ v)).trans
        ((tail.le_peak _).trans ht)
    exact ⟨fun v f => ((rec v).width_le_largest f).trans (hl v),
      fun v j => ((rec v).degree_le_largest j).trans (hl v), ih ht⟩

/-- Iteration bounds both the number of operations at each final site and the
largest field or single-entry degree reached anywhere on the selected branch. -/
theorem growth {C W M : ℕ} (chain : TermChain k N Y) (hC : 1 ≤ C)
    (hb : chain.Bounded C W) (initial : N.Site → ℕ) (hM : 1 ≤ M) (hi : ∀ u, initial u ≤ M) :
    (∀ v, chain.occurrences initial v ≤ C ^ chain.length * M) ∧
    chain.peak W + 1 ≤ C ^ chain.length * (W + 1) := by
  induction chain generalizing W M with
  | done => simp [occurrences, length, peak, hi]
  | more t rec tail ih =>
    obtain ⟨hc, hw, ht⟩ := hb
    have hcM : 1 ≤ C * M := Nat.mul_le_mul hC hM
    have hp (v : t.output.Site) : t.pushHistorySize rec initial v ≤ C * M :=
      (t.pushHistorySize_le rec initial hM hi v).trans (Nat.mul_le_mul_right _ (hc v))
    obtain ⟨hcount, hpeak⟩ := ih ht _ hcM hp
    constructor
    · intro v
      simpa only [occurrences, length, pow_succ, Nat.mul_assoc] using hcount v
    · simp only [peak, length, ← max_add_add_right, max_le_iff, pow_succ, Nat.mul_assoc]
      constructor
      · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos hC) hC) |>.trans_eq (Nat.mul_assoc ..)
      · exact hpeak.trans (Nat.mul_le_mul_left _ hw)

/-- A block with at most `s` elementary substeps costs a fixed factor `C^s`.
The constant in Theorem 7.1 is uniform in the number of blocks and the branch. -/
theorem blockGrowth {C W s T : ℕ} (chain : TermChain k N Y) (hC : 1 ≤ C)
    (hb : chain.Bounded C W) (hlen : chain.length ≤ s * T) :
    (∀ v, chain.occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
      chain.peak W + 1 ≤ (C ^ s) ^ T * (W + 1) := by
  obtain ⟨hc, hw⟩ := chain.growth hC hb (fun _ => 1) (M := 1) le_rfl (fun _ => le_rfl)
  have hpow : C ^ chain.length ≤ (C ^ s) ^ T := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hC hlen
  exact ⟨fun v => (by simpa using hc v : _ ≤ C ^ chain.length).trans hpow,
    hw.trans (Nat.mul_le_mul_right _ hpow)⟩

end TermChain
end NetworkKernel

namespace Compression

open NetworkKernel
open scoped Classical

variable {a b g n : ℕ}

variable {R : Type*} [CommSemiring R] {X : State a g}

namespace StateExecution

omit [CommSemiring R] in
private theorem chain_input_mono {N Y : Network} (chain : TermChain R N Y) {C W W' : ℕ}
    (h : chain.Bounded C W) (hle : W ≤ W') : chain.Bounded C W' := by
  cases chain with
  | done => trivial
  | more t rec tail =>
    exact ⟨h.1, h.2.1.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hle)), h.2.2⟩

omit [CommSemiring R] in
private theorem cast_bounded {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) {C W : ℕ}
    (hb : chain.Bounded C W) : (h.symm ▸ chain : TermChain R N Z).Bounded C W := by
  cases h
  exact hb

theorem termChain_bounded (E : StateExecution R b n X) (rec : E.Records) {C : ℕ}
    (hb : E.Bounded C rec) (z : E.Choices) : (E.termChain rec z).Bounded C X.maxWireWidth := by
  induction E with
  | done => trivial
  | more p tail ih =>
    obtain ⟨hpass, htail⟩ := hb
    obtain ⟨hc, hw, hnext⟩ := hpass z.1
    exact ⟨hc, hw, cast_bounded (p.output_eq z.1) _
      (chain_input_mono _ (ih z.1 (rec.2 z.1) (htail z.1) z.2) hnext)⟩

omit [CommSemiring R] in
private theorem cast_peak {N Y Z : Network} (h : N = Y) (chain : TermChain R Y Z) (W : ℕ) :
    (h.symm ▸ chain : TermChain R N Z).peak W = chain.peak W := by cases h; rfl

/-- The maximum actual final arc width is among the quantities controlled by
this branch's peak, even when the terminal layout depends on all earlier choices. -/
theorem final_maxWireWidth_le_peak (E : StateExecution R b n X) (rec : E.Records) {C W : ℕ}
    (hb : E.Bounded C rec) (hw : X.maxWireWidth ≤ W) (z : E.Choices) :
    (E.finalState z).maxWireWidth ≤ (E.termChain rec z).peak W := by
  induction E generalizing W with
  | done => exact hw
  | more p tail ih =>
    have hh := ih z.1 (rec.2 z.1) (hb.2 z.1) (hb.1 z.1).2.2 z.2
    change _ ≤ max W (((p.output_eq z.1).symm ▸ (tail z.1).termChain (rec.2 z.1) z.2 :
      TermChain R (p.step.term z.1).output _).peak (TermChain.largest (rec.1 z.1)))
    rw [cast_peak (p.output_eq z.1)]
    exact hh.trans (le_max_right _ _)

/-- Theorem 7.1's local growth conclusion for a chosen branch of an execution
of `T` blocks, each containing at most `s` substeps with bounded local records. -/
theorem localHistory_bounds (E : StateExecution R b n X) (rec : E.Records) {C s T : ℕ}
    (hC : 1 ≤ C) (hb : E.Bounded C rec) (z : E.Choices)
    (hlen : (E.termChain rec z).length ≤ s * T) :
    (∀ v, (E.termChain rec z).occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
    (E.termChain rec z).peak X.maxWireWidth + 1 ≤ (C ^ s) ^ T * (X.maxWireWidth + 1) :=
  (E.termChain rec z).blockGrowth hC (E.termChain_bounded rec hb z) hlen

end StateExecution
end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowers
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.Procedure.error_reindex _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Repeating an exact compressor block

Theorem 7.1 of *VP and VNP differ over every field* repeats the same block
along every branch of its tensor expansion. For the energy estimate (7.4),
adding a fixed multiple of the squared position count to the energy makes
this quantity contract by a factor of four at each block.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ : ℕ} {μ : ℝ} (P : Procedure R a a k κ μ)

/-- Every final branch has the exact position count after `T` blocks. -/
theorem repeat_positions (g T n : ℕ) (h : n = T * k + g) (X : State a n) :
    ∀ z, X.positions = κ ^ T * ((P.repeatExecution g T n h X).finalState z).positions := by
  induction T generalizing n with
  | zero =>
    intro z
    exact (Procedure.id R a).positions g n (by simpa using h) X z
  | succ t ih =>
    let E := P.run (t * k + g) n (by rw [h, Nat.succ_mul]; omega) X
    exact E.forall_final_bind
      (fun z => P.repeatExecution g t (t * k + g) rfl (E.finalState z))
      (fun Y => X.positions = κ ^ (t + 1) * Y.positions) fun z y => by
        rw [P.positions _ _ _ X z, ih _ rfl (E.finalState z) y, pow_succ', Nat.mul_assoc]

private theorem denominator_pos (hκ : 2 < κ) : 0 < 1 - 4 / (κ : ℝ) ^ 2 := by
  have h : (2 : ℝ) < κ := by exact_mod_cast hκ
  have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg κ)).mpr h
  apply sub_pos.mpr
  apply (div_lt_iff₀ (sq_pos_of_pos (by positivity : (0 : ℝ) < κ))).mpr
  linarith only [hsq]

theorem potentialWeight_nonneg (hκ : 2 < κ) : 0 ≤ P.potentialWeight :=
  div_nonneg (mul_nonneg (by norm_num) P.error_nonneg) (denominator_pos hκ).le

private theorem balance (hκ : 2 < κ) :
    P.potentialWeight * ((κ : ℝ) ^ 2 - 4) = 4 * P.error * (κ : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < κ := by exact_mod_cast P.divisor_pos
  have h := div_mul_cancel₀ (4 * P.error) (denominator_pos hκ).ne'
  change P.potentialWeight * (1 - 4 / (κ : ℝ) ^ 2) = 4 * P.error at h
  rw [← h, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hpos.ne')]

/-- A single block contracts the energy plus the squared-position correction. -/
theorem potential_step (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g n : ℕ) (h : n = k + g)
    (X : State a n) (z : (P.run g n h X).Choices) :
    let Y := (P.run g n h X).finalState z
    4 * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
      X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 := by
  let Y := (P.run g n h X).finalState z
  have hpos : (X.positions : ℝ) = (κ : ℝ) * Y.positions := by exact_mod_cast P.positions g n h X z
  have hen : Y.energy ≤ μ * X.energy + P.error * (X.positions : ℝ) ^ 2 := P.energy g n h X z
  have hcoeff := mul_le_mul_of_nonneg_right hμ X.energy_nonneg
  change 4 * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤ _
  rw [hpos] at hen ⊢
  have hbal := congrArg (fun c : ℝ => c * (Y.positions : ℝ) ^ 2) (P.balance hκ)
  nlinarith only [hcoeff, hen, hbal]

/-- The scaled contracting quantity along the actual branch-dependent execution. -/
theorem repeat_scaled_potential (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g T n : ℕ) (h : n = T * k + g)
    (X : State a n) : ∀ z, let Y := (P.repeatExecution g T n h X).finalState z
      (4 : ℝ) ^ T * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
        X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 := by
  induction T generalizing n with
  | zero =>
    intro z
    let E := (Procedure.id R a).run g n (by simpa using h) X
    have hc : X.positions = (E.finalState z).positions := by
      simpa only [one_mul] using (Procedure.id R a).positions g n (by simpa using h) X z
    have he : (E.finalState z).energy ≤ X.energy := by
      have he := (Procedure.id R a).energy g n (by simpa using h) X z
      change (E.finalState z).energy ≤ 1 * X.energy + 0 * (X.positions : ℝ) ^ 2 at he
      simpa only [one_mul, zero_mul, add_zero] using he
    change (4 : ℝ) ^ 0 * ((E.finalState z).energy +
      P.potentialWeight * ((E.finalState z).positions : ℝ) ^ 2) ≤ _
    rw [pow_zero, one_mul, ← hc]
    exact add_le_add he le_rfl
  | succ t ih =>
    let E := P.run (t * k + g) n (by rw [h, Nat.succ_mul]; omega) X
    exact E.forall_final_bind
      (fun z => P.repeatExecution g t (t * k + g) rfl (E.finalState z))
      (fun Y => (4 : ℝ) ^ (t + 1) * (Y.energy + P.potentialWeight * (Y.positions : ℝ) ^ 2) ≤
        X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2) fun z y => by
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih _ rfl (E.finalState z) y) (by norm_num)).trans
          (P.potential_step hκ hμ _ _ _ X z)

/-- Equation (7.4), with the coefficient of the initial position count given
explicitly. The first inequality controls all final shared wire fields. -/
theorem repeat_totalWidth_le (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (g T n : ℕ) (h : n = T * k + g)
    (X : State a n) (z : (P.repeatExecution g T n h X).Choices) :
    let Y := (P.repeatExecution g T n h X).finalState z
    (Y.totalWidth : ℝ) ≤ √Y.energy ∧
      √Y.energy ≤ (√X.energy + √P.potentialWeight * X.positions) / (2 : ℝ) ^ T := by
  let Y := (P.repeatExecution g T n h X).finalState z
  refine ⟨Y.totalWidth_le_sqrt, ?_⟩
  have hstep := P.repeat_scaled_potential hκ hμ g T n h X z
  have hB := P.potentialWeight_nonneg hκ
  have hscale : (4 : ℝ) ^ T * Y.energy ≤ X.energy + P.potentialWeight * (X.positions : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hB (sq_nonneg _)))
      (by positivity : 0 ≤ (4 : ℝ) ^ T)).trans hstep
  have hsq : ((2 : ℝ) ^ T) ^ 2 = 4 ^ T := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ T)).mpr
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))).mp
  rw [mul_pow, Real.sq_sqrt Y.energy_nonneg, hsq, add_sq, mul_pow,
    Real.sq_sqrt X.energy_nonneg, Real.sq_sqrt hB]
  linarith only [hscale, mul_nonneg (Real.sqrt_nonneg X.energy)
    (mul_nonneg (Real.sqrt_nonneg P.potentialWeight) (Nat.cast_nonneg X.positions))]

/-- Position count and final wire bound for every term, starting with any
number of lanes that suffices for the chosen repetition count. -/
theorem repeatWithLanes_bounds (hκ : 2 < κ) (hμ : μ ≤ 1 / 4) (T n : ℕ) (h : T * k ≤ n)
    (X : State a n) (z : (P.repeatWithLanes T n h X).Choices) :
    let Y := (P.repeatWithLanes T n h X).finalState z
    X.positions = κ ^ T * Y.positions ∧ (Y.totalWidth : ℝ) ≤ √Y.energy ∧
      √Y.energy ≤ (√X.energy + √P.potentialWeight * X.positions) / (2 : ℝ) ^ T :=
  ⟨P.repeat_positions _ _ _ _ X z, P.repeat_totalWidth_le hκ hμ _ _ _ _ X z⟩

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionPowerHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local records throughout a repeated compressor block

The term chosen in each substep determines the network for the next substep.
Append the actual local records along this branch-dependent execution. The
fixed per-block bound on substeps then gives the exponential bounds on local
field lengths and occurrences in Theorem 7.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression.Procedure

variable {R : Type*} [CommSemiring R] {a k κ C s : ℕ} {μ : ℝ} {P : Procedure R a a k κ μ}

/-- Every local expansion has bounded occurrence count and peak field width
with one uniform constant `C^s` per whole block. -/
theorem repeat_history_growth (B : P.RecordBounds C s) (hC : 1 ≤ C) (g T n : ℕ)
    (h : n = T * k + g) (X : State a n) (z : (P.repeatExecution g T n h X).Choices) :
    let E := P.repeatExecution g T n h X
    let chain := E.termChain (repeatRecords B g T n h X) z
    (∀ v, chain.occurrences (fun _ => 1) v ≤ (C ^ s) ^ T) ∧
      chain.peak X.maxWireWidth + 1 ≤ (C ^ s) ^ T * (X.maxWireWidth + 1) := by
  obtain ⟨hb, hl⟩ := repeat_recordBounds B g T n h X
  exact (P.repeatExecution g T n h X).localHistory_bounds _ hC hb z (hl z)

/-- Every intermediate field width, individual map degree, and final wire width
obeys the same estimate. Enlarging the coefficient to at least two gives the
constant convention of Theorem 7.1. -/
theorem repeatWithLanes_history_bounds (B : P.RecordBounds C s) (hC : 1 ≤ C) (T n : ℕ)
    (h : T * k ≤ n) (X : State a n) (z : (P.repeatWithLanes T n h X).Choices) :
    let E := P.repeatWithLanes T n h X
    let records := repeatRecords B (n - T * k) T n (Nat.add_sub_of_le h).symm X
    let chain := E.termChain records z
    let C₂ := max 2 (C ^ s)
    (∀ v, chain.occurrences (fun _ => 1) v ≤ C₂ ^ T) ∧
      chain.AllRecordsLe (C₂ ^ T * (X.maxWireWidth + 1)) ∧
      (E.finalState z).maxWireWidth ≤ C₂ ^ T * (X.maxWireWidth + 1) := by
  let eqn := (Nat.add_sub_of_le h).symm
  let E := P.repeatWithLanes T n h X
  let records := repeatRecords B (n - T * k) T n eqn X
  let chain := E.termChain records z
  have hg := repeat_history_growth B hC (n - T * k) T n eqn X z
  have hpow := Nat.pow_le_pow_left (le_max_right 2 (C ^ s)) T
  have hpeak : chain.peak X.maxWireWidth ≤ max 2 (C ^ s) ^ T * (X.maxWireWidth + 1) :=
    (Nat.le_succ _).trans (hg.2.trans (Nat.mul_le_mul_right _ hpow))
  have hb := (repeat_recordBounds B (n - T * k) T n eqn X).1
  exact ⟨fun v => (hg.1 v).trans hpow, chain.allRecordsLe_of_peak hpeak,
    (E.final_maxWireWidth_le_peak records hb le_rfl z).trans hpeak⟩

end Compression.Procedure

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_IteratedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Iterated compression with a fixed system of wire identities

Theorem 7.1 of *VP and VNP differ over every field*. The expansion here uses
the packed six-party substeps and the port refresh on the actual lifted
slots. Its finite templates, degree schedule, number of lane coordinates
per block, energy allowance, and per-vertex history bound are fixed before
choosing a network or the number of blocks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

namespace BlockSchedule.Templates

open MotifConversion

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f)

/-- The additive energy error is the same in every ring realizing the templates. -/
theorem procedure_error_eq {R' : Type*} [CommRing R'] (f' : B.Entry → R') (hf' : B.IsSolution f') :
    (B.procedure f hf).error = (B.procedure f' hf').error :=
  S.assembleBlock_error_congr (B.shrinkProcedure f hf) (B.shrinkProcedure f' hf')
    (B.refreshProcedure f hf) (B.refreshProcedure f' hf')
    (fun i => (B.shrinkProcedure_error f hf i).trans (B.shrinkProcedure_error f' hf' i).symm)
    ((B.refreshProcedure_error f hf).trans (B.refreshProcedure_error f' hf').symm)

theorem growthConstant_ge_two : 2 ≤ B.growthConstant := le_max_left _ _

/-- Every branch restores the base degree, satisfies the shared-width saving
(7.4), and keeps all intermediate fields, individual map-entry degrees and
recursive vertex expansions within the stated exponential-in-block bounds. -/
theorem branch_bounds {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n) (z : (B.execute f hf T h X).Choices) :
    let E := B.execute f hf T h X
    let Y := E.finalState z
    let chain := E.termChain (B.records f hf T h X) z
    X.positions = S.positionFactor ^ T * Y.positions ∧
      (Y.totalWidth : ℝ) ≤ Real.sqrt Y.energy ∧
      Real.sqrt Y.energy ≤ (Real.sqrt X.energy + B.widthAllowance * X.positions) / (2 : ℝ)^T ∧
      (∀ v, chain.occurrences (fun _ => 1) v ≤ B.growthConstant ^ T) ∧
      chain.AllRecordsLe (B.growthConstant ^ T * (X.maxWireWidth + 1)) ∧
      Y.maxWireWidth ≤ B.growthConstant ^ T * (X.maxWireWidth + 1) := by
  have hc := (B.procedure f hf).repeatWithLanes_bounds S.positionFactor_gt_two S.quarter T n h X z
  obtain ⟨hpos, hwidth, henergy⟩ := hc
  have heq : Real.sqrt (B.procedure f hf).potentialWeight = B.widthAllowance := by
    unfold widthAllowance Procedure.potentialWeight
    rw [B.procedure_error_eq f hf B.exists_solution.choose B.exists_solution.choose_spec]
  rw [heq] at henergy
  exact ⟨hpos, hwidth, henergy, Procedure.repeatWithLanes_history_bounds (B.recordBounds f hf)
    (le_max_left 1 _) T n h X z⟩

end BlockSchedule.Templates

open SpectralGeometry

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMClock
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The word-step exponent for parsimonious RAM transcripts

The site loop can charge a linear scan of the private-write log at each
instruction. The sorting term pays for every offset at every comparator
layer. Since the word width and the stage counts are polylogarithmic, their
constants and powers fit the slack in the exponent of Lemma 10.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressionBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Communication budgets for a compressed pair of groups

Sections 12 and 13 of *VP and VNP differ over every field* compare the
compressed bit count and the number of external accesses with the budget
of a live group. All bounds below are uniform in the choice of compression
terms, with thresholds depending only on the fixed constants.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D] <;> positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast <;> linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

/-- In a regular network with `P d` arcs of equal mass, bounding each width by `W`
bounds the initial square-root energy by `P d W`, also for an empty network. -/
theorem regularWire_sqrtEnergy_le {Wire : Type*} [Fintype Wire] (width : Wire → ℕ)
    {P d W : ℕ} (hcard : Fintype.card Wire = P * d) (hW : ∀ e, width e ≤ W) :
    Real.sqrt (∑ e, (width e : ℝ) ^ 2 / (1 / ((P : ℝ) * d))) ≤ (P : ℝ) * d * W := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _e : Wire, (W : ℝ) ^ 2 / (1 / ((P : ℝ) * d)) :=
      Finset.sum_le_sum fun e _ => by gcongr; exact_mod_cast hW e
    _ = _ := by simp [hcard, div_eq_mul_inv] <;> ring

end Compression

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordChoices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.bitField_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.pair_length _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the outer compressor term choices

In the second shrinking scan of Appendix E, and in the corresponding port-block
scan, the term index consists of one integer per supply edge. The reader checks
each binary word against the payload cap and tests the quadratic energy of the
result. Its successful streams are in bijection with the outer indices of
Theorem 6.1. The readers compose in motif order and along branch-dependent
compression passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

/-- For a fixed motif the required word width is logarithmic in the maximum
demand width. The cap itself is computed by the same fixed integer formula
used in the reader. -/
theorem outerCap_bits_le (demand : D → ℕ) (M : ℕ) (hd : ∀ i, demand i ≤ M) :
    (outerCap B demand).size ≤
      (((∑ i, MotifAdmission.weight p i) + 1) * B.scale * B.radius.num.natAbs *
        MotifAdmission.denominator q).size + Nat.clog 2 (M + 1) := by
  let K := ((∑ i, MotifAdmission.weight p i) + 1) * B.scale * B.radius.num.natAbs *
    MotifAdmission.denominator q
  have hcap : outerCap B demand ≤ K * (M + 1) :=
    MotifAdmission.payloadCap_le p q demand B.scale M B.radius B.scale_pos hd
  apply Nat.size_le.mpr
  rw [pow_add]
  exact hcap.trans_lt (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (Nat.lt_size_self K)
    (Nat.le_pow_clog (by decide) _) (Nat.succ_pos _) (Nat.zero_le _))

theorem motifPass_bits_le {I : Type} {n t : ℕ} (motifs : Fin t ≃ I) (edges : Fin n ≃ S)
    (hq : ∀ e, 0 < q e) (demand : I → D → ℕ) (w : ℕ) (hw : ∀ i, outerCap B (demand i) < 2 ^ w)
    (v : ∀ i, ↥(outerIndices B (demand i))) :
    ((motifPassReader B motifs edges hq demand w hw).encode v).length ≤ t * (n * w) := by
  unfold motifPassReader ChoiceReader.reindex
  dsimp only
  rw [ChoiceReader.vector_length]
  calc
    _ ≤ ∑ _ : Fin t, n * w := Finset.sum_le_sum fun i _ => by
      rw [outerReader_length]
      apply Nat.mul_le_mul_left
      unfold coordinateBits
      split <;> omega
    _ = _ := by simp

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationAssembly
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary readers for the repeated RAM compressor

The branch selectors read the admitted payload coordinates of each motif.
At the selected term, the layout reader consumes the absorbed fields and
checks the local map entries. These choices compose along the same
branch-dependent executions as the monomial witnesses of equation (12.2).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.LocalHistory

open CompressorRecords Compression NetworkKernel
open scoped Classical

variable {R : Type*} [CommRing R] {L : Type} [Fintype L] {κ : L → R}

variable {a b l d : ℕ} {μ : ℝ}


open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)


section Selectors

open MotifGrid MotifBlocks MotifConversion MotifSelector

variable {J D E I : Type} [Fintype J] [Fintype D] [Fintype E] [Fintype I]
  {src dst : D → J} {P : Supply J E} {p : D → ℚ} {q : E → ℚ} {H H' : ℝ}
  (B : FixedBlock k src dst P (realWidths p) (realWidths q) H H')
  (motifs : Order I) (edges : Order E) (hq : ∀ e, 0 < q e) (demand : I → D → ℕ)

theorem selectorWidth_le (M : ℕ) (hM : ∀ i j, demand i j ≤ M) :
    selectorWidth B demand ≤
      (((∑ j, MotifAdmission.weight p j) + 1) * B.scale * B.radius.num.natAbs *
        MotifAdmission.denominator q).size + Nat.clog 2 (M + 1) := by
  let bound := (((∑ j, MotifAdmission.weight p j) + 1) * B.scale * B.radius.num.natAbs *
    MotifAdmission.denominator q).size + Nat.clog 2 (M+1)
  apply Nat.size_le.mpr
  change Finset.univ.sup (fun i => outerCap B (demand i)) < 2 ^ bound
  apply lt_of_le_of_lt (Finset.sup_le (a := 2 ^ bound - 1) ?_) (by have := Nat.two_pow_pos bound; omega)
  intro i _
  have h : outerCap B (demand i) < 2 ^ bound := Nat.size_le.mp (outerCap_bits_le B (demand i) M (hM i))
  omega

theorem selectPass_bits_le (v : (i : I) → ↥(outerIndices B (demand i))) :
    ((selectPass B motifs edges hq demand).encode v).length ≤ motifs.length * (edges.length * selectorWidth B demand) :=
  motifPass_bits_le B motifs.entries edges.entries hq demand _ (selector_fits B demand) v

end Selectors

end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairSimulationSelectorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem outerBits_le_scanUnits {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses κ) (r : ExecutionReaders E W) (z : E.Choices) :
    ((ChoiceReader.execution E (outerReaders E W r)).encode z).length ≤ scanUnits E W r z := by
  induction E with
  | done => exact le_rfl
  | @more a g b' n' X p tail ih =>
    change (r.1.select.encode z.1 ++ _).length ≤ X.positions * (2 ^ a + 1) + _ + _
    rw [List.length_append]
    exact Nat.add_le_add (Nat.le_add_left _ _) (ih z.1 (W.2 z.1) (r.2 z.1) z.2)

private theorem scanBound_bind {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (f : (z : E.Choices) → StateExecution R b' n' (E.finalState z))
    (W : E.MapWitnesses κ) (V : ∀ z, (f z).MapWitnesses κ)
    (r : ExecutionReaders E W) (s : ∀ z, ExecutionReaders (f z) (V z)) (K : ℕ)
    (hr : ScanBound E W r K) (hs : ∀ z, ScanBound (f z) (V z) (s z) K) :
    ScanBound (E.bind f) _ (bindReaders E f W V r s) K := by
  induction E with
  | done => exact hs ()
  | more _ _ ih => exact ⟨hr.1, fun i => ih i _ (W.2 i) _ (r.2 i) _ (hr.2 i) (fun z => hs ⟨i,z⟩)⟩

variable {a b l d K : ℕ} {μ : ℝ}

namespace ProcedureScanBound

private theorem id (a K : ℕ) (κ : L → R) : ProcedureScanBound (ProcedureReaders.id a κ) K := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g
  trivial

private theorem ofPass {A : ℝ} (hd : 0 < d) (hμ : 0 ≤ μ) (hA : 0 ≤ A)
    (f : ∀ g (X : State a (l + g)), StatePass R X b g)
    (hc : ∀ g X (i : (f g X).step.Choice), X.positions = d * ((f g X).next i).positions)
    (he : ∀ g X (i : (f g X).step.Choice),
      ((f g X).next i).energy ≤ μ * X.energy + A * (X.positions : ℝ) ^ 2)
    (W : ∀ g X, (f g X).MapWitnesses κ) (r : ∀ g X, PassReaders (f g X) (W g X))
    (hr : ∀ g X, PassScanBound (r g X) K) :
    ProcedureScanBound (ProcedureReaders.ofPass hd hμ hA f hc he W r) K := by
  intro g n h X
  subst n
  exact ⟨hr g X, fun _ => trivial⟩

private theorem seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {W : P.MapWitnesses κ} {V : Q.MapWitnesses κ} {r : ProcedureReaders P W} {s : ProcedureReaders Q V}
    (hr : ProcedureScanBound r K) (hs : ProcedureScanBound s K) : ProcedureScanBound (r.seq s) K :=
  fun g n eqn X =>
    let E := P.run (l'+g) n (eqn.trans (Nat.add_assoc l l' g)) X
    scanBound_bind E _ _ _ _ _ K (hr _ _ _ X) (fun z => hs _ _ _ (E.finalState z))

private theorem reindex {a' b' l' d' : ℕ} {μ' : ℝ} {P : Procedure R a b l d μ} {W : P.MapWitnesses κ}
    {r : ProcedureReaders P W} (hr : ProcedureScanBound r K)
    {ha : a = a'} {hb : b = b'} {hl : l = l'} {hd : d = d'} {hμ : μ = μ'} :
    ProcedureScanBound (r.reindex (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) K := by
  subst a' b' l' d' μ'
  exact hr

end ProcedureScanBound

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (prefixReaders)
open _root_.OAI.Computability.VPVNP.Compression.BlockSchedule (prefixWitnesses)

variable {k : Type*} [Field k] (S : BlockSchedule k)

private theorem prefixScanBound (shrink : S.ShrinkProcedures R) (W : ∀ i, (shrink i).MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (hr : ∀ i, ProcedureScanBound (r i) K) (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureScanBound (prefixReaders S shrink W r j hj) K := by
  induction j with
  | zero =>
    simp only [prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact (ProcedureScanBound.id _ K κ).reindex
  | succ j ih =>
    simp only [prefixReaders, prefixWitnesses, BlockSchedule.shrinkPrefix]
    exact ((ih (Nat.le_of_succ_le hj)).seq (hr ⟨j,hj⟩).reindex).reindex

private theorem assembleScanBound (shrink : S.ShrinkProcedures R) (refresh : S.RefreshProcedure R)
    (W : ∀ i, (shrink i).MapWitnesses κ) (V : refresh.MapWitnesses κ)
    (r : ∀ i, ProcedureReaders (shrink i) (W i)) (s : ProcedureReaders refresh V)
    (h : ∀ i, ProcedureScanBound (r i) K) (h' : ProcedureScanBound s K) :
    ProcedureScanBound (assembleReaders S shrink refresh W V r s) K := by
  unfold assembleReaders
  exact ((prefixScanBound S shrink W r h S.steps le_rfl).reindex.seq h').reindex

private theorem repeatScanBound {P : Procedure R a a l d μ} {W : P.MapWitnesses κ} {r : ProcedureReaders P W}
    (hr : ProcedureScanBound r K) (g T n : ℕ) (h : n = T*l + g) (X : State a n) :
    ScanBound (P.repeatExecution g T n h X) _ (repeatReaders r g T n h X) K := by
  induction T generalizing n with
  | zero =>
    have hn : n = g := by simpa using h
    subst g
    trivial
  | succ t ih =>
    let E := P.run (t*l+g) n (by rw [h, Nat.succ_mul]; omega) X
    exact scanBound_bind E _ _ _ _ _ K (hr _ _ _ X) (fun z => ih _ rfl (E.finalState z))

omit [CommRing R] in
private theorem castAllRecordsLe {N Y Z : Network} (h : N = Y) (c : TermChain R N Z) (v : ℕ)
    (hv : (h ▸ c : TermChain R Y Z).AllRecordsLe v) : c.AllRecordsLe v := by cases h; exact hv

theorem scanUnits_le {a g b n C : ℕ} {X : State a g} (E : StateExecution R b n X) (W : E.MapWitnesses κ)
    (r : ExecutionReaders E W) (rec : E.Records) (z : E.Choices) (K width : ℕ)
    (hr : ScanBound E W r K) (hb : E.Bounded C rec) (hw : X.maxWireWidth ≤ width)
    (hrec : (E.termChain rec z).AllRecordsLe width) :
    scanUnits E W r z ≤ (E.termChain rec z).length * (X.positions * K * (K + Nat.clog 2 (width+1))) := by
  induction E with
  | done => exact Nat.zero_le _
  | @more a g b' n' X p tail ih =>
    let i := z.1
    let Z := (tail i).termChain (rec.2 i) z.2
    let per := X.positions * K * (K + Nat.clog 2 (width+1))
    obtain ⟨hpos, hbits⟩ := hr.1 i
    obtain ⟨fields, maps, htail⟩ := hrec
    have next : (p.next i).maxWireWidth ≤ width := by
      refine (hb.1 i).2.2.trans (Finset.sup_le fun v _ => max_le ?_ ?_)
      · exact Finset.sup_le fun j _ => fields v j
      · exact Finset.sup_le fun j _ => maps v j
    have hc := ih i (W.2 i) (r.2 i) (rec.2 i) z.2 (hr.2 i) (hb.2 i) next (castAllRecordsLe (p.output_eq i).symm Z width htail)
    have hp : X.positions * (2 ^ a + 1) + (r.1.select.encode i).length ≤ per :=
      hbits.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.succ_le_succ hw)) _))
    rw [StateExecution.length_more, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add hp (hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K hpos))))


section Concrete

open MotifGrid MotifBlocks MotifConversion MotifSelector ShrinkMotif Refresh DegreeRefresh

variable {S} (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)

private theorem scan_charge {n slots atoms bits w k log : ℕ}
    (hcap : w ≤ k + log) (hsize : slots + 1 + atoms ≤ k) (hbits : bits ≤ n * atoms * w) :
    n * (slots+1) + bits ≤ n * k * (k+log) := by
  have hpos : 0 < k+log := by omega
  calc
    _ ≤ n * (slots+1) * (k+log) + n * atoms * (k+log) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hpos) (hbits.trans (Nat.mul_le_mul_left _ hcap))
    _ = n * (slots+1+atoms) * (k+log) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize)

set_option maxHeartbeats 1500000 in
theorem shrinkSelector_bound (i : Fin S.steps) {g n : ℕ} (h : n = packingLaneBits (S.degreeExponent i.castSucc) g)
    (X : State (S.degreeExponent i.castSucc) n) : PassScanBound (shrinkPassReaders B f hf i h X) (scanConstant B) := by
  subst n
  intro s
  let a := S.degreeExponent i.castSucc
  let demand := X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth
  let edges := Order.prod ⟨2, finTwoEquiv⟩ (Order.fin 4)
  let K := scanConstant B
  have hbase : capBits B.shrink ≤ K :=
    (le_max_left _ _).trans ((Nat.le_add_left _ _).trans (le_max_left _ _))
  have hsize : 2^a + 1 + 2^a * 8 ≤ K :=
    (Finset.le_sup (f := fun j : Fin S.steps => 2 ^ S.degreeExponent j.castSucc + 1 +
      2 ^ S.degreeExponent j.castSucc * 8) (Finset.mem_univ i)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hc := selectPass_bits_le B.shrink (shrinkMotifOrder X) edges supplyMass_pos demand s
  have hw := selectorWidth_le B.shrink demand X.maxWireWidth
    (X.packingData.shrinkDemandWidths_le (State.two_le_packingColors _) (Nat.two_pow_pos _) X.shrinkNumber X.packingWidth
      (fun _ => X.width_le_maxWireWidth _))
  refine ⟨?_, scan_charge (hw.trans (Nat.add_le_add_right hbase _)) hsize ?_⟩
  · have hcpos := B.shrinkPassAt_positions f hf i rfl X s
    exact (Nat.le_mul_of_pos_left _ (show 0 < packingFactor a by unfold packingFactor; positivity)).trans_eq hcpos.symm
  · change ((selectPass B.shrink (shrinkMotifOrder X) edges supplyMass_pos demand).encode s).length ≤ _
    refine hc.trans ?_
    change (shrinkMotifOrder X).length * (8 * selectorWidth B.shrink demand) ≤ _
    rw [← Nat.mul_assoc, ← Nat.mul_assoc X.positions (2 ^ a) 8]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (shrinkMotif_count X))

private theorem refreshMotif_count {a g : ℕ} (X : State a (a+g)) :
    Fintype.card X.Base * 2 ^ g ≤ X.positions := by
  have hc : ∀ n, Fintype.card (BitWord n) = 2 ^ n := fun n => (Fintype.card_congr (bitWordFinEquiv n)).trans (Fintype.card_fin _)
  rw [State.positions, Fintype.card_prod, hc, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

set_option maxHeartbeats 1500000 in
private theorem refreshScanBound : ProcedureScanBound (refreshProcedureReaders B f hf) (scanConstant B) := by
  apply ProcedureScanBound.ofPass
  intro g X c
  let a := S.portExponent
  let demand := blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)
  let motifs := Order.prod ⟨_, X.baseIndex.symm⟩ ⟨_, (bitWordFinEquiv g).symm⟩
  let edges := (Order.fin (2^a)).prod (Order.fin (2 ^ S.expanderExponent))
  have hq (e : Fin (2^a) × Fin (2^S.expanderExponent)) : 0 < expanderMass S.baseDegree e := by
    unfold expanderMass BlockSchedule.baseDegree
    positivity
  have hcap : capBits B.refresh ≤ scanConstant B :=
    (le_max_right _ _).trans ((Nat.le_add_left _ _).trans (le_max_left _ _))
  have hsize : 2^a+1 + 2^a * 2^S.expanderExponent ≤ scanConstant B :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hw := selectorWidth_le B.refresh demand X.maxWireWidth (fun u j => by
    change internalWidth _ _ u j ≤ _
    unfold internalWidth
    split <;> exact X.width_le_maxWireWidth _)
  refine ⟨(dyadicRefreshNext_positions X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos S.port_order).1
    B.refresh S.port_order S.degree_bounds.2 c).le, scan_charge (hw.trans (Nat.add_le_add_right hcap _)) hsize ?_⟩
  change ((selectPass B.refresh motifs edges hq demand).encode c).length ≤ _
  refine (selectPass_bits_le B.refresh motifs edges hq demand c).trans ?_
  change (Fintype.card X.Base * 2^g) * (_ * _) ≤ _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (refreshMotif_count X))

private theorem blockScanBound : ProcedureScanBound (blockReaders B f hf) (scanConstant B) :=
  assembleScanBound S _ _ _ _ _ _ (fun i => ProcedureScanBound.ofPass _ _ _ _ _ _ _ _
    (fun g X => shrinkSelector_bound B f hf i (packingLaneBits_add _ g) X)) (refreshScanBound B f hf)

/-- Scan size on an actual complete selector path. This includes the old
site and outgoing arc records at each pass, and all its choice bits. -/
theorem execute_scanUnits {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    let r := repeatReaders (blockReaders B f hf) _ T n (Nat.add_sub_of_le h).symm X
    scanUnits (B.execute f hf T h X) _ r z ≤ ((S.steps+1)*T) * (X.positions * scanConstant B *
      (scanConstant B + Nat.clog 2 (B.growthConstant ^ T * (X.maxWireWidth+1) + 1))) := by
  let eqn := (Nat.add_sub_of_le h).symm
  let width := B.growthConstant ^ T * (X.maxWireWidth+1)
  have bound := repeatScanBound (blockScanBound B f hf) _ T n eqn X
  obtain ⟨hb, hlen⟩ := Procedure.repeat_recordBounds (B.recordBounds f hf) _ T n eqn X
  obtain ⟨_, _, _, _, hfields, _⟩ := B.branch_bounds f hf T h X z
  have hpos : 0 < B.growthConstant := (by decide : 0 < 2).trans_le B.growthConstant_ge_two
  have hw : X.maxWireWidth ≤ width := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hpos))
  exact (scanUnits_le _ _ _ _ z (scanConstant B) width bound hb hw hfields).trans (Nat.mul_le_mul_right _ (hlen z))

theorem executeOuterReader_bits_le {n : ℕ} (T : ℕ) (h : T * S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    ((executeOuterReader B f hf T h X).encode z).length ≤ ((S.steps+1)*T) * (X.positions * scanConstant B *
      (scanConstant B + Nat.clog 2 (B.growthConstant ^ T * (X.maxWireWidth+1) + 1))) :=
  (outerBits_le_scanUnits _ _ _ z).trans (execute_scanUnits B f hf T h X z)

end Concrete
end PairSimulation.LocalHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_DyadicBudget
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The savings on a dyadic grid of input volumes

For grid index s, put u = Ks, allocate 3u lane bits and u site-offset bits,
and perform s blocks. Increasing s by one changes the capacity by only the
fixed factor 2^(4K). Along the grid the local sum, selector and shared-wire
bounds all save at least s bits in the volume exponent, up to polynomials.
-/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression NetworkKernel PairSimulation.LocalHistory
open scoped Classical
noncomputable section

theorem initial_energy {a g : ℕ} (X : State a g) : Real.sqrt X.energy ≤
    (X.positions : ℝ) * (2^a : ℕ) * X.maxWireWidth := by
  have hc : Fintype.card ((X.Base × Fin (2^a)) × BitWord g) = X.positions * 2^a := by
    simp only [State.positions,Fintype.card_prod,Fintype.card_fin]
    ac_rfl
  exact regularWire_sqrtEnergy_le X.width hc X.width_le_maxWireWidth

variable {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates)

variable (f : B.Entry → R) (hf : B.IsSolution f) (s : ℕ)
    (X : State (S.degreeExponent 0) (3*(stepSize B*s)))

/-- Logarithmic cost of one terminal site's monomial choice. -/
theorem private_bits (width : X.maxWireWidth ≤ 2^(stepSize B*s+2)) :
    B.growthConstant^s * (B.growthConstant^s * (X.maxWireWidth+1)) ≤
      2^(3*(stepSize B*s)+3) := by
  let u := stepSize B*s
  have grow := growth B s
  have one : X.maxWireWidth+1 ≤ 2^(u+3) := by
    have : 0 < 2^(u+2) := Nat.two_pow_pos _
    change X.maxWireWidth ≤ 2^(u+2) at width
    rw [show u+3 = (u+2)+1 by omega,pow_succ]; omega
  calc
    _ ≤ 2^u*(2^u*2^(u+3)) := Nat.mul_le_mul grow (Nat.mul_le_mul grow one)
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; dsimp [u]; omega

private theorem s_le_u : s ≤ stepSize B*s := Nat.le_mul_of_pos_left _ (step_pos B)

/-- The selector count uses only polynomially many bits per processor. -/
theorem selector_bits (width : X.maxWireWidth ≤ 2^(stepSize B*s+2)) :
    let u := stepSize B*s
    let c := scanConstant B
    ((S.steps+1)*s) * (X.positions*c*(c+Nat.clog 2 (B.growthConstant^s*(X.maxWireWidth+1)+1))) ≤
      ((S.steps+1)*s) * (X.positions*c*(c+(2*u+4))) := by
  dsimp only
  gcongr
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  let u := stepSize B*s
  have one : X.maxWireWidth+1 ≤ 2^(u+3) := by
    have := Nat.two_pow_pos (u+2)
    change X.maxWireWidth ≤ 2^(u+2) at width
    rw [show u+3 = (u+2)+1 by omega,pow_succ]; omega
  have bound := Nat.mul_le_mul (growth B s) one
  change B.growthConstant^s * (X.maxWireWidth+1) ≤ 2^u*2^(u+3) at bound
  rw [← pow_add] at bound
  change _ ≤ 2^(2*u+4)
  rw [show 2*u+4 = (u+(u+3))+1 by omega,pow_succ]
  have := Nat.two_pow_pos (u+(u+3))
  omega

/-- All assignments on one branch use this many shared bits. This is where
the s blocks save the factor 2^s over a linear-volume enumeration. -/
theorem shared_bits (width : X.maxWireWidth ≤ 2^(stepSize B*s+2))
    (positions : X.positions = (8*(stepSize B*s)+4)*2^(3*(stepSize B*s)))
    (z : (B.execute f hf s (lanes_fit B s) X).Choices) :
    let u := stepSize B*s
    (((B.execute f hf s (lanes_fit B s) X).finalState z).totalWidth : ℝ) ≤
      (8*(u:ℝ)+4)*(4*(2:ℝ)^(S.degreeExponent 0)+B.widthAllowance)*(2:ℝ)^(4*u-s) := by
  let u := stepSize B*s
  let d := (2:ℝ)^(S.degreeExponent 0)
  obtain ⟨_,h₁,h₂,_⟩ := B.branch_bounds f hf s (lanes_fit B s) X z
  apply (h₁.trans h₂).trans
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^s)).mpr
  have hw : (X.maxWireWidth : ℝ) ≤ (2:ℝ)^(u+2) := by exact_mod_cast width
  have he := initial_energy X
  push_cast at he
  have hp : (X.positions : ℝ) = (8*(u:ℝ)+4)*2^(3*u) := by exact_mod_cast positions
  have hd : 0 ≤ d := by positivity
  have hA : 0 ≤ B.widthAllowance := Real.sqrt_nonneg _
  have hu : s ≤ u := s_le_u B s
  have powers : (2:ℝ)^(4*u-s)*2^s = (2:ℝ)^(4*u) := by rw [← pow_add]; congr 1; omega
  change _ ≤ ((8*(u:ℝ)+4)*(4*d+B.widthAllowance)*2^(4*u-s))*2^s
  rw [mul_assoc _ ((2:ℝ)^(4*u-s)),powers]
  calc
    _ ≤ (X.positions : ℝ)*d*2^(u+2) + B.widthAllowance*X.positions :=
      add_le_add (he.trans (mul_le_mul_of_nonneg_left hw (by positivity))) le_rfl
    _ ≤ (X.positions : ℝ)*d*2^(u+2) + B.widthAllowance*X.positions*2^u := by
      exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    _ = _ := by
      rw [hp,show 4*u = 3*u+u by omega,pow_add (2:ℝ) (3*u) u,pow_add (2:ℝ) u 2]; ring


end
end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VolumeGrid
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Turning the grid-index saving into a fixed power saving in the volume -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression Filter

/-- Any polynomial in the grid index times 2^((b-1)s) is eventually
absorbed by the same explicit power of the input volume. -/
theorem eventually_grid_saving {b : ℕ} (hb : 1 < b) (A : ℝ) (hA : 0 ≤ A) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      A*((index b N:ℝ)+1)^d*(2:ℝ)^((b-1)*index b N) ≤ (N:ℝ)^(1-1/(2*b:ℝ)) := by
  let e := 1-1/(b:ℝ)
  let c := (2:ℝ)^b
  have bpos : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have he : 0 ≤ e := by dsimp [e]; apply sub_nonneg.mpr; exact (div_le_one bpos).mpr hb'.le
  have ec : e < 1-1/(2*b:ℝ) := by dsimp [e]; apply sub_lt_sub_left; gcongr; linarith
  have bound := eventually_absorb_polylog (A*2^d*c^e) d ec zero_lt_one
  filter_upwards [bound,eventually_ge_atTop 2] with N bound hN
  let s := index b N
  have hbase : 2 ≤ 2^b := base_gt_one (by omega)
  have hs : s ≤ N.log2+1 :=
    (Nat.clog_anti_left (by decide : 1<2) hbase).trans (BurstRAM.clog_le_log2_succ N)
  have hl : (s:ℝ)+1 ≤ 2*((N.log2:ℝ)+1) := by
    have hc : (s:ℝ) ≤ (N.log2:ℝ)+1 := by exact_mod_cast hs
    linarith [Nat.cast_nonneg (α:=ℝ) N.log2]
  have volume : (2:ℝ)^(b*s) ≤ c*N := by dsimp only [s,c]; exact_mod_cast (grid_cover (b:=b) (by omega) (N:=N) hN).2
  have expo : ((b*s:ℕ):ℝ)*e = ((b-1)*s:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    dsimp [e]; field_simp
  have powers : (2:ℝ)^((b-1)*s) = ((2:ℝ)^(b*s))^e := by
    rw [← Real.rpow_natCast (2:ℝ) (b*s),← Real.rpow_mul (by norm_num),expo,Real.rpow_natCast]
  change A*((s:ℝ)+1)^d*(2:ℝ)^((b-1)*s) ≤ _
  rw [powers]
  calc
    _ ≤ A*(2*((N.log2:ℝ)+1))^d*(c*N)^e := by gcongr
    _ = (A*2^d*c^e)*(N:ℝ)^e*((N.log2:ℝ)+1)^d := by
      rw [mul_pow,Real.mul_rpow (by dsimp [c] <;> positivity) (by positivity)]; ring
    _ ≤ _ := by simpa only [one_mul] using bound

end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_VolumeBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform subexponential bounds on the three different enumeration indices -/

namespace OAI.Computability.MultitapeWeakETH.DyadicBudget

open VPVNP Compression PairSimulation.LocalHistory NetworkKernel FactorizedCompression Filter
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates)
    (f : B.Entry → R) (hf : B.IsSolution f)

set_option maxHeartbeats 1500000 in
/-- Select the grid before the formula and bound the actual encoded history,
all shared bits, and each site's private code, using the same saving at every
sufficiently large volume. The local parser is supplied by sparse_leaf_parsers. -/
theorem enumeration_bits_oai :
    let K := stepSize B
    let b := 4*K
    ∀ᶠ N : ℕ in atTop,
      let s := index b N
      let u := K*s
      let budget := (N:ℝ)^(1-1/(2*b:ℝ))
      ∀ (X : State (S.degreeExponent 0) (3*u)),
        X.positions = (8*u+4)*2^(3*u) → X.maxWireWidth ≤ 2^(u+2) →
        ∀ (z : (B.execute f hf s (lanes_fit B s) X).Choices),
          (((executeOuterReader B f hf s (lanes_fit B s) X).encode z).length : ℝ) ≤ budget ∧
          (((B.execute f hf s (lanes_fit B s) X).finalState z).totalWidth : ℝ) ≤ budget ∧
          ((B.growthConstant^s * (B.growthConstant^s * (X.maxWireWidth+1)) : ℕ) : ℝ) ≤ budget ∧
          ∀ (P : SiteParsers f X.network), (∀ v a c, ((P.read v a).encode c).length = 0) →
          let E := B.execute f hf s (lanes_fit B s) X
          let Q := finalParsers (E.termChain (B.records f hf s (lanes_fit B s) X) z)
            (selectedParsers B f hf s (lanes_fit B s) X z) P
          ∀ v a c, (((Q.read v a).encode c).length : ℝ) ≤ budget := by
  let K := stepSize B
  let b := 4*K
  let d := (2:ℝ)^S.degreeExponent 0
  let C := scanConstant B
  let A := (S.steps+1)*(8*K+4)*C*(C+2*K+4)
  have hK : 1 ≤ K := step_pos B
  have hb : 1 < b := by dsimp [b]; omega
  have hcoeff : 0 ≤ 4*d+B.widthAllowance := by
    have := Real.sqrt_nonneg (B.procedure B.exists_solution.choose B.exists_solution.choose_spec).potentialWeight
    dsimp [d,BlockSchedule.Templates.widthAllowance] <;> positivity
  have sel := eventually_grid_saving hb (A:ℝ) (by positivity) 3
  have sh := eventually_grid_saving hb ((8*(K:ℝ)+4)*(4*d+B.widthAllowance)) (by positivity) 1
  have loc := eventually_grid_saving hb 8 (by norm_num) 0
  filter_upwards [sel,sh,loc] with N sel sh loc
  dsimp only
  intro X pos width z
  let s := index b N
  let u := K*s
  have exp : 4*u-s = (b-1)*s := by
    dsimp only [u,b]; rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  have h3 : 3*u ≤ (b-1)*s := by
    have : s ≤ u := Nat.le_mul_of_pos_left _ hK
    omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h3
  have pbound : 8*u+4 ≤ (8*K+4)*(s+1) := by dsimp [u] <;> nlinarith
  have cbound : C+(2*u+4) ≤ (C+2*K+4)*(s+1) := by dsimp [u] <;> nlinarith
  constructor
  · have count := (executeOuterReader_bits_le B f hf s (lanes_fit B s) X z).trans
        (selector_bits B s X width)
    rw [pos] at count
    have natbound : ((S.steps+1)*s)*(((8*u+4)*2^(3*u))*C*(C+(2*u+4))) ≤
        A*(s+1)^3*2^((b-1)*s) := by
      calc
        _ ≤ ((S.steps+1)*(s+1))*((((8*K+4)*(s+1))*2^((b-1)*s))*C*((C+2*K+4)*(s+1))) := by gcongr; omega
        _ = _ := by dsimp [A] <;> ring
    exact (show (_:ℝ) ≤ (A:ℝ)*((s:ℝ)+1)^3*2^((b-1)*s) by exact_mod_cast count.trans natbound).trans sel
  constructor
  · have cost := shared_bits B f hf s X width pos z
    change _ ≤ (8*(u:ℝ)+4)*(4*d+B.widthAllowance)*(2:ℝ)^(4*u-s) at cost
    rw [exp] at cost
    apply cost.trans
    apply le_trans _ sh
    rw [pow_one]
    have h : 8*(u:ℝ)+4 ≤ (8*(K:ℝ)+4)*((s:ℝ)+1) := by exact_mod_cast pbound
    calc
      _ ≤ ((8*(K:ℝ)+4)*((s:ℝ)+1))*(4*d+B.widthAllowance)*2^((b-1)*s) := by gcongr
      _ = _ := by ring
  · suffices localCap : ((B.growthConstant^s * (B.growthConstant^s * (X.maxWireWidth+1)) : ℕ) : ℝ) ≤
        (N:ℝ)^(1-1/(2*b:ℝ)) by
      refine ⟨localCap,?_⟩
      intro P leaf v a c
      have read := selectedSite_length_le B f hf s (lanes_fit B s) X z P 0
        (fun i h c => (leaf i h c).le) v a c
      rw [Nat.zero_max] at read
      exact (Nat.cast_le.mpr read).trans localCap
    have bound := private_bits B s X width
    change _ ≤ 2^(3*u+3) at bound
    rw [pow_add] at bound
    have mul : 2^(3*u)*2^3 ≤ 8*2^((b-1)*s) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hpow
    exact (show (_:ℝ) ≤ 8*(2:ℝ)^((b-1)*s) by exact_mod_cast bound.trans mul).trans (by simpa only [pow_zero,mul_one] using loc)

end
end OAI.Computability.MultitapeWeakETH.DyadicBudget
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits_oai := @OAI.Computability.MultitapeWeakETH.DyadicBudget.enumeration_bits_oai
