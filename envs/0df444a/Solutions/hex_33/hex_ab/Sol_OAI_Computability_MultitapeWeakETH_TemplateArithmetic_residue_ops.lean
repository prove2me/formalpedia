-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.TemplateArithmetic.residue_ops
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:23:16.915833+00:00
-- url     : https://prove2.me/submissions/5340c3bd-1312-4218-b0ef-1e436e6930b2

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
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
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
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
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
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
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
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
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
import Definitions.hex_81.hex_88.Def_OAIQ684E012

section
-- module Solutions.OAIQ684.IntegerMultiplication_Grid_Signs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter

-- generic ternary solver
theorem easy_bool {X Y} [Codec X] [Codec Y] (f : X→ Sign) (a b : X→ Y)
    (h : Easy f) (v:Easy a) (q : Easy b) :
    Easy fun x=> bif f x then a x else b x :=
  (h.pair (v.pair q)).compose (Easy.ifst Easy.snd Easy.fst)

@[fun_prop] theorem easy_plus : Easy plus := by
  have d : Easy takePlus := by unfold takePlus; fun_prop
  have m : Easy takeSub := by unfold takeSub; fun_prop
  have x : Easy borrow := by unfold borrow; fun_prop
  have y : Easy minusMax := easy_bool _ _ _ x (Easy.exchange.compose m) m
  exact easy_bool _ _ _ (Easy.compose (show Easy (fun i:S×S=> (i.1.1,i.2.1)) from by fun_prop)
    (Easy.finite (fun i:Sign×Sign => decide (i.1=i.2)))) d y
theorem plus_v (p q : S) :
    whole (plus (p,q))=whole p+whole q := by
  unfold plus minusMax
  dsimp only
  by_cases h : p.1=q.1
  · simp [h,whole,takePlus,Bits.add_val,mul_add]
  have e : tag p.1= -tag q.1 := by
    cases w:p.1 <;> cases v:q.1 <;> simp_all [tag]
  simp only [h,decide_false, Bool.cond_false]
  by_cases g : borrow (p,q)=true
  ·
    have k : value p.2 < value q.2 := (more_lt ..).1 g
    rw [g]; unfold takeSub whole
    change tag q.1*(value (Bits.sub (q.2,p.2)).1:ℕ)=_
    rw [Bits.sub_val_le q.2 p.2 k.le]
    rw [Nat.cast_sub k.le,e]; ring
  · have u : value q.2 ≤ value p.2 := Nat.le_of_not_gt (fun e=> g ((more_lt ..).2 e))
    rw [Bool.eq_false_iff.mpr g]
    change tag p.1* (Bits.value (Bits.sub (p.2,q.2)).1:ℕ) = _
    rw [Bits.sub_val_le p.2 q.2 u,Nat.cast_sub u,e,whole,whole,e]; ring

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Grid_Tax
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits

variable {I : Type}

variable {A Q Z H : Type} {x : I→ A} {s : I→ℕ} [Codec A] [Codec H] [Codec Q] [Codec Z]
theorem sign_r (a b) : tag (signX (a,b)) = tag a*tag b := by cases a <;> cases b <;> decide
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.IntegerMultiplication_Brief_Mantissa
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Polynomial-sized signed integer code -/
namespace Brief
open Code Carry Grid Bits Staff Strip

@[simp] theorem timeV (u v:S) :
    whole (times (u,v))=whole u*whole v := by unfold times whole; rw [tm_value,Nat.cast_mul, sign_r]; ring
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralInstructions
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial-time signed-word programs for arithmetic in a fixed integral basis -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open scoped Classical
noncomputable section

private theorem whole_literal (z : ℤ) : whole (literal z) = z := by
  have h : z.natAbs < 2^(z.natAbs+1) := by have := Nat.lt_two_pow_self (n:=z.natAbs+1); omega
  simp only [literal,whole,value_phrase h,Int.natCast_natAbs,tag]
  by_cases e : z < 0
  · simp [e,abs_of_neg e]
  · simp [e,abs_of_nonneg (le_of_not_gt e)]

private theorem wordAt_poly (i : ℕ) : Poly (wordAt i) := by
  induction i with
  | zero => exact (Easy.listCase (literal 0) (Easy.fst (X:=S) (Y:=List S))).poly
  | succ i ih =>
    have tail : Easy (fun ws : List S => List.casesOn (motive := fun _ => List S) ws [] (fun _ t => t)) := Easy.listCase [] Easy.snd
    exact tail.poly.compose ih

private theorem wordAt_ofFn {m : ℕ} (w : Fin m → S) (i : Fin m) : wordAt i.val (List.ofFn w) = w i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ]
    refine Fin.cases rfl (fun j => ?_) i
    exact ih _ j

private theorem fixedInt {X : Type} [Codec X] (z : ℤ) : SignedPoly (fun _ : X => z) :=
  ⟨fun _ => literal z,Code.Poly.const _,fun _ => whole_literal _⟩

private theorem plusInt {X : Type} [Codec X] {a b : X → ℤ}
    (left : SignedPoly a) (right : SignedPoly b) : SignedPoly (fun x => a x+b x) := by
  obtain ⟨f,hf,ef⟩ := left
  obtain ⟨g,hg,eg⟩ := right
  exact ⟨_,(hf.pair hg).compose easy_plus.poly,fun x => (plus_v _ _).trans (by rw [ef,eg])⟩

private theorem timesInt {X : Type} [Codec X] {a b : X → ℤ}
    (left : SignedPoly a) (right : SignedPoly b) : SignedPoly (fun x => a x*b x) := by
  obtain ⟨f,hf,ef⟩ := left
  obtain ⟨g,hg,eg⟩ := right
  exact ⟨_,(hf.pair hg).compose Brief.timeP,fun x => (Brief.timeV _ _).trans (by rw [ef,eg])⟩

private theorem sumInt {X J : Type} [Codec X] (s : Finset J) (a : J → X → ℤ)
    (each : ∀ j, SignedPoly (a j)) : SignedPoly (fun x => ∑ j ∈ s, a j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (fixedInt (X:=X) 0)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using plusInt (each j) ih

private theorem encodeAll {X : Type} [Codec X] {m : ℕ} (f : Fin m → X → S) (h : ∀ i, Poly (f i)) :
    Poly (fun x => List.ofFn (fun i => f i x)) := by
  induction m with
  | zero => simpa using (Code.Poly.const (X:=X) ([] : List S))
  | succ m ih =>
    simp only [List.ofFn_succ]
    exact ((h 0).pair (ih (fun i => f i.succ) (fun i => h i.succ))).compose Poly.cons

private theorem pack {X R : Type} [Codec X] [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)
    (v : X → R) (each : ∀ i, SignedPoly (fun x => basis.repr (v x) i)) :
    ∃ f : X → List S, Poly f ∧ ∀ x, decodeCoordinates basis (f x) = v x := by
  choose w hw eq using each
  refine ⟨_,encodeAll w hw,fun x => ?_⟩
  simpa only [decodeCoordinates,wordAt_ofFn,eq] using basis.sum_repr (v x)

private theorem unpack {X R : Type} [Codec X] [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)
    (g : X → List S) (hg : Poly g) (i : Fin m) :
    SignedPoly (fun x => basis.repr (decodeCoordinates basis (g x)) i) := by
  refine ⟨_,hg.compose (wordAt_poly i.val),fun x => ?_⟩
  exact (congrFun (basis.repr_sum_self (fun j => whole (wordAt j.val (g x)))) i).symm

/-- Both operations are fixed finite stack programs with polynomial bit time
on the signed-word input lists, for any fixed integer basis. -/
theorem coordinate_programs {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R) :
    ∃ add mul : List S × List S → List S, Poly add ∧ Poly mul ∧ ∀ x y,
      decodeCoordinates basis (add (x,y)) = decodeCoordinates basis x + decodeCoordinates basis y ∧
      decodeCoordinates basis (mul (x,y)) = decodeCoordinates basis x * decodeCoordinates basis y := by
  let D := decodeCoordinates basis
  have left := unpack basis Prod.fst (Easy.fst (X:=List S) (Y:=List S)).poly
  have right := unpack basis Prod.snd (Easy.snd (X:=List S) (Y:=List S)).poly
  obtain ⟨add,ha,ea⟩ := pack basis (fun p : List S × List S => D p.1 + D p.2) (fun i => by
    simpa [D] using plusInt (left i) (right i))
  have formula (x y : R) (l : Fin m) :
      basis.repr (x*y) l = ∑ i, ∑ j, basis.repr x i * basis.repr y j * basis.repr (basis i*basis j) l := by
    conv_lhs => rw [← basis.sum_repr x,← basis.sum_repr y]
    simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,map_sum,map_smul,
      Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
  obtain ⟨mul,hm,em⟩ := pack basis (fun p : List S × List S => D p.1 * D p.2) (fun l => by
    rw [show (fun p : List S × List S => basis.repr (D p.1 * D p.2) l) = _ from
      funext fun p => formula (D p.1) (D p.2) l]
    exact sumInt _ _ fun i => sumInt _ _ fun j =>
      timesInt (timesInt (left i) (right j)) (fixedInt (basis.repr (basis i*basis j) l)))
  exact ⟨add,mul,ha,hm,fun x y => ⟨ea (x,y),em (x,y)⟩⟩

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralResidues
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded-word evaluation of an integral-basis arithmetic expression -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (wordAt)
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (wordAt_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (encodeAll)
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (wordAt_ofFn)
open scoped Classical
noncomputable section

private theorem clip_poly : Poly clip := by
  apply Easy.poly
  unfold clip
  fun_prop

private theorem clip_whole (w : ℕ) (a : S) :
    Int.ModEq ((2:ℤ)^w) (whole (clip (tally w,a))) (whole a) := by
  change Int.ModEq _ (tag a.1 * (value (sized w a.2) : ℤ)) _
  rw [sized_low,Int.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
  exact (Int.mod_modEq (value a.2) _).mul_left _

private theorem clipAll_poly (m : ℕ) : Poly (clipAll (m:=m)) :=
  encodeAll _ fun j => (Easy.fst.poly.pair (Easy.snd.poly.compose (wordAt_poly j.val))).compose clip_poly

private theorem clipAll_fits (m w : ℕ) (ws : List S) : FitsWidth m w (clipAll (m:=m) (tally w,ws)) := by
  refine ⟨List.length_ofFn,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact sized_length w _

variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

/-- Reduce all coordinates modulo a common power of two. -/
private theorem clipAll_congr (w : ℕ) (ws : List S) :
    (2:R)^w ∣ decodeCoordinates basis ws - decodeCoordinates basis (clipAll (m:=m) (tally w,ws)) := by
  simp only [decodeCoordinates,clipAll,wordAt_ofFn,← Finset.sum_sub_distrib,← sub_smul]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨c,hc⟩ := (clip_whole w (wordAt i.val ws)).dvd
  refine ⟨c • basis i,?_⟩
  rw [hc,mul_smul,zsmul_eq_mul,Int.cast_pow,Int.cast_ofNat]

/-- Addition and multiplication use polynomial bit time and emit bounded-size
representatives on every call, independently of the number of prior calls. -/
theorem residue_programs :
    ∃ add mul : Tally × (List S × List S) → List S, Poly add ∧ Poly mul ∧
      ∀ w x y, let p := (tally w,x,y)
        FitsWidth m w (add p) ∧ FitsWidth m w (mul p) ∧
        ((2:R)^w ∣ decodeCoordinates basis x + decodeCoordinates basis y - decodeCoordinates basis (add p)) ∧
        ((2:R)^w ∣ decodeCoordinates basis x * decodeCoordinates basis y - decodeCoordinates basis (mul p)) := by
  obtain ⟨a,b,ha,hb,eval⟩ := coordinate_programs basis
  refine ⟨_,_,(Easy.fst.poly.pair (Easy.snd.poly.compose ha)).compose (clipAll_poly m),
    (Easy.fst.poly.pair (Easy.snd.poly.compose hb)).compose (clipAll_poly m),?_⟩
  intro w x y p
  refine ⟨clipAll_fits m w _,clipAll_fits m w _,?_,?_⟩
  · simpa only [(eval x y).1] using clipAll_congr basis w (a (x,y))
  · simpa only [(eval x y).2] using clipAll_congr basis w (b (x,y))

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueFold
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and products of bounded integral-basis representatives -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (literal)
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (whole_literal)
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (wordAt_ofFn)
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

theorem residue_ops_oai : Nonempty (ResidueOps basis) := by
  obtain ⟨add,mul,ha,hm,ok⟩ := residue_programs basis
  refine ⟨⟨add,mul,ha,hm,fun w a b => (ok w a b).1,fun w a b => (ok w a b).2.1,?_,?_⟩⟩
  · intro w a b
    symm
    rw [residue,residue,residue,← map_add,Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.mem_span_singleton]
    exact (ok w a b).2.2.1
  · intro w a b
    symm
    rw [residue,residue,residue,← map_mul,Ideal.Quotient.mk_eq_mk_iff_sub_mem,Ideal.mem_span_singleton]
    exact (ok w a b).2.2.2

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.TemplateArithmetic.residue_ops_oai := @OAI.Computability.MultitapeWeakETH.TemplateArithmetic.residue_ops_oai
