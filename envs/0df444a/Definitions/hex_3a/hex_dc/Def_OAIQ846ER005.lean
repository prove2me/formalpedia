-- Prove2me | Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
-- name    : OAIQ846ER005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:12.581318+00:00
-- url     : https://prove2.me/theorems/3adce044-bca1-5635-9a49-65da21684b68
-- title:
--   Definitions bundle OAIQ846ER005 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1180 declarations of OpenAI's Lean: 1149 definitions, 5 inductive types or structures, 1 instance and 25 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_139`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_188`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_33`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_34`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_35`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_36`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4838_1_4`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Run`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts.cut`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Cuts.mat`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Trace`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_1`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_104`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_109`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_123`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_124`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_125`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_3888_1_128` and 1114 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Integer_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Estimates.lean), [`ExtendedRiemannHypothesis_Clock_Integer_Run`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Integer/Run.lean), [`ExtendedRiemannHypothesis_Clock_Tag_Cuts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Tag/Cuts.lean), [`ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean), [`ExtendedRiemannHypothesis_Clock_Window_API`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Window/API.lean), [`ExtendedRiemannHypothesis_Comparison_DigitIndex`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/DigitIndex.lean), [`ExtendedRiemannHypothesis_Primes_Digit_Basic`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Basic.lean), [`ExtendedRiemannHypothesis_Primes_Digit_Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Defs.lean), [`ExtendedRiemannHypothesis_Primes_Digit_Residue`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Residue.lean), [`ExtendedRiemannHypothesis_Primes_Scale`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Scale.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Bank`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Bank.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER000` and `OAIQ846ER001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER013`, `OAIQ846ER015`, `OAIQ846ER016`, `OAIQ846ER017`, `OAIQ846ER018`, `OAIQ846ER021`, `OAIQ846ER022`, `OAIQ846ER023` and `OAIQ846ER046`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.pad_width_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846`; the proof of `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kdiv_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_API
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock letters and correction matrix interface

This file defines the abstract `Criterion` encapsulating the tag-verification property of the
clock correction circuit. At this interface we evaluate in a ring of matrices indexed by
the cells of a single job, abstracting away the geometric meaning of the cells: they are
simply a finite type `C`, equipped with a "time" function `t : C → ℝ`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

noncomputable section

variable {C R : Type*} [Ring R] {B : ℕ}

open Classical in
theorem mask_apply (p : C → C → Prop) (M : Matrix C C R) (i j : C) :
    mask p M i j = if p i j then M i j else 0 :=
  rfl

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

theorem L_eq (b : Bool) (x : ℝ) : L b x = Real.log x / den b := by
  cases b
  · simp [L, den]
  · rfl

variable {b : Bool} {x y : ℝ}

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem real_log_false (x : ℝ) : Real.log x = L false x := by simp [L_eq, den]

theorem logb_two_rule (x : ℝ) : Real.logb 2 x = L true x := by rw [L_eq]; rfl

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

/-- Even the first n iterated logs beat t. -/
def Wide (b : Bool) (t : ℝ) : ℕ → ℝ → Prop
  | 0, x => t < x
  | n + 1, x => t < x ∧ Wide b t n (Rules.L b x)

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem eventually_wide : ∀ᶠ x in atTop, Wide b t n x := by
  induction n with
  | zero => simpa [Wide] using eventually_gt_atTop t
  | succ n ih =>
    have ht : Tendsto (Rules.L b) atTop atTop := by
      cases b
      · simpa [← funext Rules.real_log_false] using Real.tendsto_log_atTop
      · simpa [← funext Rules.logb_two_rule] using (Real.tendsto_logb_atTop (b:=2) (by norm_num))
    simpa [Wide] using (eventually_gt_atTop t).and (ht.eventually ih)

theorem realTop (α : Type u) (l : Filter α) (f : α → ℝ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  h.eventually (eventually_wide ..)

theorem natTop (α : Type u) (l : Filter α) (f : α → ℕ)
    (h : Tendsto f l atTop) : ∀ᶠ i in l, Wide b t n (f i) :=
  realTop b t n α l _ (tendsto_natCast_atTop_atTop.comp h)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

@[reducible] noncomputable def ec53995_4838_1_4 :
    Real → Real :=
  fun (η : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false η

@[reducible] noncomputable def ec53995_4838_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec53995_4838_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_188 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53995_4838_1_132

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Run
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running the integral clock circuit

The integral circuit has nondeterministic split gates; a split over the clock's
cells is controlled through the identity it realizes and the holding polytopes
of the pieces. This file records that contract and defines `Run`, a big-step
semantics for matrix expressions `Expr` over a letter alphabet.

Rather than iterating all paths through a long product of matrices, we compute
on **vectors**. The syntax is a formula (tree, not DAG); a vector already
computed can be input to more than one branch of a subsequent subcomputation.
Each occurrence of a letter block in the syntax thus costs just one fresh split,
not one per path.

`Run.map` lets us project a run, e.g. to compare with linear cuts in a tag test
or establish free readability modulo an ideal.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

variable {C L : Type} [Fintype C] {R R' : Type} [CommRing R] [CommRing R']

variable [DecidableEq C]

/-- Run of an `Expr` from input to output vector.
In the construction, `R` is center-indexed tuples of integers in the number field.
The `hold` predicate in each cell is availability on a polytope with large support off
the corresponding open cell. -/
inductive Run (hold : C → R → Prop) (letters : L → R) :
    Expr C L → (C → R) → (C → R) → Prop
  | diag (z : ℤ) (keep : C → Bool) (x : C → R) :
      Run hold letters (.diag z keep) x (fun c => (if keep c then z else 0) • x c)
  | block {dst src : C} {l : L} {x ys : C → R}
      (hs : IsSplit hold (letters l * x src) ys) :
      Run hold letters (.block dst src l) x (Pi.single dst (ys dst))
  | add {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F x y) (hG : Run hold letters G x z) :
      Run hold letters (.add F G) x (y + z)
  | mul {F G : Expr C L} {x y z : C → R}
      (hF : Run hold letters F y z) (hG : Run hold letters G x y) :
      Run hold letters (.mul F G) x z

variable {hold : C → R → Prop} {letters : L → R} {e : Expr C L} {x y : C → R}

/-- Single job trace: split the anchor, run the formula, sum over end cells. -/
def Trace (hold : C → R → Prop) (letters : L → R) (anchor : R)
    (e : Expr C L) (ends : Finset C) (r : R) : Prop :=
  ∃ x z, IsSplit hold anchor x ∧ Run hold letters e x z ∧ r = ∑ c ∈ ends, z c

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Tag_Cuts
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.CoreTest.project_eval _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Linear matrices attached to angular cuts

Used only within a tag test on a high-digit job (ERH manuscript, §"Commuting operators and
the integral circuit"). These cuts preserve spectral bounds at every tag. Idempotence and
orthogonality are *not* required.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag

variable {k : Type} [Field k] {m : ℕ} {C : Type} [Fintype C]

/-- Linear angular cuts, indexed by the cells `C` of a fan. -/
structure Cuts (A : SpectralAlgebra k m) (cone : C → Set Momentum) where
  proj : C → Module.End k A
  sum_proj (x : A) : ∑ i, proj i x = x
  spec_proj (i : C) (r : ℕ) (x : A) :
    A.spec r (proj i x) ⊆ A.spec r x ∩ cone i

namespace Cuts

variable {A : SpectralAlgebra k m} {cone : C → Set Momentum} (D : Cuts A cone)

/-- Vector of cut pieces. -/
def cut (x : A) (i : C) : A := D.proj i x

/-- The matrix for adding up, multiplying by a letter, and cutting again.

The cuts sum to the identity, making these matrices multiplicative and hence commuting.
The homomorphism is not assumed unital.
-/
def mat : A →ₙₐ[k] Matrix C C (Module.End k A) where
  toFun u := Matrix.of fun i _ ↦ D.proj i ∘ₗ LinearMap.mulLeft k u
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp
  map_mul' := by
    intro u v
    ext i j x
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.sum_apply,
      Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.mul_sum, D.sum_proj, mul_assoc]

end Cuts

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Defs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths, balanced generators and representatives: shared data

See “Widths and representatives” and “What one digit must do” in the manuscript.
`DigitPrime K` packages a principal degree-one unramified prime and auxiliary choices.
The residue maps take values in `ZMod`, convenient e.g. when cyclic additive structure
is used. Archimedean estimates use a width predicate: the second argument is a
**log width** (positive in final uses as a height allowance, not required positive
by the definition; impose nonnegativity separately when needed).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain

namespace DigitPrime

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

/-- Generator of the digit prime. -/
abbrev α : 𝓞 K := P.β 1

/-- Representatives modulo `α`. -/
def repOne : ZMod P.q → 𝓞 K :=
  fun x => P.rep 1 ((ZMod.ringEquivCongr (pow_one P.q)).symm x)

end DigitPrime

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Scale
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular scales

Data and asymptotic parameter in the finite comparison, following Definition a:regular
with some harmless adjustments:

* Use integer powers rather than repeatedly handling floors and real powers. Our `J`
  is large (`≥100000`), fixed. `b` is the *integer* quantity corresponding to `m^ξ` (not
  the variable for log-period in Theorem a:oneinterval). We take `m=b^J`, `X=m^2 b^100`.
  Thus we are tuning the exponents to `δ=25/(J+50)` and `ξ=1/J` rather than `ξ=δ/1000`.
  There is still plenty of slack: e.g. `m^(2+60ξ) / X = b^(-40)`.
* Drop some unused regularity conditions on the bands (such as lower bounds on lengths
  of gaps). Allow the intervals making up bands to touch. Fix the buffer and interval
  count exponents to 100.
* Use a filter for the asymptotics rather than passing everywhere to sequences.

This file also defines `BandExcess` for arbitrary prime weights; for the weights from
an inverse Frobenius, see `Scale.Excess`.
-/

section
noncomputable section

open Filter Real Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Scale

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

lemma b_pos : 0 < s.b := lt_of_lt_of_le (by decide) s.b_ge

lemma b_le_m : s.b ≤ s.m := by
  rw [s.m_eq]
  simpa using Nat.pow_le_pow_right s.b_pos (show 1 ≤ P.J from le_trans (by decide) P.J_large)

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_DigitIndex
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit index and precision

Scales use the integer parameter `b` in place of `m^ξ`, so no rounding
is needed for `N`. Precision and test depth as in a:digitprecision.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Primes

variable {q : ℕ} {sa : ScaleParams}

/-- Cutoff for sharing, in digits. -/
def Primes.Scale.N (s : Scale q sa) : ℕ := s.m * s.b ^ 2

/-- Index of a digit between multiplicity (inclusive) and cutoff (exclusive). -/
@[ext]
structure Digit (s : Scale q sa) where
  j : ℕ
  ge : s.m ≤ j
  lt : j < s.N
  deriving DecidableEq

namespace Digit

variable {s : Scale q sa}

/-- Low digit (vs high). -/
def low (d : Digit s) : Prop := 2 * d.j < s.N

instance instDecidableLow (d : Digit s) : Decidable d.low := inferInstanceAs (Decidable (_ < _))

/-- Base for precision. -/
def r (d : Digit s) : ℝ :=
  if d.low then (s.m : ℝ) ^ 5 else s.N - (d.j : ℝ) + Real.log s.m

/-- Precision. -/
def R (d : Digit s) : ℝ := d.r ^ 20

/-- Test depth. -/
def τ (d : Digit s) : ℝ := (d.r ^ 10)⁻¹

end Digit
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generator and representative estimates for the digit prime

If `i*t ≤ j`, `P.quotPow j i t` is the integral quotient
`β_j / β_i ^ t`. This covers, for example, quotients by powers of `α`.
We give its log-width bound with error term `(t+1)*P.C`.
For the case `t = 1`, see `P.quot j i`.

We also include `P.div j x` (exact division by `β_j` for divisible inputs).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma span_α : Ideal.span {P.α} = P.p.asIdeal := by
  rw [α, P.span_β, pow_one]

/-! ### Exact division by generator powers -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Choice of slack parameter and numerical hypotheses. -/
structure Size (Q : DigitPrime K) (s : Scale Q.q sa) (C : ℕ) where
  B : ℕ
  q_large : 1000000 ≤ Q.q
  q_le : Q.q ≤ B
  B_small : B ^ 500 ≤ s.b
  m_le : (s.m : ℝ) ≤ exp B
  poly_le : (s.m : ℝ) ^ C ≤ exp B
  width_le : (log s.m) ^ C ≤ B
  C_le : Q.C ≤ B
  c_lower : 1 / (B : ℝ) ≤ Q.c
  margin (d : Digit s) : Q.C + (log d.R) ^ C + log 2 ≤ (log d.R) ^ (D C)

@[reducible] noncomputable def ec11169_2319_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_8 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_34 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_48 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_59 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 3125) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec11169_2319_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) ec11169_2319_1_23

@[reducible] noncomputable def ec11169_2319_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_5

@[reducible] noncomputable def ec11169_2319_1_70 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_16 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec11169_2319_1_16

@[reducible] noncomputable def ec11169_2319_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec11169_2319_1_39

@[reducible] noncomputable def ec11169_2319_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_2

@[reducible] noncomputable def ec11169_2319_1_73 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) ec11169_2319_1_6

@[reducible] noncomputable def ec11169_2319_1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec11169_2319_1_25

@[reducible] noncomputable def ec11169_2319_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) ec11169_2319_1_46

@[reducible] noncomputable def ec11169_2319_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_25

@[reducible] noncomputable def ec11169_2319_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_49

@[reducible] noncomputable def ec11169_2319_1_79 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ ec11169_2319_1_37 (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)

@[reducible] noncomputable def ec11169_2319_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_10

@[reducible] noncomputable def ec11169_2319_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_42

@[reducible] noncomputable def ec11169_2319_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) ec11169_2319_1_44

@[reducible] noncomputable def ec11169_2319_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_33

@[reducible] noncomputable def ec11169_2319_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec11169_2319_1_56

@[reducible] noncomputable def ec11169_2319_1_86 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) ec11169_2319_1_51

@[reducible] noncomputable def ec11169_2319_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) ec11169_2319_1_19

@[reducible] noncomputable def ec11169_2319_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) ec11169_2319_1_3

@[reducible] noncomputable def ec11169_2319_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_41

@[reducible] noncomputable def ec11169_2319_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_54

@[reducible] noncomputable def ec11169_2319_1_99 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_40 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec11169_2319_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec11169_2319_1_40

@[reducible] noncomputable def ec11169_2319_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16

@[reducible] noncomputable def ec11169_2319_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_28

@[reducible] noncomputable def ec11169_2319_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec11169_2319_1_43

@[reducible] noncomputable def ec11169_2319_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec11169_2319_1_40

@[reducible] noncomputable def ec11169_2319_1_105 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) ec11169_2319_1_52

@[reducible] noncomputable def ec11169_2319_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_45

@[reducible] noncomputable def ec11169_2319_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43

@[reducible] noncomputable def ec11169_2319_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) ec11169_2319_1_9

@[reducible] noncomputable def ec11169_2319_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) ec11169_2319_1_61

@[reducible] noncomputable def ec11169_2319_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec11169_2319_1_47

@[reducible] noncomputable def ec11169_2319_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) ec11169_2319_1_26

@[reducible] noncomputable def ec11169_2319_1_115 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_47 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec11169_2319_1_47) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec11169_2319_1_47

@[reducible] noncomputable def ec11169_2319_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec11169_2319_1_60

@[reducible] noncomputable def ec11169_2319_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_57

@[reducible] noncomputable def ec11169_2319_1_118 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_28) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec11169_2319_1_28

@[reducible] noncomputable def ec11169_2319_1_136 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_67 C)

@[reducible] noncomputable def ec11169_2319_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_77

@[reducible] noncomputable def ec11169_2319_1_147 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_86 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_80

@[reducible] noncomputable def ec11169_2319_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_79 sa)

@[reducible] noncomputable def ec11169_2319_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) ec11169_2319_1_74

@[reducible] noncomputable def ec11169_2319_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec11169_2319_1_108 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2319_1_108

@[reducible] noncomputable def ec11169_2319_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) ec11169_2319_1_114

@[reducible] noncomputable def ec11169_2319_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) ec11169_2319_1_109

@[reducible] noncomputable def ec11169_2319_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_102

@[reducible] noncomputable def ec11169_2319_1_160 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_100 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_100) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec11169_2319_1_100

@[reducible] noncomputable def ec11169_2319_1_161 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_77 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_77) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec11169_2319_1_77

@[reducible] noncomputable def ec11169_2319_1_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_79 sa)

@[reducible] noncomputable def ec11169_2319_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_83

@[reducible] noncomputable def ec11169_2319_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_97

@[reducible] noncomputable def ec11169_2319_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec11169_2319_1_71

@[reducible] noncomputable def ec11169_2319_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) ec11169_2319_1_104 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec11169_2319_1_104

@[reducible] noncomputable def ec11169_2319_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) ec11169_2319_1_76

@[reducible] noncomputable def ec11169_2319_1_175 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) ec11169_2319_1_92

@[reducible] noncomputable def ec11169_2319_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_100

@[reducible] noncomputable def ec11169_2319_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_69

@[reducible] noncomputable def ec11169_2319_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_72

@[reducible] noncomputable def ec11169_2319_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_78

@[reducible] noncomputable def ec11169_2319_1_189 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_102) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec11169_2319_1_102

@[reducible] noncomputable def ec11169_2319_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_81

@[reducible] noncomputable def ec11169_2319_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_107

@[reducible] noncomputable def ec11169_2319_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) ec11169_2319_1_106

@[reducible] noncomputable def ec11169_2319_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_96

@[reducible] noncomputable def ec11169_2319_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_117

@[reducible] noncomputable def ec11169_2319_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) ec11169_2319_1_91

@[reducible] noncomputable def ec11169_2319_1_201 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_73 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) ec11169_2319_1_89

@[reducible] noncomputable def ec11169_2319_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) ec11169_2319_1_113 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec11169_2319_1_113

@[reducible] noncomputable def ec11169_2319_1_212 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_37 (ec11169_2319_1_105 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_227 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_228 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec11169_2319_1_147 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_232 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_136 C)

@[reducible] noncomputable def ec11169_2319_1_264 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_147 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_265 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec11169_2319_1_59 ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec11169_2319_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec11169_2319_1_18 ec11169_2319_1_62 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec11169_2319_1_270 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_148

@[reducible] noncomputable def ec11169_2319_1_272 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec11169_2319_1_8 ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec11169_2319_1_300 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) ec11169_2319_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec11169_2319_1_158

@[reducible] noncomputable def ec11169_2319_1_303 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_165

@[reducible] noncomputable def ec11169_2319_1_308 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2319_1_145 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2319_1_145

@[reducible] noncomputable def ec11169_2319_1_310 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_195

@[reducible] noncomputable def ec11169_2319_1_311 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_193

@[reducible] noncomputable def ec11169_2319_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_188

@[reducible] noncomputable def ec11169_2319_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_2319_1_177 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2319_1_177

@[reducible] noncomputable def ec11169_2319_1_317 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_197

@[reducible] noncomputable def ec11169_2319_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec11169_2319_1_59 ec11169_2319_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec11169_2319_1_322 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_187

@[reducible] noncomputable def ec11169_2319_1_335 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_166

@[reducible] noncomputable def ec11169_2319_1_340 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C : Nat) ↦ ec11169_2319_1_34 (ec11169_2319_1_67 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec11169_2319_1_341 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_192

@[reducible] noncomputable def ec11169_2319_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec11169_2319_1_18 ec11169_2319_1_64 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec11169_2319_1_344 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_182

@[reducible] noncomputable def ec11169_2319_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  ec11169_2319_1_59 ec11169_2319_1_65 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec11169_2319_1_354 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2319_1_214

@[reducible] noncomputable def ec11169_2319_1_357 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec11169_2319_1_212 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_359 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060119302144))

@[reducible] noncomputable def ec11169_2319_1_361 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714464768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714464768) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714464768))

@[reducible] noncomputable def ec11169_2319_1_365 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_322

@[reducible] noncomputable def ec11169_2319_1_369 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec11169_2319_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_317

@[reducible] noncomputable def ec11169_2319_1_374 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194304002640))

@[reducible] noncomputable def ec11169_2319_1_377 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14073889573289688692))

@[reducible] noncomputable def ec11169_2319_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_312

@[reducible] noncomputable def ec11169_2319_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

@[reducible] noncomputable def ec11169_2319_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400004))

@[reducible] noncomputable def ec11169_2319_1_387 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790694662148))

@[reducible] noncomputable def ec11169_2319_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec11169_2319_1_48 ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec11169_2319_1_398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  ec11169_2319_1_18 ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec11169_2319_1_401 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 193428131138340667785320))

@[reducible] noncomputable def ec11169_2319_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec11169_2319_1_404 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1661509641694961392745782830098022420))

@[reducible] noncomputable def ec11169_2319_1_406 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431614271521268))

@[reducible] noncomputable def ec11169_2319_1_407 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 483570327845851669463640))

@[reducible] noncomputable def ec11169_2319_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_335

@[reducible] noncomputable def ec11169_2319_1_417 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_310

@[reducible] noncomputable def ec11169_2319_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9444827413249156060123496448))

@[reducible] noncomputable def ec11169_2319_1_424 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec11169_2319_1_425 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673316300756))

@[reducible] noncomputable def ec11169_2319_1_427 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439850673320755204))

@[reducible] noncomputable def ec11169_2319_1_430 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694632404))

@[reducible] noncomputable def ec11169_2319_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 419434594308))

@[reducible] noncomputable def ec11169_2319_1_434 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_270

@[reducible] noncomputable def ec11169_2319_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_341

@[reducible] noncomputable def ec11169_2319_1_437 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507109835375550098304500))

@[reducible] noncomputable def ec11169_2319_1_440 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 29514790513431613714465768))

@[reducible] noncomputable def ec11169_2319_1_443 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 70369447866448437828))

@[reducible] noncomputable def ec11169_2319_1_444 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_303

@[reducible] noncomputable def ec11169_2319_1_446 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) (nat_lit 1) ec11169_2319_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 144116629230066974466048))

@[reducible] noncomputable def ec11169_2319_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_413

@[reducible] noncomputable def ec11169_2319_1_466 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_381

@[reducible] noncomputable def ec11169_2319_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_365

@[reducible] noncomputable def ec11169_2319_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_417

@[reducible] noncomputable def ec11169_2319_1_474 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_372

@[reducible] noncomputable def ec11169_2319_1_478 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_434

@[reducible] noncomputable def ec11169_2319_1_486 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_436

@[reducible] noncomputable def ec11169_2319_1_495 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_444

@[reducible] noncomputable def ec11169_2319_1_515 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_466

@[reducible] noncomputable def ec11169_2319_1_516 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_486

@[reducible] noncomputable def ec11169_2319_1_518 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_495

@[reducible] noncomputable def ec11169_2319_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_478

@[reducible] noncomputable def ec11169_2319_1_527 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_468

@[reducible] noncomputable def ec11169_2319_1_528 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_473

@[reducible] noncomputable def ec11169_2319_1_532 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_474

@[reducible] noncomputable def ec11169_2319_1_533 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_462

@[reducible] noncomputable def ec11169_2319_1_547 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_527

@[reducible] noncomputable def ec11169_2319_1_549 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_528

@[reducible] noncomputable def ec11169_2319_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_533

@[reducible] noncomputable def ec11169_2319_1_551 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_518

@[reducible] noncomputable def ec11169_2319_1_552 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_532

@[reducible] noncomputable def ec11169_2319_1_556 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_516

@[reducible] noncomputable def ec11169_2319_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_523

@[reducible] noncomputable def ec11169_2319_1_565 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_28) :=
  ec11169_2319_1_118 ec11169_2319_1_62 ec11169_2319_1_319

@[reducible] noncomputable def ec11169_2319_1_566 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_397 (ec11169_2319_1_201 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_568 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_545 C)

@[reducible] noncomputable def ec11169_2319_1_569 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_28) :=
  ec11169_2319_1_118 ec11169_2319_1_66 ec11169_2319_1_346

@[reducible] noncomputable def ec11169_2319_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_28) :=
  ec11169_2319_1_118 ec11169_2319_1_65 ec11169_2319_1_265

@[reducible] noncomputable def ec11169_2319_1_573 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec11169_2319_1_47) :=
  ec11169_2319_1_115 ec11169_2319_1_62 ec11169_2319_1_342

@[reducible] noncomputable def ec11169_2319_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec11169_2319_1_47) :=
  ec11169_2319_1_115 ec11169_2319_1_64 ec11169_2319_1_267

@[reducible] noncomputable def ec11169_2319_1_576 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_551 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_551) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_551

@[reducible] noncomputable def ec11169_2319_1_581 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_551

@[reducible] noncomputable def ec11169_2319_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_550

@[reducible] noncomputable def ec11169_2319_1_584 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_561

@[reducible] noncomputable def ec11169_2319_1_585 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_547

@[reducible] noncomputable def ec11169_2319_1_590 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_549

@[reducible] noncomputable def ec11169_2319_1_593 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_552

@[reducible] noncomputable def ec11169_2319_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_556

@[reducible] noncomputable def ec11169_2319_1_596 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_397 (ec11169_2319_1_232 C)

@[reducible] noncomputable def ec11169_2319_1_597 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_397 (ec11169_2319_1_264 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_599 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_590

@[reducible] noncomputable def ec11169_2319_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_583

@[reducible] noncomputable def ec11169_2319_1_602 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_584

@[reducible] noncomputable def ec11169_2319_1_604 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_397 (ec11169_2319_1_357 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_581

@[reducible] noncomputable def ec11169_2319_1_606 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_595

@[reducible] noncomputable def ec11169_2319_1_609 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_593

@[reducible] noncomputable def ec11169_2319_1_612 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_585

@[reducible] noncomputable def ec11169_2319_1_615 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec11169_2319_1_619 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_581 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_581) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_581

@[reducible] noncomputable def ec11169_2319_1_621 :
    Real → Prop :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_623 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16) :=
  fun (C : Nat) ↦ ec11169_2319_1_70 ec11169_2319_1_216 (ec11169_2319_1_340 C)

@[reducible] noncomputable def ec11169_2319_1_625 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_612

@[reducible] noncomputable def ec11169_2319_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_609

@[reducible] noncomputable def ec11169_2319_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_599

@[reducible] noncomputable def ec11169_2319_1_633 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_605

@[reducible] noncomputable def ec11169_2319_1_639 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_606

@[reducible] noncomputable def ec11169_2319_1_645 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_602

@[reducible] noncomputable def ec11169_2319_1_647 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_601

@[reducible] noncomputable def ec11169_2319_1_651 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec11169_2319_1_47) :=
  ec11169_2319_1_115 ec11169_2319_1_216 ec11169_2319_1_398

@[reducible] noncomputable def ec11169_2319_1_652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400004) ec11169_2319_1_61) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400004) ec11169_2319_1_61 ec11169_2319_1_214 ec11169_2319_1_385

@[reducible] noncomputable def ec11169_2319_1_654 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) ec11169_2319_1_5 ec11169_2319_1_227 ec11169_2319_1_374

@[reducible] noncomputable def ec11169_2319_1_655 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) ec11169_2319_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) ec11169_2319_1_3 ec11169_2319_1_214 ec11169_2319_1_431

@[reducible] noncomputable def ec11169_2319_1_659 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_633

@[reducible] noncomputable def ec11169_2319_1_660 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_647

@[reducible] noncomputable def ec11169_2319_1_662 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_625

@[reducible] noncomputable def ec11169_2319_1_667 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_639

@[reducible] noncomputable def ec11169_2319_1_673 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_645

@[reducible] noncomputable def ec11169_2319_1_674 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_204 ec11169_2319_1_573

@[reducible] noncomputable def ec11169_2319_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_629

@[reducible] noncomputable def ec11169_2319_1_678 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_204 ec11169_2319_1_574

@[reducible] noncomputable def ec11169_2319_1_681 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_628

@[reducible] noncomputable def ec11169_2319_1_684 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec11169_2319_1_48 ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec11169_2319_1_687 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  ec11169_2319_1_8 ec11169_2319_1_615 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec11169_2319_1_688 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec11169_2319_1_163 sa) (ec11169_2319_1_572 C)

@[reducible] noncomputable def ec11169_2319_1_690 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_681

@[reducible] noncomputable def ec11169_2319_1_692 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_659

@[reducible] noncomputable def ec11169_2319_1_693 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_676

@[reducible] noncomputable def ec11169_2319_1_696 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_660

@[reducible] noncomputable def ec11169_2319_1_697 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_289 (ec11169_2319_1_566 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_699 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_667

@[reducible] noncomputable def ec11169_2319_1_700 :
    Nat → Prop :=
  fun (i : Nat) ↦ ec11169_2319_1_621 (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_702 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_605 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_605) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_605 ec11169_2319_1_65

@[reducible] noncomputable def ec11169_2319_1_705 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_673

@[reducible] noncomputable def ec11169_2319_1_707 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_662

@[reducible] noncomputable def ec11169_2319_1_717 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_289 (ec11169_2319_1_596 C)

@[reducible] noncomputable def ec11169_2319_1_723 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_693

@[reducible] noncomputable def ec11169_2319_1_725 :
    Nat → Real → Prop :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_726 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_707

@[reducible] noncomputable def ec11169_2319_1_727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_696

@[reducible] noncomputable def ec11169_2319_1_730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_102) :=
  ec11169_2319_1_189 ec11169_2319_1_62 ec11169_2319_1_569

@[reducible] noncomputable def ec11169_2319_1_732 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_289 (ec11169_2319_1_597 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_733 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_692

@[reducible] noncomputable def ec11169_2319_1_734 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_699

@[reducible] noncomputable def ec11169_2319_1_736 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_690

@[reducible] noncomputable def ec11169_2319_1_737 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_102) :=
  ec11169_2319_1_189 ec11169_2319_1_66 ec11169_2319_1_570

@[reducible] noncomputable def ec11169_2319_1_739 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_705

@[reducible] noncomputable def ec11169_2319_1_742 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec11169_2319_1_102) :=
  ec11169_2319_1_189 ec11169_2319_1_65 ec11169_2319_1_565

@[reducible] noncomputable def ec11169_2319_1_745 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_289 (ec11169_2319_1_604 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_748 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_765 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_204 ec11169_2319_1_651

@[reducible] noncomputable def ec11169_2319_1_768 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_734

@[reducible] noncomputable def ec11169_2319_1_770 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 400004) ec11169_2319_1_112 ec11169_2319_1_652

@[reducible] noncomputable def ec11169_2319_1_771 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_739

@[reducible] noncomputable def ec11169_2319_1_772 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_726

@[reducible] noncomputable def ec11169_2319_1_776 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_659 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_659) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_659 ec11169_2319_1_64

@[reducible] noncomputable def ec11169_2319_1_780 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_727

@[reducible] noncomputable def ec11169_2319_1_781 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_733

@[reducible] noncomputable def ec11169_2319_1_782 :
    Nat → Real → Prop :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_723

@[reducible] noncomputable def ec11169_2319_1_788 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_798 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_781

theorem ec11169_2319_1_800 :
    @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec11169_2319_1_591 (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false ec11169_2319_1_591 (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_801 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_692 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_692) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_692 ec11169_2319_1_66

@[reducible] noncomputable def ec11169_2319_1_802 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_804 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_780

@[reducible] noncomputable def ec11169_2319_1_805 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_768

@[reducible] noncomputable def ec11169_2319_1_806 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_771

@[reducible] noncomputable def ec11169_2319_1_807 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_772

@[reducible] noncomputable def ec11169_2319_1_808 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_784

@[reducible] noncomputable def ec11169_2319_1_812 :
    Nat → Nat → Prop :=
  fun (B₀ i : Nat) ↦ ec11169_2319_1_725 B₀ (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_813 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_57) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_57 (ec11169_2319_1_568 C) ec11169_2319_1_404

@[reducible] noncomputable def ec11169_2319_1_816 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec11169_2319_1_40) :=
  ec11169_2319_1_99 ec11169_2319_1_615 ec11169_2319_1_272

@[reducible] noncomputable def ec11169_2319_1_817 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  ec11169_2319_1_103 ec11169_2319_1_591 ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_818 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_808

@[reducible] noncomputable def ec11169_2319_1_823 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_805

@[reducible] noncomputable def ec11169_2319_1_824 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_806

@[reducible] noncomputable def ec11169_2319_1_826 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (i : Nat) ↦ ec11169_2319_1_748 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_827 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec11169_2319_1_40) :=
  ec11169_2319_1_99 ec11169_2319_1_64 ec11169_2319_1_687

@[reducible] noncomputable def ec11169_2319_1_830 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_807

@[reducible] noncomputable def ec11169_2319_1_831 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_804

@[reducible] noncomputable def ec11169_2319_1_834 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_798

@[reducible] noncomputable def ec11169_2319_1_835 :
    Nat → Nat → Prop :=
  fun (C i : Nat) ↦ ec11169_2319_1_782 C (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_838 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_824

@[reducible] noncomputable def ec11169_2319_1_839 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_834

@[reducible] noncomputable def ec11169_2319_1_840 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) ec11169_2319_1_45 ec11169_2319_1_615 ec11169_2319_1_407

@[reducible] noncomputable def ec11169_2319_1_841 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_781 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_781) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_781 ec11169_2319_1_62

@[reducible] noncomputable def ec11169_2319_1_842 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_830

@[reducible] noncomputable def ec11169_2319_1_843 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_818

@[reducible] noncomputable def ec11169_2319_1_847 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec11169_2319_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec11169_2319_1_56 ec11169_2319_1_615 ec11169_2319_1_424

@[reducible] noncomputable def ec11169_2319_1_849 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) ec11169_2319_1_51) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) ec11169_2319_1_51 ec11169_2319_1_615 ec11169_2319_1_401

@[reducible] noncomputable def ec11169_2319_1_850 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (i : Nat) ↦ ec11169_2319_1_788 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_823

@[reducible] noncomputable def ec11169_2319_1_852 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_2 ec11169_2319_1_615 ec11169_2319_1_446

@[reducible] noncomputable def ec11169_2319_1_853 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_831

@[reducible] noncomputable def ec11169_2319_1_854 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec11169_2319_1_60) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec11169_2319_1_60 ec11169_2319_1_615 ec11169_2319_1_369

@[reducible] noncomputable def ec11169_2319_1_858 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_300 ec11169_2319_1_730

@[reducible] noncomputable def ec11169_2319_1_862 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_300 ec11169_2319_1_737

@[reducible] noncomputable def ec11169_2319_1_869 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Prop :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (i : Nat) ↦ ec11169_2319_1_802 K ec_h0 ec_h1 Q (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_871 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_300 ec11169_2319_1_742

@[reducible] noncomputable def ec11169_2319_1_876 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_842

@[reducible] noncomputable def ec11169_2319_1_880 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_853

@[reducible] noncomputable def ec11169_2319_1_882 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_843

@[reducible] noncomputable def ec11169_2319_1_885 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_839

@[reducible] noncomputable def ec11169_2319_1_887 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_838

@[reducible] noncomputable def ec11169_2319_1_891 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_851

theorem ec11169_2319_1_894 :
    ∀ (B₀ : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_686 B₀) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (B₀ : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_686 B₀) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_895 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_882

@[reducible] noncomputable def ec11169_2319_1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_880

@[reducible] noncomputable def ec11169_2319_1_897 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_887

theorem ec11169_2319_1_898 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_697 K ec_h0 ec_h1 Q) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_899 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_891

@[reducible] noncomputable def ec11169_2319_1_902 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_885

@[reducible] noncomputable def ec11169_2319_1_904 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_876

theorem ec11169_2319_1_905 :
    ∀ (C : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_717 C) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_717 C) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_910 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_103 (ec11169_2319_1_686 B₀) ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_912 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_169 ec11169_2319_1_816

@[reducible] noncomputable def ec11169_2319_1_916 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_169 ec11169_2319_1_827

@[reducible] noncomputable def ec11169_2319_1_919 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec11169_2319_1_153 ec11169_2319_1_817

theorem ec11169_2319_1_921 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_732 K ec_h0 ec_h1 Q) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_922 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_895

@[reducible] noncomputable def ec11169_2319_1_924 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_904

@[reducible] noncomputable def ec11169_2319_1_925 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_902

@[reducible] noncomputable def ec11169_2319_1_926 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_897

@[reducible] noncomputable def ec11169_2319_1_927 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_899

@[reducible] noncomputable def ec11169_2319_1_928 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_896

@[reducible] noncomputable def ec11169_2319_1_929 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_103 (ec11169_2319_1_697 K ec_h0 ec_h1 Q) ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_935 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (C : Nat) ↦ ec11169_2319_1_103 (ec11169_2319_1_717 C) ec11169_2319_1_402

theorem ec11169_2319_1_940 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_745 K ec_h0 ec_h1 Q) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_942 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2319_1_116 ec11169_2319_1_854

@[reducible] noncomputable def ec11169_2319_1_943 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2319_1_84 ec11169_2319_1_847

@[reducible] noncomputable def ec11169_2319_1_945 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_926

@[reducible] noncomputable def ec11169_2319_1_946 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_925

@[reducible] noncomputable def ec11169_2319_1_947 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_924

@[reducible] noncomputable def ec11169_2319_1_949 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_103 (ec11169_2319_1_732 K ec_h0 ec_h1 Q) ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_951 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_927

@[reducible] noncomputable def ec11169_2319_1_954 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_100) :=
  fun (C : Nat) ↦ ec11169_2319_1_160 (ec11169_2319_1_545 C) (ec11169_2319_1_623 C)

@[reducible] noncomputable def ec11169_2319_1_960 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec11169_2319_1_591 (ec11169_2319_1_688 sa C)

@[reducible] noncomputable def ec11169_2319_1_964 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_103 (ec11169_2319_1_745 K ec_h0 ec_h1 Q) ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_967 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_946 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060123496448) ec11169_2319_1_946

@[reducible] noncomputable def ec11169_2319_1_985 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_947

@[reducible] noncomputable def ec11169_2319_1_988 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_945

@[reducible] noncomputable def ec11169_2319_1_1000 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_885 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_885) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_885 (ec11169_2319_1_150 sa)

@[reducible] noncomputable def ec11169_2319_1_1004 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B₀ : Nat) ↦ ec11169_2319_1_153 (ec11169_2319_1_910 B₀)

@[reducible] noncomputable def ec11169_2319_1_1029 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real → Prop :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (nat_lit 3)

@[reducible] noncomputable def ec11169_2319_1_1034 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_988

@[reducible] noncomputable def ec11169_2319_1_1044 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_153 (ec11169_2319_1_929 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_1057 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ ec11169_2319_1_153 (ec11169_2319_1_935 C)

@[reducible] noncomputable def ec11169_2319_1_1075 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) ec11169_2319_1_69 ec11169_2319_1_615 ec11169_2319_1_654

@[reducible] noncomputable def ec11169_2319_1_1076 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_153 (ec11169_2319_1_949 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_1095 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_153 (ec11169_2319_1_964 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_2319_1_1111 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ ec11169_2319_1_314 (ec11169_2319_1_954 C)

@[reducible] noncomputable def ec11169_2319_1_1114 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Prop :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i : Nat) ↦ ec11169_2319_1_1029 sa C (ec11169_2319_1_37 i)

theorem ec11169_2319_1_1184 :
    ∀ (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec11169_2319_1_960 sa C) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec11169_2319_1_35 :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec11169_2319_1_960 sa C) (nat_lit 3) Nat ec11169_2319_1_35 (fun (x : Nat) ↦ x) ec11169_2319_1_90

@[reducible] noncomputable def ec11169_2319_1_1201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2319_1_43) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_103 (ec11169_2319_1_960 sa C) ec11169_2319_1_402

@[reducible] noncomputable def ec11169_2319_1_1223 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  ec11169_2319_1_87 ec11169_2319_1_700 ec11169_2319_1_800

@[reducible] noncomputable def ec11169_2319_1_1247 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_153 (ec11169_2319_1_1201 sa C)

@[reducible] noncomputable def ec11169_2319_1_1328 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 419434594308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 419434594308) ec11169_2319_1_92) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 419434594308) ec11169_2319_1_92 (ec11169_2319_1_960 sa C) ec11169_2319_1_655

@[reducible] noncomputable def ec11169_2319_1_1403 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 419434594308) ec11169_2319_1_175 (ec11169_2319_1_1328 sa C)

@[reducible] noncomputable def ec11169_2319_1_1888 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec11169_2319_1_35 :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ : Nat) ↦ ec11169_2319_1_349 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_812 B₀) (ec11169_2319_1_894 B₀)) (ec11169_2319_1_87 (ec11169_2319_1_869 K ec_h0 ec_h1 Q) (ec11169_2319_1_940 K ec_h0 ec_h1 Q))) (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_1114 sa C) (ec11169_2319_1_1184 sa C)) ec11169_2319_1_1223)) (ec11169_2319_1_93 (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_835 C) (ec11169_2319_1_905 C)) ec11169_2319_1_1223) (ec11169_2319_1_93 (ec11169_2319_1_87 (ec11169_2319_1_826 K ec_h0 ec_h1 Q) (ec11169_2319_1_898 K ec_h0 ec_h1 Q)) (ec11169_2319_1_87 (ec11169_2319_1_850 K ec_h0 ec_h1 Q) (ec11169_2319_1_921 K ec_h0 ec_h1 Q))))) (ec11169_2319_1_93 ec11169_2319_1_833 ec11169_2319_1_833))

@[reducible] noncomputable def ec11169_2319_1_1940 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_960 sa C

@[reducible] noncomputable def ec11169_2319_1_1942 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C : Nat) ↦ ec11169_2319_1_1403 sa C

@[reducible] noncomputable def ec11169_2319_1_1957 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 i)

@[reducible] noncomputable def ec11169_2319_1_1959 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_37 m)

@[reducible] noncomputable def ec11169_2319_1_1961 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_455 i (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)

@[reducible] noncomputable def ec11169_2319_1_1967 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_105 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1968 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_201 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1969 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_732 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1970 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_697 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1972 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_86 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1973 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1931 m)

@[reducible] noncomputable def ec11169_2319_1_1976 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_264 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1977 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_228 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1978 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_37 (ec11169_2319_1_1961 sa i)

@[reducible] noncomputable def ec11169_2319_1_1979 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_745 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1982 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_453 (ec11169_2319_1_37 i) (OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams.J sa)

@[reducible] noncomputable def ec11169_2319_1_1986 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_212 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1989 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_147 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1992 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_73 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1996 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_357 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_1999 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_389 C (ec11169_2319_1_1959 m)

@[reducible] noncomputable def ec11169_2319_1_2002 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1956 C m)

@[reducible] noncomputable def ec11169_2319_1_2004 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1959 m)

@[reducible] noncomputable def ec11169_2319_1_2005 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1957 i)

@[reducible] noncomputable def ec11169_2319_1_2007 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_159 (ec11169_2319_1_79 sa) (ec11169_2319_1_1957 i)

@[reducible] noncomputable def ec11169_2319_1_2009 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1978 sa i)

@[reducible] noncomputable def ec11169_2319_1_2012 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1962 C m)

@[reducible] noncomputable def ec11169_2319_1_2013 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_389 C (ec11169_2319_1_1973 m)

@[reducible] noncomputable def ec11169_2319_1_2014 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_646 C (ec11169_2319_1_1973 m)

@[reducible] noncomputable def ec11169_2319_1_2017 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1982 sa i)

@[reducible] noncomputable def ec11169_2319_1_2018 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec11169_2319_1_159 (ec11169_2319_1_2004 m)

@[reducible] noncomputable def ec11169_2319_1_2023 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2004 m)

@[reducible] noncomputable def ec11169_2319_1_2026 :
    Nat → Real :=
  fun (m : Nat) ↦ ec11169_2319_1_2018 m ec11169_2319_1_216

@[reducible] noncomputable def ec11169_2319_1_2027 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_1999 C m)

@[reducible] noncomputable def ec11169_2319_1_2030 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2001 C m)

@[reducible] noncomputable def ec11169_2319_1_2031 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec11169_2319_1_39) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec11169_2319_1_39 (ec11169_2319_1_1957 i) ec11169_2319_1_382

@[reducible] noncomputable def ec11169_2319_1_2036 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2002 C m)

@[reducible] noncomputable def ec11169_2319_1_2040 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2005 i)

@[reducible] noncomputable def ec11169_2319_1_2045 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2018 m (ec11169_2319_1_67 C)

@[reducible] noncomputable def ec11169_2319_1_2048 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2014 C m)

@[reducible] noncomputable def ec11169_2319_1_2050 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_902 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_902) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_902 (ec11169_2319_1_2004 m)

@[reducible] noncomputable def ec11169_2319_1_2056 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2007 sa i)

@[reducible] noncomputable def ec11169_2319_1_2058 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_633 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_633) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_633 (ec11169_2319_1_2005 i)

@[reducible] noncomputable def ec11169_2319_1_2061 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_150 sa) (ec11169_2319_1_2005 i)

@[reducible] noncomputable def ec11169_2319_1_2062 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2009 sa i)

@[reducible] noncomputable def ec11169_2319_1_2071 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2079 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_25) :=
  fun (C m : Nat) ↦ ec11169_2319_1_75 (ec11169_2319_1_2033 C m) ec11169_2319_1_393

@[reducible] noncomputable def ec11169_2319_1_2081 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) ec11169_2319_1_46) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) ec11169_2319_1_46 (ec11169_2319_1_2005 i) ec11169_2319_1_387

@[reducible] noncomputable def ec11169_2319_1_2083 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_834 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_834) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_834 (ec11169_2319_1_2014 C m)

@[reducible] noncomputable def ec11169_2319_1_2087 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_798 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_798) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_798 (ec11169_2319_1_2030 C m)

@[reducible] noncomputable def ec11169_2319_1_2088 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_733 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_733) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_733 (ec11169_2319_1_2040 i)

@[reducible] noncomputable def ec11169_2319_1_2089 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2056 sa i)

@[reducible] noncomputable def ec11169_2319_1_2090 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2053 C m)

@[reducible] noncomputable def ec11169_2319_1_2092 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_34 (ec11169_2319_1_2056 sa i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec11169_2319_1_2093 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2075 C m)

@[reducible] noncomputable def ec11169_2319_1_2094 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) ec11169_2319_1_52) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) ec11169_2319_1_52 (ec11169_2319_1_2033 C m) ec11169_2319_1_406

@[reducible] noncomputable def ec11169_2319_1_2096 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2080 C m)

@[reducible] noncomputable def ec11169_2319_1_2097 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_25) :=
  fun (C m : Nat) ↦ ec11169_2319_1_75 (ec11169_2319_1_2071 C m) ec11169_2319_1_684

@[reducible] noncomputable def ec11169_2319_1_2100 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) ec11169_2319_1_9) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) ec11169_2319_1_9 (ec11169_2319_1_2033 C m) ec11169_2319_1_440

@[reducible] noncomputable def ec11169_2319_1_2101 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_925 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_925) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_925 (ec11169_2319_1_2062 sa i)

@[reducible] noncomputable def ec11169_2319_1_2102 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2072 C m)

@[reducible] noncomputable def ec11169_2319_1_2104 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194304002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194304002640) ec11169_2319_1_182) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194304002640) ec11169_2319_1_182 (ec11169_2319_1_2040 i) ec11169_2319_1_1075

@[reducible] noncomputable def ec11169_2319_1_2106 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) ec11169_2319_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_839) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_839 (ec11169_2319_1_2056 sa i)

@[reducible] noncomputable def ec11169_2319_1_2108 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2071 C m)

@[reducible] noncomputable def ec11169_2319_1_2110 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_117) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_117 (ec11169_2319_1_2023 m) (ec11169_2319_1_813 C)

@[reducible] noncomputable def ec11169_2319_1_2111 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2090 C m)

@[reducible] noncomputable def ec11169_2319_1_2113 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2085 C m)

@[reducible] noncomputable def ec11169_2319_1_2115 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_72) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_72 (ec11169_2319_1_2062 sa i) ec11169_2319_1_852

@[reducible] noncomputable def ec11169_2319_1_2116 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_33) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_33 (ec11169_2319_1_2045 C m) ec11169_2319_1_421

@[reducible] noncomputable def ec11169_2319_1_2117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_41) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_41 (ec11169_2319_1_2062 sa i) ec11169_2319_1_377

@[reducible] noncomputable def ec11169_2319_1_2119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_54) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_54 (ec11169_2319_1_2062 sa i) ec11169_2319_1_443

@[reducible] noncomputable def ec11169_2319_1_2120 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) (nat_lit 1) (ec11169_2319_1_2030 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115293303383969707753472))

@[reducible] noncomputable def ec11169_2319_1_2122 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_42) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_42 (ec11169_2319_1_2045 C m) ec11169_2319_1_359

@[reducible] noncomputable def ec11169_2319_1_2124 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2096 C m)

@[reducible] noncomputable def ec11169_2319_1_2125 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2102 C m)

@[reducible] noncomputable def ec11169_2319_1_2127 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2093 C m)

@[reducible] noncomputable def ec11169_2319_1_2128 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_107) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) ec11169_2319_1_107 (ec11169_2319_1_2071 C m) ec11169_2319_1_840

@[reducible] noncomputable def ec11169_2319_1_2130 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714464768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714464768) ec11169_2319_1_44) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714464768) ec11169_2319_1_44 (ec11169_2319_1_2072 C m) ec11169_2319_1_361

@[reducible] noncomputable def ec11169_2319_1_2131 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194304002640) ec11169_2319_1_344 (ec11169_2319_1_2104 i)

@[reducible] noncomputable def ec11169_2319_1_2133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_70 (ec11169_2319_1_150 sa) (ec11169_2319_1_2092 sa i)

@[reducible] noncomputable def ec11169_2319_1_2136 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2319_1_2121 C m)

@[reducible] noncomputable def ec11169_2319_1_2146 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) ec11169_2319_1_26) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) ec11169_2319_1_26 (ec11169_2319_1_2093 C m) ec11169_2319_1_430

@[reducible] noncomputable def ec11169_2319_1_2147 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) ec11169_2319_1_6) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) ec11169_2319_1_6 (ec11169_2319_1_2093 C m) ec11169_2319_1_425

@[reducible] noncomputable def ec11169_2319_1_2151 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) ec11169_2319_1_19) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) ec11169_2319_1_19 (ec11169_2319_1_2093 C m) ec11169_2319_1_427

@[reducible] noncomputable def ec11169_2319_1_2156 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 193428131138340667785320) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 193428131138340667785320) ec11169_2319_1_89) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 193428131138340667785320) ec11169_2319_1_89 (ec11169_2319_1_2102 C m) ec11169_2319_1_849

@[reducible] noncomputable def ec11169_2319_1_2159 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714464768) ec11169_2319_1_82 (ec11169_2319_1_2130 C m)

@[reducible] noncomputable def ec11169_2319_1_2160 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) ec11169_2319_1_71) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) ec11169_2319_1_71 (ec11169_2319_1_2005 i) (ec11169_2319_1_2031 i)

@[reducible] noncomputable def ec11169_2319_1_2161 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_10) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_10 ec11169_2319_1_127 (ec11169_2319_1_2120 C m)

@[reducible] noncomputable def ec11169_2319_1_2162 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_197) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_197 ec11169_2319_1_615 (ec11169_2319_1_2110 C m)

@[reducible] noncomputable def ec11169_2319_1_2167 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) (nat_lit 1) (ec11169_2319_1_2093 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004))

@[reducible] noncomputable def ec11169_2319_1_2172 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_49) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_49 (ec11169_2319_1_2124 C m) ec11169_2319_1_437

@[reducible] noncomputable def ec11169_2319_1_2177 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_70 (ec11169_2319_1_2005 i) (ec11169_2319_1_2092 sa i)

@[reducible] noncomputable def ec11169_2319_1_2180 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 193428131138340667785320) ec11169_2319_1_203 (ec11169_2319_1_2156 C m)

@[reducible] noncomputable def ec11169_2319_1_2184 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516699086852) ec11169_2319_1_168 (ec11169_2319_1_2160 i)

@[reducible] noncomputable def ec11169_2319_1_2198 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_161 (ec11169_2319_1_2072 C m) (ec11169_2319_1_2079 C m)

@[reducible] noncomputable def ec11169_2319_1_2199 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790694662148) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790694662148) ec11169_2319_1_76) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790694662148) ec11169_2319_1_76 (ec11169_2319_1_2040 i) (ec11169_2319_1_2081 i)

@[reducible] noncomputable def ec11169_2319_1_2204 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_100) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_160 (ec11169_2319_1_2005 i) (ec11169_2319_1_2133 sa i)

@[reducible] noncomputable def ec11169_2319_1_2205 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_308 (ec11169_2319_1_2198 C m)

@[reducible] noncomputable def ec11169_2319_1_2206 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_317) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_317 (ec11169_2319_1_79 sa) (ec11169_2319_1_2162 C m)

@[reducible] noncomputable def ec11169_2319_1_2207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_100) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_160 (ec11169_2319_1_150 sa) (ec11169_2319_1_2177 sa i)

@[reducible] noncomputable def ec11169_2319_1_2216 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_314 (ec11169_2319_1_2207 sa i)

@[reducible] noncomputable def ec11169_2319_1_2218 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_314 (ec11169_2319_1_2204 sa i)

@[reducible] noncomputable def ec11169_2319_1_2223 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_81) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_81 (ec11169_2319_1_2026 m) (ec11169_2319_1_2122 C m)

@[reducible] noncomputable def ec11169_2319_1_2225 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790694662148) ec11169_2319_1_170 (ec11169_2319_1_2199 i)

@[reducible] noncomputable def ec11169_2319_1_2226 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_83) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_83 (ec11169_2319_1_2026 m) (ec11169_2319_1_2116 C m)

@[reducible] noncomputable def ec11169_2319_1_2235 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) ec11169_2319_1_106) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431614271521268) ec11169_2319_1_106 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2094 C m)

@[reducible] noncomputable def ec11169_2319_1_2236 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) ec11169_2319_1_109) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29514790513431613714465768) ec11169_2319_1_109 (ec11169_2319_1_2072 C m) (ec11169_2319_1_2100 C m)

@[reducible] noncomputable def ec11169_2319_1_2237 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_187) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_187 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2115 sa i)

@[reducible] noncomputable def ec11169_2319_1_2238 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_97) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_97 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2119 sa i)

@[reducible] noncomputable def ec11169_2319_1_2240 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2319_1_77) :=
  fun (C m : Nat) ↦ ec11169_2319_1_161 (ec11169_2319_1_2102 C m) (ec11169_2319_1_2097 C m)

@[reducible] noncomputable def ec11169_2319_1_2241 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_96) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_96 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2117 sa i)

@[reducible] noncomputable def ec11169_2319_1_2243 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_308 (ec11169_2319_1_2240 C m)

@[reducible] noncomputable def ec11169_2319_1_2252 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_80) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_80 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2161 C m)

@[reducible] noncomputable def ec11169_2319_1_2256 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_165) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_165 ec11169_2319_1_615 (ec11169_2319_1_2226 C m)

@[reducible] noncomputable def ec11169_2319_1_2258 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_192) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_192 ec11169_2319_1_615 (ec11169_2319_1_2223 C m)

@[reducible] noncomputable def ec11169_2319_1_2261 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431614271521268) ec11169_2319_1_194 (ec11169_2319_1_2235 C m)

@[reducible] noncomputable def ec11169_2319_1_2267 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29514790513431613714465768) ec11169_2319_1_157 (ec11169_2319_1_2236 C m)

@[reducible] noncomputable def ec11169_2319_1_2268 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_322) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_322 ec11169_2319_1_214 (ec11169_2319_1_2237 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2273 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) ec11169_2319_1_114) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694632404) ec11169_2319_1_114 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2146 C m)

@[reducible] noncomputable def ec11169_2319_1_2275 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_193) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 483570327845851669463640) ec11169_2319_1_193 (ec11169_2319_1_2102 C m) (ec11169_2319_1_2128 C m)

@[reducible] noncomputable def ec11169_2319_1_2276 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) ec11169_2319_1_74) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673316300756) ec11169_2319_1_74 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2147 C m)

@[reducible] noncomputable def ec11169_2319_1_2281 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) ec11169_2319_1_23) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) ec11169_2319_1_23 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2167 C m)

@[reducible] noncomputable def ec11169_2319_1_2282 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_166) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_166 (ec11169_2319_1_150 sa) (ec11169_2319_1_2238 sa i)

@[reducible] noncomputable def ec11169_2319_1_2286 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_148) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_148 ec11169_2319_1_615 (ec11169_2319_1_2252 C m)

@[reducible] noncomputable def ec11169_2319_1_2290 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 483570327845851669463640) ec11169_2319_1_311 (ec11169_2319_1_2275 C m)

@[reducible] noncomputable def ec11169_2319_1_2303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673316300756) ec11169_2319_1_152 (ec11169_2319_1_2276 C m)

@[reducible] noncomputable def ec11169_2319_1_2304 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_341) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_341 ec11169_2319_1_214 (ec11169_2319_1_2258 C m)

@[reducible] noncomputable def ec11169_2319_1_2306 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_303) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_303 ec11169_2319_1_214 (ec11169_2319_1_2256 C m)

@[reducible] noncomputable def ec11169_2319_1_2308 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516694632404) ec11169_2319_1_156 (ec11169_2319_1_2273 C m)

@[reducible] noncomputable def ec11169_2319_1_2310 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec11169_2319_1_68 (ec11169_2319_1_2281 C m)

@[reducible] noncomputable def ec11169_2319_1_2313 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) ec11169_2319_1_91) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439850673320755204) ec11169_2319_1_91 (ec11169_2319_1_2127 C m) (ec11169_2319_1_2151 C m)

@[reducible] noncomputable def ec11169_2319_1_2315 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_78) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_78 (ec11169_2319_1_2093 C m) (ec11169_2319_1_2172 C m)

@[reducible] noncomputable def ec11169_2319_1_2324 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_335) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_335 ec11169_2319_1_615 (ec11169_2319_1_2282 sa i)

@[reducible] noncomputable def ec11169_2319_1_2325 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_270) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_270 ec11169_2319_1_214 (ec11169_2319_1_2286 C m)

@[reducible] noncomputable def ec11169_2319_1_2330 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439850673320755204) ec11169_2319_1_200 (ec11169_2319_1_2313 C m)

@[reducible] noncomputable def ec11169_2319_1_2331 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_444) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_444 ec11169_2319_1_354 (ec11169_2319_1_2306 C m)

@[reducible] noncomputable def ec11169_2319_1_2334 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_195) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_195 (ec11169_2319_1_2026 m) (ec11169_2319_1_2241 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2335 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_436) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_436 ec11169_2319_1_354 (ec11169_2319_1_2304 C m)

@[reducible] noncomputable def ec11169_2319_1_2338 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_413) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_413 ec11169_2319_1_214 (ec11169_2319_1_2324 sa i)

@[reducible] noncomputable def ec11169_2319_1_2340 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_372) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_372 (ec11169_2319_1_2125 C m) (ec11169_2319_1_2206 sa C m)

@[reducible] noncomputable def ec11169_2319_1_2341 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_310) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_310 ec11169_2319_1_615 (ec11169_2319_1_2334 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2343 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_365) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_365 (ec11169_2319_1_2026 m) (ec11169_2319_1_2268 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2349 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_417) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_417 ec11169_2319_1_214 (ec11169_2319_1_2341 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2350 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_468) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_468 ec11169_2319_1_354 (ec11169_2319_1_2343 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2353 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_474) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_474 (ec11169_2319_1_1940 sa C) (ec11169_2319_1_2340 sa C m)

@[reducible] noncomputable def ec11169_2319_1_2355 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_188) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_188 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2315 C m)

@[reducible] noncomputable def ec11169_2319_1_2359 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_434) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_434 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2325 C m)

@[reducible] noncomputable def ec11169_2319_1_2361 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_473) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_473 ec11169_2319_1_354 (ec11169_2319_1_2349 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2362 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_495) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_495 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2331 C m)

@[reducible] noncomputable def ec11169_2319_1_2363 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_486) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_486 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2335 C m)

@[reducible] noncomputable def ec11169_2319_1_2364 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_462) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_462 (ec11169_2319_1_2026 m) (ec11169_2319_1_2338 sa i)

@[reducible] noncomputable def ec11169_2319_1_2366 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_527) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_527 (ec11169_2319_1_1989 K ec_h0 ec_h1 Q) (ec11169_2319_1_2350 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2368 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_533) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_533 ec11169_2319_1_354 (ec11169_2319_1_2364 sa i m)

@[reducible] noncomputable def ec11169_2319_1_2369 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_532) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_532 (ec11169_2319_1_2005 i) (ec11169_2319_1_2353 sa C m)

@[reducible] noncomputable def ec11169_2319_1_2377 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_478) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_478 (ec11169_2319_1_2045 C m) (ec11169_2319_1_2359 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2379 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_547) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_547 (ec11169_2319_1_1969 K ec_h0 ec_h1 Q) (ec11169_2319_1_2366 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2380 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_518) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060123496448) ec11169_2319_1_518 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2362 C m)

@[reducible] noncomputable def ec11169_2319_1_2381 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_516) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_516 (ec11169_2319_1_2033 C m) (ec11169_2319_1_2363 C m)

@[reducible] noncomputable def ec11169_2319_1_2382 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_528) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_528 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2361 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_312) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_312 (ec11169_2319_1_2096 C m) (ec11169_2319_1_2355 C m)

@[reducible] noncomputable def ec11169_2319_1_2385 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_551) :=
  fun (C B₀ m : Nat) ↦ ec11169_2319_1_576 (ec11169_2319_1_63 B₀) (ec11169_2319_1_2380 C m)

@[reducible] noncomputable def ec11169_2319_1_2390 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_549) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_549 ec11169_2319_1_591 (ec11169_2319_1_2382 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2391 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_552) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_552 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2369 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2392 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_581) :=
  fun (C B₀ m : Nat) ↦ ec11169_2319_1_619 (ec11169_2319_1_686 B₀) (ec11169_2319_1_2385 C B₀ m)

@[reducible] noncomputable def ec11169_2319_1_2393 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_550) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_550 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2368 sa i m)

@[reducible] noncomputable def ec11169_2319_1_2394 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_551) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ ec11169_2319_1_576 (ec11169_2319_1_1986 K ec_h0 ec_h1 Q) (ec11169_2319_1_2380 C m)

@[reducible] noncomputable def ec11169_2319_1_2397 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_605) :=
  fun (C B₀ m : Nat) ↦ ec11169_2319_1_702 (ec11169_2319_1_2392 C B₀ m)

@[reducible] noncomputable def ec11169_2319_1_2399 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_381) :=
  fun (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_381 (ec11169_2319_1_1957 i) (ec11169_2319_1_2383 C m)

@[reducible] noncomputable def ec11169_2319_1_2400 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_556) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_556 (ec11169_2319_1_1992 K ec_h0 ec_h1 Q) (ec11169_2319_1_2381 C m)

@[reducible] noncomputable def ec11169_2319_1_2402 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_523) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_523 (ec11169_2319_1_2026 m) (ec11169_2319_1_2377 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2403 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_583) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_583 ec11169_2319_1_591 (ec11169_2319_1_2393 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2404 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_593) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_593 (ec11169_2319_1_150 sa) (ec11169_2319_1_2391 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2405 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_581) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ ec11169_2319_1_619 (ec11169_2319_1_1979 K ec_h0 ec_h1 Q) (ec11169_2319_1_2394 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2409 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_605) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ ec11169_2319_1_702 (ec11169_2319_1_2405 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2411 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_590) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_590 (ec11169_2319_1_2005 i) (ec11169_2319_1_2390 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2412 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_601) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_601 ec11169_2319_1_65 (ec11169_2319_1_2403 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2413 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_561) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_561 ec11169_2319_1_354 (ec11169_2319_1_2402 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2414 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_595) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_595 (ec11169_2319_1_1970 K ec_h0 ec_h1 Q) (ec11169_2319_1_2400 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2415 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_633) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_2058 i (ec11169_2319_1_2397 C B₀ m)

@[reducible] noncomputable def ec11169_2319_1_2417 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_659) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_776 (ec11169_2319_1_2415 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2419 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_466) :=
  fun (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507109835375550098304500) ec11169_2319_1_466 (ec11169_2319_1_2005 i) (ec11169_2319_1_2399 C i m)

@[reducible] noncomputable def ec11169_2319_1_2423 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_585) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_585 (ec11169_2319_1_2136 C m) (ec11169_2319_1_2379 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2424 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_692) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_801 (ec11169_2319_1_2417 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2426 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_599) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_599 ec11169_2319_1_65 (ec11169_2319_1_2411 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2428 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_584) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_584 (ec11169_2319_1_717 C) (ec11169_2319_1_2413 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2433 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507109835375550098304500) ec11169_2319_1_515 (ec11169_2319_1_2419 C i m)

@[reducible] noncomputable def ec11169_2319_1_2435 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_606) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_606 ec11169_2319_1_65 (ec11169_2319_1_2414 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2443 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_629) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_629 ec11169_2319_1_64 (ec11169_2319_1_2426 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2444 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_633) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_2058 i (ec11169_2319_1_2409 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2445 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_647) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_647 (ec11169_2319_1_2005 i) (ec11169_2319_1_2412 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2446 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_659) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_776 (ec11169_2319_1_2444 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2447 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_692) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_801 (ec11169_2319_1_2446 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2449 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_609) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_609 (ec11169_2319_1_2108 C m) (ec11169_2319_1_2404 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2452 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_612) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_612 (ec11169_2319_1_2005 i) (ec11169_2319_1_2423 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2453 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_660) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_660 ec11169_2319_1_64 (ec11169_2319_1_2445 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2454 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_639) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_639 (ec11169_2319_1_2005 i) (ec11169_2319_1_2435 K ec_h0 ec_h1 Q C m)

@[reducible] noncomputable def ec11169_2319_1_2455 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_733) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_2088 i (ec11169_2319_1_2424 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2456 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_781) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_841 (ec11169_2319_1_2455 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2457 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_696) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_696 ec11169_2319_1_66 (ec11169_2319_1_2453 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2462 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_602) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_602 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2428 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2463 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_667) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_667 ec11169_2319_1_64 (ec11169_2319_1_2454 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2464 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_676) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_676 (ec11169_2319_1_2040 i) (ec11169_2319_1_2443 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2466 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_733) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_2088 i (ec11169_2319_1_2447 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2468 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_781) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_841 (ec11169_2319_1_2466 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2469 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_699) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_699 ec11169_2319_1_66 (ec11169_2319_1_2463 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2470 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_693) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_693 ec11169_2319_1_66 (ec11169_2319_1_2464 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2473 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_625) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_625 (ec11169_2319_1_2040 i) (ec11169_2319_1_2452 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2475 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_628) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_628 (ec11169_2319_1_2089 sa i) (ec11169_2319_1_2449 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2476 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_798) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_2087 C m (ec11169_2319_1_2456 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2477 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_645) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_645 (ec11169_2319_1_2005 i) (ec11169_2319_1_2462 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2478 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_723) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_723 ec11169_2319_1_62 (ec11169_2319_1_2470 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2479 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_727) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_727 (ec11169_2319_1_2040 i) (ec11169_2319_1_2457 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2480 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_662) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_662 ec11169_2319_1_65 (ec11169_2319_1_2473 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2482 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_681) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_681 (ec11169_2319_1_545 C) (ec11169_2319_1_2475 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2484 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_780) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_780 ec11169_2319_1_62 (ec11169_2319_1_2479 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2486 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_707) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_707 ec11169_2319_1_64 (ec11169_2319_1_2480 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2487 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_798) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_2087 C m (ec11169_2319_1_2468 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2488 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_734) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_734 (ec11169_2319_1_2040 i) (ec11169_2319_1_2469 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2489 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_726) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_726 ec11169_2319_1_66 (ec11169_2319_1_2486 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2492 :
    Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_834) :=
  fun (C B₀ i m : Nat) ↦ ec11169_2319_1_2083 C m (ec11169_2319_1_2476 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2493 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_673) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_673 (ec11169_2319_1_2040 i) (ec11169_2319_1_2477 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2494 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_768) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_768 ec11169_2319_1_62 (ec11169_2319_1_2488 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2495 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_772) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_772 ec11169_2319_1_62 (ec11169_2319_1_2489 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2497 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_804) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_804 (ec11169_2319_1_2012 C m) (ec11169_2319_1_2484 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2498 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_705) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_705 ec11169_2319_1_65 (ec11169_2319_1_2493 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2499 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_834) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ ec11169_2319_1_2083 C m (ec11169_2319_1_2487 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2500 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_690) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_690 (ec11169_2319_1_2048 C m) (ec11169_2319_1_2482 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2501 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_784) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_784 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2478 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2504 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_736 (ec11169_2319_1_2500 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2509 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_739) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_739 ec11169_2319_1_64 (ec11169_2319_1_2498 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2520 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_839) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2106 sa i (ec11169_2319_1_2492 C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2522 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_805) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_805 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2494 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2523 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_771) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_771 ec11169_2319_1_66 (ec11169_2319_1_2509 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2525 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_885) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_1000 sa (ec11169_2319_1_2520 sa C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2526 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_831) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_831 (ec11169_2319_1_2013 C m) (ec11169_2319_1_2497 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2528 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_806) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_806 ec11169_2319_1_62 (ec11169_2319_1_2523 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2529 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_808) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_808 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2501 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2530 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_839) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2106 sa i (ec11169_2319_1_2499 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2531 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_807) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_807 (ec11169_2319_1_2113 C m) (ec11169_2319_1_2495 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2532 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_885) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_1000 sa (ec11169_2319_1_2530 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2533 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_823) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_823 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2522 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2534 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_902) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2050 m (ec11169_2319_1_2525 sa C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2535 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_818) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_818 (ec11169_2319_1_150 sa) (ec11169_2319_1_2529 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2539 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_853) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_853 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2526 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2540 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_902) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2050 m (ec11169_2319_1_2532 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2541 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_830) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_830 (ec11169_2319_1_2071 C m) (ec11169_2319_1_2531 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2542 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_824) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_824 (ec11169_2319_1_2111 C m) (ec11169_2319_1_2528 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2543 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_851) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_851 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2533 K ec_h0 ec_h1 Q C i m)

@[reducible] noncomputable def ec11169_2319_1_2544 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_843) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_843 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2535 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2545 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_925) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_2101 sa i (ec11169_2319_1_2534 sa C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2548 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_880) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_880 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2539 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2549 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C B₀ i m : Nat) ↦ ec11169_2319_1_967 (ec11169_2319_1_2545 sa C B₀ i m)

@[reducible] noncomputable def ec11169_2319_1_2565 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_891) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_891 (ec11169_2319_1_150 sa) (ec11169_2319_1_2543 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2566 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060123496448) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060123496448) ec11169_2319_1_925) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2101 sa i (ec11169_2319_1_2540 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2572 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_967 (ec11169_2319_1_2566 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2583 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_838) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_838 (ec11169_2319_1_2036 C m) (ec11169_2319_1_2542 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2584 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_842) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_842 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2541 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2585 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_882) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_882 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2544 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2587 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 70369447866448437828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 70369447866448437828) ec11169_2319_1_896) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 70369447866448437828) ec11169_2319_1_896 (ec11169_2319_1_2004 m) (ec11169_2319_1_2548 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2591 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 70369447866448437828) ec11169_2319_1_928 (ec11169_2319_1_2587 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2593 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_899) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_899 (ec11169_2319_1_2004 m) (ec11169_2319_1_2565 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2603 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_876) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_876 (ec11169_2319_1_150 sa) (ec11169_2319_1_2584 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2606 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14073889573289688692) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14073889573289688692) ec11169_2319_1_895) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14073889573289688692) ec11169_2319_1_895 (ec11169_2319_1_2004 m) (ec11169_2319_1_2585 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2607 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_887) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_887 (ec11169_2319_1_2027 C m) (ec11169_2319_1_2583 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2611 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14073889573289688692) ec11169_2319_1_922 (ec11169_2319_1_2606 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2624 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_897) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_897 (ec11169_2319_1_136 C) (ec11169_2319_1_2607 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2625 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 9444827413249156060119302144) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9444827413249156060119302144) ec11169_2319_1_927) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 9444827413249156060119302144) ec11169_2319_1_927 (ec11169_2319_1_2062 sa i) (ec11169_2319_1_2593 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2626 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_904) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_904 (ec11169_2319_1_2030 C m) (ec11169_2319_1_2603 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2627 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9444827413249156060119302144) ec11169_2319_1_951 (ec11169_2319_1_2625 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2644 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_926) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_926 (ec11169_2319_1_2004 m) (ec11169_2319_1_2624 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2645 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_924) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_924 (ec11169_2319_1_2014 C m) (ec11169_2319_1_2626 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2646 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_947) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 144116629230066974466048) ec11169_2319_1_947 (ec11169_2319_1_2004 m) (ec11169_2319_1_2645 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2647 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_945) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_945 (ec11169_2319_1_2056 sa i) (ec11169_2319_1_2644 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2650 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 144116629230066974466048) ec11169_2319_1_985 (ec11169_2319_1_2646 K ec_h0 ec_h1 Q sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2665 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115293303383969707753472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115293303383969707753472) ec11169_2319_1_988) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115293303383969707753472) ec11169_2319_1_988 (ec11169_2319_1_150 sa) (ec11169_2319_1_2647 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_2669 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115293303383969707753472) ec11169_2319_1_1034 (ec11169_2319_1_2665 sa C i m)

@[reducible] noncomputable def ec11169_2319_1_3210 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 483570327845851669463640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 483570327845851669463640) ec11169_2319_1_107) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2128 C m

@[reducible] noncomputable def ec11169_2319_1_3211 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694632404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694632404) ec11169_2319_1_26) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2146 C m

@[reducible] noncomputable def ec11169_2319_1_3217 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2308 C m

@[reducible] noncomputable def ec11169_2319_1_3219 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2159 C m

@[reducible] noncomputable def ec11169_2319_1_3222 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673320755204) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673320755204) ec11169_2319_1_19) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2151 C m

@[reducible] noncomputable def ec11169_2319_1_3231 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431613714465768) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431613714465768) ec11169_2319_1_9) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2100 C m

@[reducible] noncomputable def ec11169_2319_1_3250 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_78) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2315 C m

@[reducible] noncomputable def ec11169_2319_1_3257 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2261 C m

@[reducible] noncomputable def ec11169_2319_1_3262 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2089 sa i

@[reducible] noncomputable def ec11169_2319_1_3265 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2310 C m

@[reducible] noncomputable def ec11169_2319_1_3268 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439850673316300756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439850673316300756) ec11169_2319_1_6) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2147 C m

@[reducible] noncomputable def ec11169_2319_1_3275 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2243 C m

@[reducible] noncomputable def ec11169_2319_1_3278 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_49) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2172 C m

@[reducible] noncomputable def ec11169_2319_1_3283 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29514790513431614271521268) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29514790513431614271521268) ec11169_2319_1_52) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2094 C m

@[reducible] noncomputable def ec11169_2319_1_3293 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2205 C m

@[reducible] noncomputable def ec11169_2319_1_3296 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2330 C m

@[reducible] noncomputable def ec11169_2319_1_3300 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2267 C m

@[reducible] noncomputable def ec11169_2319_1_3307 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec11169_2319_1_2303 C m

@[reducible] noncomputable def ec11169_2319_1_3323 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_312) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2383 C m

@[reducible] noncomputable def ec11169_2319_1_3326 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2056 sa i

@[reducible] noncomputable def ec11169_2319_1_3329 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec11169_2319_1_2167 C m

@[reducible] noncomputable def ec11169_2319_1_3342 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2433 C i m

@[reducible] noncomputable def ec11169_2319_1_3347 :
    Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507109835375550098304500) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507109835375550098304500) ec11169_2319_1_381) :=
  fun (C i m : Nat) ↦ ec11169_2319_1_2399 C i m

@[reducible] noncomputable def ec11169_2319_1_3348 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_317) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C m : Nat) ↦ ec11169_2319_1_2206 sa C m

@[reducible] noncomputable def ec11169_2319_1_3354 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1661509641694961392745782830098022420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1661509641694961392745782830098022420) ec11169_2319_1_593) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2404 sa C i m

@[reducible] noncomputable def ec11169_2319_1_3394 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2056 sa i

@[reducible] noncomputable def ec11169_2319_1_3408 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2062 sa i

@[reducible] noncomputable def ec11169_2319_1_3414 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2062 sa i

@[reducible] noncomputable def ec11169_2319_1_3421 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2062 sa i

@[reducible] noncomputable def ec11169_2319_1_3422 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1992 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_3435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2056 sa i

@[reducible] noncomputable def ec11169_2319_1_3436 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_2319_1_1972 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_2319_1_3440 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 144116629230066974466048) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 144116629230066974466048) ec11169_2319_1_842) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (C i m : Nat) ↦ ec11169_2319_1_2584 K ec_h0 ec_h1 Q sa C i m

@[reducible] noncomputable def ec11169_2319_1_3452 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2216 sa i

@[reducible] noncomputable def ec11169_2319_1_3455 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2092 sa i

@[reducible] noncomputable def ec11169_2319_1_3462 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2319_1_16) :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2177 sa i

@[reducible] noncomputable def ec11169_2319_1_3466 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams → Nat → Real :=
  fun (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (i : Nat) ↦ ec11169_2319_1_2056 sa i

@[reducible] noncomputable def ec11169_2560_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_13 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) (nat_lit 1)

@[reducible] noncomputable def ec11169_2560_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) ec11169_2560_1_47

@[reducible] noncomputable def ec11169_2560_1_55 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2560_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec11169_2560_1_32

@[reducible] noncomputable def ec11169_2560_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec11169_2560_1_21

@[reducible] noncomputable def ec11169_2560_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec11169_2560_1_41

@[reducible] noncomputable def ec11169_2560_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_48

@[reducible] noncomputable def ec11169_2560_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec11169_2560_1_22

@[reducible] noncomputable def ec11169_2560_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec11169_2560_1_23

@[reducible] noncomputable def ec11169_2560_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_20

@[reducible] noncomputable def ec11169_2560_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_12

@[reducible] noncomputable def ec11169_2560_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_19

@[reducible] noncomputable def ec11169_2560_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2560_1_8

@[reducible] noncomputable def ec11169_2560_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_10

@[reducible] noncomputable def ec11169_2560_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_34

@[reducible] noncomputable def ec11169_2560_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) ec11169_2560_1_50

@[reducible] noncomputable def ec11169_2560_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_32

@[reducible] noncomputable def ec11169_2560_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) ec11169_2560_1_35

@[reducible] noncomputable def ec11169_2560_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) ec11169_2560_1_37

@[reducible] noncomputable def ec11169_2560_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_14

@[reducible] noncomputable def ec11169_2560_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec11169_2560_1_45

@[reducible] noncomputable def ec11169_2560_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) ec11169_2560_1_28

@[reducible] noncomputable def ec11169_2560_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_4

@[reducible] noncomputable def ec11169_2560_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec11169_2560_1_0

@[reducible] noncomputable def ec11169_2560_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec11169_2560_1_25

@[reducible] noncomputable def ec11169_2560_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_24

@[reducible] noncomputable def ec11169_2560_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) ec11169_2560_1_30

@[reducible] noncomputable def ec11169_2560_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) ec11169_2560_1_1

@[reducible] noncomputable def ec11169_2560_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) ec11169_2560_1_18

@[reducible] noncomputable def ec11169_2560_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) ec11169_2560_1_7

@[reducible] noncomputable def ec11169_2560_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2560_1_16

@[reducible] noncomputable def ec11169_2560_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) ec11169_2560_1_29

@[reducible] noncomputable def ec11169_2560_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) ec11169_2560_1_11

@[reducible] noncomputable def ec11169_2560_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) ec11169_2560_1_91

@[reducible] noncomputable def ec11169_2560_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_64

@[reducible] noncomputable def ec11169_2560_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_69

@[reducible] noncomputable def ec11169_2560_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_79

@[reducible] noncomputable def ec11169_2560_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) ec11169_2560_1_72

@[reducible] noncomputable def ec11169_2560_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) ec11169_2560_1_86

@[reducible] noncomputable def ec11169_2560_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec11169_2560_1_57

@[reducible] noncomputable def ec11169_2560_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec11169_2560_1_81

@[reducible] noncomputable def ec11169_2560_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_62

@[reducible] noncomputable def ec11169_2560_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_74

@[reducible] noncomputable def ec11169_2560_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_83

@[reducible] noncomputable def ec11169_2560_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2560_1_90

@[reducible] noncomputable def ec11169_2560_1_129 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec11169_2560_1_71 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_71) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec11169_2560_1_71

@[reducible] noncomputable def ec11169_2560_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) ec11169_2560_1_92

@[reducible] noncomputable def ec11169_2560_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) ec11169_2560_1_87

@[reducible] noncomputable def ec11169_2560_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec11169_2560_1_56

@[reducible] noncomputable def ec11169_2560_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) ec11169_2560_1_78

@[reducible] noncomputable def ec11169_2560_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_65

@[reducible] noncomputable def ec11169_2560_1_142 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec11169_2560_1_60

@[reducible] noncomputable def ec11169_2560_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) ec11169_2560_1_73

@[reducible] noncomputable def ec11169_2560_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) ec11169_2560_1_89

@[reducible] noncomputable def ec11169_2560_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_59

@[reducible] noncomputable def ec11169_2560_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_68

@[reducible] noncomputable def ec11169_2560_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_71

@[reducible] noncomputable def ec11169_2560_1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_121

@[reducible] noncomputable def ec11169_2560_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_113

@[reducible] noncomputable def ec11169_2560_1_222 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_112

@[reducible] noncomputable def ec11169_2560_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_111

@[reducible] noncomputable def ec11169_2560_1_229 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_149

@[reducible] noncomputable def ec11169_2560_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_122

@[reducible] noncomputable def ec11169_2560_1_243 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_141

@[reducible] noncomputable def ec11169_2560_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_145

@[reducible] noncomputable def ec11169_2560_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_126

@[reducible] noncomputable def ec11169_2560_1_257 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_147

@[reducible] noncomputable def ec11169_2560_1_274 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4616))

@[reducible] noncomputable def ec11169_2560_1_277 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27487790956548))

@[reducible] noncomputable def ec11169_2560_1_283 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_257

@[reducible] noncomputable def ec11169_2560_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336120))

@[reducible] noncomputable def ec11169_2560_1_285 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1157890052))

@[reducible] noncomputable def ec11169_2560_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_243

@[reducible] noncomputable def ec11169_2560_1_302 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec11169_2560_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115343360520))

@[reducible] noncomputable def ec11169_2560_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec11169_2560_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576070553604))

@[reducible] noncomputable def ec11169_2560_1_323 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec11169_2560_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129364))

@[reducible] noncomputable def ec11169_2560_1_325 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_223

@[reducible] noncomputable def ec11169_2560_1_326 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44064))

@[reducible] noncomputable def ec11169_2560_1_329 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451700))

@[reducible] noncomputable def ec11169_2560_1_333 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec11169_2560_1_13 ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec11169_2560_1_334 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 423624708))

@[reducible] noncomputable def ec11169_2560_1_335 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4716))

@[reducible] noncomputable def ec11169_2560_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8430551315724))

@[reducible] noncomputable def ec11169_2560_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec11169_2560_1_343 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097164))

@[reducible] noncomputable def ec11169_2560_1_347 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097160) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1801439576066097160))

@[reducible] noncomputable def ec11169_2560_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194306640))

@[reducible] noncomputable def ec11169_2560_1_353 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 11534336012))

@[reducible] noncomputable def ec11169_2560_1_354 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38029518006839503357579552279758000))

@[reducible] noncomputable def ec11169_2560_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

@[reducible] noncomputable def ec11169_2560_1_356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475739525896764129284))

@[reducible] noncomputable def ec11169_2560_1_358 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) (nat_lit 1) ec11169_2560_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804))

@[reducible] noncomputable def ec11169_2560_1_395 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_283

@[reducible] noncomputable def ec11169_2560_1_397 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 240))

@[reducible] noncomputable def ec11169_2560_1_400 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) (nat_lit 1) ec11169_2560_1_184 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 264))

@[reducible] noncomputable def ec11169_2560_1_409 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_325

@[reducible] noncomputable def ec11169_2560_1_410 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_293

@[reducible] noncomputable def ec11169_2560_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_395

@[reducible] noncomputable def ec11169_2560_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_410

@[reducible] noncomputable def ec11169_2560_1_470 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) ec11169_2560_1_46 ec11169_2560_1_355

@[reducible] noncomputable def ec11169_2560_1_488 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_436

@[reducible] noncomputable def ec11169_2560_1_493 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_442

@[reducible] noncomputable def ec11169_2560_1_508 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_488

@[reducible] noncomputable def ec11169_2560_1_510 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_493

@[reducible] noncomputable def ec11169_2560_1_523 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_508

@[reducible] noncomputable def ec11169_2560_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_510

@[reducible] noncomputable def ec11169_2560_1_529 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec11169_2560_1_509

@[reducible] noncomputable def ec11169_2560_1_543 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_525

@[reducible] noncomputable def ec11169_2560_1_550 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_523

@[reducible] noncomputable def ec11169_2560_1_551 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec11169_2560_1_4 ec11169_2560_1_184 ec11169_2560_1_326

@[reducible] noncomputable def ec11169_2560_1_552 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_10 ec11169_2560_1_193 ec11169_2560_1_336

@[reducible] noncomputable def ec11169_2560_1_553 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_32) :=
  ec11169_2560_1_55 ec11169_2560_1_193 ec11169_2560_1_333

@[reducible] noncomputable def ec11169_2560_1_554 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) ec11169_2560_1_20 ec11169_2560_1_184 ec11169_2560_1_351

@[reducible] noncomputable def ec11169_2560_1_558 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_543

@[reducible] noncomputable def ec11169_2560_1_561 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_550

@[reducible] noncomputable def ec11169_2560_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  ec11169_2560_1_13 ec11169_2560_1_529 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec11169_2560_1_574 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_558

@[reducible] noncomputable def ec11169_2560_1_578 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_561

@[reducible] noncomputable def ec11169_2560_1_592 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_574

@[reducible] noncomputable def ec11169_2560_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_578

@[reducible] noncomputable def ec11169_2560_1_601 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_592

@[reducible] noncomputable def ec11169_2560_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_595

@[reducible] noncomputable def ec11169_2560_1_614 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_601

@[reducible] noncomputable def ec11169_2560_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_605

@[reducible] noncomputable def ec11169_2560_1_628 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_618

@[reducible] noncomputable def ec11169_2560_1_629 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_614

@[reducible] noncomputable def ec11169_2560_1_634 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec11169_2560_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec11169_2560_1_0 ec11169_2560_1_529 ec11169_2560_1_306

@[reducible] noncomputable def ec11169_2560_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) ec11169_2560_1_34 ec11169_2560_1_529 ec11169_2560_1_284

@[reducible] noncomputable def ec11169_2560_1_638 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_628

@[reducible] noncomputable def ec11169_2560_1_641 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec11169_2560_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec11169_2560_1_45 ec11169_2560_1_529 ec11169_2560_1_323

@[reducible] noncomputable def ec11169_2560_1_642 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) ec11169_2560_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) ec11169_2560_1_18 ec11169_2560_1_529 ec11169_2560_1_303

@[reducible] noncomputable def ec11169_2560_1_643 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_19 ec11169_2560_1_529 ec11169_2560_1_354

@[reducible] noncomputable def ec11169_2560_1_662 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec11169_2560_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) ec11169_2560_1_21 ec11169_2560_1_529 ec11169_2560_1_397

@[reducible] noncomputable def ec11169_2560_1_663 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec11169_2560_1_41) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec11169_2560_1_41 ec11169_2560_1_529 ec11169_2560_1_400

@[reducible] noncomputable def ec11169_2560_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec11169_2560_1_80 ec11169_2560_1_634

@[reducible] noncomputable def ec11169_2560_1_689 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec11169_2560_1_76 ec11169_2560_1_641

@[reducible] noncomputable def ec11169_2560_1_700 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec11169_2560_1_25) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec11169_2560_1_25 (ec11169_2560_1_607 C) ec11169_2560_1_358

@[reducible] noncomputable def ec11169_2560_1_702 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_71) :=
  fun (C : Nat) ↦ ec11169_2560_1_129 (ec11169_2560_1_467 C) ec11169_2560_1_553

@[reducible] noncomputable def ec11169_2560_1_730 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_79) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec11169_2560_1_79 ec11169_2560_1_529 ec11169_2560_1_551

@[reducible] noncomputable def ec11169_2560_1_732 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) ec11169_2560_1_62 ec11169_2560_1_529 ec11169_2560_1_554

@[reducible] noncomputable def ec11169_2560_1_754 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_149) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_51 C) (ec11169_2560_1_702 C)

@[reducible] noncomputable def ec11169_2560_1_778 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) ec11169_2560_1_81) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) ec11169_2560_1_81 (ec11169_2560_1_467 C) (ec11169_2560_1_700 C)

@[reducible] noncomputable def ec11169_2560_1_781 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_229 (ec11169_2560_1_754 C)

@[reducible] noncomputable def ec11169_2560_1_810 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec11169_2560_1_119 (ec11169_2560_1_778 C)

@[reducible] noncomputable def ec11169_2560_1_829 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) ec11169_2560_1_37) :=
  fun (c : Real) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) ec11169_2560_1_37 (ec11169_2560_1_797 c C) ec11169_2560_1_334

@[reducible] noncomputable def ec11169_2560_1_831 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec11169_2560_1_8) :=
  fun (c : Real) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec11169_2560_1_8 (ec11169_2560_1_797 c C) ec11169_2560_1_302

@[reducible] noncomputable def ec11169_2560_1_839 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec11169_2560_1_67 (ec11169_2560_1_831 c C)

@[reducible] noncomputable def ec11169_2560_1_878 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 423624708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 423624708) ec11169_2560_1_73) :=
  fun (c : Real) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 423624708) ec11169_2560_1_73 (ec11169_2560_1_607 C) (ec11169_2560_1_829 c C)

@[reducible] noncomputable def ec11169_2560_1_888 :
    Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 423624708) ec11169_2560_1_143 (ec11169_2560_1_878 c C)

@[reducible] noncomputable def ec11169_2560_1_959 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false R

@[reducible] noncomputable def ec11169_2560_1_960 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false i

@[reducible] noncomputable def ec11169_2560_1_969 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.log R)

@[reducible] noncomputable def ec11169_2560_1_972 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_961 i)

@[reducible] noncomputable def ec11169_2560_1_976 :
    Real → Real :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_959 R)

@[reducible] noncomputable def ec11169_2560_1_977 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_960 i)

@[reducible] noncomputable def ec11169_2560_1_979 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_970 C R)

@[reducible] noncomputable def ec11169_2560_1_980 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_282 C (ec11169_2560_1_969 R)

@[reducible] noncomputable def ec11169_2560_1_984 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_623 C (ec11169_2560_1_969 R)

@[reducible] noncomputable def ec11169_2560_1_985 :
    Real → Real → Real :=
  fun (R : Real) ↦ ec11169_2560_1_124 (ec11169_2560_1_976 R)

@[reducible] noncomputable def ec11169_2560_1_989 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_973 C R)

@[reducible] noncomputable def ec11169_2560_1_991 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097160) ec11169_2560_1_30) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097160) ec11169_2560_1_30 (ec11169_2560_1_961 i) ec11169_2560_1_347

@[reducible] noncomputable def ec11169_2560_1_992 :
    Real → Real :=
  fun (R : Real) ↦ ec11169_2560_1_985 R ec11169_2560_1_193

@[reducible] noncomputable def ec11169_2560_1_993 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) ec11169_2560_1_35) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) ec11169_2560_1_35 (ec11169_2560_1_960 i) ec11169_2560_1_315

@[reducible] noncomputable def ec11169_2560_1_994 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) ec11169_2560_1_1) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) ec11169_2560_1_1 (ec11169_2560_1_960 i) ec11169_2560_1_343

@[reducible] noncomputable def ec11169_2560_1_996 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2560_1_16) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec11169_2560_1_16 (ec11169_2560_1_960 i) ec11169_2560_1_339

@[reducible] noncomputable def ec11169_2560_1_997 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_975 i)

@[reducible] noncomputable def ec11169_2560_1_998 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_977 i)

@[reducible] noncomputable def ec11169_2560_1_1000 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129284) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129284) ec11169_2560_1_47) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129284) ec11169_2560_1_47 (ec11169_2560_1_959 R) ec11169_2560_1_356

@[reducible] noncomputable def ec11169_2560_1_1001 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_972 i)

@[reducible] noncomputable def ec11169_2560_1_1003 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_985 R (ec11169_2560_1_607 C)

@[reducible] noncomputable def ec11169_2560_1_1005 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_32) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_55 (ec11169_2560_1_983 c C R) ec11169_2560_1_570

@[reducible] noncomputable def ec11169_2560_1_1006 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_985 R (ec11169_2560_1_467 C)

@[reducible] noncomputable def ec11169_2560_1_1012 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_983 c C R)

@[reducible] noncomputable def ec11169_2560_1_1014 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) (nat_lit 1)) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) (nat_lit 1) (ec11169_2560_1_959 R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16777336))

@[reducible] noncomputable def ec11169_2560_1_1016 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 264) ec11169_2560_1_57) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 264) ec11169_2560_1_57 (ec11169_2560_1_976 R) ec11169_2560_1_663

@[reducible] noncomputable def ec11169_2560_1_1017 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) ec11169_2560_1_28) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) ec11169_2560_1_28 (ec11169_2560_1_977 i) ec11169_2560_1_277

@[reducible] noncomputable def ec11169_2560_1_1021 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44064) ec11169_2560_1_113) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44064) ec11169_2560_1_113 (ec11169_2560_1_976 R) ec11169_2560_1_730

@[reducible] noncomputable def ec11169_2560_1_1023 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 240) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 240) ec11169_2560_1_56) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 240) ec11169_2560_1_56 (ec11169_2560_1_972 i) ec11169_2560_1_662

@[reducible] noncomputable def ec11169_2560_1_1026 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec11169_2560_1_1009 c C R)

@[reducible] noncomputable def ec11169_2560_1_1027 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115343360520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115343360520) ec11169_2560_1_87) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115343360520) ec11169_2560_1_87 (ec11169_2560_1_983 c C R) ec11169_2560_1_642

@[reducible] noncomputable def ec11169_2560_1_1028 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_69) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) ec11169_2560_1_69 (ec11169_2560_1_983 c C R) ec11169_2560_1_636

@[reducible] noncomputable def ec11169_2560_1_1031 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336012) ec11169_2560_1_50) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336012) ec11169_2560_1_50 (ec11169_2560_1_983 c C R) ec11169_2560_1_353

@[reducible] noncomputable def ec11169_2560_1_1034 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129284) ec11169_2560_1_54 (ec11169_2560_1_1000 R)

@[reducible] noncomputable def ec11169_2560_1_1035 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097160) ec11169_2560_1_84 (ec11169_2560_1_991 i)

@[reducible] noncomputable def ec11169_2560_1_1042 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) ec11169_2560_1_29) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) ec11169_2560_1_29 (ec11169_2560_1_989 C R) ec11169_2560_1_285

@[reducible] noncomputable def ec11169_2560_1_1043 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) ec11169_2560_1_7) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) ec11169_2560_1_7 (ec11169_2560_1_992 R) ec11169_2560_1_274

@[reducible] noncomputable def ec11169_2560_1_1044 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec11169_2560_1_22) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) ec11169_2560_1_22 (ec11169_2560_1_997 i) ec11169_2560_1_324

@[reducible] noncomputable def ec11169_2560_1_1045 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194306640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194306640) ec11169_2560_1_121) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194306640) ec11169_2560_1_121 (ec11169_2560_1_998 i) ec11169_2560_1_732

@[reducible] noncomputable def ec11169_2560_1_1049 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_48) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) ec11169_2560_1_48 (ec11169_2560_1_1006 C R) ec11169_2560_1_335

@[reducible] noncomputable def ec11169_2560_1_1050 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 264) ec11169_2560_1_118 (ec11169_2560_1_1016 R)

@[reducible] noncomputable def ec11169_2560_1_1053 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_65) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_65 (ec11169_2560_1_1003 C R) ec11169_2560_1_643

@[reducible] noncomputable def ec11169_2560_1_1056 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) ec11169_2560_1_11) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) ec11169_2560_1_11 (ec11169_2560_1_1003 C R) ec11169_2560_1_329

@[reducible] noncomputable def ec11169_2560_1_1058 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) (ec11169_2560_1_997 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def ec11169_2560_1_1065 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 240) ec11169_2560_1_137 (ec11169_2560_1_1023 i)

@[reducible] noncomputable def ec11169_2560_1_1066 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44064) ec11169_2560_1_217 (ec11169_2560_1_1021 R)

@[reducible] noncomputable def ec11169_2560_1_1067 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_68) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_68 (ec11169_2560_1_1003 C R) ec11169_2560_1_552

@[reducible] noncomputable def ec11169_2560_1_1073 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336012) ec11169_2560_1_70 (ec11169_2560_1_1031 c C R)

@[reducible] noncomputable def ec11169_2560_1_1077 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) (nat_lit 1) (ec11169_2560_1_1012 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1792520))

@[reducible] noncomputable def ec11169_2560_1_1080 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_2560_1_90) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec11169_2560_1_90 (ec11169_2560_1_961 i) (ec11169_2560_1_996 i)

@[reducible] noncomputable def ec11169_2560_1_1082 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) (nat_lit 1)) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) (nat_lit 1) (ec11169_2560_1_1012 c C R) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176760))

@[reducible] noncomputable def ec11169_2560_1_1084 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576066097164) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576066097164) ec11169_2560_1_86) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576066097164) ec11169_2560_1_86 (ec11169_2560_1_961 i) (ec11169_2560_1_994 i)

@[reducible] noncomputable def ec11169_2560_1_1085 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115343360520) ec11169_2560_1_133 (ec11169_2560_1_1027 c C R)

@[reducible] noncomputable def ec11169_2560_1_1086 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_12) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) ec11169_2560_1_12 (ec11169_2560_1_586 C) (ec11169_2560_1_1014 R)

@[reducible] noncomputable def ec11169_2560_1_1102 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194306640) ec11169_2560_1_214 (ec11169_2560_1_1045 i)

@[reducible] noncomputable def ec11169_2560_1_1110 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1801439576070553604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1801439576070553604) ec11169_2560_1_72) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1801439576070553604) ec11169_2560_1_72 (ec11169_2560_1_977 i) (ec11169_2560_1_993 i)

@[reducible] noncomputable def ec11169_2560_1_1112 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_2560_1_128 (ec11169_2560_1_1080 i)

@[reducible] noncomputable def ec11169_2560_1_1116 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576066097164) ec11169_2560_1_116 (ec11169_2560_1_1084 i)

@[reducible] noncomputable def ec11169_2560_1_1122 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_147) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_147 ec11169_2560_1_529 (ec11169_2560_1_1067 C R)

@[reducible] noncomputable def ec11169_2560_1_1125 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_71) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_129 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1005 c C R)

@[reducible] noncomputable def ec11169_2560_1_1127 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_24) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) ec11169_2560_1_24 ec11169_2560_1_98 (ec11169_2560_1_1077 c C R)

@[reducible] noncomputable def ec11169_2560_1_1128 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_14) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) ec11169_2560_1_14 ec11169_2560_1_98 (ec11169_2560_1_1082 c C R)

@[reducible] noncomputable def ec11169_2560_1_1132 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1801439576070553604) ec11169_2560_1_114 (ec11169_2560_1_1110 i)

@[reducible] noncomputable def ec11169_2560_1_1137 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475739525896764129364) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475739525896764129364) ec11169_2560_1_60) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475739525896764129364) ec11169_2560_1_60 (ec11169_2560_1_972 i) (ec11169_2560_1_1044 i)

@[reducible] noncomputable def ec11169_2560_1_1139 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_64) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) ec11169_2560_1_64 (ec11169_2560_1_965 c C) (ec11169_2560_1_1086 C R)

@[reducible] noncomputable def ec11169_2560_1_1140 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4616) ec11169_2560_1_89) :=
  fun (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4616) ec11169_2560_1_89 (ec11169_2560_1_976 R) (ec11169_2560_1_1043 R)

@[reducible] noncomputable def ec11169_2560_1_1141 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1157890052) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1157890052) ec11169_2560_1_91) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1157890052) ec11169_2560_1_91 (ec11169_2560_1_973 C R) (ec11169_2560_1_1042 C R)

@[reducible] noncomputable def ec11169_2560_1_1142 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27487790956548) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27487790956548) ec11169_2560_1_78) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27487790956548) ec11169_2560_1_78 (ec11169_2560_1_998 i) (ec11169_2560_1_1017 i)

@[reducible] noncomputable def ec11169_2560_1_1145 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec11169_2560_1_23) :=
  fun (i : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) ec11169_2560_1_23 (ec11169_2560_1_972 i) (ec11169_2560_1_1058 i)

@[reducible] noncomputable def ec11169_2560_1_1147 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec11169_2560_1_149 (ec11169_2560_1_1125 c C R)

@[reducible] noncomputable def ec11169_2560_1_1149 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_74) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) ec11169_2560_1_74 ec11169_2560_1_529 (ec11169_2560_1_1128 c C R)

@[reducible] noncomputable def ec11169_2560_1_1150 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_112) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11534336120) ec11169_2560_1_112 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1028 c C R)

@[reducible] noncomputable def ec11169_2560_1_1151 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_83) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) ec11169_2560_1_83 ec11169_2560_1_184 (ec11169_2560_1_1127 c C R)

@[reducible] noncomputable def ec11169_2560_1_1155 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475739525896764129364) ec11169_2560_1_142 (ec11169_2560_1_1137 i)

@[reducible] noncomputable def ec11169_2560_1_1156 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4616) ec11169_2560_1_144 (ec11169_2560_1_1140 R)

@[reducible] noncomputable def ec11169_2560_1_1160 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1157890052) ec11169_2560_1_110 (ec11169_2560_1_1141 C R)

@[reducible] noncomputable def ec11169_2560_1_1162 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27487790956548) ec11169_2560_1_138 (ec11169_2560_1_1142 i)

@[reducible] noncomputable def ec11169_2560_1_1166 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_59) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) ec11169_2560_1_59 (ec11169_2560_1_992 R) (ec11169_2560_1_1049 C R)

@[reducible] noncomputable def ec11169_2560_1_1176 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451700) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451700) ec11169_2560_1_92) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451700) ec11169_2560_1_92 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1056 C R)

@[reducible] noncomputable def ec11169_2560_1_1181 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_141) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_141 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1053 C R)

@[reducible] noncomputable def ec11169_2560_1_1184 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 84) ec11169_2560_1_61 (ec11169_2560_1_1145 i)

@[reducible] noncomputable def ec11169_2560_1_1192 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11534336120) ec11169_2560_1_222 (ec11169_2560_1_1150 c C R)

@[reducible] noncomputable def ec11169_2560_1_1197 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_126) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1792520) ec11169_2560_1_126 ec11169_2560_1_529 (ec11169_2560_1_1151 c C R)

@[reducible] noncomputable def ec11169_2560_1_1202 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451700) ec11169_2560_1_131 (ec11169_2560_1_1176 C R)

@[reducible] noncomputable def ec11169_2560_1_1207 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_257) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_257 (ec11169_2560_1_1006 C R) (ec11169_2560_1_1122 C R)

@[reducible] noncomputable def ec11169_2560_1_1209 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_111) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) ec11169_2560_1_111 (ec11169_2560_1_977 i) (ec11169_2560_1_1139 c C R)

@[reducible] noncomputable def ec11169_2560_1_1213 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1792520) ec11169_2560_1_252 (ec11169_2560_1_1197 c C R)

@[reducible] noncomputable def ec11169_2560_1_1227 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4716) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4716) ec11169_2560_1_145) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4716) ec11169_2560_1_145 (ec11169_2560_1_980 C R) (ec11169_2560_1_1166 C R)

@[reducible] noncomputable def ec11169_2560_1_1228 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_243) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_243 (ec11169_2560_1_992 R) (ec11169_2560_1_1181 C R)

@[reducible] noncomputable def ec11169_2560_1_1232 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4716) ec11169_2560_1_249 (ec11169_2560_1_1227 C R)

@[reducible] noncomputable def ec11169_2560_1_1234 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_122) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176760) ec11169_2560_1_122 (ec11169_2560_1_1026 c C R) (ec11169_2560_1_1149 c C R)

@[reducible] noncomputable def ec11169_2560_1_1241 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_223) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) ec11169_2560_1_223 (ec11169_2560_1_997 i) (ec11169_2560_1_1209 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1242 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176760) ec11169_2560_1_241 (ec11169_2560_1_1234 c C R)

@[reducible] noncomputable def ec11169_2560_1_1243 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_283) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_283 (ec11169_2560_1_992 R) (ec11169_2560_1_1207 C R)

@[reducible] noncomputable def ec11169_2560_1_1259 :
    Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_293) :=
  fun (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_293 (ec11169_2560_1_973 C R) (ec11169_2560_1_1228 C R)

@[reducible] noncomputable def ec11169_2560_1_1260 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_395) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_395 (ec11169_2560_1_965 c C) (ec11169_2560_1_1243 C R)

@[reducible] noncomputable def ec11169_2560_1_1265 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16777336) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16777336) ec11169_2560_1_325) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16777336) ec11169_2560_1_325 (ec11169_2560_1_972 i) (ec11169_2560_1_1241 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1270 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16777336) ec11169_2560_1_409 (ec11169_2560_1_1265 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1282 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_410) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_410 (ec11169_2560_1_1009 c C R) (ec11169_2560_1_1259 C R)

@[reducible] noncomputable def ec11169_2560_1_1283 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_436) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_436 (ec11169_2560_1_998 i) (ec11169_2560_1_1260 c C R)

@[reducible] noncomputable def ec11169_2560_1_1286 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_442) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_442 (ec11169_2560_1_965 c C) (ec11169_2560_1_1282 c C R)

@[reducible] noncomputable def ec11169_2560_1_1292 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_488) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_488 (ec11169_2560_1_989 C R) (ec11169_2560_1_1283 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1301 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_493) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_493 (ec11169_2560_1_998 i) (ec11169_2560_1_1286 c C R)

@[reducible] noncomputable def ec11169_2560_1_1303 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_508) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_508 (ec11169_2560_1_984 C R) (ec11169_2560_1_1292 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1306 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_523) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_523 (ec11169_2560_1_586 C) (ec11169_2560_1_1303 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1307 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_510) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_510 (ec11169_2560_1_989 C R) (ec11169_2560_1_1301 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1311 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_550) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_550 (ec11169_2560_1_976 R) (ec11169_2560_1_1306 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1314 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_525) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_525 (ec11169_2560_1_984 C R) (ec11169_2560_1_1307 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1316 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_561) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_561 (ec11169_2560_1_607 C) (ec11169_2560_1_1311 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1323 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_543) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_543 (ec11169_2560_1_983 c C R) (ec11169_2560_1_1314 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1326 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_578) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_578 (ec11169_2560_1_1001 i) (ec11169_2560_1_1316 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1327 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_558) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_558 (ec11169_2560_1_976 R) (ec11169_2560_1_1323 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1328 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_595) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_595 (ec11169_2560_1_467 C) (ec11169_2560_1_1326 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1330 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_574) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_574 c (ec11169_2560_1_1327 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1332 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_605) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_605 (ec11169_2560_1_979 C R) (ec11169_2560_1_1328 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1334 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_592) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_592 (ec11169_2560_1_1001 i) (ec11169_2560_1_1330 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1337 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_618) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_618 (ec11169_2560_1_980 C R) (ec11169_2560_1_1332 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1338 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_601) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_601 (ec11169_2560_1_970 C R) (ec11169_2560_1_1334 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1341 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8430551315724) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8430551315724) ec11169_2560_1_628) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8430551315724) ec11169_2560_1_628 (ec11169_2560_1_51 C) (ec11169_2560_1_1337 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1346 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8430551315724) ec11169_2560_1_638 (ec11169_2560_1_1341 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1357 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38029518006839503357579552279758000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_614) :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_614 (ec11169_2560_1_980 C R) (ec11169_2560_1_1338 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1361 :
    Real → Nat → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (i R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38029518006839503357579552279758000) ec11169_2560_1_629 (ec11169_2560_1_1357 c C i R)

@[reducible] noncomputable def ec11169_2560_1_1510 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_24) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1127 c C R

@[reducible] noncomputable def ec11169_2560_1_1512 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1213 c C R

@[reducible] noncomputable def ec11169_2560_1_1524 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11534336120) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11534336120) ec11169_2560_1_69) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1028 c C R

@[reducible] noncomputable def ec11169_2560_1_1534 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec11169_2560_1_32) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1005 c C R

@[reducible] noncomputable def ec11169_2560_1_1535 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1792520) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1792520) ec11169_2560_1_83) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1151 c C R

@[reducible] noncomputable def ec11169_2560_1_1539 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1147 c C R

@[reducible] noncomputable def ec11169_2560_1_1558 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1242 c C R

@[reducible] noncomputable def ec11169_2560_1_1559 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_14) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1128 c C R

@[reducible] noncomputable def ec11169_2560_1_1560 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1192 c C R

@[reducible] noncomputable def ec11169_2560_1_1564 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176760) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176760) ec11169_2560_1_74) :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1149 c C R

@[reducible] noncomputable def ec11169_2560_1_1569 :
    Real → Nat → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1073 c C R

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

@[reducible] noncomputable def ec11169_3888_1_1 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec11169_3888_1_14 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_3888_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_3888_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec11169_3888_1_6

@[reducible] noncomputable def ec11169_3888_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_3888_1_6

@[reducible] noncomputable def ec11169_3888_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_3

@[reducible] noncomputable def ec11169_3888_1_20 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_3888_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec11169_3888_1_2

@[reducible] noncomputable def ec11169_3888_1_37 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec11169_3888_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec11169_3888_1_15

@[reducible] noncomputable def ec11169_3888_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_19

@[reducible] noncomputable def ec11169_3888_1_44 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_3888_1_0 (ec11169_3888_1_20 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_3888_1_45 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m (ec11169_3888_1_20 K ec_h0 ec_h1 Q) sa s

@[reducible] noncomputable def ec11169_3888_1_47 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.b (ec11169_3888_1_20 K ec_h0 ec_h1 Q) sa s

@[reducible] noncomputable def ec11169_3888_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_42

@[reducible] noncomputable def ec11169_3888_1_56 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_3888_1_60 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_44 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec11169_3888_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec11169_3888_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec11169_3888_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) (nat_lit 1) ec11169_3888_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17646288))

@[reducible] noncomputable def ec11169_3888_1_64 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_0 (ec11169_3888_1_45 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_65 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_0 (ec11169_3888_1_47 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_52

@[reducible] noncomputable def ec11169_3888_1_73 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_56 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_74 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_64 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_67

@[reducible] noncomputable def ec11169_3888_1_80 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_65 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_83 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_73 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_85 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_3888_1_74 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_78

@[reducible] noncomputable def ec11169_3888_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_88

@[reducible] noncomputable def ec11169_3888_1_90 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_38 (ec11169_3888_1_64 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_89

@[reducible] noncomputable def ec11169_3888_1_94 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_38 (ec11169_3888_1_73 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_96 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_71 (ec11169_3888_1_45 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_3 ec11169_3888_1_12 ec11169_3888_1_63

@[reducible] noncomputable def ec11169_3888_1_99 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_70 (ec11169_3888_1_56 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec11169_3888_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_91

@[reducible] noncomputable def ec11169_3888_1_104 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_0 (ec11169_3888_1_96 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_101

@[reducible] noncomputable def ec11169_3888_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec11169_3888_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec11169_3888_1_2 ec11169_3888_1_48 ec11169_3888_1_62

@[reducible] noncomputable def ec11169_3888_1_109 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_72 (ec11169_3888_1_73 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_110 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_70 (ec11169_3888_1_47 K ec_h0 ec_h1 sa Q s) ec11169_3888_1_18

@[reducible] noncomputable def ec11169_3888_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_105

@[reducible] noncomputable def ec11169_3888_1_112 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_94 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_22

@[reducible] noncomputable def ec11169_3888_1_113 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_99 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_16

@[reducible] noncomputable def ec11169_3888_1_114 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_87 (ec11169_3888_1_64 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_115 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_99 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_13

@[reducible] noncomputable def ec11169_3888_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_111

@[reducible] noncomputable def ec11169_3888_1_117 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_114 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_118 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_72 (ec11169_3888_1_65 K ec_h0 ec_h1 sa Q s) ec11169_3888_1_18

@[reducible] noncomputable def ec11169_3888_1_119 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_0 (ec11169_3888_1_110 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_120 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_109 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_13

@[reducible] noncomputable def ec11169_3888_1_122 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_115 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_123 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_109 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_16

@[reducible] noncomputable def ec11169_3888_1_124 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_113 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_116

@[reducible] noncomputable def ec11169_3888_1_127 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_38 (ec11169_3888_1_104 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_128 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_118 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_131 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec11169_3888_1_21 ec11169_3888_1_107

@[reducible] noncomputable def ec11169_3888_1_134 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_125

@[reducible] noncomputable def ec11169_3888_1_136 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_123 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_137 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_124 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_138 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_120 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_19 ec11169_3888_1_9 ec11169_3888_1_98

@[reducible] noncomputable def ec11169_3888_1_140 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_134

@[reducible] noncomputable def ec11169_3888_1_143 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_38 (ec11169_3888_1_120 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_144 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_41 (ec11169_3888_1_96 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_56 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_145 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_38 (ec11169_3888_1_122 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_146 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_127 K ec_h0 ec_h1 sa Q s ec11169_3888_1_22

@[reducible] noncomputable def ec11169_3888_1_149 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_144 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_151 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_41 (ec11169_3888_1_45 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_110 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_155 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_143 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_22

@[reducible] noncomputable def ec11169_3888_1_156 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_145 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_22

@[reducible] noncomputable def ec11169_3888_1_157 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_127 K ec_h0 ec_h1 sa Q s (ec11169_3888_1_73 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_158 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_0 (ec11169_3888_1_151 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_42) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_42 ec11169_3888_1_11 ec11169_3888_1_139

@[reducible] noncomputable def ec11169_3888_1_165 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_158 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_166 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_90 K ec_h0 ec_h1 sa Q s (ec11169_3888_1_119 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_167 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ ec11169_3888_1_90 K ec_h0 ec_h1 sa Q s (ec11169_3888_1_118 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_168 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_38 (ec11169_3888_1_149 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_170 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_94 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_120 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_171 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_167 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_172 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_166 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_176 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_170 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_179 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_168 K ec_h0 ec_h1 sa Q s C sz ec11169_3888_1_22

@[reducible] noncomputable def ec11169_3888_1_184 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_38 (ec11169_3888_1_170 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_187 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_94 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_146 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_197 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_94 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_155 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_204 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_184 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_64 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_209 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec11169_3888_1_204 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_210 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_41 (ec11169_3888_1_115 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_144 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_215 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_143 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_146 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_216 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_210 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_219 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_216 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_222 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_168 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_120 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_223 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_145 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_149 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_52 ec11169_3888_1_100 ec11169_3888_1_161

@[reducible] noncomputable def ec11169_3888_1_229 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_1 (ec11169_3888_1_216 K ec_h0 ec_h1 sa Q s C sz) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec11169_3888_1_231 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_223 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_233 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_143 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_157 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_238 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Nat :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_71 (ec11169_3888_1_210 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_239 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_184 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_114 K ec_h0 ec_h1 sa Q s)

@[reducible] noncomputable def ec11169_3888_1_243 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_239 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_246 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_0 (ec11169_3888_1_238 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_249 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_1 (ec11169_3888_1_239 K ec_h0 ec_h1 sa Q s C sz) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec11169_3888_1_250 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_246 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_252 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_87 (ec11169_3888_1_216 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_254 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_145 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_179 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_255 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_168 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_155 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_256 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec11169_3888_1_252 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_262 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_94 K ec_h0 ec_h1 sa Q s C sz (ec11169_3888_1_215 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_277 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_67) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_67 (ec11169_3888_1_136 K ec_h0 ec_h1 sa Q s C sz) ec11169_3888_1_228

@[reducible] noncomputable def ec11169_3888_1_293 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_78) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_78 (ec11169_3888_1_83 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_277 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_301 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_3888_1_6) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_14 (ec11169_3888_1_204 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_249 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_311 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_37 (ec11169_3888_1_301 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_315 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec11169_3888_1_6) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_14 (ec11169_3888_1_252 K ec_h0 ec_h1 sa Q s C sz) (ec11169_3888_1_229 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_319 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_3888_1_37 (ec11169_3888_1_315 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_332 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_88) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_88 (ec11169_3888_1_172 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_293 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_339 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_89) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_89 (ec11169_3888_1_74 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_332 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_344 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_91) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_91 (ec11169_3888_1_128 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_339 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_3888_1_348 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17646288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17646288) ec11169_3888_1_101) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17646288) ec11169_3888_1_101 (ec11169_3888_1_80 K ec_h0 ec_h1 sa Q s) (ec11169_3888_1_344 K ec_h0 ec_h1 sa Q s C sz)

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Digit_Residue
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.budget_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.charge_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.h_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.res_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.v_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.x_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_l _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TagTest.project_toCoreTest _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.charge_comap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit reductions

* The residue field is `ZMod P.q`.
* Reduction at one precision can be truncated to any earlier precision.
* Each new layer is an additive copy of the residue field by multiplication
  by the corresponding `β`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime

open NumberField

variable {K : Type} [Field K] [NumberField K] (P : DigitPrime K)

lemma red_eq_zero {j} {x} : P.red j x = 0 ↔ P.β j ∣ x := by
  rw [← RingHom.mem_ker, P.ker_red, ← P.span_β, Ideal.mem_span_singleton]

@[simp] lemma red_β (j) : P.red j (P.β j) = 0 := P.red_eq_zero.mpr (dvd_refl _)

/-! ### The residue field -/

@[simp] lemma res_repOne (x) : P.res (P.repOne x) = x := by
  simp [res, repOne]

lemma surjective_res : Function.Surjective P.res :=
  fun x => ⟨_, P.res_repOne x⟩

lemma res_eq_zero {x} : P.res x = 0 ↔ P.α ∣ x := by
  simp [res, α, P.red_eq_zero]

@[simp] lemma res_α : P.res P.α = 0 := P.res_eq_zero.mpr (dvd_refl _)

lemma ker_res : RingHom.ker P.res = P.p.asIdeal := by
  rw [← P.span_α]
  ext
  rw [RingHom.mem_ker, P.res_eq_zero, Ideal.mem_span_singleton]

/-- Residue-field isomorphism, matching `res`. -/
def equiv : 𝓞 K ⧸ P.p.asIdeal ≃+* ZMod P.q :=
  (Ideal.quotEquivOfEq P.ker_res.symm).trans
    (RingHom.quotientKerEquivOfSurjective P.surjective_res)

@[simp] lemma equiv_mk (x) : P.equiv (Ideal.Quotient.mk _ x) = P.res x := rfl

/-! ### Truncation -/

/-! ### Layers -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Bank
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# High seed: geometric payload

An interface for items 1–4 of Definition a:seed. See also the high digit circuit
(a:clock). The eventual upgrade uses the following variant.

* No signs: absorb negatives into anchor `y` and product `w`. Scramble acts before
  summing packets.
* Open sectors and endpoints. Instead of a holding cell for `w` with support bounds,
  we request virtual localization to endpoints (`localize`) and the projected product
  rule there (`agree`). This is convenient when re-splitting `x`.
* Record sector *overlap* in the right half-plane, not an integral bound.
* Sizes/counts are polynomial (in `m`, width polylog) where needed. No size restrictions
  on holding cells; no `w` width bounds.
* Two stages, via the parameter `Z` for wall height: the bank from the last multiplication
  and the bank after re-splitting the shared factors `x` with larger `Z`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Auxiliary data of a seed. -/
structure SeedBank (K : Type) [Field K] [NumberField K] (n : ℕ) (E : Type) where
  /-- Scale for slope intervals. -/
  M : ℝ
  /-- List indices for shared first factors. -/
  X : Type
  /-- Term indices (one per output packet). -/
  W : Type
  [fintypeX : Fintype X]
  [fintypeW : Fintype W]
  /-- Which shared first factor is used in each output packet. -/
  key : W → X
  Ix : X → ClockSector
  Iy : W → ClockSector
  Iw : W → ClockSector
  /-- Holding cells. -/
  Ux : X → Cell
  Uy : W → Cell
  /-- Shared first factors. -/
  x : X → Sig n E (𝓞 K)
  /-- Anchor packets. -/
  y : W → Sig n E (𝓞 K)
  /-- Output packets. -/
  w : W → Sig n E (𝓞 K)
  /-- Permutations acting on packets. -/
  perm : W → E → Equiv.Perm (Fin n)

namespace SeedBank

attribute [instance] fintypeX fintypeW

end SeedBank

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end


