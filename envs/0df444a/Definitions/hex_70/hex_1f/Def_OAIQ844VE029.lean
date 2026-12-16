-- Prove2me | Definitions.hex_70.hex_1f.Def_OAIQ844VE029
-- name    : OAIQ844VE029
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:50:31.043359+00:00
-- url     : https://prove2.me/theorems/701ff24c-e382-5e7e-bd12-72b81fdaeda4
-- title:
--   Definitions bundle OAIQ844VE029 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 619 declarations of OpenAI's Lean: 355 definitions and 264 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_143`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_175`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_176`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_180`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_192`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_208`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_247`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_260`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_262`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_268`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_275`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_34`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_354`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_356`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_363`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_376`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_413`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_415`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_421`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_430`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_463`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_474`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_475`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_484`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_495`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_535`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_544`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_545`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_575`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_594`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_596`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_610`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_617`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_628`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_631`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_638` and 315 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartCertificate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartCertificate.lean), [`EffectiveVojta_Jacobian_IntegralLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegralLabels.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_SingleTargetGluing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/SingleTargetGluing.lean), [`Transcendence_Arith_AlgHeight_Mv`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/AlgHeight/Mv.lean), [`Transcendence_Arith_Scl_Pack`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE002`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE009`, `OAIQ844VE011` and `OAIQ844VE012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE055`, `OAIQ844VE056`, `OAIQ844VE057`, `OAIQ844VE058`, `OAIQ844VE059`, `OAIQ844VE060`, `OAIQ844VE068`, `OAIQ844VE069`, `OAIQ844VE070`, `OAIQ844VE071` and `OAIQ844VE072`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_fc.hex_0e.Def_OAIQ844VE009
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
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

variable {b : Bool} {x y : ℝ}

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]

end Scale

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

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational chart polynomial with explicit thresholds

The bounds on the degrees and numbers of chart generators combine
with the explicit threshold on Witt length to produce a polynomial
admitting representatives on all charts.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Count Transition
open MvPolynomial Filter Real

@[reducible] noncomputable def ec70422_944_1_13 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp x)

@[reducible] noncomputable def ec70422_944_1_18 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_944_1_7 x)

@[reducible] noncomputable def ec70422_944_1_22 :
    Real → Real :=
  fun (x : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec70422_944_1_12 x)

@[reducible] noncomputable def ec70422_944_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec70422_944_1_23

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegralLabels
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer labels

A label encodes the original tuple, a homogenizing coordinate, the
scaled chart coordinates and auxiliary Bézout coefficients. Three
derived coordinates encode the factors in the jet identities.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian MvPolynomial

namespace Frame

variable {I A : Type} (C : Frame I A)

def z (x : I → ℤ) : ℤ :=
  eval x C.Z

variable [Fintype I] [DecidableEq I]

def twist (x : I → ℤ) : ℤ :=
  (C.z x) ^ denominatorExponent I C.T

def retractionFactor (u : LabelData I A) : ℤ :=
  clearingFactor I C.m C.T (C.z u.x) u.w

variable [Fintype A]

def linear (u : LabelData I A) : ℤ :=
  ∑ a, u.t a * C.j u.x a

def label (u : LabelData I A) : Index I A → ℤ
  | .x i => u.x i
  | .w => u.w
  | .y a i => u.y a i
  | .t a => u.t a
  | .r => C.linear u * C.twist u.x
  | .d => C.j u.x C.star * C.twist u.x
  | .b => C.linear u * C.retractionFactor u * C.j u.x C.star

end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_AlgHeight_Mv
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height and size of multivariate polynomials

* `MvSize`: bound on degree, degree of the coefficient field, and
  joint affine height.
* Height of a product.
* Size of a determinant (entries with a common coefficient pool).
* From individual to joint sizes.
* Basic evaluation upper bound.
* Integer version `IntMvSize`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open MvPolynomial Real

variable {ι κ τ : Type*}

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

variable [Algebra.IsAlgebraic ℚ K]

/-! ## Reindexing -/

/-! ## Products -/

lemma card_support_exp [Finite ι] {R : Type*} [CommSemiring R] {d : ℝ} {f : MvPolynomial ι R}
    (hd : f.totalDegree ≤ d) :
    f.support.card ≤ exp (Nat.card ι * d) := by
  cases nonempty_fintype ι
  rw [exp_nat_mul, Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr f.card_support_le).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    ((add_le_add hd le_rfl).trans (add_one_le_exp d)) _

/-! ## Determinants -/

/-! ## Individual bounds -/

/-! ## Evaluation upper bounds -/

/-! ## Integer coefficients -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size bounds for the labels

Uniform polynomial bounds in the Witt length control the log sizes of
the auxiliary coordinates. The same estimate applies to the target
and to lifts at a smaller scale.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry.Jacobian
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Short

variable {a b : ℤ}

lemma mul (ha : Short r a) (hb : Short s b) : Short (r + s) (a * b) := by
  rw [Short, Real.exp_add, norm_mul]
  exact mul_le_mul ha hb (by positivity) (by positivity)

end Short

-- Explicit version of the eval bound computation in norm_aeval_le.
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma eval_short {p : MvPolynomial I ℤ} (hp : IntMvSize n r p)
    {x : I → ℤ} (hs : 0 ≤ s) (hx : ∀ i, Short s (x i)) :
    Short (Fintype.card I * n + r + n * s) (eval x p) := by
  refine (norm_eval_le_pow (Real.one_le_exp hs) hx p).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, Real.exp_add, ← Nat.card_eq_fintype_card]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp.coeff i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hp.deg) (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hp.deg hs

-- Differentiation increases the log size bound by at most the degree bound.
omit [Fintype I] in
lemma diff_size {p : MvPolynomial I ℤ} (hp : IntMvSize n r p) (i : I) :
    IntMvSize n (r + n) (pderiv i p) := by
  refine ⟨(Nat.cast_le.mpr (degree_pderiv ..)).trans hp.deg, fun m => ?_⟩
  have hd : coeff m (pderiv i p) = coeff (m + Finsupp.single i 1) p * (m i + 1) :=
    coeff_pderiv p m
  rw [hd]
  by_cases z : coeff (m + Finsupp.single i 1) p = 0
  · rw [z, zero_mul, norm_zero]; positivity
  have u := monomial_le_degreeOf i (mem_support_iff.mpr z)
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at u
  rw [Real.exp_add, norm_mul, ← Nat.cast_add_one, Int.norm_natCast]
  refine mul_le_mul (hp.coeff _) ?_ (by positivity) (by positivity)
  exact (Nat.cast_le.mpr (u.trans (degreeOf_le_totalDegree ..))).trans
    (hp.deg.trans (by linarith only [Real.add_one_le_exp n]))

namespace Frame

variable {A : Type} [Fintype A] (C : Frame I A)

variable {C}

namespace Bounds

variable (h : C.Bounds n r) {x : I → ℤ}
include h

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_34 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_143 :
    Real → Real → Real :=
  ec70991_4962_1_56 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_175 :
    Real → Real → Real :=
  ec70991_4962_1_52 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70991_4962_1_65))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_176 :
    Real → Real → Real :=
  ec70991_4962_1_56 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec70991_4962_1_65))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_180 :
    Real :=
  ec70991_4962_1_0 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec70991_4962_1_88))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_192 :
    Real → Nat → Real :=
  ec70991_4962_1_55 (ec70991_4962_1_40 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec70991_4962_1_11))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_195 :
    @Eq.{1} (Real → Real → Real) ec70991_4962_1_176 ec70991_4962_1_176 :=
  ec70991_4962_1_48 ec70991_4962_1_176

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_198 :
    @Eq.{1} Real (ec70991_4962_1_20 (ec70991_4962_1_42 (@AddMonoidWithOne.toNatCast.{0} Real ec70991_4962_1_61) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) (ec70991_4962_1_20 (ec70991_4962_1_42 (@AddMonoidWithOne.toNatCast.{0} Real ec70991_4962_1_61) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) :=
  @Eq.refl.{1} Real (ec70991_4962_1_20 (ec70991_4962_1_42 (@AddMonoidWithOne.toNatCast.{0} Real ec70991_4962_1_61) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_208 :
    Real → Real → Real :=
  ec70991_4962_1_52 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70991_4962_1_83))))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_237 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec70991_4962_1_176 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70991_4962_1_83))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 (ec70991_4962_1_176 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec70991_4962_1_83 ec70991_4962_1_176

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_247 :
    Real → Real :=
  ec70991_4962_1_176 ec70991_4962_1_138

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_260 :
    Real → Real :=
  ec70991_4962_1_176 ec70991_4962_1_159

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_262 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_187 (ec70991_4962_1_118 r n) r

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_268 :
    Real → Real :=
  ec70991_4962_1_176 ec70991_4962_1_160

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_275 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec70991_4962_1_180

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_354 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_187 ec70991_4962_1_211 n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_356 :
    Real :=
  ec70991_4962_1_176 ec70991_4962_1_139 ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_363 :
    Real :=
  ec70991_4962_1_247 ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_376 :
    Real :=
  ec70991_4962_1_268 ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_388 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70991_4962_1_363 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec70991_4962_1_363 :=
  ec70991_4962_1_16 ec70991_4962_1_363

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_413 :
    Nat :=
  Nat.mul (nat_lit 2) ec70991_4962_1_392

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_415 :
    Nat :=
  ec70991_4962_1_306 ec70991_4962_1_149

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_421 :
    Real → Real → Real :=
  fun (r : Real) ↦ ec70991_4962_1_175 (ec70991_4962_1_192 r ec70991_4962_1_162)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_426 :
    Real :=
  ec70991_4962_1_20 (ec70991_4962_1_42 (@AddMonoidWithOne.toNatCast.{0} Real ec70991_4962_1_88) (@Nat.instAtLeastTwoHAddOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 8) ec70991_4962_1_69) (@instNeZeroNatHAdd_1 (nat_lit 8) ec70991_4962_1_69 ec70991_4962_1_76)))

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_430 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_175 (ec70991_4962_1_192 n ec70991_4962_1_162)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_440 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_4962_1_61 ec70991_4962_1_211 (nat_lit 10) :=
  @ec70991_4962_1_92 ec70991_4962_1_211 (nat_lit 10) ec70991_4962_1_198

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_451 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring}, @OAI.NumberTheory.Transcendence.Arith.IntMvSize.{0} I n (ec70991_4962_1_118 r n) p → ∀ {x : I → Int}, @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_4962_1_327 r I A C) → (∀ (i : I), OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_327 r I A C) (x i)) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) n) (ec70991_4962_1_118 r n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) n (ec70991_4962_1_327 r I A C))) (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x) p) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.eval_short (ec70991_4962_1_118 r n) (ec70991_4962_1_327 r I A C) n I ec_h0

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_463 :
    Nat :=
  ec70991_4962_1_305 ec70991_4962_1_220

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_474 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_430 n ec70991_4962_1_139

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_475 :
    Real → Real :=
  fun (r : Real) ↦ ec70991_4962_1_421 r ec70991_4962_1_139

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_484 :
    Real → Real :=
  fun (r : Real) ↦ ec70991_4962_1_421 r ec70991_4962_1_159

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_485 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_430 n ec70991_4962_1_159

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_495 :
    Real :=
  ec70991_4962_1_52 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec70991_4962_1_21))) ec70991_4962_1_211 ec70991_4962_1_275

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_508 :
    Real → Real → Real :=
  fun (r : Real) ↦ ec70991_4962_1_176 (ec70991_4962_1_484 r)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_535 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_176 (ec70991_4962_1_474 n) ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_539 :
    Real → Real :=
  fun (r : Real) ↦ ec70991_4962_1_508 r ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_544 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_176 (ec70991_4962_1_485 n) ec70991_4962_1_161

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_545 :
    Real :=
  ec70991_4962_1_52 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70991_4962_1_39)) ec70991_4962_1_426 ec70991_4962_1_275

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_552 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec70991_4962_1_544 n)) (ec70991_4962_1_544 n) :=
  fun (n : Real) ↦ ec70991_4962_1_18 (ec70991_4962_1_544 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_575 :
    Nat :=
  Nat.add ec70991_4962_1_463 ec70991_4962_1_413

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_594 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_247 (ec70991_4962_1_544 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_596 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_4962_1_268 (ec70991_4962_1_535 n)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_608 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_533 r n I ec_h0 A C) a → @LE.le.{0} Real Real.instLE (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_324 r I A C) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_4962_1_324 r I A C) a :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mono (ec70991_4962_1_533 r n I ec_h0 A C) (ec70991_4962_1_324 r I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_610 :
    Nat :=
  Nat.add ec70991_4962_1_366 ec70991_4962_1_524

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_617 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_143 ec70991_4962_1_545 (ec70991_4962_1_262 r n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_628 :
    Nat :=
  Nat.add ec70991_4962_1_415 ec70991_4962_1_575

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_631 :
    Nat :=
  ec70991_4962_1_26 ec70991_4962_1_628

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_638 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_508 r (ec70991_4962_1_544 n)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_646 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70991_4962_1_83)) (ec70991_4962_1_260 ec70991_4962_1_139) (nat_lit 0) :=
  @ec70991_4962_1_110 (ec70991_4962_1_260 ec70991_4962_1_139) (nat_lit 0) (@ec70991_4962_1_237 ec70991_4962_1_159 ec70991_4962_1_139 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec70991_4962_1_195 ec70991_4962_1_338 ec70991_4962_1_140 ec70991_4962_1_51)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_650 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_143 (ec70991_4962_1_617 r n) (ec70991_4962_1_354 n)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_656 :
    ∀ (n a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70991_4962_1_161 (ec70991_4962_1_544 n)) (ec70991_4962_1_544 n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec70991_4962_1_161) (ec70991_4962_1_544 n)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec70991_4962_1_544 n)) :=
  fun (n : Real) ↦ @ec70991_4962_1_188 (ec70991_4962_1_544 n) (ec70991_4962_1_544 n)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_681 :
    Nat :=
  Nat.add ec70991_4962_1_631 ec70991_4962_1_610

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_723 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_258 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_724 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_726 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) d t :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_727 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 42928) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 42928) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 42928) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_258 d) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_728 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_729 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_730 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_731 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_732 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_733 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_734 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_4962_1_725 r n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_725 r n I A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_4962_1_725 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_741 :
    Nat :=
  Nat.add ec70991_4962_1_667 ec70991_4962_1_669

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_778 :
    Nat :=
  Nat.add ec70991_4962_1_681 ec70991_4962_1_741

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_779 :
    ∀ (r : Real), @Eq.{1} Real r (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec70991_4962_1_484 r) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (r : Real) ↦ @ec70991_4962_1_35 (ec70991_4962_1_484 r) r ec70991_4962_1_162 ec70991_4962_1_183 (@Eq.mpr.{0} (@Eq.{1} Real (ec70991_4962_1_484 r) (ec70991_4962_1_484 r)) (@Eq.{1} Real (ec70991_4962_1_484 r) (ec70991_4962_1_484 r)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec70991_4962_1_484 r) (ec70991_4962_1_484 r)) (@Eq.{1} Real (ec70991_4962_1_484 r) (ec70991_4962_1_484 r))) (ec70991_4962_1_282 (fun (_a : Real) ↦ @Eq.{1} Real (ec70991_4962_1_484 r) (ec70991_4962_1_421 r _a)) ec70991_4962_1_401)) (@Eq.refl.{1} Real (ec70991_4962_1_484 r)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_780 :
    ∀ (n : Real), @Eq.{1} Real n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec70991_4962_1_485 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @ec70991_4962_1_35 (ec70991_4962_1_485 n) n ec70991_4962_1_162 ec70991_4962_1_183 (@Eq.mpr.{0} (@Eq.{1} Real (ec70991_4962_1_485 n) (ec70991_4962_1_485 n)) (@Eq.{1} Real (ec70991_4962_1_485 n) (ec70991_4962_1_485 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec70991_4962_1_485 n) (ec70991_4962_1_485 n)) (@Eq.{1} Real (ec70991_4962_1_485 n) (ec70991_4962_1_485 n))) (ec70991_4962_1_282 (fun (_a : Real) ↦ @Eq.{1} Real (ec70991_4962_1_485 n) (ec70991_4962_1_430 n _a)) ec70991_4962_1_401)) (@Eq.refl.{1} Real (ec70991_4962_1_485 n)))

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_785 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_245 (ec70991_4962_1_691 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_245 (ec70991_4962_1_36 r) (ec70991_4962_1_691 r n I A C) (ec70991_4962_1_724 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_798 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_230 (ec70991_4962_1_675 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_230 (ec70991_4962_1_272 I A C) (ec70991_4962_1_675 r n I A C) (ec70991_4962_1_785 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_803 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_221 (ec70991_4962_1_664 r n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_221 ec70991_4962_1_235 (ec70991_4962_1_664 r n I A C) (ec70991_4962_1_798 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_808 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_196 (ec70991_4962_1_634 n I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_196 (ec70991_4962_1_346 r I A C) (ec70991_4962_1_634 n I A C) (ec70991_4962_1_803 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_812 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_189 (ec70991_4962_1_623 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_189 (ec70991_4962_1_29 n) (ec70991_4962_1_623 I A C) (ec70991_4962_1_808 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_813 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)) (ec70991_4962_1_29 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_258 ec70991_4962_1_189) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_723 r n I A C ec70991_4962_1_189 (ec70991_4962_1_29 n) (ec70991_4962_1_623 I A C) (ec70991_4962_1_808 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_822 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_4962_1_229) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_4962_1_258 ec70991_4962_1_173) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_727 r n I A C ec70991_4962_1_173 ec70991_4962_1_229 (ec70991_4962_1_558 I A C) (ec70991_4962_1_812 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_823 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_173 (ec70991_4962_1_558 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_173 ec70991_4962_1_229 (ec70991_4962_1_558 I A C) (ec70991_4962_1_812 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_824 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C)) ec70991_4962_1_229 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_4962_1_258 ec70991_4962_1_173) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_723 r n I A C ec70991_4962_1_173 ec70991_4962_1_229 (ec70991_4962_1_558 I A C) (ec70991_4962_1_812 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_828 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_142 (ec70991_4962_1_510 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_142 ec70991_4962_1_47 (ec70991_4962_1_510 I A C) (ec70991_4962_1_823 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_831 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_136 (ec70991_4962_1_468 I A C) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_136 ec70991_4962_1_111 (ec70991_4962_1_468 I A C) (ec70991_4962_1_828 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_835 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_86 ec70991_4962_1_316 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_86 (ec70991_4962_1_137 I A C) ec70991_4962_1_316 (ec70991_4962_1_831 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_836 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_68 ec70991_4962_1_227 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_68 ec70991_4962_1_50 ec70991_4962_1_227 (ec70991_4962_1_835 r n I A C)

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_840 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 42928) ec70991_4962_1_258 (ec70991_4962_1_721 r n I A C) ec70991_4962_1_14 ec70991_4962_1_115 :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_726 r n I A C ec70991_4962_1_14 ec70991_4962_1_74 ec70991_4962_1_115 (ec70991_4962_1_836 r n I A C)

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_871 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_118 r n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_872 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_650 r n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_873 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_638 r n

omit h [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_874 :
    Real → Real → Real :=
  fun (r n : Real) ↦ ec70991_4962_1_262 r n

omit h [Fintype I] [Fintype A] in
theorem ec70991_4962_1_1057 :
    ∀ (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_4962_1_760 r n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_4962_1_766 r n I A C

variable [DecidableEq I]

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec70991_5798_1_27

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_37

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_5798_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_69 :
    Nat :=
  ec70991_5798_1_54 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_73 :
    Nat :=
  ec70991_5798_1_56 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_76 :
    ∀ (I : Type) {a₁ a₂ : @MvPolynomial.{0, 0} I Int ec70991_5798_1_21} (f : @MvPolynomial.{0, 0} I Int ec70991_5798_1_21 → Prop), @Eq.{1} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  fun (I : Type) ↦ @congrArg.{1, 1} (@MvPolynomial.{0, 0} I Int ec70991_5798_1_21) Prop

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_83 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Nat), @Eq.{1} Bool (Nat.ble (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) n)) (And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) n)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_68 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec70991_5798_1_68 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_88 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_69

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_90 :
    Nat :=
  ec70991_5798_1_54 ec70991_5798_1_15

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_91 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.one I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_93 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_5798_1_73

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_94 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE n (@Nat.cast.{0} Real Real.instNatCast (@OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.m I A C)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n_le r n I ec_h0 A ec_h1 C h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_95 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.n0 I ec_h0 A ec_h1 C n r h

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_114 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_115 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec70991_5798_1_88

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_141 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_35)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_5798_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_68 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_35) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_83 I A C ec70991_5798_1_35 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_142 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_49)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_5798_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C)))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec70991_5798_1_68 I A C) → @LE.le.{0} Real Real.instLE (ec70991_5798_1_68 I A C) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_49) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_83 I A C ec70991_5798_1_49 (@Eq.refl.{1} Bool Bool.true)).2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_143 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_49)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_5798_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_142 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_145 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec70991_5798_1_68 I A C) ec70991_5798_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70991_5798_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70991_5798_1_68 I A C))) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ (ec70991_5798_1_141 I A C).2.1

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_146 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero r :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (ec_h1 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h1 C n r) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec70991_5798_1_91 r n I ec_h0 A ec_h1 C h)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_154 :
    Nat :=
  Nat.add ec70991_5798_1_93 ec70991_5798_1_90

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_5798_1_162

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_178 :
    (I : Type) → AddGroup.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) :=
  fun (I : Type) ↦ @AddGroupWithOne.toAddGroup.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@Ring.toAddGroupWithOne.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_74 I Int.instRing (ec70991_5798_1_31 I)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_198 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec70991_5798_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec70991_5798_1_152 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_216 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_211

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_219 :
    Nat :=
  ec70991_5798_1_216 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_221 :
    Nat :=
  ec70991_5798_1_214 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_225 :
    @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 0) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec70991_5798_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec70991_5798_1_52)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec70991_5798_1_162 ec70991_5798_1_52 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_227 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_230 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_4

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_232 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_219

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_236 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_237 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_45

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_241 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_230

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_242 :
    Nat :=
  ec70991_5798_1_11 ec70991_5798_1_232

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_244 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_5798_1_237

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_249 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_58

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_250 :
    (I : Type) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I : Type) ↦ @HMul.hMul.{0, 0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instHMul.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_5798_1_151 I))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_254 :
    Nat :=
  ec70991_5798_1_17 ec70991_5798_1_241

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_255 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_256 :
    Nat :=
  ec70991_5798_1_253 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_257 :
    Nat :=
  ec70991_5798_1_255 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_258 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_260 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_97

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_264 :
    Nat :=
  ec70991_5798_1_262 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_265 :
    Nat :=
  ec70991_5798_1_261 (nat_lit 1)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_266 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_267 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_269 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_10

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_271 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_256

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_273 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_109

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_275 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 ec70991_5798_1_37 ec70991_5798_1_239 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_276 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_277 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_278 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_279 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_44

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_280 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_281 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_44

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_282 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_269

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_283 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_2

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_284 :
    Nat :=
  Nat.add (nat_lit 0) ec70991_5798_1_264

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_285 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_117

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_287 :
    Nat :=
  ec70991_5798_1_7 ec70991_5798_1_271

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_289 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_63

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_290 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_293 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_133

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_295 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_41

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_296 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_5798_1_278

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_297 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_63

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_298 :
    Nat :=
  Nat.mul (nat_lit 594) ec70991_5798_1_281

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_299 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_41

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_300 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_5798_1_283

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_301 :
    Nat :=
  ec70991_5798_1_20 ec70991_5798_1_284

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_303 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_282

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_306 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_96

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_307 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_309 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_311 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_137

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_313 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_59

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_314 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_96

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_316 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_317 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_148

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_318 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_87

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_319 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_320 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_87

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_321 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_112

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_322 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_5798_1_307

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_323 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_324 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_325 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_108

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_326 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_169

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_327 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_122

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_328 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_169

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_329 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_5798_1_316

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_333 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_5798_1_328

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_334 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_181

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_335 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_336 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_119

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_337 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_119

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_339 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_128

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_341 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_191

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_342 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_343 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_139

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_344 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_191

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_345 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_139

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_346 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_132

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_348 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_349 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_140

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_350 :
    Nat :=
  ec70991_5798_1_214 ec70991_5798_1_201

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_351 :
    Nat :=
  ec70991_5798_1_216 ec70991_5798_1_201

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_352 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_353 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_155

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_354 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_158

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_355 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_166

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_356 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_5798_1_352

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_357 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_166

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_358 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_158

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_360 :
    Nat :=
  Nat.mul (nat_lit 1) ec70991_5798_1_354

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_361 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_164

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_362 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_174

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_363 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_174

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_364 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_164

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_365 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_5798_1_355

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_366 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_367 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_192

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_368 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_369 :
    Nat :=
  Nat.mul (nat_lit 256) ec70991_5798_1_361

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_370 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_176

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_371 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_188

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_372 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_206

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_373 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_188

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_374 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_206

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_375 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short.mul (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_376 :
    Nat :=
  Nat.add ec70991_5798_1_221 ec70991_5798_1_236

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_378 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_205

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_379 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_213

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_380 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_213

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_381 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_212

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_382 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_5798_1_379

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_383 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_220

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_384 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_220

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_385 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_5798_1_380

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_386 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_212

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_389 :
    Nat → Nat :=
  Nat.add ec70991_5798_1_383

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_390 :
    Nat :=
  ec70991_5798_1_11 ec70991_5798_1_376

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_391 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_392 :
    Nat :=
  Nat.mul (nat_lit 10) ec70991_5798_1_381

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_393 :
    Nat :=
  Nat.mul (nat_lit 4) ec70991_5798_1_386

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_395 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_222

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_396 :
    Nat :=
  Nat.mul (nat_lit 3) ec70991_5798_1_386

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_399 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_229

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_402 :
    Nat :=
  ec70991_5798_1_255 ec70991_5798_1_238

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_403 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_231

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_404 :
    Nat :=
  ec70991_5798_1_253 ec70991_5798_1_238

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_405 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_231

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_406 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_240

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_407 :
    Nat :=
  Nat.add ec70991_5798_1_242 ec70991_5798_1_254

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_408 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_240

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_410 :
    Nat :=
  ec70991_5798_1_261 ec70991_5798_1_248

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_411 :
    Nat :=
  ec70991_5798_1_262 ec70991_5798_1_248

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_412 :
    Nat :=
  Nat.add ec70991_5798_1_227 ec70991_5798_1_290

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_413 :
    Nat :=
  Nat.add ec70991_5798_1_258 ec70991_5798_1_266

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_414 :
    Nat :=
  ec70991_5798_1_17 ec70991_5798_1_412

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_415 :
    Nat :=
  Nat.add ec70991_5798_1_257 ec70991_5798_1_279

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_416 :
    Nat :=
  Nat.add ec70991_5798_1_237 ec70991_5798_1_311

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_417 :
    Nat :=
  Nat.add ec70991_5798_1_280 ec70991_5798_1_260

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_419 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_413

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_422 :
    Nat :=
  Nat.add ec70991_5798_1_265 ec70991_5798_1_283

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_425 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_416

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_426 :
    Nat :=
  ec70991_5798_1_7 ec70991_5798_1_415

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_427 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_417

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_428 :
    Nat :=
  ec70991_5798_1_20 ec70991_5798_1_422

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_429 :
    Nat :=
  Nat.add ec70991_5798_1_244 ec70991_5798_1_329

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_434 :
    Nat :=
  Nat.add ec70991_5798_1_287 ec70991_5798_1_303

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_435 :
    Nat :=
  Nat.add ec70991_5798_1_273 ec70991_5798_1_326

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_437 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_435

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_439 :
    Nat :=
  Nat.add ec70991_5798_1_267 ec70991_5798_1_345

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_446 :
    Nat :=
  Nat.add ec70991_5798_1_322 ec70991_5798_1_317

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_447 :
    Nat :=
  Nat.add ec70991_5798_1_314 ec70991_5798_1_323

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_448 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_439

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_449 :
    Nat :=
  Nat.add ec70991_5798_1_281 ec70991_5798_1_353

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_450 :
    Nat :=
  Nat.add ec70991_5798_1_339 ec70991_5798_1_306

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_451 :
    Nat :=
  ec70991_5798_1_3 ec70991_5798_1_447

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_452 :
    Nat :=
  Nat.add ec70991_5798_1_320 ec70991_5798_1_336

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_453 :
    Nat :=
  Nat.add ec70991_5798_1_278 ec70991_5798_1_358

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_454 :
    Nat :=
  Nat.add ec70991_5798_1_350 ec70991_5798_1_293

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_455 :
    Nat :=
  ec70991_5798_1_3 ec70991_5798_1_449

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_456 :
    Nat :=
  ec70991_5798_1_3 ec70991_5798_1_450

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_457 :
    Nat :=
  Nat.add ec70991_5798_1_321 ec70991_5798_1_343

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_458 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_452

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_459 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_453

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_460 :
    Nat :=
  Nat.add ec70991_5798_1_298 ec70991_5798_1_365

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_461 :
    Nat :=
  Nat.add ec70991_5798_1_289 ec70991_5798_1_363

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_462 :
    Nat :=
  Nat.add ec70991_5798_1_325 ec70991_5798_1_342

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_463 :
    Nat :=
  Nat.add ec70991_5798_1_349 ec70991_5798_1_318

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_468 :
    Nat :=
  Nat.add ec70991_5798_1_334 ec70991_5798_1_341

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_469 :
    Nat :=
  Nat.add ec70991_5798_1_296 ec70991_5798_1_369

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_470 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec70991_5798_1_460

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_471 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_461

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_473 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_463

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_475 :
    Nat :=
  Nat.add ec70991_5798_1_313 ec70991_5798_1_370

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_476 :
    Nat :=
  Nat.add ec70991_5798_1_333 ec70991_5798_1_351

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_480 :
    Nat :=
  ec70991_5798_1_17 ec70991_5798_1_476

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_481 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_475

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_483 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 ec70991_5798_1_15 ec70991_5798_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec70991_5798_1_37 ec70991_5798_1_239 ec70991_5798_1_15 ec70991_5798_1_152 ec70991_5798_1_104 ec70991_5798_1_275

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_486 :
    Nat :=
  Nat.add ec70991_5798_1_327 ec70991_5798_1_379

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_487 :
    Nat :=
  Nat.add ec70991_5798_1_356 ec70991_5798_1_357

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_488 :
    Nat :=
  Nat.add ec70991_5798_1_385 ec70991_5798_1_319

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_489 :
    Nat :=
  Nat.add ec70991_5798_1_384 ec70991_5798_1_323

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_490 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1791)) ec70991_5798_1_486

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_491 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_488

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_492 :
    Nat :=
  Nat.add ec70991_5798_1_360 ec70991_5798_1_364

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_493 :
    Nat :=
  Nat.add ec70991_5798_1_337 ec70991_5798_1_386

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_494 :
    Nat :=
  Nat.add ec70991_5798_1_392 ec70991_5798_1_324

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec70991_5798_1_489

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_497 :
    Nat :=
  Nat.add ec70991_5798_1_391 ec70991_5798_1_336

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_498 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_494

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_499 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec70991_5798_1_493

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_502 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_497

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_503 :
    Nat :=
  Nat.add ec70991_5798_1_367 ec70991_5798_1_374

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_504 :
    Nat :=
  Nat.add ec70991_5798_1_411 ec70991_5798_1_346

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_505 :
    Nat :=
  Nat.add ec70991_5798_1_373 ec70991_5798_1_378

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_507 :
    Nat :=
  Nat.add ec70991_5798_1_301 ec70991_5798_1_428

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_508 :
    Nat :=
  Nat.add ec70991_5798_1_366 ec70991_5798_1_404

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_512 :
    Nat :=
  Nat.add ec70991_5798_1_371 ec70991_5798_1_405

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_514 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_508

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_516 :
    Nat :=
  ec70991_5798_1_389 ec70991_5798_1_399

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_517 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_512

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_519 :
    Nat :=
  Nat.add ec70991_5798_1_446 ec70991_5798_1_285

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_520 :
    Nat :=
  Nat.add ec70991_5798_1_402 ec70991_5798_1_382

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_521 :
    Nat :=
  Nat.add ec70991_5798_1_403 ec70991_5798_1_396

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_522 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_519

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_523 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_520

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_524 :
    Nat :=
  Nat.add ec70991_5798_1_395 ec70991_5798_1_406

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_525 :
    Nat :=
  Nat.add ec70991_5798_1_468 ec70991_5798_1_249

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_526 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_521

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_527 :
    Nat :=
  Nat.add ec70991_5798_1_410 ec70991_5798_1_393

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_528 :
    Nat :=
  ec70991_5798_1_17 ec70991_5798_1_525

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_529 :
    Nat :=
  Nat.add ec70991_5798_1_457 ec70991_5798_1_297

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_530 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_527

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_531 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_529

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_532 :
    Nat :=
  Nat.add ec70991_5798_1_462 ec70991_5798_1_309

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_535 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_532

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_536 :
    Nat :=
  Nat.add ec70991_5798_1_454 ec70991_5798_1_344

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_538 :
    Nat :=
  ec70991_5798_1_17 ec70991_5798_1_536

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_541 :
    Nat :=
  Nat.add ec70991_5798_1_419 ec70991_5798_1_414

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_542 :
    Nat :=
  Nat.add ec70991_5798_1_437 ec70991_5798_1_407

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_543 :
    Nat :=
  Nat.add ec70991_5798_1_487 ec70991_5798_1_335

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_545 :
    Nat :=
  Nat.add ec70991_5798_1_425 ec70991_5798_1_429

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_546 :
    Nat :=
  ec70991_5798_1_3 ec70991_5798_1_543

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_547 :
    Nat :=
  Nat.add ec70991_5798_1_492 ec70991_5798_1_348

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_549 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_547

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_550 :
    Nat :=
  Nat.add ec70991_5798_1_362 ec70991_5798_1_503

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_551 :
    Nat :=
  Nat.add ec70991_5798_1_299 ec70991_5798_1_524

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_552 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_550

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_554 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_551

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_555 :
    Nat :=
  Nat.add ec70991_5798_1_368 ec70991_5798_1_505

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_556 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_555

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_557 :
    Nat :=
  Nat.add ec70991_5798_1_480 ec70991_5798_1_427

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_560 :
    Nat :=
  Nat.add ec70991_5798_1_372 ec70991_5798_1_516

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_562 :
    Nat :=
  Nat.add ec70991_5798_1_426 ec70991_5798_1_491

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_563 :
    Nat :=
  Nat.add ec70991_5798_1_408 ec70991_5798_1_504

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_564 :
    Nat :=
  ec70991_5798_1_18 ec70991_5798_1_560

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_565 :
    Nat :=
  ec70991_5798_1_6 ec70991_5798_1_563

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_566 :
    Nat :=
  Nat.add ec70991_5798_1_470 ec70991_5798_1_451

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_567 :
    Nat :=
  Nat.add ec70991_5798_1_469 ec70991_5798_1_458

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_571 :
    Nat :=
  Nat.add ec70991_5798_1_448 ec70991_5798_1_490

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_578 :
    Nat :=
  Nat.add ec70991_5798_1_498 ec70991_5798_1_517

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_579 :
    Nat :=
  Nat.add ec70991_5798_1_390 ec70991_5798_1_557

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_580 :
    Nat :=
  Nat.add ec70991_5798_1_481 ec70991_5798_1_535

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_583 :
    Nat :=
  Nat.add ec70991_5798_1_546 ec70991_5798_1_455

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_585 :
    Nat :=
  Nat.add ec70991_5798_1_514 ec70991_5798_1_523

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_587 :
    Nat :=
  Nat.add ec70991_5798_1_549 ec70991_5798_1_459

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_588 :
    Nat :=
  Nat.add ec70991_5798_1_526 ec70991_5798_1_530

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_589 :
    Nat :=
  Nat.add ec70991_5798_1_434 ec70991_5798_1_562

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_590 :
    Nat :=
  Nat.add ec70991_5798_1_552 ec70991_5798_1_471

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_592 :
    Nat :=
  Nat.add ec70991_5798_1_538 ec70991_5798_1_528

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_594 :
    Nat :=
  Nat.add ec70991_5798_1_522 ec70991_5798_1_545

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_595 :
    Nat :=
  Nat.add ec70991_5798_1_502 ec70991_5798_1_554

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_596 :
    Nat :=
  Nat.add ec70991_5798_1_499 ec70991_5798_1_556

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_597 :
    Nat :=
  Nat.add ec70991_5798_1_564 ec70991_5798_1_495

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_600 :
    Nat :=
  Nat.add ec70991_5798_1_456 ec70991_5798_1_583

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_602 :
    Nat :=
  Nat.add ec70991_5798_1_473 ec70991_5798_1_587

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_603 :
    Nat :=
  Nat.add ec70991_5798_1_507 ec70991_5798_1_578

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_618 :
    Nat :=
  Nat.add ec70991_5798_1_566 ec70991_5798_1_571

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_619 :
    Nat :=
  Nat.add ec70991_5798_1_542 ec70991_5798_1_579

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_622 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_211 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_623 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_624 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_625 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_211 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_626 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_627 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_628 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_629 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_630 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_631 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_632 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_5798_1_621 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_633 :
    Nat :=
  Nat.add ec70991_5798_1_541 ec70991_5798_1_592

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_635 :
    Nat :=
  Nat.add ec70991_5798_1_531 ec70991_5798_1_597

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_637 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_162) ec70991_5798_1_237 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec70991_5798_1_162)) (Nat.mul n_1 ec70991_5798_1_237) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_629 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_237

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_638 :
    Nat :=
  Nat.add ec70991_5798_1_565 ec70991_5798_1_595

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_640 :
    Nat :=
  Nat.add ec70991_5798_1_567 ec70991_5798_1_596

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_642 :
    Nat :=
  Nat.add ec70991_5798_1_585 ec70991_5798_1_600

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_645 :
    Nat :=
  Nat.add ec70991_5798_1_588 ec70991_5798_1_602

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_650 :
    Nat :=
  Nat.add ec70991_5798_1_590 ec70991_5798_1_635

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_651 :
    Nat :=
  Nat.add ec70991_5798_1_594 ec70991_5798_1_633

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_652 :
    Nat :=
  Nat.add ec70991_5798_1_580 ec70991_5798_1_638

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_659 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_661 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_662 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 81104) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 81104) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 81104) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_664 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_665 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_667 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_668 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_669 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_670 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_671 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_672 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_674 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_675 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_5798_1_663 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_677 :
    Nat :=
  Nat.add ec70991_5798_1_589 ec70991_5798_1_642

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_679 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_681 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) d t :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_682 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21648) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21648) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21648) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 d) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_683 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_684 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_685 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_686 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_687 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_688 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_689 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_690 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_691 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_692 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_693 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add k l) (Bool.or s t) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec70991_5798_1_680 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_697 :
    Nat :=
  Nat.add ec70991_5798_1_603 ec70991_5798_1_645

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_703 :
    Nat :=
  Nat.add ec70991_5798_1_618 ec70991_5798_1_650

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_710 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_201 (ec70991_5798_1_599 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_201 (ec70991_5798_1_197 I A C) (ec70991_5798_1_599 r n I ec_h0 A C) (ec70991_5798_1_623 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_711 :
    Nat :=
  Nat.add ec70991_5798_1_640 ec70991_5798_1_652

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_714 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_191 (ec70991_5798_1_591 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_191 (ec70991_5798_1_234 r I A C) (ec70991_5798_1_591 r n I ec_h0 A C) (ec70991_5798_1_710 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_715 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_238 (ec70991_5798_1_654 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_238 (ec70991_5798_1_196 I A C) (ec70991_5798_1_654 r n I ec_h0 A C) (ec70991_5798_1_664 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_717 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_181 (ec70991_5798_1_581 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_181 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_581 r n I ec_h0 A C) (ec70991_5798_1_714 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_718 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_248 (ec70991_5798_1_656 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_248 (ec70991_5798_1_197 I A C) (ec70991_5798_1_656 r n I ec_h0 A C) (ec70991_5798_1_683 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_720 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_169 (ec70991_5798_1_575 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_169 (ec70991_5798_1_86 I A C) (ec70991_5798_1_575 r n I ec_h0 A C) (ec70991_5798_1_717 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_722 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_148 (ec70991_5798_1_568 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_148 ec70991_5798_1_23 (ec70991_5798_1_568 r n I ec_h0 A C) (ec70991_5798_1_720 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_724 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_229 (ec70991_5798_1_647 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_229 (ec70991_5798_1_445 r I ec_h0 A C) (ec70991_5798_1_647 r n I ec_h0 A C) (ec70991_5798_1_715 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_725 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_240 (ec70991_5798_1_653 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_240 (ec70991_5798_1_234 r I A C) (ec70991_5798_1_653 r n I ec_h0 A C) (ec70991_5798_1_718 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_726 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_137 (ec70991_5798_1_553 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_137 ec70991_5798_1_27 (ec70991_5798_1_553 r n I ec_h0 A C) (ec70991_5798_1_722 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_727 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_133 (ec70991_5798_1_544 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_133 (ec70991_5798_1_9 r) (ec70991_5798_1_544 r n I ec_h0 A C) (ec70991_5798_1_726 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_728 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_117 (ec70991_5798_1_533 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_117 ec70991_5798_1_26 (ec70991_5798_1_533 r n I ec_h0 A C) (ec70991_5798_1_727 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_729 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_220 (ec70991_5798_1_644 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_220 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_644 r n I ec_h0 A C) (ec70991_5798_1_724 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_731 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_231 (ec70991_5798_1_648 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_231 (ec70991_5798_1_196 I A C) (ec70991_5798_1_648 r n I ec_h0 A C) (ec70991_5798_1_725 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_732 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_109 (ec70991_5798_1_513 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_109 (ec70991_5798_1_8 n) (ec70991_5798_1_513 r I ec_h0 A C) (ec70991_5798_1_728 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_733 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_97 (ec70991_5798_1_466 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_97 ec70991_5798_1_163 (ec70991_5798_1_466 r I ec_h0 A C) (ec70991_5798_1_732 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_734 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (ec70991_5798_1_86 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_213) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_213 (ec70991_5798_1_86 I A C) (ec70991_5798_1_641 r n I ec_h0 A C) (ec70991_5798_1_729 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_735 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_213 (ec70991_5798_1_641 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_213 (ec70991_5798_1_86 I A C) (ec70991_5798_1_641 r n I ec_h0 A C) (ec70991_5798_1_729 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_736 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_58 ec70991_5798_1_332 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_58 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_332 (ec70991_5798_1_733 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_737 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_222 (ec70991_5798_1_646 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_222 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_646 r n I ec_h0 A C) (ec70991_5798_1_731 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_738 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_211 ec70991_5798_1_45) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_45 ec70991_5798_1_162 ec70991_5798_1_187 (ec70991_5798_1_736 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_739 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_45 ec70991_5798_1_187 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_45 ec70991_5798_1_162 ec70991_5798_1_187 (ec70991_5798_1_736 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_740 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14992) ec70991_5798_1_211 (ec70991_5798_1_606 r n I ec_h0 A C) ec70991_5798_1_4 ec70991_5798_1_103 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_624 r n I ec_h0 A C ec70991_5798_1_4 ec70991_5798_1_80 ec70991_5798_1_103 (ec70991_5798_1_739 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_741 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_206 (ec70991_5798_1_636 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_206 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_636 r n I ec_h0 A C) (ec70991_5798_1_735 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_742 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_162 ec70991_5798_1_236 → @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_221 ec70991_5798_1_236) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_627 r n I ec_h0 A C ec70991_5798_1_52 ec70991_5798_1_162 ec70991_5798_1_221 ec70991_5798_1_236 (ec70991_5798_1_625 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) (ec70991_5798_1_740 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_743 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_200 I A C) ec70991_5798_1_319 → @Eq.{1} Real (ec70991_5798_1_200 I A C) (ec70991_5798_1_106 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_385 ec70991_5798_1_319) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C (ec70991_5798_1_106 I A C) (ec70991_5798_1_200 I A C) ec70991_5798_1_385 ec70991_5798_1_319 (ec70991_5798_1_671 r n I ec_h0 A C (ec70991_5798_1_86 I A C) ec70991_5798_1_380 (nat_lit 10) (ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_213 (ec70991_5798_1_86 I A C) (ec70991_5798_1_641 r n I ec_h0 A C) (ec70991_5798_1_729 r n I ec_h0 A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_746 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_212 (ec70991_5798_1_643 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_212 (ec70991_5798_1_86 I A C) (ec70991_5798_1_643 r n I ec_h0 A C) (ec70991_5798_1_737 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_749 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70991_5798_1_55 ec70991_5798_1_23)) (Nat.add ec70991_5798_1_322 ec70991_5798_1_317) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_630 r n I ec_h0 A C ec70991_5798_1_55 ec70991_5798_1_23 ec70991_5798_1_322 ec70991_5798_1_317 (ec70991_5798_1_629 r n I ec_h0 A C ec70991_5798_1_27 ec70991_5798_1_307 (nat_lit 1) (ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_137 ec70991_5798_1_27 (ec70991_5798_1_553 r n I ec_h0 A C) (ec70991_5798_1_722 r n I ec_h0 A C))) (ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_148 ec70991_5798_1_23 (ec70991_5798_1_568 r n I ec_h0 A C) (ec70991_5798_1_720 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_750 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_219) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec70991_5798_1_621 r n I ec_h0 A C) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 (nat_lit 0) ec70991_5798_1_219 (ec70991_5798_1_628 r n I ec_h0 A C) (ec70991_5798_1_622 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992)) (ec70991_5798_1_740 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_751 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_219) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_750 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_753 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 913)) ec70991_5798_1_232) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_232 Bool.true (nat_lit 913) (ec70991_5798_1_751 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_757 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_192 (ec70991_5798_1_620 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_192 (ec70991_5798_1_195 I A C) (ec70991_5798_1_620 r n I ec_h0 A C) (ec70991_5798_1_741 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_758 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_26 ec70991_5798_1_285 → @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_446 ec70991_5798_1_285) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_627 r n I ec_h0 A C ec70991_5798_1_111 ec70991_5798_1_26 ec70991_5798_1_446 ec70991_5798_1_285 (ec70991_5798_1_749 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_759 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_5798_1_8 n) (ec70991_5798_1_86 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_273 ec70991_5798_1_326) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_632 r n I ec_h0 A C (ec70991_5798_1_8 n) (ec70991_5798_1_86 I A C) ec70991_5798_1_273 ec70991_5798_1_326 (ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_109 (ec70991_5798_1_8 n) (ec70991_5798_1_513 r I ec_h0 A C) (ec70991_5798_1_728 r n I ec_h0 A C)) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_169 (ec70991_5798_1_86 I A C) (ec70991_5798_1_575 r n I ec_h0 A C) (ec70991_5798_1_717 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_763 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_242 ec70991_5798_1_254) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_242 ec70991_5798_1_254 Bool.true Bool.false (ec70991_5798_1_753 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_765 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_205 (ec70991_5798_1_639 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_205 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_639 r n I ec_h0 A C) (ec70991_5798_1_746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_766 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_479 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_205) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_205 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_639 r n I ec_h0 A C) (ec70991_5798_1_746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_767 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_479 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_205) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_205 (ec70991_5798_1_479 r I ec_h0 A C) (ec70991_5798_1_639 r n I ec_h0 A C) (ec70991_5798_1_746 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_775 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_174 (ec70991_5798_1_582 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_174 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_582 r n I A C) (ec70991_5798_1_757 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_781 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_195 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_188) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_188 (ec70991_5798_1_195 I A C) (ec70991_5798_1_634 r n I ec_h0 A C) (ec70991_5798_1_765 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_783 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_188 (ec70991_5798_1_634 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_188 (ec70991_5798_1_195 I A C) (ec70991_5798_1_634 r n I ec_h0 A C) (ec70991_5798_1_765 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_787 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_166 (ec70991_5798_1_576 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_166 ec70991_5798_1_23 (ec70991_5798_1_576 r n I A C) (ec70991_5798_1_775 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_788 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_166) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_166 ec70991_5798_1_23 (ec70991_5798_1_576 r n I A C) (ec70991_5798_1_775 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_791 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_27 ec70991_5798_1_162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_237 ec70991_5798_1_311) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_627 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_27 ec70991_5798_1_237 ec70991_5798_1_311 (ec70991_5798_1_738 r n I ec_h0 A C) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_137 ec70991_5798_1_27 (ec70991_5798_1_553 r n I ec_h0 A C) (ec70991_5798_1_722 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_792 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_237 ec70991_5798_1_311) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_791 r n I ec_h0 A C (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_793 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_163 ec70991_5798_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_280 ec70991_5798_1_260) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_627 r n I ec_h0 A C ec70991_5798_1_26 ec70991_5798_1_163 ec70991_5798_1_280 ec70991_5798_1_260 (ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_117 ec70991_5798_1_26 (ec70991_5798_1_533 r n I ec_h0 A C) (ec70991_5798_1_727 r n I ec_h0 A C)) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_97 ec70991_5798_1_163 (ec70991_5798_1_466 r I ec_h0 A C) (ec70991_5798_1_732 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_794 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_280 ec70991_5798_1_260) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_793 r n I ec_h0 A C ec70991_5798_1_198

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_797 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_234 r I A C)) (Nat.add ec70991_5798_1_395 ec70991_5798_1_406) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_685 r n I ec_h0 A C (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_234 r I A C) ec70991_5798_1_395 ec70991_5798_1_406 (ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_222 (ec70991_5798_1_77 I ec_h0) (ec70991_5798_1_646 r n I ec_h0 A C) (ec70991_5798_1_731 r n I ec_h0 A C)) (ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_240 (ec70991_5798_1_234 r I A C) (ec70991_5798_1_653 r n I ec_h0 A C) (ec70991_5798_1_718 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_798 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_172 ec70991_5798_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_244 ec70991_5798_1_329) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_632 r n I ec_h0 A C ec70991_5798_1_172 ec70991_5798_1_57 ec70991_5798_1_244 ec70991_5798_1_329 (ec70991_5798_1_637 r n I ec_h0 A C (nat_lit 594) (ec70991_5798_1_738 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_23 ec70991_5798_1_316 (nat_lit 256) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_148 ec70991_5798_1_23 (ec70991_5798_1_568 r n I ec_h0 A C) (ec70991_5798_1_720 r n I ec_h0 A C)))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_801 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_479 r I ec_h0 A C) ec70991_5798_1_378 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_195 I A C) (ec70991_5798_1_479 r I ec_h0 A C)) (Nat.add ec70991_5798_1_373 ec70991_5798_1_378) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_685 r n I ec_h0 A C (ec70991_5798_1_195 I A C) (ec70991_5798_1_479 r I ec_h0 A C) ec70991_5798_1_373 ec70991_5798_1_378 (ec70991_5798_1_781 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_802 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_416) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_416 Bool.false (nat_lit 255) (ec70991_5798_1_792 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_803 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_5798_1_23) (Nat.mul (nat_lit 256) ec70991_5798_1_355) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_675 r n I ec_h0 A C ec70991_5798_1_23 ec70991_5798_1_355 (nat_lit 256) (ec70991_5798_1_788 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_804 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_176 (ec70991_5798_1_593 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_176 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_593 r n I ec_h0 A C) (ec70991_5798_1_783 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_805 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_518 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_176) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_176 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_593 r n I ec_h0 A C) (ec70991_5798_1_783 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_806 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_518 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_176) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_176 (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_593 r n I ec_h0 A C) (ec70991_5798_1_783 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_807 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_155 (ec70991_5798_1_572 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_155 ec70991_5798_1_27 (ec70991_5798_1_572 r n I A C) (ec70991_5798_1_787 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_811 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_417) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_417 Bool.false (nat_lit 255) (ec70991_5798_1_794 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_817 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_425 ec70991_5798_1_429) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_425 ec70991_5798_1_429 Bool.false Bool.false (ec70991_5798_1_802 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_823 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (ec70991_5798_1_9 r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_139) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_139 (ec70991_5798_1_9 r) (ec70991_5798_1_559 r n I A C) (ec70991_5798_1_807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_824 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_9 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_139) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_139 (ec70991_5798_1_9 r) (ec70991_5798_1_559 r n I A C) (ec70991_5798_1_807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_825 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_139 (ec70991_5798_1_559 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_139 (ec70991_5798_1_9 r) (ec70991_5798_1_559 r n I A C) (ec70991_5798_1_807 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_828 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_164) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_164 ec70991_5798_1_23 (ec70991_5798_1_586 r n I ec_h0 A C) (ec70991_5798_1_804 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_829 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_164 (ec70991_5798_1_586 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_164 ec70991_5798_1_23 (ec70991_5798_1_586 r n I ec_h0 A C) (ec70991_5798_1_804 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_831 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_511 r I ec_h0 A C) ec70991_5798_1_505 → @Eq.{1} Real (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_511 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_368 ec70991_5798_1_505) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_687 r n I ec_h0 A C (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_511 r I ec_h0 A C) ec70991_5798_1_368 ec70991_5798_1_505 (ec70991_5798_1_805 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_836 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_26) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_128) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_128 ec70991_5798_1_26 (ec70991_5798_1_548 r n I A C) (ec70991_5798_1_825 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_837 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_128 (ec70991_5798_1_548 r n I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_128 ec70991_5798_1_26 (ec70991_5798_1_548 r n I A C) (ec70991_5798_1_825 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_838 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70991_5798_1_23) (Nat.mul (nat_lit 256) ec70991_5798_1_361) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_688 r n I ec_h0 A C ec70991_5798_1_23 ec70991_5798_1_361 (nat_lit 256) (ec70991_5798_1_828 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_840 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_26 ec70991_5798_1_111 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_446 ec70991_5798_1_285) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_758 r n I ec_h0 A C (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_117 ec70991_5798_1_26 (ec70991_5798_1_533 r n I ec_h0 A C) (ec70991_5798_1_727 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_841 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_446 ec70991_5798_1_285) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_840 r n I ec_h0 A C ec70991_5798_1_114

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_843 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_158 (ec70991_5798_1_577 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_158 ec70991_5798_1_27 (ec70991_5798_1_577 r n I ec_h0 A C) (ec70991_5798_1_829 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_847 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_519) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_519 Bool.false (nat_lit 255) (ec70991_5798_1_841 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_848 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_163 ec70991_5798_1_306 → @Eq.{1} Real ec70991_5798_1_163 ec70991_5798_1_26 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_339 ec70991_5798_1_306) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C ec70991_5798_1_26 ec70991_5798_1_163 ec70991_5798_1_339 ec70991_5798_1_306 (ec70991_5798_1_836 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_849 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_8 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_122) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_122 (ec70991_5798_1_8 n) (ec70991_5798_1_540 r I A C) (ec70991_5798_1_837 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_850 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (ec70991_5798_1_8 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_122) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_122 (ec70991_5798_1_8 n) (ec70991_5798_1_540 r I A C) (ec70991_5798_1_837 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_851 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_122 (ec70991_5798_1_540 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_122 (ec70991_5798_1_8 n) (ec70991_5798_1_540 r I A C) (ec70991_5798_1_837 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_853 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_221 ec70991_5798_1_236) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_742 r n I ec_h0 A C (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_45 ec70991_5798_1_162 ec70991_5798_1_187 (ec70991_5798_1_736 r n I ec_h0 A C))

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_854 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_221 ec70991_5798_1_236) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_853 r n I ec_h0 A C ec70991_5798_1_225

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_857 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_140 (ec70991_5798_1_574 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_140 ec70991_5798_1_26 (ec70991_5798_1_574 r n I ec_h0 A C) (ec70991_5798_1_843 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_858 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_545 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_522 ec70991_5798_1_545) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_522 ec70991_5798_1_545 Bool.false Bool.false (ec70991_5798_1_847 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_861 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 913)) ec70991_5798_1_376) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_376 Bool.false (nat_lit 913) (ec70991_5798_1_854 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_862 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_86 I A C) ec70991_5798_1_379 → @LE.le.{0} Real Real.instLE (ec70991_5798_1_8 n) (ec70991_5798_1_86 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_327 ec70991_5798_1_379) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_674 r n I ec_h0 A C (ec70991_5798_1_8 n) (ec70991_5798_1_86 I A C) ec70991_5798_1_327 ec70991_5798_1_379 (ec70991_5798_1_849 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_863 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_200 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_112) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_112 (ec70991_5798_1_200 I A C) (ec70991_5798_1_500 r I A C) (ec70991_5798_1_851 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_864 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_112 (ec70991_5798_1_500 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_112 (ec70991_5798_1_200 I A C) (ec70991_5798_1_500 r I A C) (ec70991_5798_1_851 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_865 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (ec70991_5798_1_200 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_112) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_112 (ec70991_5798_1_200 I A C) (ec70991_5798_1_500 r I A C) (ec70991_5798_1_851 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_868 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) ec70991_5798_1_557 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_390 ec70991_5798_1_557) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_390 ec70991_5798_1_557 Bool.false Bool.false (ec70991_5798_1_861 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_870 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_9 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_132) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_132 (ec70991_5798_1_9 r) (ec70991_5798_1_570 r n I ec_h0 A C) (ec70991_5798_1_857 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_871 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_132 (ec70991_5798_1_570 r n I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_132 (ec70991_5798_1_9 r) (ec70991_5798_1_570 r n I ec_h0 A C) (ec70991_5798_1_857 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_873 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_96) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_96 ec70991_5798_1_163 (ec70991_5798_1_436 r I A C) (ec70991_5798_1_864 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_875 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_96 (ec70991_5798_1_436 r I A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_96 ec70991_5798_1_163 (ec70991_5798_1_436 r I A C) (ec70991_5798_1_864 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_876 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_9 r)) ec70991_5798_1_343 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r))) (Nat.add ec70991_5798_1_321 ec70991_5798_1_343) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_670 r n I ec_h0 A C (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r) ec70991_5798_1_321 ec70991_5798_1_343 (ec70991_5798_1_863 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_877 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_119 (ec70991_5798_1_558 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_119 (ec70991_5798_1_8 n) (ec70991_5798_1_558 r I ec_h0 A C) (ec70991_5798_1_871 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_878 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_8 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_119) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_119 (ec70991_5798_1_8 n) (ec70991_5798_1_558 r I ec_h0 A C) (ec70991_5798_1_871 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_883 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_63 ec70991_5798_1_331 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_63 (ec70991_5798_1_233 r I A C) ec70991_5798_1_331 (ec70991_5798_1_875 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_885 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (ec70991_5798_1_233 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_63) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_63 (ec70991_5798_1_233 r I A C) ec70991_5798_1_331 (ec70991_5798_1_875 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_886 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_8 n) ec70991_5798_1_323 → @LE.le.{0} Real Real.instLE ec70991_5798_1_163 (ec70991_5798_1_8 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_314 ec70991_5798_1_323) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_674 r n I ec_h0 A C ec70991_5798_1_163 (ec70991_5798_1_8 n) ec70991_5798_1_314 ec70991_5798_1_323 (ec70991_5798_1_873 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_889 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_480 ec70991_5798_1_427) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_631 r n I ec_h0 A C ec70991_5798_1_480 ec70991_5798_1_427 Bool.false Bool.false (ec70991_5798_1_626 r n I ec_h0 A C ec70991_5798_1_476 Bool.false (nat_lit 63) (ec70991_5798_1_627 r n I ec_h0 A C (ec70991_5798_1_101 I A C) (ec70991_5798_1_197 I A C) ec70991_5798_1_333 ec70991_5798_1_351 (ec70991_5798_1_629 r n I ec_h0 A C (ec70991_5798_1_86 I A C) ec70991_5798_1_328 (nat_lit 4) (ec70991_5798_1_625 r n I ec_h0 A C ec70991_5798_1_169 (ec70991_5798_1_86 I A C) (ec70991_5798_1_575 r n I ec_h0 A C) (ec70991_5798_1_717 r n I ec_h0 A C))) (ec70991_5798_1_622 r n I ec_h0 A C ec70991_5798_1_201 (ec70991_5798_1_197 I A C) (ec70991_5798_1_599 r n I ec_h0 A C) (ec70991_5798_1_623 r n I ec_h0 A C)) (ec70991_5798_1_143 I A C))) (ec70991_5798_1_811 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_891 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_200 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_108) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_108 (ec70991_5798_1_200 I A C) (ec70991_5798_1_539 r I ec_h0 A C) (ec70991_5798_1_877 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_893 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_108 (ec70991_5798_1_539 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_108 (ec70991_5798_1_200 I A C) (ec70991_5798_1_539 r I ec_h0 A C) (ec70991_5798_1_877 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_898 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_44 ec70991_5798_1_182 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_44 ec70991_5798_1_162 ec70991_5798_1_182 (ec70991_5798_1_883 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_899 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_44) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_44 ec70991_5798_1_162 ec70991_5798_1_182 (ec70991_5798_1_883 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_900 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_44) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_44 ec70991_5798_1_162 ec70991_5798_1_182 (ec70991_5798_1_883 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_903 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_9 r)) ec70991_5798_1_342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r))) (Nat.add ec70991_5798_1_325 ec70991_5798_1_342) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_689 r n I ec_h0 A C (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r) ec70991_5798_1_325 ec70991_5798_1_342 (ec70991_5798_1_891 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_904 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_163) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_87) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_87 ec70991_5798_1_163 (ec70991_5798_1_506 r I ec_h0 A C) (ec70991_5798_1_893 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_906 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_87 (ec70991_5798_1_506 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_87 ec70991_5798_1_163 (ec70991_5798_1_506 r I ec_h0 A C) (ec70991_5798_1_893 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_907 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 ec70991_5798_1_10) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C ec70991_5798_1_10 ec70991_5798_1_80 ec70991_5798_1_110 (ec70991_5798_1_898 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_908 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C) ec70991_5798_1_10 ec70991_5798_1_110 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_662 r n I ec_h0 A C ec70991_5798_1_10 ec70991_5798_1_80 ec70991_5798_1_110 (ec70991_5798_1_898 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_909 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_80) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 ec70991_5798_1_10) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C ec70991_5798_1_10 ec70991_5798_1_80 ec70991_5798_1_110 (ec70991_5798_1_898 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_910 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_5798_1_162)) (Nat.mul (nat_lit 594) ec70991_5798_1_281) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_671 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_281 (nat_lit 594) (ec70991_5798_1_899 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_914 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) ec70991_5798_1_52 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_245 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_659 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81104)) (ec70991_5798_1_908 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_915 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 81104) ec70991_5798_1_245 (ec70991_5798_1_658 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_245 (nat_lit 1)) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_661 r n I ec_h0 A C (nat_lit 1) ec70991_5798_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 81104)) (ec70991_5798_1_908 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_916 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_8 n) ec70991_5798_1_336 → @LE.le.{0} Real Real.instLE ec70991_5798_1_163 (ec70991_5798_1_8 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_320 ec70991_5798_1_336) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_692 r n I ec_h0 A C ec70991_5798_1_163 (ec70991_5798_1_8 n) ec70991_5798_1_320 ec70991_5798_1_336 (ec70991_5798_1_904 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_917 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_9 r) ec70991_5798_1_345 → @LE.le.{0} Real Real.instLE ec70991_5798_1_80 (ec70991_5798_1_9 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_267 ec70991_5798_1_345) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_674 r n I ec_h0 A C ec70991_5798_1_80 (ec70991_5798_1_9 r) ec70991_5798_1_267 ec70991_5798_1_345 (ec70991_5798_1_909 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_918 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_233 r I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_59) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_59 (ec70991_5798_1_233 r I A C) (ec70991_5798_1_431 r I ec_h0 A C) (ec70991_5798_1_906 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_919 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_59 (ec70991_5798_1_431 r I ec_h0 A C) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_59 (ec70991_5798_1_233 r I A C) (ec70991_5798_1_431 r I ec_h0 A C) (ec70991_5798_1_906 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_920 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_233 r I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_59) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_59 (ec70991_5798_1_233 r I A C) (ec70991_5798_1_431 r I ec_h0 A C) (ec70991_5798_1_906 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_921 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_57 ec70991_5798_1_365 → @LE.le.{0} Real Real.instLE ec70991_5798_1_172 ec70991_5798_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_298 ec70991_5798_1_365) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_674 r n I ec_h0 A C ec70991_5798_1_172 ec70991_5798_1_57 ec70991_5798_1_298 ec70991_5798_1_365 (ec70991_5798_1_910 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_922 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_80 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_269) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_80 (nat_lit 0) ec70991_5798_1_269 (ec70991_5798_1_672 r n I ec_h0 A C) (ec70991_5798_1_907 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_924 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_162 ec70991_5798_1_279 → @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_257 ec70991_5798_1_279) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C ec70991_5798_1_52 ec70991_5798_1_162 ec70991_5798_1_257 ec70991_5798_1_279 (ec70991_5798_1_915 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_926 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70991_5798_1_305 r I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_41) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_41 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_247 (ec70991_5798_1_919 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_927 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (ec70991_5798_1_305 r I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_41) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_41 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_247 (ec70991_5798_1_919 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_928 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C) ec70991_5798_1_41 ec70991_5798_1_247 :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_681 r n I ec_h0 A C ec70991_5798_1_41 (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_247 (ec70991_5798_1_919 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_930 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_518 r I ec_h0 A C) ec70991_5798_1_370 → @LT.lt.{0} Real Real.instLT (ec70991_5798_1_233 r I A C) (ec70991_5798_1_518 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_313 ec70991_5798_1_370) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_684 r n I ec_h0 A C (ec70991_5798_1_233 r I A C) (ec70991_5798_1_518 r I ec_h0 A C) ec70991_5798_1_313 ec70991_5798_1_370 (ec70991_5798_1_920 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_931 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_195 I A C) (ec70991_5798_1_479 r I ec_h0 A C)) (Nat.add ec70991_5798_1_373 ec70991_5798_1_378) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_801 r n I ec_h0 A C (ec70991_5798_1_767 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_932 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_256) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_665 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70991_5798_1_52 (nat_lit 0) ec70991_5798_1_256 (ec70991_5798_1_672 r n I ec_h0 A C) (ec70991_5798_1_914 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_933 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add (nat_lit 0) ec70991_5798_1_256) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_932 r n I ec_h0 A C OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_935 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) ec70991_5798_1_162 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70991_5798_1_259 ec70991_5798_1_2) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_682 r n I ec_h0 A C ec70991_5798_1_2 ec70991_5798_1_162 ec70991_5798_1_99 (ec70991_5798_1_928 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_937 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21648) ec70991_5798_1_259 (ec70991_5798_1_660 r n I ec_h0 A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70991_5798_1_162) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70991_5798_1_259 ec70991_5798_1_2) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_679 r n I ec_h0 A C ec70991_5798_1_2 ec70991_5798_1_162 ec70991_5798_1_99 (ec70991_5798_1_928 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_938 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_171 ec70991_5798_1_300 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_171) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_685 r n I ec_h0 A C (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_171 ec70991_5798_1_295 ec70991_5798_1_300 (ec70991_5798_1_927 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_939 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_286 r I ec_h0 A C) ec70991_5798_1_524 → @Eq.{1} Real (ec70991_5798_1_305 r I ec_h0 A C) (ec70991_5798_1_286 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_299 ec70991_5798_1_524) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_687 r n I ec_h0 A C (ec70991_5798_1_305 r I ec_h0 A C) (ec70991_5798_1_286 r I ec_h0 A C) ec70991_5798_1_299 ec70991_5798_1_524 (ec70991_5798_1_926 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_940 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec70991_5798_1_8 n) (ec70991_5798_1_86 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_327 ec70991_5798_1_379) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_862 r n I ec_h0 A C (ec70991_5798_1_734 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_941 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 3737)) ec70991_5798_1_271) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_271 Bool.true (nat_lit 3737) (ec70991_5798_1_933 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_944 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70991_5798_1_162)) (Nat.mul (nat_lit 594) ec70991_5798_1_278) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_686 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_278 (nat_lit 594) (ec70991_5798_1_937 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_945 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec70991_5798_1_162) (Nat.mul (nat_lit 3) ec70991_5798_1_283) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_688 r n I ec_h0 A C ec70991_5798_1_162 ec70991_5798_1_283 (nat_lit 3) (ec70991_5798_1_935 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_948 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_303 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_287 ec70991_5798_1_303) (Bool.or Bool.true Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_287 ec70991_5798_1_303 Bool.true Bool.false (ec70991_5798_1_941 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_951 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) ec70991_5798_1_57 ec70991_5798_1_369 → @LE.le.{0} Real Real.instLE ec70991_5798_1_172 ec70991_5798_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_296 ec70991_5798_1_369) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_692 r n I ec_h0 A C ec70991_5798_1_172 ec70991_5798_1_57 ec70991_5798_1_296 ec70991_5798_1_369 (ec70991_5798_1_944 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_952 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_200 I A C) (ec70991_5798_1_106 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_385 ec70991_5798_1_319) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_743 r n I ec_h0 A C (ec70991_5798_1_865 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_953 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_385 ec70991_5798_1_319) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_952 r n I ec_h0 A C (ec70991_5798_1_145 I A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_961 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 255)) ec70991_5798_1_488) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_488 Bool.false (nat_lit 255) (ec70991_5798_1_953 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_987 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r))) (Nat.add ec70991_5798_1_321 ec70991_5798_1_343) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_876 r n I ec_h0 A C (ec70991_5798_1_824 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_990 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_663 r n I ec_h0 A C) (ec70991_5798_1_233 r I A C) ec70991_5798_1_297 → @Eq.{1} Real (ec70991_5798_1_233 r I A C) (ec70991_5798_1_215 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_457 ec70991_5798_1_297) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_669 r n I ec_h0 A C (ec70991_5798_1_215 r I A C) (ec70991_5798_1_233 r I A C) ec70991_5798_1_457 ec70991_5798_1_297 (ec70991_5798_1_987 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_999 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_172 ec70991_5798_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_298 ec70991_5798_1_365) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_921 r n I ec_h0 A C (ec70991_5798_1_803 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1004 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_163 (ec70991_5798_1_8 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_314 ec70991_5798_1_323) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_886 r n I ec_h0 A C (ec70991_5798_1_850 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1006 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_80 (ec70991_5798_1_9 r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_267 ec70991_5798_1_345) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_917 r n I ec_h0 A C (ec70991_5798_1_823 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1008 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT (ec70991_5798_1_233 r I A C) (ec70991_5798_1_518 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_313 ec70991_5798_1_370) Bool.true :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_930 r n I ec_h0 A C (ec70991_5798_1_806 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1011 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_305 r I ec_h0 A C) (ec70991_5798_1_286 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_299 ec70991_5798_1_524) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_939 r n I ec_h0 A C (ec70991_5798_1_797 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1014 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_621 r n I ec_h0 A C) (Nat.add ec70991_5798_1_390 ec70991_5798_1_557) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_868 r n I ec_h0 A C (ec70991_5798_1_889 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1016 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_518 r I ec_h0 A C) (ec70991_5798_1_511 r I ec_h0 A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_368 ec70991_5798_1_505) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_831 r n I ec_h0 A C (ec70991_5798_1_931 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1020 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_200 I A C) (ec70991_5798_1_9 r))) (Nat.add ec70991_5798_1_325 ec70991_5798_1_342) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_903 r n I ec_h0 A C (ec70991_5798_1_870 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1022 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (ec70991_5798_1_233 r I A C) ec70991_5798_1_309 → @Eq.{1} Real (ec70991_5798_1_233 r I A C) (ec70991_5798_1_215 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_462 ec70991_5798_1_309) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_690 r n I ec_h0 A C (ec70991_5798_1_215 r I A C) (ec70991_5798_1_233 r I A C) ec70991_5798_1_462 ec70991_5798_1_309 (ec70991_5798_1_1020 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1025 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_163 (ec70991_5798_1_8 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_320 ec70991_5798_1_336) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_916 r n I ec_h0 A C (ec70991_5798_1_878 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1027 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE ec70991_5798_1_172 ec70991_5798_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_296 ec70991_5798_1_369) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_951 r n I ec_h0 A C (ec70991_5798_1_838 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1039 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec70991_5798_1_375 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1064 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec70991_5798_1_1039 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1070 :
    ∀ (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) {a b : Int}, OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) a → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (ec70991_5798_1_224 r I A C) b → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Short (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec70991_5798_1_224 r I A C) (ec70991_5798_1_224 r I A C)) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) a b) :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @ec70991_5798_1_1064 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1073 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec70991_5798_1_162 ec70991_5798_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_257 ec70991_5798_1_279) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_924 r n I ec_h0 A C (ec70991_5798_1_900 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1074 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_257 ec70991_5798_1_279) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1073 r n I ec_h0 A C ec70991_5798_1_225

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1079 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.mul (Nat.succ (nat_lit 3737)) ec70991_5798_1_415) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_667 r n I ec_h0 A C ec70991_5798_1_415 Bool.false (nat_lit 3737) (ec70991_5798_1_1074 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1082 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) ec70991_5798_1_491 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_426 ec70991_5798_1_491) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_668 r n I ec_h0 A C ec70991_5798_1_426 ec70991_5798_1_491 Bool.false Bool.false (ec70991_5798_1_1079 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1084 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70991_5798_1_680 r n I ec_h0 A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70991_5798_1_305 r I ec_h0 A C) ec70991_5798_1_171) (Nat.add ec70991_5798_1_295 ec70991_5798_1_300) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_938 r n I ec_h0 A C (ec70991_5798_1_945 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1096 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_233 r I A C) (ec70991_5798_1_215 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_457 ec70991_5798_1_297) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_990 r n I ec_h0 A C (ec70991_5798_1_885 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1108 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec70991_5798_1_233 r I A C) (ec70991_5798_1_215 r I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_680 r n I ec_h0 A C) (Nat.add ec70991_5798_1_462 ec70991_5798_1_309) Bool.false :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1022 r n I ec_h0 A C (ec70991_5798_1_918 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_1117 :
    ∀ (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70991_5798_1_663 r n I ec_h0 A C) (Nat.add ec70991_5798_1_426 ec70991_5798_1_491) (Bool.or Bool.false Bool.false) :=
  fun (r n : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_1082 r n I ec_h0 A C (ec70991_5798_1_961 r n I ec_h0 A C)

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1144 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_224 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1145 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_223 r I A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1147 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_515 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1150 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_294 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1153 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_472 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1155 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_433 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1157 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_438 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1158 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_420 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1160 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_312 r I ec_h0 A C

omit h [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_1163 :
    Real → (I : Type) → Fintype.{0} I → (A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (r : Real) (I : Type) (ec_h0 : Fintype.{0} I) (A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec70991_5798_1_310 r I ec_h0 A C

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_SingleTargetGluing
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Single-target gluing

We choose the scales explicitly so the short-row construction and subsequent
correction turn any seed into a witness of `Obstruction.JetAgreement`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian
open Gluing
open Real (exp)

@[reducible] noncomputable def ec30303_784_1_45 :
    Real → Real :=
  ec30303_784_1_8 ec30303_784_1_21

end OAI.NumberTheory.EffectiveVojta.Jacobian
end


