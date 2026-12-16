-- Prove2me | Definitions.hex_23.hex_da.Def_OAIQ844VE008
-- name    : OAIQ844VE008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:45:00.515376+00:00
-- url     : https://prove2.me/theorems/23dab6de-349e-5a6a-911e-3ee87b9111b3
-- title:
--   Definitions bundle OAIQ844VE008 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 753 declarations of OpenAI's Lean: 508 definitions, 2 inductive types or structures, 1 instance and 242 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_1`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_104`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_1063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_11`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_131`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_138`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_161`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_162`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_17`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_179`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_187`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_201`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_21`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_225`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_24`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_241`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_25`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_289`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_38`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_39`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_41`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_43`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_44`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_46`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_49`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_516`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_518`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_6`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_61`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_63`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_65`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds.ec70991_4962_1_7` and 470 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_AmbientJets`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/AmbientJets.lean), [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ClearedDegree`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ClearedDegree.lean), [`EffectiveVojta_Jacobian_IntegralLabels`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegralLabels.lean), [`EffectiveVojta_Jacobian_LabelBounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/LabelBounds.lean), [`EffectiveVojta_Jacobian_TargetLabel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetLabel.lean), [`Transcendence_Arith_Scl_Cuts`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Cuts.lean), [`Transcendence_Arith_Scl_Generate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Generate.lean), [`Transcendence_Arith_Scl_Pack`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean), [`Transcendence_Arith_Scl_Search`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Search.lean).
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE028`, `OAIQ844VE029`, `OAIQ844VE030`, `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE036`, `OAIQ844VE037`, `OAIQ844VE038`, `OAIQ844VE039`, `OAIQ844VE040` and `OAIQ844VE041`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AmbientJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ambient jet representatives on each chart

Write `P = p ^ m` for Witt length `m + 1`. Homogenization handles
nonintegral chart coordinates. Taylor truncation retracts the ambient
Witt space onto the chart through weight `P`.

On the jet through weight `3P/4`, the Jacobian factors behave as
scalars because they occur to the power `P`. This gives scaled
representatives with controlled degree for invariant derivatives
of low weight through weight `P/2`.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial

variable {p m T : ℕ} [Fact p.Prime]

variable {I : Type} [Fintype I]

section
variable (I)

/-- Exponent on w contributed by homogenization. -/
@[expose] def homogenizingExponent (m T : ℕ) : ℕ := (m + 1) * ((1 + 2 * Fintype.card I) * T)

/-- Degree budget: original chart degree, extra cost in the w row, and
retraction cost. -/
@[expose] def weightedDegreeCost (n δ : ℝ) (m T : ℕ) (Y W : ℝ) : ℝ :=
  (δ + (1 + δ) * Y) * T + homogenizingExponent I m T * W + ((m : ℝ) + 1) * (n + 1)

/-- Exponent clearing Jacobian denominator at scale T. -/
@[expose] def denominatorExponent (T : ℕ) : ℕ := 2 * Fintype.card I * T

end

variable {Z : MvPolynomial I ℤ}
  {N : I → MvPolynomial I ℤ}
variable {n δ : ℝ}
variable [DecidableEq I]

/-- Extra twist coming from retraction and homogenization. -/
@[expose] def clearingFactor (I : Type) [Fintype I] (m T : ℕ) (z w : ℤ) : ℤ :=
  z ^ (m + 1) * w ^ homogenizingExponent I m T

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ClearedDegree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Degree of cleared Jacobian entries -/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial

variable {I R : Type*} [CommRing R]

-- Adapted rather than imported to avoid a large dependency.
lemma degree_pderiv (p : MvPolynomial I R) (i) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  exact (Finsupp.degree_mono le_self_add).trans
    (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd)))

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_IntegralLabels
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

open MvPolynomial

structure LabelData (I A : Type) where
  x : I → ℤ
  w : ℤ
  y : A → I → ℤ
  t : A → ℤ

inductive Index (I A : Type)
  | x : I → Index I A
  | w
  | y : A → I → Index I A
  | t : A → Index I A
  | r
  | b
  | d

namespace Index

variable {I A : Type} [Fintype I] [Fintype A]

instance instFintype : Fintype (Index I A) := Fintype.ofEquiv _ (proxy_equiv% (Index I A))

end Index

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Pack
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
noncomputable section
section
namespace RealTerm

abbrev le (a b : ℝ) := a ≤ b
abbrev lt (a b : ℝ) := a < b

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Rules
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

section
def swell (n : Nat) (x : ℝ) : ℝ :=
  bif Nat.beq n 0 then x else (↑(2 ^ n : Nat):ℝ) * x
end

theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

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

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Generate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]
theorem scale (d : ℝ) (n : Nat) (x y : ℝ) (e : d * x = y) : d * (n * x) = n * y := by rw [mul_left_comm, e]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Search
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section
/-- Under a hypothetical guard. -/
theorem skipGuard (P A B : Prop) (f : P → A → B) (x : A) (p : P) : B := f p x

section
variable (P : Prop) (a b : ℝ)

theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

theorem splitGuard (a b : ℝ) (h : a ≤ b → False) (g : b < a → False) : False :=
  (le_or_gt a b).elim h g

end

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Transcendence_Arith_Scl_Cuts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_LabelBounds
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

open MvPolynomial OAI.NumberTheory.Transcendence.Arith
open Real (exp log)

variable {r s n : ℝ} {I : Type} [Fintype I]

namespace Frame

variable {A : Type}
  [Fintype A]

variable {C}

namespace Bounds

variable {x : I → ℤ}

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_3 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_5 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_6 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_10 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_11 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 721))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_15 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_16 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_18 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_21 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_22 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_23 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2037))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_27 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_35 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_37 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_38 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_39 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_41 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_43 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_44 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_46 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_48 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_49 :
    (I : Type) → AddCommMonoid.{0} (@Finsupp.{0, 0} I Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat (@AddCommMonoid.toAddMonoid.{0} Nat Nat.instAddCommMonoid))))) :=
  fun (I : Type) ↦ @Finsupp.instAddCommMonoid.{0, 0} I Nat Nat.instAddCommMonoid

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_51 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_61 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec70991_4962_1_43

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_63 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec70991_4962_1_38

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_65 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec70991_4962_1_11

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_70 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_72 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec70991_4962_1_44

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_75 :
    Real :=
  ec70991_4962_1_6 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_83 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_88 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_92 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec70991_4962_1_61) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_4962_1_61 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec70991_4962_1_61

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_104 :
    Int → Real :=
  @Int.rawCast.{0} Real ec70991_4962_1_83

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_109 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70991_4962_1_83)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec70991_4962_1_83

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_110 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70991_4962_1_83)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec70991_4962_1_83

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_112 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 (@Int.rawCast.{0} Real ec70991_4962_1_83 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec70991_4962_1_83

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_131 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec70991_4962_1_11))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_138 :
    Real :=
  ec70991_4962_1_104 (Int.negOfNat (nat_lit 10))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_139 :
    Real :=
  ec70991_4962_1_104 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_140 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 (@Int.rawCast.{0} Real ec70991_4962_1_83 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec70991_4962_1_112 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_146 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_4962_1_131 (@Nat.rawCast.{0} Real ec70991_4962_1_131 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec70991_4962_1_131

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_148 :
    (I : Type) → AddCommMonoid.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_152 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec70991_4962_1_131

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_159 :
    Real :=
  ec70991_4962_1_152 (nat_lit 1)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_160 :
    Real :=
  ec70991_4962_1_152 (nat_lit 10)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_161 :
    Real :=
  ec70991_4962_1_6 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70991_4962_1_11)))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_162 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_166 :
    Real :=
  ec70991_4962_1_6 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70991_4962_1_21)))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_179 :
    (I : Type) → CommSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.commSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring (ec70991_4962_1_49 I)

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_183 :
    @Eq.{1} Nat ec70991_4962_1_162 ec70991_4962_1_162 :=
  @rfl.{1} Nat ec70991_4962_1_162

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_187 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec70991_4962_1_43))))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_188 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70991_4962_1_161 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec70991_4962_1_161) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec70991_4962_1_161

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_201 :
    (I : Type) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38 (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_223 :
    (I : Type) → @Module.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38) ec70991_4962_1_38 (@AddMonoidAlgebra.instAddCommMonoid.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.instModule.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38 ec70991_4962_1_38 (@Semiring.toModule.{0} Int ec70991_4962_1_38)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_225 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec70991_4962_1_83))))))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_238 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_4962_1_61 ec70991_4962_1_75 (nat_lit 0) :=
  @ec70991_4962_1_92 ec70991_4962_1_75 (nat_lit 0) (@Nat.cast_zero.{0} Real ec70991_4962_1_61)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_241 :
    (I : Type) → @Module.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_4962_1_179 I)) (@Semiring.toAddCommMonoid.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_4962_1_179 I))) :=
  fun (I : Type) ↦ @Semiring.toModule.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@CommSemiring.toSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec70991_4962_1_179 I))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_265 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70991_4962_1_159 ec70991_4962_1_139) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec70991_4962_1_159) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec70991_4962_1_139)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring ec70991_4962_1_159 ec70991_4962_1_139

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_282 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec70991_4962_1_159 ec70991_4962_1_159 → @Eq.{1} Prop (f ec70991_4962_1_159) (f ec70991_4962_1_159) :=
  @ec70991_4962_1_15 ec70991_4962_1_159 ec70991_4962_1_159

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_289 :
    (I : Type) → @Algebra.{0, 0} Int (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38) Int.instCommSemiring (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec70991_4962_1_38 (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ec70991_4962_1_49 I))) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.algebra.{0, 0, 0} Int Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int.instCommSemiring ec70991_4962_1_38 (@Algebra.id.{0} Int Int.instCommSemiring) (@AddCommMonoid.toAddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (ec70991_4962_1_49 I))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_338 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 ec70991_4962_1_159 (Int.ofNat (nat_lit 1)) :=
  @ec70991_4962_1_109 ec70991_4962_1_159 (nat_lit 1) (ec70991_4962_1_146 (nat_lit 1))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_340 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_4962_1_83 ec70991_4962_1_160 (Int.ofNat (nat_lit 10)) :=
  @ec70991_4962_1_109 ec70991_4962_1_160 (nat_lit 10) (ec70991_4962_1_146 (nat_lit 10))

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_401 :
    @Eq.{1} Real ec70991_4962_1_159 ec70991_4962_1_159 :=
  @Eq.symm.{1} Real ec70991_4962_1_159 ec70991_4962_1_159 (@rfl.{1} Real ec70991_4962_1_159)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_516 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) ↦ @DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_4962_1_201 I) ec70991_4962_1_63) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec70991_4962_1_201 I) ec70991_4962_1_63) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring x)

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_518 :
    (I : Type) → (I → Int) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Int :=
  fun (I : Type) (x : I → Int) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ ec70991_4962_1_516 I x p

omit [Fintype I] [Fintype A] in
theorem ec70991_4962_1_639 :
    @Eq.{1} Real (ec70991_4962_1_225 ec70991_4962_1_159) (@Int.rawCast.{0} Real ec70991_4962_1_83 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70991_4962_1_225 ec70991_4962_1_159) (Int.negOfNat (nat_lit 1)) ec70991_4962_1_83 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec70991_4962_1_83 ec70991_4962_1_225 ec70991_4962_1_159 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec70991_4962_1_225) ec70991_4962_1_338 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] [Fintype A] in
@[reducible] noncomputable def ec70991_4962_1_1063 :
    (I : Type) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → I → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I : Type) (p : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (i : I) ↦ @DFunLike.coe.{1, 1, 1} (@Derivation.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (ec70991_4962_1_179 I) (ec70991_4962_1_148 I) (ec70991_4962_1_289 I) (ec70991_4962_1_241 I) (ec70991_4962_1_223 I)) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ @MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@Derivation.instFunLike.{0, 0, 0} Int (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int.instCommSemiring (ec70991_4962_1_179 I) (ec70991_4962_1_148 I) (ec70991_4962_1_289 I) (ec70991_4962_1_241 I) (ec70991_4962_1_223 I)) (@MvPolynomial.pderiv.{0, 0} Int I Int.instCommSemiring i) p

variable [DecidableEq I]

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1279))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3737))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 913))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_12 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 465))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_5798_1_46 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_5798_1_65 :
    Int → Real :=
  @Norm.norm.{0} Int (@NormedRing.toNorm.{0} Int (@NormedCommRing.toNormedRing.{0} Int Int.instNormedCommRing))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_0 :
    AddZeroClass.{0} Real :=
  @AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_6 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 10))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_9 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.r I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2303))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_12 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real Real.instPreorder

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9093))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_14 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_15 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_18 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_20 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 337))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_28 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.b I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_32 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_34 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1781))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_36 :
    (I A : Type) → A → I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.y I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_39 :
    (A : Type) → Fintype.{0} A → Nat :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ @Fintype.card.{0} A ec_h1

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_41 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_42 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_46 :
    (I A : Type) → I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.x I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_47 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.d I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_48 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9349))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_52 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_53 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_54 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2815))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_58 :
    (I A : Type) → A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.t I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_60 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_62 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_63 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7137))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_67 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7393))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_68 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A :=
  fun (I A : Type) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index.w I A

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_69 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 9) → OfNat.{0} Real (nat_lit 9) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 9)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_71 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_72 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_73 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_75 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5437))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_76 :
    OfNat.{0} Real (nat_lit 9) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 9)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_77 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_81 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_82 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_83 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_87 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_90 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_92 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → A → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.t I A u

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_93 :
    ∀ (I A : Type) {a b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) a b → @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) b a :=
  fun (I A : Type) ↦ @Eq.symm.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_94 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_95 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), And (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_32 I ec_h0))) (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_32 I ec_h0)) → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_32 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec70991_6921_1_32 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_99 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_100 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.w I A u

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_101 :
    ∀ (I A : Type) {a : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A} {motive : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Prop}, motive a → ∀ {b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A}, @Eq.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) a b → motive b :=
  fun (I A : Type) ↦ @Eq.ndrec.{0, 1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_102 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_104 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A → I → Int :=
  fun (I A : Type) (u : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData I A) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.LabelData.x I A u

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_105 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_107 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 19) (instOfNatNat (nat_lit 19))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_113 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec70991_6921_1_52

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_118 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec70991_6921_1_15

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_121 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_124 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_127 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_129 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_130 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_142 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_144 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec70991_6921_1_42

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_145 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_150 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_151 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_155 :
    Real :=
  ec70991_6921_1_77 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_156 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_60 (ec70991_6921_1_32 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_160 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ ec70991_6921_1_60 (ec70991_6921_1_39 A ec_h1)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_162 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_168 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_169 :
    Real :=
  ec70991_6921_1_48 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_184 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_187 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_191 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_201 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec70991_6921_1_144) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_6921_1_144 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec70991_6921_1_144

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_205 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_206 :
    Real → Real → Real :=
  ec70991_6921_1_99 (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_207 :
    Real → Real → Real :=
  ec70991_6921_1_102 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_208 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec70991_6921_1_144

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_209 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec70991_6921_1_144) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec70991_6921_1_144))) :=
  @Nat.cast_one.{0} Real ec70991_6921_1_144

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_227 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70991_6921_1_162)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec70991_6921_1_162

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_232 :
    Real → Real → Real :=
  fun (r : Real) ↦ ec70991_6921_1_207 r

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_238 :
    Int → Real :=
  @Int.rawCast.{0} Real ec70991_6921_1_162

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_240 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70991_6921_1_162)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec70991_6921_1_162

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_248 :
    Real :=
  ec70991_6921_1_60 ec70991_6921_1_150

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_254 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 (@Int.rawCast.{0} Real ec70991_6921_1_162 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec70991_6921_1_162

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_259 :
    Real :=
  ec70991_6921_1_60 ec70991_6921_1_130

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_294 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec70991_6921_1_130 (ec70991_6921_1_32 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast ec70991_6921_1_130) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_32 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec70991_6921_1_130 (ec70991_6921_1_32 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_332 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec70991_6921_1_52))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_362 :
    Real :=
  ec70991_6921_1_238 (Int.negOfNat (nat_lit 10))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_363 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 (@Int.rawCast.{0} Real ec70991_6921_1_162 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec70991_6921_1_254 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_368 :
    Real :=
  ec70991_6921_1_238 (Int.negOfNat (nat_lit 9))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_371 :
    Real :=
  ec70991_6921_1_238 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_381 :
    Decidable (@LE.le.{0} Nat instLENat ec70991_6921_1_129 ec70991_6921_1_127) :=
  Nat.decLe ec70991_6921_1_129 ec70991_6921_1_127

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_410 :
    Decidable (@LE.le.{0} Nat instLENat ec70991_6921_1_124 ec70991_6921_1_107) :=
  Nat.decLe ec70991_6921_1_124 ec70991_6921_1_107

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_413 :
    Decidable (@LE.le.{0} Nat instLENat ec70991_6921_1_142 ec70991_6921_1_127) :=
  Nat.decLe ec70991_6921_1_142 ec70991_6921_1_127

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_424 :
    Decidable (@LE.le.{0} Nat instLENat ec70991_6921_1_130 ec70991_6921_1_127) :=
  Nat.decLe ec70991_6921_1_130 ec70991_6921_1_127

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_446 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_6921_1_332 (@Nat.rawCast.{0} Real ec70991_6921_1_332 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec70991_6921_1_332

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_454 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec70991_6921_1_332

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_467 :
    Real → Real → Real :=
  ec70991_6921_1_99 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_475 :
    Real :=
  ec70991_6921_1_454 (nat_lit 1)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_477 :
    Real :=
  ec70991_6921_1_454 (nat_lit 10)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_480 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_483 :
    Real :=
  ec70991_6921_1_48 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70991_6921_1_52)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_485 :
    Real :=
  ec70991_6921_1_454 (nat_lit 9)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_486 :
    Real :=
  ec70991_6921_1_48 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70991_6921_1_73)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_489 :
    Int → Nat → Int :=
  @HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_529 :
    Real → Real → Real :=
  ec70991_6921_1_102 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70991_6921_1_113))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_537 :
    Real → Real → Real :=
  ec70991_6921_1_99 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec70991_6921_1_113))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_554 :
    Real :=
  ec70991_6921_1_77 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec70991_6921_1_205))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_555 :
    Real → Real :=
  fun (r : Real) ↦ ec70991_6921_1_232 r ec70991_6921_1_155

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_577 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec70991_6921_1_42))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_584 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_184 ec70991_6921_1_130 (ec70991_6921_1_32 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_619 :
    @Eq.{1} (Real → Real → Real) ec70991_6921_1_537 ec70991_6921_1_537 :=
  ec70991_6921_1_90 ec70991_6921_1_537

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_637 :
    @Eq.{1} Real (ec70991_6921_1_76 (ec70991_6921_1_69 ec70991_6921_1_208 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) (ec70991_6921_1_76 (ec70991_6921_1_69 ec70991_6921_1_208 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) :=
  @Eq.refl.{1} Real (ec70991_6921_1_76 (ec70991_6921_1_69 ec70991_6921_1_208 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_648 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_60 (ec70991_6921_1_584 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_650 :
    Real → Real → Real :=
  ec70991_6921_1_102 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70991_6921_1_162))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_666 :
    Real :=
  ec70991_6921_1_76 (ec70991_6921_1_69 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70991_6921_1_151 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_683 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70991_6921_1_648 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_648 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec70991_6921_1_648 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_695 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec70991_6921_1_162))))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_710 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec70991_6921_1_537 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70991_6921_1_162))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 (ec70991_6921_1_537 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec70991_6921_1_162 ec70991_6921_1_537

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_718 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_6921_1_144 ec70991_6921_1_169 (nat_lit 0) :=
  @ec70991_6921_1_201 ec70991_6921_1_169 (nat_lit 0) (@Nat.cast_zero.{0} Real ec70991_6921_1_144)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_722 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70991_6921_1_144 ec70991_6921_1_155 (nat_lit 1) :=
  @ec70991_6921_1_201 ec70991_6921_1_155 (nat_lit 1) ec70991_6921_1_209

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_723 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_207 ec70991_6921_1_259 (ec70991_6921_1_156 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_732 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_577 n ec70991_6921_1_155

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_733 :
    (I : Type) → Fintype.{0} I → Nat → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_184 (ec70991_6921_1_584 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_747 :
    Real → Real :=
  ec70991_6921_1_537 ec70991_6921_1_371

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_748 :
    Real → Real :=
  ec70991_6921_1_537 ec70991_6921_1_362

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_759 :
    Real → Real :=
  ec70991_6921_1_537 ec70991_6921_1_368

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_789 :
    Real → Real :=
  ec70991_6921_1_537 ec70991_6921_1_475

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_808 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_207 (ec70991_6921_1_648 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_809 :
    Real → Real :=
  ec70991_6921_1_537 ec70991_6921_1_477

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_838 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec70991_6921_1_554

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_848 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_187 ec70991_6921_1_150 (ec70991_6921_1_584 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_899 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_60 (ec70991_6921_1_848 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_931 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_808 I ec_h0 ec70991_6921_1_155

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_964 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70991_6921_1_162 ec70991_6921_1_475 (Int.ofNat (nat_lit 1)) :=
  @ec70991_6921_1_227 ec70991_6921_1_475 (nat_lit 1) (ec70991_6921_1_446 (nat_lit 1))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_980 :
    (I : Type) → Fintype.{0} I → Nat → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_184 (ec70991_6921_1_848 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1004 :
    Real :=
  ec70991_6921_1_759 ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1018 :
    Real :=
  ec70991_6921_1_747 ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1051 :
    Real :=
  ec70991_6921_1_809 ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1054 :
    Real :=
  ec70991_6921_1_789 ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1056 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_207 (ec70991_6921_1_899 I ec_h0)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1064 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70991_6921_1_1004 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec70991_6921_1_1004 :=
  ec70991_6921_1_3 ec70991_6921_1_1004

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1111 :
    Real :=
  ec70991_6921_1_76 (ec70991_6921_1_69 (@AddMonoidWithOne.toNatCast.{0} Real ec70991_6921_1_205) (@Nat.instAtLeastTwoHAddOfNat (ec70991_6921_1_187 (nat_lit 7) ec70991_6921_1_150) (@instNeZeroNatHAdd_1 (nat_lit 7) ec70991_6921_1_150 ec70991_6921_1_168)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1113 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_529 (ec70991_6921_1_105 (ec70991_6921_1_63 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec70991_6921_1_52)))) n ec70991_6921_1_480)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1282 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_1113 n ec70991_6921_1_371

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1314 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_1113 n ec70991_6921_1_475

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1415 :
    Real :=
  ec70991_6921_1_102 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec70991_6921_1_73))) ec70991_6921_1_666 ec70991_6921_1_838

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1596 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_537 (ec70991_6921_1_1282 n) ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1608 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_537 (ec70991_6921_1_1314 n) ec70991_6921_1_483

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1614 :
    Real :=
  ec70991_6921_1_102 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70991_6921_1_62)) ec70991_6921_1_1111 ec70991_6921_1_838

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1783 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_809 (ec70991_6921_1_1596 n)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1786 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_748 (ec70991_6921_1_1608 n)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1788 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_747 (ec70991_6921_1_1608 n)

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_1852 :
    Real → Real :=
  fun (n : Real) ↦ ec70991_6921_1_467 ec70991_6921_1_1614 (ec70991_6921_1_732 n)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_1971 :
    @Eq.{1} Real (ec70991_6921_1_695 ec70991_6921_1_475) (@Int.rawCast.{0} Real ec70991_6921_1_162 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70991_6921_1_695 ec70991_6921_1_475) (Int.negOfNat (nat_lit 1)) ec70991_6921_1_162 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec70991_6921_1_162 ec70991_6921_1_695 ec70991_6921_1_475 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec70991_6921_1_695) ec70991_6921_1_964 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2082 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec70991_6921_1_475 ec70991_6921_1_483)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec70991_6921_1_371 ec70991_6921_1_483) :=
  @ec70991_6921_1_41 ec70991_6921_1_475 ec70991_6921_1_483 ec70991_6921_1_371 ec70991_6921_1_483 ec70991_6921_1_1971 ec70991_6921_1_83

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_2433 :
    ∀ (n : Real), @Eq.{1} Real n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec70991_6921_1_1314 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring (ec70991_6921_1_1314 n) n ec70991_6921_1_480 (@rfl.{1} Nat ec70991_6921_1_480) (@Eq.mpr.{0} (@Eq.{1} Real (ec70991_6921_1_1314 n) (ec70991_6921_1_1314 n)) (@Eq.{1} Real (ec70991_6921_1_1314 n) (ec70991_6921_1_1314 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec70991_6921_1_1314 n) (ec70991_6921_1_1314 n)) (@Eq.{1} Real (ec70991_6921_1_1314 n) (ec70991_6921_1_1314 n))) (@ec70991_6921_1_2 ec70991_6921_1_475 ec70991_6921_1_475 (fun (_a : Real) ↦ @Eq.{1} Real (ec70991_6921_1_1314 n) (ec70991_6921_1_1113 n _a)) (@Eq.symm.{1} Real ec70991_6921_1_475 ec70991_6921_1_475 (@rfl.{1} Real ec70991_6921_1_475)))) (@Eq.refl.{1} Real (ec70991_6921_1_1314 n)))

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3691 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h1 : Fintype.{0} A) ↦ ec70991_6921_1_160 A ec_h1

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3712 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_648 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3713 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_723 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3714 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_931 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3715 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (ec70991_6921_1_648 I ec_h0) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec70991_6921_1_648 I ec_h0) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_683 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3761 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_648 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem ec70991_6921_1_3763 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @Eq.{1} Real (@Nat.cast.{0} Real Real.instNatCast (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec70991_6921_1_130 (ec70991_6921_1_32 I ec_h0))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast ec70991_6921_1_130) (@Nat.cast.{0} Real Real.instNatCast (ec70991_6921_1_32 I ec_h0))) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_294 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3769 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_899 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3777 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_156 I ec_h0

omit [Fintype I] [Fintype A] [DecidableEq I] in
@[reducible] noncomputable def ec70991_6921_1_3781 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70991_6921_1_723 I ec_h0

end Bounds
end Frame

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetLabel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

open MvPolynomial

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

variable {n H : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_3 :
    (A : Type) → Fintype.{0} A → Nat :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ @Fintype.card.{0} A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_4 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_10 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_22 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_26 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_27 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_29 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 9) → OfNat.{0} Real (nat_lit 9) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 9)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_39 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_40 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_42 :
    OfNat.{0} Real (nat_lit 9) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 9)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_43 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_45 :
    OfNat.{0} Int (nat_lit 1) → Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_55 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_61 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_62 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_67 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_71 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_74 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_79 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec9403_3318_1_55

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_86 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_90 :
    Int :=
  ec9403_3318_1_45 (@instOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_98 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_99 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 12) (instOfNatNat (nat_lit 12))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_107 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_114 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec9403_3318_1_10

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_121 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec9403_3318_1_22 (ec9403_3318_1_3 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec9403_3318_1_122 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_125 :
    Real :=
  ec9403_3318_1_43 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_126 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_146 :
    Real → Real → Real :=
  ec9403_3318_1_71 (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_164 :
    Real → Real → Real :=
  ec9403_3318_1_67 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_168 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_182 :
    Int → Real :=
  @Int.rawCast.{0} Real ec9403_3318_1_126

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_245 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec9403_3318_1_10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_280 :
    Real :=
  ec9403_3318_1_182 (Int.negOfNat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_282 :
    Real :=
  ec9403_3318_1_182 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_291 :
    Real → Real → Real :=
  ec9403_3318_1_71 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_293 :
    Real → Real → Real :=
  ec9403_3318_1_71 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec9403_3318_1_26))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_322 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec9403_3318_1_245

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_356 :
    Real :=
  ec9403_3318_1_322 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_358 :
    Real :=
  ec9403_3318_1_4 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec9403_3318_1_10)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_359 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_379 :
    Real → Real → Real :=
  ec9403_3318_1_67 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec9403_3318_1_114))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_389 :
    Real → Real → Real :=
  ec9403_3318_1_71 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec9403_3318_1_114))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_409 :
    Real :=
  ec9403_3318_1_43 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec9403_3318_1_168))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_415 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec9403_3318_1_61))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_432 :
    Real → Nat → Real :=
  ec9403_3318_1_74 (ec9403_3318_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec9403_3318_1_10))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_452 :
    (I : Type) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec9403_3318_1_55) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec9403_3318_1_55 (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_472 :
    Real :=
  ec9403_3318_1_39 (ec9403_3318_1_62 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec9403_3318_1_98)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_474 :
    Real :=
  ec9403_3318_1_42 (ec9403_3318_1_29 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec9403_3318_1_98 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_507 :
    Real → Real :=
  ec9403_3318_1_389 ec9403_3318_1_280

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_517 :
    Real → Real :=
  ec9403_3318_1_389 ec9403_3318_1_282

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_557 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec9403_3318_1_409

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_627 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_415 ec9403_3318_1_472 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_691 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_379 (ec9403_3318_1_432 n ec9403_3318_1_359)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_693 :
    Real :=
  ec9403_3318_1_42 (ec9403_3318_1_29 (@AddMonoidWithOne.toNatCast.{0} Real ec9403_3318_1_168) (@Nat.instAtLeastTwoHAddOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 7) ec9403_3318_1_107) (@instNeZeroNatHAdd_1 (nat_lit 7) ec9403_3318_1_107 ec9403_3318_1_122)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_752 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_691 n ec9403_3318_1_282

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_759 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_691 n ec9403_3318_1_356

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_801 :
    Real :=
  ec9403_3318_1_67 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec9403_3318_1_40))) ec9403_3318_1_474 ec9403_3318_1_557

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_849 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_389 (ec9403_3318_1_752 n) ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_855 :
    Real → Real :=
  fun (n : Real) ↦ ec9403_3318_1_389 (ec9403_3318_1_759 n) ec9403_3318_1_358

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec9403_3318_1_857 :
    Real :=
  ec9403_3318_1_67 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec9403_3318_1_26)) ec9403_3318_1_693 ec9403_3318_1_557

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_0 :
    [NatCast.{0} Real] → [Nat.AtLeastTwo (nat_lit 10)] → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1 :
    ∀ {a c₁ c₂ : Real} {b₁ b₂ : Nat} {d : Real}, @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a b₁) c₁ → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a b₂) c₂ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.pow_add.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3 :
    [self : OfNat.{0} Nat (nat_lit 0)] → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4 :
    ∀ {f g : Real → Prop}, @Eq.{1} (Real → Prop) f g → ∀ (a : Real), @Eq.{1} Prop (f a) (g a) :=
  @congrFun'.{1, 1} Real Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_7 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_14 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_18 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_19 :
    ∀ {a₃ b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₃ b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) a₃) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_left.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_20 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_21 :
    ∀ (a b c : Real), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real Real.instDivisionRing))) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@DivisionRing.toRing.{0} Real Real.instDivisionRing)))))) a b) c) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@DivisionRing.toRing.{0} Real Real.instDivisionRing)))))) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real Real.instDivisionRing))) a c) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real Real.instDivisionRing))) b c)) :=
  @sub_div.{0} Real Real.instDivisionRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_23 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_24 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_25 :
    (I : Type) → Fintype.{0} I → Finset.{0} I :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Finset.univ.{0} I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_27 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_28 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_30 :
    ∀ {a a' c : Real} {b b' : Nat}, @Eq.{1} Real a a' → @Eq.{1} Nat b b' → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a' b') c → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.pow_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_32 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_33 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4351))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 833))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_35 :
    SubNegMonoid.{0} Real :=
  @AddGroup.toSubNegMonoid.{0} Real Real.instAddGroup

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_39 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_40 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_42 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_46 :
    @Eq.{1} Nat (nat_lit 1) (nat_lit 1) :=
  @Eq.refl.{1} Nat (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_48 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1114111))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_55 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_56 :
    [Pow.{0, 0} Real Nat] → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_62 :
    ∀ {a n : Nat}, @Eq.{1} Nat (@Nat.cast.{0} Nat (@AddMonoidWithOne.toNatCast.{0} Nat Nat.instAddMonoidWithOne) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Nat Nat.instAddMonoidWithOne a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Nat Nat.instAddMonoidWithOne

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_63 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_65 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_67 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (nat_lit 0) → @Eq.{1} Real a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_68 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_69 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_70 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_73 :
    [self : OfNat.{0} Real (nat_lit 10)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_77 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_79 :
    ∀ {a₂ b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_81 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_91 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_92 :
    ∀ {a n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) a n → @Eq.{1} Nat a (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat (@Distrib.toAdd.{0} Nat (@instDistribOfSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (@Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) n) (@OfNat.ofNat.{0} Nat (nat_lit 0) (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Nat Nat.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_99 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_104 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_106 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_107 :
    (I : Type) → [AddCommMonoid.{0} Real] → Finset.{0} I → (I → Real) → Real :=
  fun (I : Type) ↦ @Finset.sum.{0, 0} I Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_108 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_110 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_112 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_113 :
    [SMul.{0, 0} Nat Real] → HSMul.{0, 0, 0} Nat Real Real :=
  @instHSMul.{0, 0} Nat Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_114 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_115 :
    Int → Real :=
  @Int.cast.{0} Real Real.instIntCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_116 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_117 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_118 :
    AddZeroClass.{0} Real :=
  @AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_119 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_123 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_126 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_131 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_134 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_137 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_142 :
    Semiring.{0} Nat :=
  @CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_144 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_146 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_147 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_148 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_152 :
    [self : OfNat.{0} Real (nat_lit 1)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_154 :
    ∀ (a : Real) {e : Real}, @Eq.{1} Real (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) e → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) e (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.pow_zero.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_159 :
    ∀ {a c : Real} {b : Nat}, @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a b) c → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.single_pow.{0} Real Real.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_164 :
    [self : HSMul.{0, 0, 0} Nat Real Real] → Nat → Real → Real :=
  @HSMul.hSMul.{0, 0, 0} Nat Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_166 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_131 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_168 :
    [self : HSub.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_170 :
    [self : HAdd.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_171 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_174 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_175 :
    [self : HMul.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_179 :
    [self : HAdd.{0, 0, 0} Nat Nat Nat] → Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_180 :
    [self : HPow.{0, 0, 0} Real Nat Real] → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_185 :
    [self : HMul.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_186 :
    [self : HDiv.{0, 0, 0} Real Real Real] → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_187 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} (Real → Prop) (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real (Real → Prop)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_188 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@Nat.cast.{0} Real Real.instNatCast (ec1702_3440_1_23 I ec_h0)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec1702_3440_1_23 I ec_h0)).1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_193 :
    @AddRightMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_194 :
    ∀ {a b c : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b c → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a b) c :=
  @Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_197 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_198 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_203 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_205 :
    ∀ {a b : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) a) b → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))))) :=
  @Mathlib.Tactic.Ring.Common.inv_single.{0} Real ec1702_3440_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_212 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_216 :
    Mul.{0} Real :=
  @MulZeroClass.toMul.{0} Real ec1702_3440_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_219 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real ec1702_3440_1_20

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_220 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_221 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_226 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_227 :
    AddZero.{0} Real :=
  @AddZeroClass.toAddZero.{0} Real ec1702_3440_1_118

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_233 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_234 :
    ∀ {a₁ : Real} {a₂ : Nat} {a₃ b₁ b₃ c : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) a₁) b₁ → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) a₃) b₃ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) b₃ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))) b₁ a₂) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (nat_lit 1)))) c → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))) a₁ a₂) a₃)) c :=
  @Mathlib.Tactic.Ring.Common.inv_mul.{0} Real ec1702_3440_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_236 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec1702_3440_1_48

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_240 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_247 :
    AddGroup.{0} Real :=
  @AddGroupWithOne.toAddGroup.{0} Real ec1702_3440_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_251 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real ec1702_3440_1_24

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_252 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_255 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) a c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.div_pf.{0} Real ec1702_3440_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_256 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_262 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) a' b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.div_congr.{0} Real ec1702_3440_1_68

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_263 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_269 :
    Distrib.{0} Nat :=
  @instDistribOfSemiring.{0} Nat ec1702_3440_1_142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_276 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_279 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec1702_3440_1_112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_281 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_282 :
    Nat :=
  @ec1702_3440_1_3 (instOfNatNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_284 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) a b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_285 :
    NonAssocRing.{0} Real :=
  @NonAssocCommRing.toNonAssocRing.{0} Real (@CommRing.toNonAssocCommRing.{0} Real Real.commRing)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_290 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_294 :
    ∀ (n : Real) {a₂ : Nat} {a₃ b₁ b₃ c : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) n) b₁ → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) a₃) b₃ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) b₃ (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))) b₁ a₂) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (nat_lit 1)))) c → @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))) n a₂) a₃)) c :=
  fun (n : Real) ↦ @ec1702_3440_1_234 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_295 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_134 (ec1702_3440_1_23 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_299 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_305 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec1702_3440_1_282 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec1702_3440_1_282

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_306 :
    Real :=
  @ec1702_3440_1_152 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_313 :
    Nat → Nat → Nat :=
  @ec1702_3440_1_179 (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_316 :
    Int → Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec1702_3440_1_112)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_333 :
    ∀ (m n : Int), @Eq.{1} Real (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec1702_3440_1_285))) (@HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul) m n)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real (@NonAssocRing.toNonUnitalNonAssocRing.{0} Real ec1702_3440_1_285))))) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec1702_3440_1_285))) m) (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec1702_3440_1_285))) n)) :=
  @Int.cast_mul.{0} Real ec1702_3440_1_285

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_338 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_279 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec1702_3440_1_279

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_350 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec1702_3440_1_256

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_357 :
    (I : Type) → Fintype.{0} I → (I → Real) → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @ec1702_3440_1_107 I Real.instAddCommMonoid (ec1702_3440_1_25 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_358 :
    Real → Real → Real :=
  @ec1702_3440_1_168 (@instHSub.{0} Real Real.instSub)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_361 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_372 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_377 :
    DivisionCommMonoid.{0} Real :=
  @CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_382 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec1702_3440_1_256

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_386 :
    Nat → Nat → Nat :=
  @ec1702_3440_1_175 (@instHMul.{0} Nat instMulNat)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_398 :
    Real → Real → Prop :=
  @LE.le.{0} Real ec1702_3440_1_219

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_401 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec1702_3440_1_279)))))) :=
  @Nat.cast_zero.{0} Real ec1702_3440_1_279

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_402 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec1702_3440_1_279))) :=
  @Nat.cast_one.{0} Real ec1702_3440_1_279

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_403 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec1702_3440_1_106)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_409 :
    Real → Real → Prop :=
  @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec1702_3440_1_20)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_412 :
    Real → Real → Real :=
  @ec1702_3440_1_170 (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_413 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 (@Int.rawCast.{0} Real ec1702_3440_1_290 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec1702_3440_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_425 :
    Real :=
  ec1702_3440_1_134 ec1702_3440_1_203

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_439 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec1702_3440_1_290)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec1702_3440_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_451 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_452 :
    Int → Real :=
  @Int.rawCast.{0} Real ec1702_3440_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_466 :
    Real :=
  ec1702_3440_1_134 ec1702_3440_1_221

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_472 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec1702_3440_1_290)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec1702_3440_1_290

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_505 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_403

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_513 :
    AddMonoidWithOne.{0} Nat :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec1702_3440_1_142))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_533 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec1702_3440_1_48))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_555 :
    DivisionMonoid.{0} Real :=
  @DivisionCommMonoid.toDivisionMonoid.{0} Real ec1702_3440_1_377

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_559 :
    NegZeroClass.{0} Real :=
  @SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_582 :
    Real → Real → Real :=
  @ec1702_3440_1_186 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_617 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne'.{0} Real ec1702_3440_1_382

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_639 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 (@Int.rawCast.{0} Real ec1702_3440_1_290 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec1702_3440_1_413 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_652 :
    Real :=
  ec1702_3440_1_452 (Int.negOfNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_660 :
    Real :=
  ec1702_3440_1_452 (Int.negOfNat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_685 :
    @CharZero.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec1702_3440_1_148))) :=
  @FloorSemiring.instCharZero.{0} Real ec1702_3440_1_148 Real.partialOrder ec1702_3440_1_226

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_700 :
    Real → Real → Real :=
  fun (n H : Real) ↦ ec1702_3440_1_582 H n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_739 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_533 (@Nat.rawCast.{0} Real ec1702_3440_1_533 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec1702_3440_1_533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_741 :
    DivInvMonoid.{0} Real :=
  @DivisionMonoid.toDivInvMonoid.{0} Real ec1702_3440_1_555

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_761 :
    Nat → Nat :=
  @Nat.rawCast.{0} Nat ec1702_3440_1_513

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_767 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Nat ec1702_3440_1_513 (@Nat.rawCast.{0} Nat ec1702_3440_1_513 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Nat ec1702_3440_1_513

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_780 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec1702_3440_1_533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_798 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_166 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_820 :
    Nat → Real :=
  @Nat.cast.{0} Real ec1702_3440_1_505

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_825 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real ec1702_3440_1_216)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_826 :
    Real → Real → Real :=
  @ec1702_3440_1_186 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@DivisionRing.toDivInvMonoid.{0} Real Real.instDivisionRing)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_828 :
    Real → Real → Real :=
  @ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real ec1702_3440_1_35))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_841 :
    Real → Real → Real :=
  @ec1702_3440_1_170 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_863 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec1702_3440_1_55))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_866 :
    Real :=
  ec1702_3440_1_780 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_867 :
    Real :=
  @Nat.rawCast.{0} Real ec1702_3440_1_617 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_869 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_533 (@Nat.rawCast.{0} Real ec1702_3440_1_533 (nat_lit 1)) (nat_lit 1) :=
  ec1702_3440_1_739 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_871 :
    Real :=
  ec1702_3440_1_780 (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_872 :
    Real → Nat → Real :=
  @ec1702_3440_1_180 (@ec1702_3440_1_56 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_873 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec1702_3440_1_48)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_874 :
    Nat :=
  ec1702_3440_1_761 (nat_lit 20)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_876 :
    Nat :=
  ec1702_3440_1_761 (nat_lit 6)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_880 :
    Nat :=
  ec1702_3440_1_761 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_883 :
    Nat :=
  @ec1702_3440_1_3 (@Zero.toOfNat0.{0} Nat (@MulZeroClass.toZero.{0} Nat (@instMulZeroClassOfSemiring.{0} Nat ec1702_3440_1_142)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_885 :
    @Mathlib.Meta.NormNum.IsNat.{0} Nat ec1702_3440_1_513 (@Nat.rawCast.{0} Nat ec1702_3440_1_513 (nat_lit 1)) (nat_lit 1) :=
  ec1702_3440_1_767 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_891 :
    Real :=
  @ec1702_3440_1_152 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec1702_3440_1_279))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_903 :
    Int → Real :=
  @Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real (@AddCommGroupWithOne.toAddGroupWithOne.{0} Real (@NonAssocRing.toAddCommGroupWithOne.{0} Real ec1702_3440_1_285)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_906 :
    Real → Real :=
  ec1702_3440_1_372 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_910 :
    Real → Real → Real :=
  @ec1702_3440_1_170 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec1702_3440_1_236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_922 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_372 (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_941 :
    Nat → Nat → Nat :=
  @ec1702_3440_1_175 (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat ec1702_3440_1_269))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_954 :
    Nat → Nat → Nat :=
  @ec1702_3440_1_179 (@instHAdd.{0} Nat (@Distrib.toAdd.{0} Nat ec1702_3440_1_269))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_956 :
    Real → Real :=
  ec1702_3440_1_412 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_970 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec1702_3440_1_236))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_974 :
    MulZeroClass.{0} Real :=
  @MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec1702_3440_1_350))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1012 :
    Real → Real → Real :=
  @ec1702_3440_1_170 (@instHAdd.{0} Real (@AddCommMagma.toAdd.{0} Real (@AddCommSemigroup.toAddCommMagma.{0} Real (@AddCommMonoid.toAddCommSemigroup.{0} Real Real.instAddCommMonoid))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1014 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec1702_3440_1_872 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1024 :
    Real :=
  @ec1702_3440_1_152 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec1702_3440_1_403))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1028 :
    @Eq.{1} Real ec1702_3440_1_866 ec1702_3440_1_866 :=
  @rfl.{1} Real ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1034 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_820 (ec1702_3440_1_23 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1037 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_412 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1042 :
    @Eq.{1} Nat ec1702_3440_1_880 ec1702_3440_1_880 :=
  @rfl.{1} Nat ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1055 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec1702_3440_1_873) ec1702_3440_1_873 :=
  ec1702_3440_1_70 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1061 :
    ∀ (b : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec1702_3440_1_866 b) ec1702_3440_1_866 :=
  @Mathlib.Tactic.Ring.Common.one_pow.{0} Real Real.instCommSemiring ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1072 :
    ∀ {b c : Real} (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec1702_3440_1_866) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) c) :=
  @ec1702_3440_1_19 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1073 :
    Real → Real → Real :=
  @ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real ec1702_3440_1_247)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1075 :
    Real → Real :=
  ec1702_3440_1_582 ec1702_3440_1_299

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1090 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec1702_3440_1_28 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1101 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_873 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec1702_3440_1_873) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @ec1702_3440_1_79 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1103 :
    (I : Type) → Fintype.{0} I → (I → Real) → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @ec1702_3440_1_107 I (@Semiring.toAddCommMonoid.{0} Real ec1702_3440_1_382) (ec1702_3440_1_25 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1116 :
    Real → Real :=
  ec1702_3440_1_582 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1118 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec1702_3440_1_69 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1127 :
    ∀ {a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) ec1702_3440_1_866) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec1702_3440_1_866 a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @ec1702_3440_1_110 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1131 :
    ∀ {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 a₂) b) d :=
  @ec1702_3440_1_39 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1135 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_386 ec1702_3440_1_203 (ec1702_3440_1_23 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1152 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real ec1702_3440_1_559))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1153 :
    Real → Nat → Real :=
  @ec1702_3440_1_180 (@ec1702_3440_1_56 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec1702_3440_1_48))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1157 :
    ∀ (n : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) n ec1702_3440_1_880) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) n ec1702_3440_1_880) b) :=
  fun (n : Real) ↦ @ec1702_3440_1_77 n ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1158 :
    ∀ {n : Int}, Iff (@Ne.{1} Real (@Int.cast.{0} Real (@AddGroupWithOne.toIntCast.{0} Real ec1702_3440_1_112) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@AddGroup.toSubtractionMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec1702_3440_1_112)))))))) (@Ne.{1} Int n (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) :=
  @Int.cast_ne_zero.{0} Real ec1702_3440_1_112 ec1702_3440_1_685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1163 :
    Real → Real → Real :=
  @ec1702_3440_1_168 (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@DivisionRing.toRing.{0} Real Real.instDivisionRing))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1170 :
    Real → Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real ec1702_3440_1_555)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1172 :
    @Eq.{1} Real (@ec1702_3440_1_73 (@ec1702_3440_1_0 (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) (@ec1702_3440_1_73 (@ec1702_3440_1_0 (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) :=
  @Eq.refl.{1} Real (@ec1702_3440_1_73 (@ec1702_3440_1_0 (@AddMonoidWithOne.toNatCast.{0} Real ec1702_3440_1_279) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1184 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_798 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1186 :
    @Eq.{1} (Nat → Nat → Nat) ec1702_3440_1_941 ec1702_3440_1_941 :=
  @Eq.refl.{1} (Nat → Nat → Nat) ec1702_3440_1_941

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1202 :
    Real → Real → Real :=
  @ec1702_3440_1_170 (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@SubNegMonoid.toAddMonoid.{0} Real ec1702_3440_1_35)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1206 :
    Real → Real → Real :=
  @ec1702_3440_1_186 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real ec1702_3440_1_350)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1207 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1153 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1213 :
    @Eq.{1} (Real → Real → Real) ec1702_3440_1_910 ec1702_3440_1_910 :=
  ec1702_3440_1_171 ec1702_3440_1_910

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1216 :
    @Eq.{1} (Real → Real → Real) ec1702_3440_1_970 ec1702_3440_1_970 :=
  ec1702_3440_1_171 ec1702_3440_1_970

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1225 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1170 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1227 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_134 (ec1702_3440_1_1135 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1228 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_1170 H

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1231 :
    ∀ {a b : Real} {a' b' c : Nat}, @Eq.{1} (Real → Real → Real) ec1702_3440_1_970 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec1702_3440_1_48)))) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec1702_3440_1_48))) a a' → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec1702_3440_1_48))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec1702_3440_1_48))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec1702_3440_1_48))) a b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Real ec1702_3440_1_48 ec1702_3440_1_970

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1233 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real (@NegZeroClass.toZero.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@AddGroup.toSubtractionMonoid.{0} Real ec1702_3440_1_247)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1234 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1014 n ec1702_3440_1_220

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1236 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec1702_3440_1_290))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1241 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1014 n ec1702_3440_1_233

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1247 :
    Real :=
  @ec1702_3440_1_73 (@ec1702_3440_1_0 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1251 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{0} Real (@NonAssocRing.toNonUnitalNonAssocRing.{0} Real ec1702_3440_1_285)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1254 :
    (I : Type) → Fintype.{0} I → Real → Prop :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_252 (ec1702_3440_1_1034 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1276 :
    Real → Real → Real :=
  @ec1702_3440_1_186 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real ec1702_3440_1_741))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1278 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_412 (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1293 :
    ∀ (n : Real), @Eq.{1} Real (ec1702_3440_1_1225 n) (ec1702_3440_1_1225 n) :=
  fun (n : Real) ↦ @Eq.refl.{1} Real (ec1702_3440_1_1225 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1298 :
    Real :=
  @ec1702_3440_1_119 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec1702_3440_1_974))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1300 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec1702_3440_1_290))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1307 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_279 ec1702_3440_1_306 (nat_lit 1) :=
  @ec1702_3440_1_338 ec1702_3440_1_306 (nat_lit 1) ec1702_3440_1_402

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1315 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_131 (ec1702_3440_1_1241 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1317 :
    ∀ (n : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1225 n) a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1225 n) a₂) b) :=
  fun (n : Real) ↦ ec1702_3440_1_77 (ec1702_3440_1_1225 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1322 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec1702_3440_1_910 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec1702_3440_1_290))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 (ec1702_3440_1_910 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec1702_3440_1_290 ec1702_3440_1_910

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1343 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_279 ec1702_3440_1_299 (nat_lit 0) :=
  @ec1702_3440_1_338 ec1702_3440_1_299 (nat_lit 0) ec1702_3440_1_401

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1344 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_1037 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1345 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_372 ec1702_3440_1_425 (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1347 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1073 n ec1702_3440_1_299

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1351 :
    Real → Prop :=
  @Eq.{1} Real ec1702_3440_1_1298

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1402 :
    Real → Real :=
  ec1702_3440_1_910 ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1410 :
    Real → Real :=
  ec1702_3440_1_910 ec1702_3440_1_660

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1449 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @ec1702_3440_1_164 (@ec1702_3440_1_113 (@NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Finset.card.{0} I (ec1702_3440_1_25 I ec_h0)) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1452 :
    Nat → Nat :=
  ec1702_3440_1_941 ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1459 :
    ∀ (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 ec1702_3440_1_652) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec1702_3440_1_866) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) ec1702_3440_1_652)) (nat_lit 0) :=
  @ec1702_3440_1_81 ec1702_3440_1_866 ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1460 :
    Real → Real :=
  ec1702_3440_1_910 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1470 :
    Real → Real :=
  ec1702_3440_1_910 ec1702_3440_1_871

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1477 :
    Real → Real → Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@MulOne.toMul.{0} Real (@MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real (@DivInvMonoid.toMonoid.{0} Real ec1702_3440_1_741)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1504 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_372 (ec1702_3440_1_1278 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1513 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec1702_3440_1_866 ec1702_3440_1_866 → @Eq.{1} Prop (f ec1702_3440_1_866) (f ec1702_3440_1_866) :=
  @ec1702_3440_1_6 ec1702_3440_1_866 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1525 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_313 ec1702_3440_1_221 (ec1702_3440_1_1135 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1527 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1344 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1557 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_873 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 ec1702_3440_1_873) b) d :=
  @ec1702_3440_1_1131 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1563 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real ec1702_3440_1_559) ec1702_3440_1_1024

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1598 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_451 n (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1602 :
    Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec1702_3440_1_350)))) ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1624 :
    ∀ {b a' b' c : Nat}, @Eq.{1} (Nat → Nat → Nat) ec1702_3440_1_941 (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat (@instDistribOfSemiring.{0} Nat ec1702_3440_1_142)))) → @Mathlib.Meta.NormNum.IsNat.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec1702_3440_1_142))) ec1702_3440_1_880 a' → @Mathlib.Meta.NormNum.IsNat.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec1702_3440_1_142))) b b' → @Eq.{1} Nat (Nat.mul a' b') c → @Mathlib.Meta.NormNum.IsNat.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat ec1702_3440_1_142))) (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat (@Distrib.toMul.{0} Nat (@instDistribOfSemiring.{0} Nat ec1702_3440_1_142))) ec1702_3440_1_880 b) c :=
  @Mathlib.Meta.NormNum.isNat_mul.{0} Nat ec1702_3440_1_142 ec1702_3440_1_941 ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1628 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_134 (ec1702_3440_1_1525 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1648 :
    @Eq.{1} Real ec1702_3440_1_299 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @ec1702_3440_1_67 ec1702_3440_1_299 ec1702_3440_1_1343

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1649 :
    (I : Type) → Fintype.{0} I → Real → Prop :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_252 (ec1702_3440_1_1449 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1678 :
    @Eq.{1} Real ec1702_3440_1_306 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @ec1702_3440_1_14 ec1702_3440_1_306 (nat_lit 1) ec1702_3440_1_1307

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1722 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1116 (ec1702_3440_1_1241 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1747 :
    ∀ (H : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1228 H) ec1702_3440_1_880) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1228 H) ec1702_3440_1_880) b) :=
  fun (H : Real) ↦ @ec1702_3440_1_77 (ec1702_3440_1_1228 H) ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1748 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 ec1702_3440_1_866 (Int.ofNat (nat_lit 1)) :=
  @ec1702_3440_1_439 ec1702_3440_1_866 (nat_lit 1) ec1702_3440_1_869

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1753 :
    ∀ (n : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1225 n) ec1702_3440_1_876) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) (ec1702_3440_1_1225 n) ec1702_3440_1_876) b) :=
  fun (n : Real) ↦ @ec1702_3440_1_1317 n ec1702_3440_1_876

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1762 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec1702_3440_1_290 ec1702_3440_1_871 (Int.ofNat (nat_lit 10)) :=
  @ec1702_3440_1_439 ec1702_3440_1_871 (nat_lit 10) (ec1702_3440_1_739 (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1768 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1153 (ec1702_3440_1_1225 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1770 :
    (I : Type) → Fintype.{0} I → Nat → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_386 (ec1702_3440_1_1525 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1771 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_906 (ec1702_3440_1_1315 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1789 :
    Real :=
  ec1702_3440_1_1402 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1791 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1073 ec1702_3440_1_1247 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1800 :
    Real :=
  ec1702_3440_1_1410 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1866 :
    Real :=
  ec1702_3440_1_1460 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1869 :
    Real :=
  ec1702_3440_1_1470 ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1876 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_372 (ec1702_3440_1_1628 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1909 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_1800 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec1702_3440_1_1800 :=
  ec1702_3440_1_7 ec1702_3440_1_1800

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1917 :
    ∀ (a₁ : Real) (a₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 ec1702_3440_1_866) ec1702_3440_1_866 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec1702_3440_1_866) ec1702_3440_1_866) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a₁ a₂) ec1702_3440_1_866) :=
  @ec1702_3440_1_1072 ec1702_3440_1_866 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1931 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_867 ec1702_3440_1_866) ec1702_3440_1_866 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_867 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec1702_3440_1_866)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec1702_3440_1_866) :=
  @ec1702_3440_1_99 ec1702_3440_1_867 ec1702_3440_1_866 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1940 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 ec1702_3440_1_866) ec1702_3440_1_866 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_866 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec1702_3440_1_866)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec1702_3440_1_866) :=
  @ec1702_3440_1_99 ec1702_3440_1_866 ec1702_3440_1_866 ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1941 :
    ∀ {b c₁ : Nat} {xa₁ c₃ d : Real}, @Eq.{1} Nat (@HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat) ec1702_3440_1_880 b) c₁ → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec1702_3440_1_866 b) ec1702_3440_1_866 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) xa₁ c₁) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) c₃ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₃ ec1702_3440_1_866) d → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) xa₁ ec1702_3440_1_880) ec1702_3440_1_866) b) d :=
  @Mathlib.Tactic.Ring.Common.mul_pow_mul.{0} Real Real.instCommSemiring ec1702_3440_1_866 ec1702_3440_1_866 ec1702_3440_1_880

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1956 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_412 (ec1702_3440_1_1722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1962 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) ec1702_3440_1_1866) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec1702_3440_1_104 ec1702_3440_1_1866

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_1969 :
    @Eq.{1} Real ec1702_3440_1_866 ec1702_3440_1_866 :=
  @Eq.symm.{1} Real ec1702_3440_1_866 ec1702_3440_1_866 ec1702_3440_1_1028

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2008 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_1722 n) n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2014 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_533 ec1702_3440_1_866 ec1702_3440_1_221 :=
  @Mathlib.Meta.NormNum.IsNat.mk.{0} Real ec1702_3440_1_533 ec1702_3440_1_866 ec1702_3440_1_221 ec1702_3440_1_1028

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2018 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1207 n ec1702_3440_1_876)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2021 :
    Real :=
  @ec1702_3440_1_73 (@ec1702_3440_1_0 ec1702_3440_1_505 (@Nat.instAtLeastTwoHAddOfNat (ec1702_3440_1_313 (nat_lit 8) ec1702_3440_1_221) (@instNeZeroNatHAdd_1 (nat_lit 8) ec1702_3440_1_221 ec1702_3440_1_305)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2029 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1207 n ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2032 :
    ∀ {b c d : Real}, @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_1866 c) d → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_1866 b) d :=
  @ec1702_3440_1_255 ec1702_3440_1_1866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2035 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 H ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2067 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_1876 I ec_h0 ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2079 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec1702_3440_1_279 ec1702_3440_1_1247 (nat_lit 10) :=
  @ec1702_3440_1_338 ec1702_3440_1_1247 (nat_lit 10) ec1702_3440_1_1172

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2137 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_956 (ec1702_3440_1_1722 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2153 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_1771 n) ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2190 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_922 I ec_h0 (ec1702_3440_1_1771 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2229 :
    ∀ {b b' c : Real}, @Eq.{1} Real ec1702_3440_1_306 ec1702_3440_1_1866 → @Eq.{1} Real b b' → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_1866 b') c → @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_306 b) c :=
  @ec1702_3440_1_262 ec1702_3440_1_306 ec1702_3440_1_1866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2329 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2029 n ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2356 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_2137 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2372 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2029 n ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2373 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2018 n ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2377 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_2035 H ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2430 :
    Real → Real → Prop :=
  fun (n : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2372 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2432 :
    Real → Real → Prop :=
  fun (n : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2373 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2448 :
    Real → Real → Prop :=
  fun (H : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2377 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2463 :
    ∀ (n : Real) {a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (ec1702_3440_1_2372 n)) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (ec1702_3440_1_2372 n) a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  fun (n : Real) ↦ @ec1702_3440_1_110 (ec1702_3440_1_2372 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2471 :
    ∀ (n : Real) {a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2372 n) b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2372 n) a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  fun (n : Real) ↦ @ec1702_3440_1_27 (ec1702_3440_1_2372 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2476 :
    ∀ (n : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_867 ec1702_3440_1_866) ec1702_3440_1_866 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_867 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec1702_3440_1_1225 n) b₂) ec1702_3440_1_866)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec1702_3440_1_1225 n) b₂) ec1702_3440_1_866) :=
  fun (n : Real) ↦ ec1702_3440_1_1931 (ec1702_3440_1_1225 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2544 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1153 (ec1702_3440_1_1228 H) ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2554 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1768 n ec1702_3440_1_880)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2557 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_970 (ec1702_3440_1_1768 n ec1702_3440_1_876)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2562 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_2356 n (ec1702_3440_1_295 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2571 :
    Real :=
  @ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec1702_3440_1_148))) ec1702_3440_1_1247 ec1702_3440_1_1563

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2730 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2329 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2767 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2372 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2801 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_2544 H ec1702_3440_1_652

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2824 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_2544 H ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2836 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2557 n ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2846 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2554 n ec1702_3440_1_866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2858 :
    Real → Real → Prop :=
  fun (n : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2873 :
    Real → Real → Prop :=
  fun (H : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2824 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2874 :
    Real → Real → Prop :=
  fun (n : Real) ↦ @Eq.{1} Real (ec1702_3440_1_2846 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2885 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (n : Real) ↦ ec1702_3440_1_28 (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2886 :
    ∀ (n : Real) {a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) a₂) b) d :=
  fun (n : Real) ↦ @ec1702_3440_1_39 (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2890 :
    ∀ (n : Real) {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  fun (n : Real) ↦ @ec1702_3440_1_69 (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2924 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2730 n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2947 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2377 H) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2948 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2373 n) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2952 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2767 n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2956 :
    Real :=
  ec1702_3440_1_863 ec1702_3440_1_2021 ec1702_3440_1_1563

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2959 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1956 n (ec1702_3440_1_2008 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2967 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2952 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec1702_3440_1_2952 n) :=
  fun (n : Real) ↦ ec1702_3440_1_7 (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2975 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec1702_3440_1_2952 n)) (ec1702_3440_1_2952 n) :=
  fun (n : Real) ↦ ec1702_3440_1_70 (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2982 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2948 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec1702_3440_1_2948 n) :=
  fun (n : Real) ↦ ec1702_3440_1_7 (ec1702_3440_1_2948 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_2983 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec1702_3440_1_2952 n)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (n : Real) ↦ ec1702_3440_1_104 (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3010 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3035 :
    ∀ (n : Real) {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_873 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2836 n) ec1702_3440_1_873) b) d :=
  fun (n : Real) ↦ @ec1702_3440_1_2886 n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3047 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_2959 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3127 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_3047 n ec1702_3440_1_306

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3147 :
    Real → Real :=
  fun (H : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2824 H) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3150 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_3010 n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3151 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_2846 n) ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3184 :
    ∀ (H : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec1702_3440_1_3147 H)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  fun (H : Real) ↦ ec1702_3440_1_104 (ec1702_3440_1_3147 H)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3190 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3150 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec1702_3440_1_3150 n) :=
  fun (n : Real) ↦ ec1702_3440_1_7 (ec1702_3440_1_3150 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3196 :
    (I : Type) → Fintype.{0} I → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_1956 n (ec1702_3440_1_2562 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3219 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1470 (ec1702_3440_1_2924 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3221 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1410 (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3246 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3258 :
    (I : Type) → Fintype.{0} I → Real → Real → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_372 (ec1702_3440_1_3196 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3317 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_2029 n (ec1702_3440_1_2836 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3318 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_841 ec1702_3440_1_2956 (ec1702_3440_1_1347 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3381 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_1460 (ec1702_3440_1_3150 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3421 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_910 (ec1702_3440_1_3317 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3481 :
    ∀ (n : Real) {b b' c : Real}, @Eq.{1} Real (ec1702_3440_1_1722 n) (ec1702_3440_1_3150 n) → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3150 n) b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) b) c :=
  fun (n : Real) ↦ @ec1702_3440_1_65 (ec1702_3440_1_1722 n) (ec1702_3440_1_3150 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3488 :
    ∀ (n : Real) {b b' c : Real}, @Eq.{1} Real (ec1702_3440_1_1722 n) (ec1702_3440_1_3150 n) → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3150 n) b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) b) c :=
  fun (n : Real) ↦ @ec1702_3440_1_123 (ec1702_3440_1_1722 n) (ec1702_3440_1_3150 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3513 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_3421 n ec1702_3440_1_873

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3517 :
    @Eq.{1} Real (ec1702_3440_1_970 ec1702_3440_1_866 ec1702_3440_1_866) (@Nat.rawCast.{0} Real ec1702_3440_1_533 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec1702_3440_1_970 ec1702_3440_1_866 ec1702_3440_1_866) (nat_lit 1) ec1702_3440_1_533 (@ec1702_3440_1_1231 ec1702_3440_1_866 ec1702_3440_1_866 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec1702_3440_1_1216 ec1702_3440_1_869 ec1702_3440_1_869 ec1702_3440_1_46)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3521 :
    @Eq.{1} Real (ec1702_3440_1_970 ec1702_3440_1_867 ec1702_3440_1_866) (@Nat.rawCast.{0} Real ec1702_3440_1_533 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real (ec1702_3440_1_970 ec1702_3440_1_867 ec1702_3440_1_866) (nat_lit 1) ec1702_3440_1_533 (@ec1702_3440_1_1231 ec1702_3440_1_867 ec1702_3440_1_866 (nat_lit 1) (nat_lit 1) (nat_lit 1) ec1702_3440_1_1216 (@Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec1702_3440_1_617 (nat_lit 1)) ec1702_3440_1_869 ec1702_3440_1_46)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3537 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3513 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (ec1702_3440_1_3513 n) :=
  fun (n : Real) ↦ ec1702_3440_1_7 (ec1702_3440_1_3513 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3548 :
    @Eq.{1} Real ec1702_3440_1_1602 (@Nat.rawCast.{0} Real ec1702_3440_1_617 (nat_lit 1)) :=
  @Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Real ec1702_3440_1_1602 (nat_lit 1) ec1702_3440_1_617 (@Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec1702_3440_1_382 ec1702_3440_1_1602 (nat_lit 1) (@Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec1702_3440_1_256 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec1702_3440_1_226) ec1702_3440_1_866 (nat_lit 0) (nat_lit 1) (@Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec1702_3440_1_382 ec1702_3440_1_866 (nat_lit 1) ec1702_3440_1_869)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3561 :
    @Eq.{1} Real (ec1702_3440_1_1300 ec1702_3440_1_866) (@Int.rawCast.{0} Real ec1702_3440_1_290 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec1702_3440_1_1300 ec1702_3440_1_866) (Int.negOfNat (nat_lit 1)) ec1702_3440_1_290 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec1702_3440_1_290 ec1702_3440_1_1300 ec1702_3440_1_866 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec1702_3440_1_1300) ec1702_3440_1_1748 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3594 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec1702_3440_1_290)) (ec1702_3440_1_1460 ec1702_3440_1_652) (nat_lit 0) :=
  @ec1702_3440_1_472 (ec1702_3440_1_1460 ec1702_3440_1_652) (nat_lit 0) (@ec1702_3440_1_1322 ec1702_3440_1_866 ec1702_3440_1_652 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec1702_3440_1_1213 ec1702_3440_1_1748 ec1702_3440_1_639 ec1702_3440_1_174)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3606 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_841 (ec1702_3440_1_3318 n) (ec1702_3440_1_1791 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3663 :
    ∀ (n a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec1702_3440_1_873 (ec1702_3440_1_2952 n)) (ec1702_3440_1_2952 n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec1702_3440_1_873) (ec1702_3440_1_2952 n)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec1702_3440_1_2952 n)) :=
  fun (n : Real) ↦ @ec1702_3440_1_1101 (ec1702_3440_1_2952 n) (ec1702_3440_1_2952 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3709 :
    ∀ (n : Real), @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) n ec1702_3440_1_880) ec1702_3440_1_866)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) n ec1702_3440_1_880) ec1702_3440_1_652) :=
  fun (n : Real) ↦ @ec1702_3440_1_1157 n ec1702_3440_1_866 ec1702_3440_1_652 ec1702_3440_1_3561

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3726 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) n ec1702_3440_1_876) ec1702_3440_1_866) ec1702_3440_1_866) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) n ec1702_3440_1_876) ec1702_3440_1_866) :=
  fun (n : Real) ↦ ec1702_3440_1_1917 n ec1702_3440_1_876 ec1702_3440_1_3517

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_3742 :
    ∀ (n : Real), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) n ec1702_3440_1_880) ec1702_3440_1_866) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) n ec1702_3440_1_880) ec1702_3440_1_652)) (nat_lit 0) :=
  fun (n : Real) ↦ ec1702_3440_1_1459 n ec1702_3440_1_880 ec1702_3440_1_3594

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3824 :
    Real → Real :=
  fun (n : Real) ↦ ec1702_3440_1_3421 n (ec1702_3440_1_3150 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4399 :
    ∀ (n : Real), @Eq.{1} Real n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2372 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @ec1702_3440_1_42 (ec1702_3440_1_2372 n) n ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2430 n (ec1702_3440_1_2372 n)) (ec1702_3440_1_2430 n (ec1702_3440_1_2372 n)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2430 n (ec1702_3440_1_2372 n)) (ec1702_3440_1_2430 n (ec1702_3440_1_2372 n))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2430 n (ec1702_3440_1_2029 n _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2372 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4400 :
    ∀ (H : Real), @Eq.{1} Real H (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_2377 H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (H : Real) ↦ @ec1702_3440_1_42 (ec1702_3440_1_2377 H) H ec1702_3440_1_880 ec1702_3440_1_1042 (@Eq.mpr.{0} (ec1702_3440_1_2448 H (ec1702_3440_1_2377 H)) (ec1702_3440_1_2448 H (ec1702_3440_1_2377 H)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2448 H (ec1702_3440_1_2377 H)) (ec1702_3440_1_2448 H (ec1702_3440_1_2377 H))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2448 H (ec1702_3440_1_2035 H _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2377 H)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4630 :
    ∀ (H : Real), @Eq.{1} Real (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@DivisionCommMonoid.toDivisionMonoid.{0} Real (@CommGroupWithZero.toDivisionCommMonoid.{0} Real (@Semifield.toCommGroupWithZero.{0} Real ec1702_3440_1_68)))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (ec1702_3440_1_2377 H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68)))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) (ec1702_3440_1_2824 H) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))))) :=
  fun (H : Real) ↦ @ec1702_3440_1_205 (ec1702_3440_1_2377 H) (ec1702_3440_1_2824 H) (@ec1702_3440_1_234 H ec1702_3440_1_880 ec1702_3440_1_866 (ec1702_3440_1_1228 H) ec1702_3440_1_867 (ec1702_3440_1_2824 H) (@Eq.refl.{1} Real (ec1702_3440_1_1228 H)) ec1702_3440_1_3548 (@Eq.rec.{0, 1} Real (ec1702_3440_1_2824 H) (fun (x : Real) (h : ec1702_3440_1_2873 H x) ↦ @Eq.{1} Real (@ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_867 x) (ec1702_3440_1_2824 H)) (ec1702_3440_1_1931 (ec1702_3440_1_1228 H) ec1702_3440_1_880 ec1702_3440_1_3521) (ec1702_3440_1_2824 H) (@Eq.symm.{1} Real (ec1702_3440_1_2824 H) (ec1702_3440_1_2824 H) (@Eq.mpr.{0} (ec1702_3440_1_2873 H (ec1702_3440_1_2824 H)) (ec1702_3440_1_2873 H (ec1702_3440_1_2824 H)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2873 H (ec1702_3440_1_2824 H)) (ec1702_3440_1_2873 H (ec1702_3440_1_2824 H))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2873 H (ec1702_3440_1_2544 H _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2824 H))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4747 :
    ∀ (n : Real), @Eq.{1} Real (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_306 (ec1702_3440_1_1241 n)) (ec1702_3440_1_3150 n) :=
  fun (n : Real) ↦ @ec1702_3440_1_2229 (ec1702_3440_1_1241 n) (ec1702_3440_1_2948 n) (ec1702_3440_1_3150 n) ec1702_3440_1_1678 (@ec1702_3440_1_30 n (ec1702_3440_1_2952 n) (ec1702_3440_1_2948 n) ec1702_3440_1_233 (ec1702_3440_1_954 ec1702_3440_1_876 ec1702_3440_1_883) (ec1702_3440_1_4399 n) (@ec1702_3440_1_92 ec1702_3440_1_233 (nat_lit 6) (@ec1702_3440_1_62 ec1702_3440_1_233 (nat_lit 6) (@Eq.refl.{1} Nat ec1702_3440_1_233))) (@ec1702_3440_1_1 (ec1702_3440_1_2952 n) (ec1702_3440_1_2948 n) ec1702_3440_1_1866 ec1702_3440_1_876 ec1702_3440_1_282 (ec1702_3440_1_2948 n) (@ec1702_3440_1_159 (ec1702_3440_1_2372 n) (ec1702_3440_1_2373 n) ec1702_3440_1_876 (@ec1702_3440_1_1941 ec1702_3440_1_876 ec1702_3440_1_876 n (ec1702_3440_1_2373 n) (ec1702_3440_1_2373 n) (@Mathlib.Meta.NormNum.IsNat.to_raw_eq.{0} Nat (ec1702_3440_1_1452 ec1702_3440_1_876) (nat_lit 6) ec1702_3440_1_513 (@ec1702_3440_1_1624 ec1702_3440_1_876 (nat_lit 1) (nat_lit 6) (nat_lit 6) ec1702_3440_1_1186 ec1702_3440_1_885 (ec1702_3440_1_767 (nat_lit 6)) (@Eq.refl.{1} Nat (nat_lit 6)))) (ec1702_3440_1_1061 ec1702_3440_1_876 ec1702_3440_1_2014) (@Eq.mpr.{0} (ec1702_3440_1_2432 n (ec1702_3440_1_2373 n)) (ec1702_3440_1_2432 n (ec1702_3440_1_2373 n)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2432 n (ec1702_3440_1_2373 n)) (ec1702_3440_1_2432 n (ec1702_3440_1_2373 n))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2432 n (ec1702_3440_1_2018 n _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2373 n))) (ec1702_3440_1_3726 n))) (@ec1702_3440_1_154 (ec1702_3440_1_2952 n) ec1702_3440_1_866 ec1702_3440_1_1028) (@ec1702_3440_1_39 (ec1702_3440_1_2373 n) ec1702_3440_1_873 ec1702_3440_1_1866 (ec1702_3440_1_2948 n) ec1702_3440_1_873 (ec1702_3440_1_2948 n) (@ec1702_3440_1_69 (ec1702_3440_1_2373 n) ec1702_3440_1_866 ec1702_3440_1_873 (ec1702_3440_1_2373 n) ec1702_3440_1_873 (ec1702_3440_1_2948 n) (ec1702_3440_1_3726 n) (ec1702_3440_1_28 (ec1702_3440_1_2373 n)) (ec1702_3440_1_2982 n)) ec1702_3440_1_1962 (ec1702_3440_1_2982 n)))) (@ec1702_3440_1_2032 (ec1702_3440_1_2948 n) (ec1702_3440_1_3150 n) (ec1702_3440_1_3150 n) (@ec1702_3440_1_205 (ec1702_3440_1_2373 n) (ec1702_3440_1_2836 n) (@ec1702_3440_1_294 n ec1702_3440_1_876 ec1702_3440_1_866 (ec1702_3440_1_1225 n) ec1702_3440_1_867 (ec1702_3440_1_2836 n) (ec1702_3440_1_1293 n) ec1702_3440_1_3548 (@Eq.rec.{0, 1} Real (ec1702_3440_1_2836 n) (fun (x : Real) (h : ec1702_3440_1_2858 n x) ↦ @Eq.{1} Real (@ec1702_3440_1_185 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec1702_3440_1_68))))) ec1702_3440_1_867 x) (ec1702_3440_1_2836 n)) (ec1702_3440_1_2476 n ec1702_3440_1_876 ec1702_3440_1_3521) (ec1702_3440_1_2836 n) (@Eq.symm.{1} Real (ec1702_3440_1_2836 n) (ec1702_3440_1_2836 n) (@Eq.mpr.{0} (ec1702_3440_1_2858 n (ec1702_3440_1_2836 n)) (ec1702_3440_1_2858 n (ec1702_3440_1_2836 n)) (@id.{0} (@Eq.{1} Prop (ec1702_3440_1_2858 n (ec1702_3440_1_2836 n)) (ec1702_3440_1_2858 n (ec1702_3440_1_2836 n))) (ec1702_3440_1_1513 (fun (_a : Real) ↦ ec1702_3440_1_2858 n (ec1702_3440_1_2557 n _a)) ec1702_3440_1_1969)) (@Eq.refl.{1} Real (ec1702_3440_1_2836 n))))))) (@ec1702_3440_1_1557 (ec1702_3440_1_3150 n) (ec1702_3440_1_3150 n) ec1702_3440_1_873 (ec1702_3440_1_3150 n) (@ec1702_3440_1_1118 (ec1702_3440_1_2836 n) ec1702_3440_1_873 (ec1702_3440_1_2836 n) ec1702_3440_1_873 (ec1702_3440_1_3150 n) (ec1702_3440_1_1940 (ec1702_3440_1_1225 n) ec1702_3440_1_876 ec1702_3440_1_3517) ec1702_3440_1_1090 (ec1702_3440_1_3190 n)) (ec1702_3440_1_104 (ec1702_3440_1_3150 n)) (ec1702_3440_1_3190 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4794 :
    ∀ (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) n) (ec1702_3440_1_3513 n) :=
  fun (n : Real) ↦ @ec1702_3440_1_3481 n n (ec1702_3440_1_2952 n) (ec1702_3440_1_3513 n) (ec1702_3440_1_4747 n) (ec1702_3440_1_4399 n) (@ec1702_3440_1_3035 n (ec1702_3440_1_2952 n) (ec1702_3440_1_3513 n) ec1702_3440_1_873 (ec1702_3440_1_3513 n) (@ec1702_3440_1_2890 n (ec1702_3440_1_2372 n) ec1702_3440_1_873 (ec1702_3440_1_3317 n) ec1702_3440_1_873 (ec1702_3440_1_3513 n) (@ec1702_3440_1_99 (ec1702_3440_1_2836 n) ec1702_3440_1_866 (ec1702_3440_1_2836 n) n ec1702_3440_1_880 (ec1702_3440_1_1917 (ec1702_3440_1_1225 n) ec1702_3440_1_876 ec1702_3440_1_3517)) (ec1702_3440_1_2885 n) (ec1702_3440_1_3537 n)) (ec1702_3440_1_2983 n) (ec1702_3440_1_3537 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5239 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_3150 n) (ec1702_3440_1_3513 n)) (ec1702_3440_1_3824 n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) (ec1702_3440_1_2008 n)) (ec1702_3440_1_3824 n) :=
  fun (n : Real) ↦ @ec1702_3440_1_3488 n (ec1702_3440_1_2008 n) (ec1702_3440_1_3513 n) (ec1702_3440_1_3824 n) (ec1702_3440_1_4747 n) (ec1702_3440_1_4794 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5259 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec1702_3440_1_1722 n) (ec1702_3440_1_2008 n)) (ec1702_3440_1_3824 n) :=
  fun (n : Real) ↦ ec1702_3440_1_5239 n (@ec1702_3440_1_91 (ec1702_3440_1_3150 n) ec1702_3440_1_873 (ec1702_3440_1_3150 n) (ec1702_3440_1_3317 n) (ec1702_3440_1_3190 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_6536 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec1702_3440_1_1278 I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end


