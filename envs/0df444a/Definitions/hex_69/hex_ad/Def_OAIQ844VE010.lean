-- Prove2me | Definitions.hex_69.hex_ad.Def_OAIQ844VE010
-- name    : OAIQ844VE010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:44:54.864175+00:00
-- url     : https://prove2.me/theorems/69ad749d-de02-546f-b36d-9ee720257287
-- title:
--   Definitions bundle OAIQ844VE010 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1012 declarations of OpenAI's Lean: 766 definitions, 3 inductive types or structures and 243 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_0`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_114`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_117`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_119`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_13`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_145`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_16`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_2`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_21`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_227`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_228`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_29`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_296`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_299`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_31`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_32`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_323`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_388`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_393`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_415`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_417`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_440`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_450`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_477`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_50`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_509`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_52`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_541`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_551`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_567`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_57`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_6`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_627`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_629`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_65`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_66`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec70422_1298_1_679` and 729 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `EffectiveVojta_Jacobian_AugmentedDiscrepancy`, `EffectiveVojta_Jacobian_BasePowers`, `EffectiveVojta_Jacobian_ChartBound`, `EffectiveVojta_Jacobian_ChartCertificate`, `EffectiveVojta_Jacobian_ChartComplexity`, `EffectiveVojta_Jacobian_DerivativeIdealIdentity`, `EffectiveVojta_Jacobian_TargetDigits`, `EffectiveVojta_Jacobian_WittLengthThreshold`, `Transcendence_Arith_Scl_Rules`, `Transcendence_Arith_Scl_Search`, `Vojta_Geometry_JetCounting_BoxComparison`, `Vojta_Geometry_JetCounting_CoefficientSpaces`, `Vojta_Geometry_WittTransition_ChartModels`, `Vojta_Geometry_WittTransition_Filtration`, `Vojta_Geometry_WittTransition_ImplicitCoordinates`, `Vojta_Geometry_WittTransition_ImplicitCriterion`, `Vojta_Geometry_WittTransition_SlotEnergy`, `Vojta_Geometry_WittTransition_UnipotentSubstitution`, `Vojta_Geometry_WittTransition_UniversalIdentity`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE031`, `OAIQ844VE032`, `OAIQ844VE033`, `OAIQ844VE034`, `OAIQ844VE035`, `OAIQ844VE038` and `OAIQ844VE039`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.ForwardDiff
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
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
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
import Mathlib.LinearAlgebra.Matrix.Kronecker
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
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_AugmentedDiscrepancy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-scale discrepancy on jets

Adjoining short rows to a seed gives a polynomial `V` of low weighted degree
that is nonzero at the target. On jets, the difference between `V` and a
multiple of the larger prescribed factor is a combination of terms of low
weighted degree divisible on jets by a smaller factor.

The additional coordinate indexed by `none` gives the digit base `θ`.
-/

section
noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Filter MvPolynomial
open Real (exp log)

variable {ι : Type}

/-- Logarithmic sizes at height scale `H`, using `log 0 = 0`. -/
def sizes (H : ℝ) (z : ι → ℤ) : ι → ℝ := fun i => log (z i) / H

/-- Weight of the last slot (in use `s` is positive). -/
def lastWeight (p s : ℕ) : ℕ := p ^ (s - 1)

/-- Separation between the bound `B`, digit parameter `K` and height scale `H`. -/
structure Scale (B K H : ℝ) : Prop where
  hB : 10 ^ 10 ≤ B
  hK : exp^[20] (B ^ 3) ≤ K
  hH : exp^[30] K ≤ H

/-- Logarithmic lift bound unit. -/
def liftBound (K H : ℝ) (ℓ : ℕ) : ℝ := log ℓ + H / exp^[30] K

/-! ## Sizes and scales -/

variable {B K H : ℝ}

lemma sizes_nonneg (hH : 0 ≤ H) (z : ι → ℤ) (i : ι) : 0 ≤ sizes H z i :=
  div_nonneg (Real.log_intCast_nonneg _) hH

lemma sizes_le (hH : 0 < H) {z : ι → ℤ} {i : ι} (hB : 0 ≤ B)
    (h : |(z i : ℝ)| ≤ exp (B * H)) : sizes H z i ≤ B := by
  apply (div_le_iff₀ hH).mpr
  by_cases h0 : (z i : ℝ) = 0
  · rw [h0, Real.log_zero]
    exact mul_nonneg hB hH.le
  rwa [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr h0)]

lemma le_exp (x : ℝ) : x ≤ exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma tower {m n : ℕ} (hmn : m ≤ n) (x : ℝ) : exp^[m] x ≤ exp^[n] x :=
  Real.exp_monotone.monotone_iterate_of_le_map (le_exp x) hmn

namespace Scale

variable (s : Scale B K H)
include s

lemma oneB : 1 ≤ B := le_trans (by norm_num) s.hB

lemma cube : B ≤ B ^ 3 := le_self_pow₀ s.oneB (by decide)

lemma expB : exp B ≤ K :=
  (Real.exp_monotone s.cube).trans ((tower (by decide : 1 ≤ 20) _).trans s.hK)

lemma BK : B ≤ K := (le_exp _).trans s.expB
lemma oneK : 1 ≤ K := s.oneB.trans s.BK
lemma Bpos : 0 < B := zero_lt_one.trans_le s.oneB
lemma Kpos : 0 < K := zero_lt_one.trans_le s.oneK
lemma KH : K ≤ H := (tower (Nat.zero_le 30) K).trans s.hH
lemma Hpos : 0 < H := s.Kpos.trans_le s.KH
lemma tower_pos : 0 < exp^[30] K := s.Kpos.trans_le (tower (Nat.zero_le 30) _)

end Scale

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_BasePowers
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets of base powers

At integer centers, high Frobenius powers in the base slots have constant jets.
-/

section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
open Filter MvPolynomial

variable (p s : ℕ) {ι : Type}

lemma lastWeight_cast : (lastWeight p s : ℝ) = (p : ℝ) ^ (s - 1) := Nat.cast_pow ..

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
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

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem realNLt (a b : ℝ) (h : ¬a < b) : b ≤ a := le_of_not_gt h

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLt (a b : ℝ) (h : a < b → False) : b ≤ a := le_of_not_gt h

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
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

section
variable (P : Prop) (a b : ℝ)

theorem revLt (f : P → a < b) (x : b ≤ a) (p : P) : False := (f p).not_ge x
theorem revEq (f : P → a = b) (x : b < a) (p : P) : False := x.ne' (f p)
end

end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCriterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transition lemma for implicit Witt coordinates: interface

This step cost-controls the coordinate changes, notably the lower-slot remainders;
it provides paths to be used with `LongJets`. We use an implicit polynomial format in
order to share the construction between rational Jacobians and log canonical geometry.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

/-- Positive-slot polynomial ring. `Fin m` indexes slot `j+1`. -/
abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]

/-- An explicit uniform constant. -/
def moveCost (b : ℝ) : ℝ := b*b + 4*b

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ChartModels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

@[expose] def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)

end chart

open Filter

omit [Fintype I] [DecidableEq I] in
lemma survives (P : MvPolynomial I ℤ) (h : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  have : ∃ e, P.coeff e ≠ 0 := by
    by_contra! hn
    exact h (MvPolynomial.ext _ _ (by simp [hn]))
  obtain ⟨e, he⟩ := this
  filter_upwards [eventually_gt_atTop (P.coeff e).natAbs] with p hp heq
  replace heq := congrArg (fun P => P.coeff e) heq
  rw [coeff_map, MvPolynomial.coeff_zero, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero heq he)

open scoped nonZeroDivisors

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartComplexity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chart generators of bounded degree

Gaussian elimination gives short factorizations into elementary matrices.
Each step contributes at most two fractional generators and increases
the bound on numerator and denominator degrees by a factor of three.
The product of the denominators clears the whole family of generators.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian Transition
open MvPolynomial

variable {I k K : Type} [Field k] [Field K] [Algebra k K]
  {u : MvPolynomial I k →ₐ[k] K} {d e : ℕ}

/-! ## Low-degree fractions -/

/-! ## Bounded generators -/

variable {c c' : ℕ} {b : ℝ}

variable [Fintype I] [DecidableEq I]

/-! ## Degree growth under elementary row operations -/

/-! ## Putting the charts together -/

/-- Degree bound per fractional generator. -/
@[expose] def fractionDegreeBound (n : ℕ) : ℕ :=
  3 ^ ((n + 1) ^ 2) * (4 * n + 1)

open Filter

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_BoxComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coefficient boxes and their slow dimension growth. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]

def pencil (x : R) : Submodule k R := Submodule.span k {1, x}

def box (S : Finset R) (n : ℕ) : Submodule k R := (∏ x ∈ S, pencil k x) ^ n

variable {k}

variable {S : Finset R} {m n : ℕ}

lemma one_le_pencil (x : R) : 1 ≤ pencil k x :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))

lemma one_le_prod_pencil : 1 ≤ ∏ x ∈ S, pencil k x :=
  Finset.one_le_prod' fun _ _ => one_le_pencil _

lemma one_le_box : 1 ≤ box k S n :=
  one_le_pow_of_one_le' one_le_prod_pencil _

lemma box_mono (h : m ≤ n) : box k S m ≤ box k S n :=
  pow_le_pow_right' one_le_prod_pencil h

lemma box_mul : box k S m * box k S n = box k S (m + n) :=
  (pow_add _ _ _).symm

lemma pencil_fg (x : R) : (pencil k x).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

lemma pencil_mul (x : R) (V : Submodule k R) :
    pencil k x * V = V ⊔ V.map (LinearMap.mulLeft k x) := by
  rw [pencil, Submodule.span_insert, ← Submodule.one_eq_span, Submodule.sup_mul,
    one_mul, Submodule.span_singleton_mul]
  rfl

lemma concavity {U V : Submodule k R} [Module.Finite k V] (f : R →ₗ[k] R)
    (h : U ≤ V) (hf : U.map f ≤ V) :
    finrank k ↥(V ⊔ V.map f) + finrank k U ≤ 2 * finrank k V := by
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let C := Q ⊓ V
  have h1 : U ⊔ C = V := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have h2 : U ⊓ C = ⊥ := (hQ.disjoint.mono_right inf_le_left).eq_bot
  have h3 : V ⊔ V.map f = V ⊔ C.map f := by
    nth_rw 2 [← h1]
    rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hf]
  rw [h3]
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_right)
  have h4 : finrank k V = finrank k U + finrank k C := by
    have e := U.finrank_sup_add_finrank_inf_eq C
    rw [h1, h2] at e
    simpa using e
  have h5 := V.finrank_sup_add_finrank_inf_eq (C.map f)
  have h6 := Submodule.finrank_map_le f C
  omega

lemma concave_ratio (a : ℕ → ℝ) (hz : a 1 ≤ 2 * a 0)
    (ha : ∀ i : ℕ, a (i+2) + a i ≤ 2 * a (i+1)) (hmn : m ≤ n) :
    a n ≤ ((n+1 : ℝ)/(m+1 : ℝ)) * a m := by
  have step (i : ℕ) : a (i+1) * (i+1) ≤ a i * ((i+1) + 1) := by
    induction i with
    | zero => push_cast; linear_combination hz
    | succ i ih =>
      push_cast
      linear_combination ((i : ℝ) + 2) * ha i + ih
  have anti : Antitone (fun i : ℕ => a i / (i+1 : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact step _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (a m)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (anti hmn)

lemma pencil_ratio (x : R) (V : Submodule k R) (hV : V.FG) (hmn : m ≤ n) :
    (finrank k ↥(pencil k x ^ n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) * finrank k ↥(pencil k x ^ m * V) := by
  let W := fun i => pencil k x ^ i * V
  let f := LinearMap.mulLeft k x
  have (i : ℕ) : Module.Finite k (W i) :=
    Module.Finite.iff_fg.mpr (((pencil_fg x).pow _).mul hV)
  have succ (i : ℕ) : W (i+1) = W i ⊔ (W i).map f := by
    unfold W
    rw [pow_succ', mul_assoc, pencil_mul]
  refine concave_ratio (fun i => finrank k (W i)) ?_ ?_ hmn
  · rw [succ 0]
    have e := concavity (V := W 0) f (U := ⊥) bot_le (by simp)
    exact_mod_cast (Nat.le_add_right _ _).trans e
  · intro i
    rw [succ (i+1)]
    have w : W i ⊔ (W i).map f ≤ W (i+1) := (succ _).ge
    exact_mod_cast concavity f (sup_le_iff.mp w).1 (sup_le_iff.mp w).2

lemma box_mono_gens {S' : Finset R} (h : S' ⊆ S) : box k S' n ≤ box k S n := by
  apply pow_le_pow_left'
  exact Finset.prod_le_prod_of_subset_of_one_le' h (fun _ _ _ => one_le_pencil _)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_JetCounting_CoefficientSpaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear algebra for approximate-invariance path gluing and coefficient spaces. -/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

open Module

variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

section Path

variable {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable {A B : Submodule k V} [Module.Finite k B]

lemma path_one (hAB : A ≤ B)
    (l : List (Module.End R V))
    (hl : ∀ t ∈ l, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + l.length * (finrank k B - finrank k A) ∧
      ∀ x ∈ C, ∃ y ∈ A, l.prod y = x := by
  induction l with
  | nil => exact ⟨A, le_rfl, Nat.le_add_right _ _, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons t l ih =>
    obtain ⟨C, hCA, hr, hx⟩ := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hinj, hm⟩ := hl t (List.mem_cons_self ..)
    let f := t.restrictScalars k
    let D := C.map f
    have hDB : D ≤ B := by
      rintro _ ⟨x, hxC, rfl⟩
      exact hm (hCA hxC)
    refine ⟨A ⊓ D, inf_le_left, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hAB
      have := Submodule.finiteDimensional_of_le hDB
      have h1 := A.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hAB hDB)
      have h3 : finrank k C = finrank k D := (C.equivMapOfInjective f hinj).finrank_eq
      rw [List.length_cons, Nat.succ_mul]
      omega
    · rintro _ ⟨-, x, hxC, rfl⟩
      obtain ⟨y, hyA, rfl⟩ := hx x hxC
      exact ⟨y, hyA, by rw [List.prod_cons]; rfl⟩

variable {ι : Type} {L : ℕ}

lemma path_many (hAB : A ≤ B)
    (l : ι → List (Module.End R V))
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B)
    (s : Finset ι) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + s.card * (L * (finrank k B - finrank k A)) ∧
      ∀ i ∈ s, ∀ x ∈ C, ∃ y ∈ A, (l i).prod y = x := by
  classical
  have := Submodule.finiteDimensional_of_le hAB
  induction s using Finset.induction_on with
  | empty => exact ⟨A, le_rfl, Nat.le_add_right _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hr, hx⟩ := ih
    obtain ⟨D, hD, hr', hx'⟩ := path_one hAB (l i) (hl i)
    refine ⟨C ⊓ D, inf_le_left.trans hC, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hC
      have := Submodule.finiteDimensional_of_le hD
      have h1 := C.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hC hD)
      have h3 := Nat.mul_le_mul_right (finrank k B - finrank k A) (hlen i)
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega
    · intro j hj x hxCD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx' x hxCD.2
      · exact hx j hj x hxCD.1

lemma glue [Fintype ι] (hAB : A ≤ B)
    {K : ℕ} {A' : Submodule k V} (hA' : A' ≤ A)
    (hsize : finrank k A ≤ K * finrank k A')
    (hgap : (K * L ^ 2) * finrank k B < (K * L ^ 2 + 1) * finrank k A)
    (l : ι → List (Module.End R V)) (hi : Fintype.card ι ≤ L)
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A' ∧ ∀ i, ∃ y ∈ A, (l i).prod y = x := by
  obtain ⟨C, hC, hr, hx⟩ := path_many hAB l hlen hl Finset.univ
  have := Submodule.finiteDimensional_of_le hAB
  have := Submodule.finiteDimensional_of_le hA'
  have := Submodule.finiteDimensional_of_le hC
  have hc : 0 < finrank k ↥(A' ⊓ C) := by
    rw [Finset.card_univ, ← mul_assoc] at hr
    have hL : Fintype.card ι * L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hi
    have h1 : finrank k A ≤ finrank k C + L ^ 2 * (finrank k B - finrank k A) :=
      hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
    have h2 : L ^ 2 * (finrank k B - finrank k A) < finrank k A' := by
      have h3 := Nat.mul_le_mul_left (K * L ^ 2) (Submodule.finrank_mono hAB)
      by_contra! hh
      have h4 := hsize.trans (Nat.mul_le_mul_left K hh)
      rw [← mul_assoc, Nat.mul_sub] at h4
      rw [Nat.succ_mul] at hgap
      omega
    have h3 := Submodule.finrank_mono (sup_le hA' hC)
    have h4 := A'.finrank_sup_add_finrank_inf_eq C
    omega
  have := Module.finrank_pos_iff.mp hc
  obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(A' ⊓ C))
  exact ⟨x, fun h => hx0 (Subtype.ext h), x.prop.1, fun i => hx i (Finset.mem_univ _) x x.prop.2⟩

end Path

section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)

@[expose] def space : Submodule k (MvPolynomial σ R) where
  carrier := {f | f.support ⊆ s ∧ ∀ e, f.coeff e ∈ b e}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    classical
    constructor
    · exact support_add.trans (Finset.union_subset hx.1 hy.1)
    · intro e
      rw [MvPolynomial.coeff_add]
      exact (b e).add_mem (hx.2 e) (hy.2 e)
  smul_mem' z x hx := by
    constructor
    · exact support_smul.trans hx.1
    · intro e
      rw [coeff_smul]
      exact (b e).smul_mem z (hx.2 e)

def coeffsL : (space s b) →ₗ[k] (∀ e : s, b e) where
  toFun f e := ⟨f.val.coeff e.val, f.prop.2 _⟩
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext (coeff_smul _ _ _)

end Spaces

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 51199))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 345599))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1669_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 174))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_8 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 799))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_6 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_9 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_10 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_11 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] in
theorem ec76064_2162_1_12 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_14 :
    ∀ {a b₂ c : Real} (b₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_17 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq.{1} Real a₁ a₂ → @Eq.{1} Real (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Real

omit [Fintype I] in
theorem ec76064_2162_1_19 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_24 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 917503))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_30 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_33 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] in
theorem ec76064_2162_1_35 :
    ∀ {a b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @Mathlib.Tactic.Ring.Common.mul_pf_right.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_36 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_37 :
    ∀ (a : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_39 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] in
theorem ec76064_2162_1_42 :
    ∀ {a b c d : Real}, @Eq.{1} Real a b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c b) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) c a) d :=
  @Mathlib.Tactic.CancelDenoms.derive_trans.{0} Real Real.instMul

omit [Fintype I] in
theorem ec76064_2162_1_44 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

omit [Fintype I] in
theorem ec76064_2162_1_45 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] in
theorem ec76064_2162_1_50 :
    ∀ (b : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_51 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_53 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fintype I] in
theorem ec76064_2162_1_54 :
    ∀ {a b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

omit [Fintype I] in
theorem ec76064_2162_1_56 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_57 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] in
theorem ec76064_2162_1_60 :
    @Eq.{1} Nat (nat_lit 2) (nat_lit 2) :=
  @Eq.refl.{1} Nat (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_61 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 131071))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791))

omit [Fintype I] in
theorem ec76064_2162_1_65 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_66 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4925))

omit [Fintype I] in
theorem ec76064_2162_1_67 :
    ∀ {a₂ b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_68 :
    DivisionRing.{0} Real :=
  @Field.toDivisionRing.{0} Real Real.instField

omit [Fintype I] in
theorem ec76064_2162_1_69 :
    ∀ {a₁ a₂ b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) b) d :=
  @Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_70 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2037))

omit [Fintype I] in
theorem ec76064_2162_1_71 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] in
theorem ec76064_2162_1_72 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] in
theorem ec76064_2162_1_76 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec76064_2162_1_79 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_81 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_83 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_84 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] in
theorem ec76064_2162_1_90 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] in
theorem ec76064_2162_1_92 :
    ∀ {r s : Real → Real → Prop} {t : outParam.{1} (Real → Real → Prop)} [self : @Trans.{0, 0, 0, 1, 1, 1} Real Real Real r s t] {a b c : Real}, r a b → s b c → t a c :=
  @Trans.trans.{0, 0, 0, 1, 1, 1} Real Real Real

omit [Fintype I] in
theorem ec76064_2162_1_94 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_98 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec76064_2162_1_9

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_103 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_110 :
    DivisionSemiring.{0} Real :=
  @Semifield.toDivisionSemiring.{0} Real ec76064_2162_1_53

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_112 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_115 :
    Lattice.{0} Real :=
  @DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)

omit [Fintype I] in
theorem ec76064_2162_1_121 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] in
theorem ec76064_2162_1_123 :
    @Eq.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1)) (Nat.mul (nat_lit 1) (nat_lit 1)) :=
  @Eq.refl.{1} Nat (Nat.mul (nat_lit 1) (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_129 :
    MulOneClass.{0} Real :=
  @MulZeroOneClass.toMulOneClass.{0} Real (@instMulZeroOneClassOfSemiring.{0} Real Real.semiring)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_132 :
    Ring.{0} Real :=
  @DivisionRing.toRing.{0} Real ec76064_2162_1_68

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_135 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec76064_2162_1_81

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_142 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_152 :
    Real :=
  @ec76064_2162_1_6 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_173 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real ec76064_2162_1_33)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_183 :
    NonUnitalNonAssocRing.{0} Real :=
  @NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{0} Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing))

omit [Fintype I] in
theorem ec76064_2162_1_184 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_135) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_2162_1_135))) :=
  @Nat.cast_one.{0} Real ec76064_2162_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_185 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real ec76064_2162_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_187 :
    Semiring.{0} Real :=
  @DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_194 :
    MulOne.{0} Real :=
  @MulOneClass.toMulOne.{0} Real ec76064_2162_1_129

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_200 :
    Real → Real → Prop :=
  @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec76064_2162_1_33)

omit [Fintype I] in
theorem ec76064_2162_1_209 :
    ∀ {a b : Real} {cn cd : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110)))) a (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110))))) b)) cn cd → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110)))) a b) cn cd :=
  @Mathlib.Meta.NormNum.isNNRat_div.{0} Real ec76064_2162_1_110

omit [Fintype I] in
theorem ec76064_2162_1_210 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_135) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec76064_2162_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_211 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_215 :
    Int → Real :=
  @Int.rawCast.{0} Real ec76064_2162_1_142

omit [Fintype I] in
theorem ec76064_2162_1_220 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_2162_1_142)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec76064_2162_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_231 :
    AddMonoidWithOne.{0} Real :=
  @Mathlib.Meta.NormNum.instAddMonoidWithOne.{0} Real ec76064_2162_1_142

omit [Fintype I] in
theorem ec76064_2162_1_238 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec76064_2162_1_142)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec76064_2162_1_142

omit [Fintype I] in
theorem ec76064_2162_1_244 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (@Int.rawCast.{0} Real ec76064_2162_1_142 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec76064_2162_1_142

omit [Fintype I] in
theorem ec76064_2162_1_265 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_187))) a n → @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec76064_2162_1_187 a n (nat_lit 1) :=
  @Mathlib.Meta.NormNum.IsNat.to_isNNRat.{0} Real ec76064_2162_1_187

omit [Fintype I] in
theorem ec76064_2162_1_267 :
    ∀ {a n' d' : Real}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) a (nat_lit 1) (nat_lit 2) → @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110))))) (nat_lit 1)) n' → @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110))))) (nat_lit 2)) d' → @Eq.{1} Real a (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real (@GroupWithZero.toDivInvMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110)))) n' d') :=
  @Mathlib.Meta.NormNum.IsNNRat.to_eq.{0} Real ec76064_2162_1_110 (nat_lit 1) (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_290 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec76064_2162_1_53))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_325 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_9))

omit [Fintype I] in
theorem ec76064_2162_1_327 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real ec76064_2162_1_187 a n (nat_lit 1) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_187))) a n :=
  @Mathlib.Meta.NormNum.IsNNRat.to_isNat.{0} Real ec76064_2162_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_332 :
    Real :=
  ec76064_2162_1_215 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_337 :
    Real :=
  ec76064_2162_1_215 (Int.negOfNat (nat_lit 2))

omit [Fintype I] in
theorem ec76064_2162_1_339 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (@Int.rawCast.{0} Real ec76064_2162_1_142 (Int.negOfNat (nat_lit 2))) (Int.negOfNat (nat_lit 2)) :=
  ec76064_2162_1_244 (Int.negOfNat (nat_lit 2))

omit [Fintype I] in
theorem ec76064_2162_1_343 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (@Int.rawCast.{0} Real ec76064_2162_1_142 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec76064_2162_1_244 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_361 :
    Mul.{0} Real :=
  @Distrib.toMul.{0} Real ec76064_2162_1_290

omit [Fintype I] in
theorem ec76064_2162_1_375 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_325 (@Nat.rawCast.{0} Real ec76064_2162_1_325 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec76064_2162_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_396 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec76064_2162_1_325

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_407 :
    Real :=
  @Nat.rawCast.{0} Real ec76064_2162_1_231 (nat_lit 1)

omit [Fintype I] in
theorem ec76064_2162_1_430 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_325 (@Nat.rawCast.{0} Real ec76064_2162_1_325 (nat_lit 2)) (nat_lit 2) :=
  ec76064_2162_1_375 (nat_lit 2)

omit [Fintype I] in
theorem ec76064_2162_1_431 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_325 (@Nat.rawCast.{0} Real ec76064_2162_1_325 (nat_lit 1)) (nat_lit 1) :=
  ec76064_2162_1_375 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_434 :
    Real :=
  @ec76064_2162_1_6 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76064_2162_1_57)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_435 :
    Real :=
  @ec76064_2162_1_6 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec76064_2162_1_9)))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_437 :
    AddMonoidWithOne.{0} Real :=
  @inferInstance.{1} (AddMonoidWithOne.{0} Real) (@AddGroupWithOne.toAddMonoidWithOne.{0} Real ec76064_2162_1_185)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_439 :
    Real :=
  ec76064_2162_1_396 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_440 :
    Real :=
  ec76064_2162_1_396 (nat_lit 2)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_441 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_474 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec76064_2162_1_187))

omit [Fintype I] in
theorem ec76064_2162_1_492 :
    @Eq.{1} Nat ec76064_2162_1_441 ec76064_2162_1_441 :=
  @rfl.{1} Nat ec76064_2162_1_441

omit [Fintype I] in
theorem ec76064_2162_1_501 :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  ec76064_2162_1_37 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_505 :
    ∀ {b₁ b₂ c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 b₁) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 b₂) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) d :=
  @ec76064_2162_1_54 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_511 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_2162_1_474) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec76064_2162_1_474))) :=
  @Nat.cast_one.{0} Real ec76064_2162_1_474

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_521 :
    Real → Real → Prop :=
  @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real ec76064_2162_1_115))))

omit [Fintype I] in
theorem ec76064_2162_1_524 :
    ∀ {b₃ c : Real} (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 b₃) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) b₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) c) :=
  @ec76064_2162_1_35 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_543 :
    ∀ {a : Real} {n d : Nat}, @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) a (Nat.succ n) d → @Mathlib.Meta.NormNum.IsNNRat.{0} Real (@DivisionSemiring.toSemiring.{0} Real ec76064_2162_1_110) (@Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real (@DivisionSemiring.toGroupWithZero.{0} Real ec76064_2162_1_110))))) a) d (Nat.succ n) :=
  @Mathlib.Meta.NormNum.isNNRat_inv_pos.{0} Real ec76064_2162_1_110 (@FloorSemiring.instCharZero.{0} Real Real.semiring Real.partialOrder ec76064_2162_1_112)

omit [Fintype I] in
theorem ec76064_2162_1_545 :
    ∀ (R : Real) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) R ec76064_2162_1_441) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) R ec76064_2162_1_441) b) :=
  fun (R : Real) ↦ @ec76064_2162_1_44 R ec76064_2162_1_441

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_553 :
    Real → Real :=
  @Inv.inv.{0} Real (@InvOneClass.toInv.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec76064_2162_1_211))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_614 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_2162_1_142))))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_630 :
    Real → Prop :=
  fun (_a : Real) ↦ ec76064_2162_1_200 _a ec76064_2162_1_434

omit [Fintype I] in
theorem ec76064_2162_1_645 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_2162_1_135 ec76064_2162_1_152 (nat_lit 0) :=
  @ec76064_2162_1_210 ec76064_2162_1_152 (nat_lit 0) (@Nat.cast_zero.{0} Real ec76064_2162_1_135)

omit [Fintype I] in
theorem ec76064_2162_1_655 :
    @Eq.{1} (Real → Real) ec76064_2162_1_614 ec76064_2162_1_614 :=
  @Eq.refl.{1} (Real → Real) ec76064_2162_1_614

omit [Fintype I] in
theorem ec76064_2162_1_717 :
    ∀ {b c₁ c₂ d : Real}, @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 b) c₁ → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_435 b) c₂ → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) c₁ c₂) d → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 ec76064_2162_1_435) b) d :=
  @ec76064_2162_1_69 ec76064_2162_1_440 ec76064_2162_1_435

omit [Fintype I] in
theorem ec76064_2162_1_719 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec76064_2162_1_439 ec76064_2162_1_439 → @Eq.{1} Prop (f ec76064_2162_1_439) (f ec76064_2162_1_439) :=
  @ec76064_2162_1_11 ec76064_2162_1_439 ec76064_2162_1_439

omit [Fintype I] in
theorem ec76064_2162_1_729 :
    ∀ {a : Real} {a' b : Int}, @Eq.{1} (Real → Real) ec76064_2162_1_614 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_2162_1_142))))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 a a' → @Eq.{1} Int (Int.neg a') b → @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec76064_2162_1_142)))))) a) b :=
  @Mathlib.Meta.NormNum.isInt_neg.{0} Real ec76064_2162_1_142 ec76064_2162_1_614

omit [Fintype I] in
theorem ec76064_2162_1_794 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec76064_2162_1_142 ec76064_2162_1_440 (Int.ofNat (nat_lit 2)) :=
  @ec76064_2162_1_220 ec76064_2162_1_440 (nat_lit 2) ec76064_2162_1_430

omit [Fintype I] in
theorem ec76064_2162_1_867 :
    ∀ (b₁ : Real) (b₂ : Nat), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 ec76064_2162_1_439) ec76064_2162_1_440 → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec76064_2162_1_440 (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec76064_2162_1_439)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b₁ b₂) ec76064_2162_1_440) :=
  @ec76064_2162_1_524 ec76064_2162_1_439 ec76064_2162_1_440

omit [Fintype I] in
theorem ec76064_2162_1_887 :
    @Eq.{1} Real ec76064_2162_1_439 ec76064_2162_1_439 :=
  @Eq.symm.{1} Real ec76064_2162_1_439 ec76064_2162_1_439 (@rfl.{1} Real ec76064_2162_1_439)

omit [Fintype I] in
theorem ec76064_2162_1_1547 :
    @Eq.{1} Real (ec76064_2162_1_614 ec76064_2162_1_440) (@Int.rawCast.{0} Real ec76064_2162_1_142 (Int.negOfNat (nat_lit 2))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec76064_2162_1_614 ec76064_2162_1_440) (Int.negOfNat (nat_lit 2)) ec76064_2162_1_142 (@ec76064_2162_1_729 ec76064_2162_1_440 (Int.ofNat (nat_lit 2)) (Int.negOfNat (nat_lit 2)) ec76064_2162_1_655 ec76064_2162_1_794 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 2))))

omit [Fintype I] in
theorem ec76064_2162_1_1667 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec76064_2162_1_439 ec76064_2162_1_435)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec76064_2162_1_332 ec76064_2162_1_435) :=
  @ec76064_2162_1_79 ec76064_2162_1_439 ec76064_2162_1_435 ec76064_2162_1_332 ec76064_2162_1_435 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec76064_2162_1_614 ec76064_2162_1_439) (Int.negOfNat (nat_lit 1)) ec76064_2162_1_142 (@ec76064_2162_1_729 ec76064_2162_1_439 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) ec76064_2162_1_655 (@ec76064_2162_1_220 ec76064_2162_1_439 (nat_lit 1) ec76064_2162_1_431) (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))) ec76064_2162_1_72

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_16 :
    Prod.{0, 0} Int Real → Int :=
  @Prod.fst.{0, 0} Int Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 785))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 721))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_38 :
    Int → Int :=
  @Neg.neg.{0} Int Int.instNegInt

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_43 :
    Int → Real → Prod.{0, 0} Int Real :=
  @Prod.mk.{0, 0} Int Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_52 :
    [i : GroupWithZero.{0} Real] → GroupWithZero.{0} Real :=
  @inferInstance.{1} (GroupWithZero.{0} Real)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_55 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_62 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 31))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_64 :
    Prod.{0, 0} Int Real → Real :=
  @Prod.snd.{0, 0} Int Real

omit [Fintype I] in
theorem ec76064_3062_1_66 :
    ∀ (f : Real → Real → Real) {x x' y y' : Real}, @Eq.{1} Real x x' → @Eq.{1} Real y y' → @Eq.{1} Real (f x y) (f x' y') :=
  @congr_arg₂.{1, 1, 1} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_71 :
    List.{0} (Prod.{0, 0} Int Real) :=
  @List.nil.{0} (Prod.{0, 0} Int Real)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_90 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_93 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 2) (@instOfNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_103 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 3) (@instOfNat (nat_lit 3))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_178 :
    Int :=
  ec76064_3062_1_38 ec76064_3062_1_103

omit [Fintype I] in
@[reducible] noncomputable def ec76064_3062_1_253 :
    Decidable (@Eq.{1} Int ec76064_3062_1_90 ec76064_3062_1_90) :=
  Int.instDecidableEq ec76064_3062_1_90 ec76064_3062_1_90

omit [Fintype I] in
theorem ec76064_4235_1_1 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_5 :
    [self : OfNat.{0} Real (nat_lit 0)] → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5949))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_15 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_17 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_18 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_24 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_25 :
    Real → Real → Prop :=
  @LE.le.{0} Real Real.instLE

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_26 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_27 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 268434943))

omit [Fintype I] in
theorem ec76064_4235_1_45 :
    ∀ {a b : Real} [inst : Preorder.{0} Real] [@PosMulMono.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26) (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26) inst], @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) a → @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) b → @LE.le.{0} Real (@Preorder.toLE.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26)) a b) :=
  @mul_nonneg.{0} Real ec76064_4235_1_26

omit [Fintype I] in
theorem ec76064_4235_1_46 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit [Fintype I] in
theorem ec76064_4235_1_47 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_52 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit [Fintype I] in
theorem ec76064_4235_1_57 :
    @ZeroLEOneClass.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@AddMonoidWithOne.toOne.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) :=
  @IsStrictOrderedRing.toZeroLEOneClass.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
theorem ec76064_4235_1_59 :
    @PosMulMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsOrderedRing.toPosMulMono.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing

omit [Fintype I] in
theorem ec76064_4235_1_62 :
    ∀ {a b : Real} [inst : Preorder.{0} Real] [@PosMulStrictMono.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26) (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26) inst], @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) a → @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) b → @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26)) a b) :=
  @mul_pos.{0} Real ec76064_4235_1_26

omit [Fintype I] in
theorem ec76064_4235_1_63 :
    ∀ {a : Real} [@PosMulStrictMono.{0} Real (@MulZeroClass.toMul.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@PartialOrder.toPreorder.{0} Real Real.partialOrder)] [@ZeroLEOneClass.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))) (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder))], @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) a → ∀ (n : Nat), @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring)))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring))))) a n) :=
  @pow_pos.{0} Real (@Semiring.toMonoidWithZero.{0} Real Real.semiring) Real.partialOrder

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_66 :
    Real :=
  @ec76064_4235_1_5 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
theorem ec76064_4235_1_76 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_4235_1_52) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec76064_4235_1_52 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec76064_4235_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_81 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real (@Field.toSemifield.{0} Real Real.instField))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_88 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec76064_4235_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_93 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 5) (@instOfNatAtLeastTwo.{0} Real (nat_lit 5) Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_98 :
    Real :=
  Real.exp ec76064_4235_1_93

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_99 :
    Real → Prop :=
  ec76064_4235_1_25 ec76064_4235_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_101 :
    Real → Prop :=
  @LT.lt.{0} Real Real.instLT ec76064_4235_1_66

omit [Fintype I] in
theorem ec76064_4235_1_113 :
    ∀ {b : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real ec76064_4235_1_24) ec76064_4235_1_66 b → @LE.le.{0} Real (@Preorder.toLE.{0} Real ec76064_4235_1_24) ec76064_4235_1_66 b :=
  @le_of_lt.{0} Real ec76064_4235_1_24 ec76064_4235_1_66

omit [Fintype I] in
theorem ec76064_4235_1_130 :
    ∀ (n : Nat), @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec76064_4235_1_52)))))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec76064_4235_1_52) n) :=
  @Nat.cast_nonneg'.{0} Real ec76064_4235_1_52 Real.partialOrder ec76064_4235_1_46 Real.instZeroLEOneClass

omit [Fintype I] in
theorem ec76064_4235_1_193 :
    @PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26) (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @PosMulReflectLE.toPosMulReflectLT.{0} Real ec76064_4235_1_26 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec76064_4235_1_26) (@MulZeroClass.toZero.{0} Real ec76064_4235_1_26) Real.linearOrder ec76064_4235_1_47)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_Filtration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

/-- Lightweight real-indexed ring filtration, cf. `IsRingFiltration`.
`F.has d x`: x has degree at most d. -/
structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)

namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}

lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx

lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h

lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)

lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)

lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd

/-- Polynomial extension by a weight. No signs required. -/
def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [MvPolynomial.coeff_zero]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [MvPolynomial.coeff_add]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)

lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero

lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero

/-! ## Witt extension -/

section
open AddMonoidAlgebra

lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero

def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))

end

/-- An admissible sequence of extra allowances. -/
structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)

lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)

end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_SlotEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharpened slot energy estimate

For implicit coordinate changes we need nonlinearity (terms from lower slots)
to strictly lower a shifted energy, thus paying for its coefficients.
For the polynomial equation the key is the allowance profile
`max (2i−1) 0`, which remains superadditive and nondecreasing if we lower
any one positive-index value by 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}


def capped (j : ℕ) (M : ℝ) (hM : 0 ≤ M) (hj : 0 < j) : EnergyFiltration.Allowance where
  val i := M * ((2 * i - (if i = j then 2 else 1) : ℕ) : ℝ)
  nn := by positivity
  mono := by
    intro a b h
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
  supadd a b := by
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega

/-- Shifted energy rate at a level `j`; the actual energy is multiplied by p^j. -/
@[expose] def shiftRate (j : ℕ) : ℝ := ((2 * j - 1 : ℕ) : ℝ)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UnipotentSubstitution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary moves for unipotent substitutions and linear changes
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}

lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'

def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))

variable (p) [Fact p.Prime] [CharP R p] [Fintype I]

def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)

lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]

variable [DecidableEq I]

lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]

lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_ImplicitCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Proof of the implicit transition lemma

Residual estimate applied to defining equations gives slot bounds inductively
and then strict bounds upon removing the leading linear action. Absorbing the
linear action (split into elementary matrices) yields the path.

See also the two modules for the estimates and moves separately.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

/-! ## Linear combination of the residuals -/

lemma combine
    {I J A R P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype A]
    [CommRing R] [CommRing P] (φ : R →+* P) (j : J)
    (x : I → J) (z : J → P)
    (B : I → R) (L : A → R) (d : A → J → R)
    (h : ∀ t, (∑ a, L a * d a t) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B i else 0) :
    z j - ∑ i, φ (B i) * z (x i) =
      ∑ a, φ (L a) * ∑ t, φ (d a t) * z t := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, h]
  simp_rw [map_sub, map_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite]


end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end

section
-- module Solutions.OAIQ844VE.Vojta_Geometry_WittTransition_UniversalIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generic equality to universal equality

A polynomial identity on the Witt vectors x, N(x)/Z(x), valid for symbolic slots over
the field of rational functions of the base slots, specializes whenever Z(x)
is invertible, even when some other denominators used in its derivation are not.
To see this just work universally over the localization at Z.

This file also derives paths in generic coordinates from the implicit lemma.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open MvPolynomial

variable {I : Type} {p m : ℕ} [Fact p.Prime]

variable {R S : Type} [CommRing R] [CommRing S]

lemma int_eval
    (x : I → R) (φ : R →+* S) (f : MvPolynomial I ℤ →+* S)
    (h : ∀ i, φ (x i) = f (X i)) (P : MvPolynomial I ℤ) :
    φ (aeval x P) = f P := by
  have : φ.toIntAlgHom.comp (aeval x) = f.toIntAlgHom :=
    MvPolynomial.algHom_ext (fun i => by rw [AlgHom.comp_apply, aeval_X]; exact h i)
  exact DFunLike.congr_fun this P

variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

lemma int_eval_map (φ : S →+* R) (c : I → R) (P : MvPolynomial I ℤ) :
    eval₂Hom φ c (map (Int.castRingHom S) P) = aeval c P := by
  change eval₂ φ c _ = eval₂ (algebraMap ℤ R) c P
  rw [eval₂_map, Subsingleton.elim (φ.comp _) (algebraMap ℤ R)]

/-- Integer polynomial equations for the chart. -/
@[expose] def equations (i : I) : MvPolynomial (I ⊕ I) ℤ :=
  rename Sum.inl Z * X (Sum.inr i) - rename Sum.inl (N i)

variable [DecidableEq I]

def clift (f : MvPolynomial I ℤ →+* R) (q : R) : I ⊕ I → R :=
  Sum.elim (fun i => f (X i)) (fun i => f (N i) * q)

def Blift (M : Matrix I I R) : I ⊕ I → I → R :=
  Sum.elim (fun i j => if j = i then 1 else 0) (fun i => M i)

def Llift (q : R) : I ⊕ I → I → R :=
  Sum.elim (fun _ _ => 0) (fun i j => if j = i then q else 0)

variable [Fintype I]

lemma jacobian (f : MvPolynomial I ℤ →+* R) (q : R) (hq : f Z * q = 1)
    (j t : I ⊕ I) :
    (∑ a, Llift q j a * aeval (clift N f q) (pderiv t (equations Z N a))) =
      (if t = j then (1 : R) else 0) -
        ∑ i, if t = Sum.inl i then Blift (jac Z N f q) j i else 0 := by
  rcases j with j|j
  · cases t <;> simp [Blift, Llift]
  have he (P) : aeval (clift N f q) (rename Sum.inl P) = f P := by
    rw [aeval_rename]
    exact int_eval _ (RingHom.id _) f (fun _ => rfl) P
  have hc i : clift N f q (Sum.inr i) = f (N i) * q := rfl
  simp only [Llift, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  rw [equations, map_sub, pderiv_mul, pderiv_X, Pi.single_apply]
  rcases t with i|i
  · rw [pderiv_rename Sum.inl_injective, pderiv_rename Sum.inl_injective]
    simp [Blift, jac, he, hc]
    linear_combination q * f (pderiv i (N j)) * hq
  · have he' (P : MvPolynomial I ℤ) :
        pderiv (Sum.inr i) (rename Sum.inl P) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      simpa using vars_rename _ _ h
    rw [he', he']
    by_cases e : i = j
    · simp [e, he, mul_comm q, hq]
    · simp [e, Ne.symm e]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartCertificate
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

-- Parameters for atScale_explicit: B = n^8, K = exp^[3] n.
@[reducible] noncomputable def ec70422_944_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

@[reducible] noncomputable def ec70422_944_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 67108863))

@[reducible] noncomputable def ec70422_944_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

variable {n K : ℝ} {m : ℕ} {I : Type} [Fintype I]

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 13107199))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_13 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_16 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_21 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 6399))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 38399))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 199))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_50 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_52 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_57 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_65 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_66 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_88 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_114 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_117 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_119 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_144 :
    Real :=
  ec70422_1298_1_21 ec70422_1298_1_65

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_145 :
    Real :=
  ec70422_1298_1_21 ec70422_1298_1_52

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_152 :
    Real :=
  ec70422_1298_1_21 ec70422_1298_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_227 :
    Real → Nat :=
  fun (n : Real) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_228 :
    Real → Real :=
  fun (n : Real) ↦ @Max.max.{0} Real Real.instMax n ec70422_1298_1_88

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_296 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_299 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_323 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_227 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_388 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_296 n ec70422_1298_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_393 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1298_1_388 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_415 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_119 ec70422_1298_1_65 (ec70422_1298_1_227 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_417 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_117 (ec70422_1298_1_227 n) ec70422_1298_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_440 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_417 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_450 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_415 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_477 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 ec70422_1298_1_144 (ec70422_1298_1_323 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_509 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_117 (ec70422_1298_1_415 n) ec70422_1298_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_541 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_509 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_551 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_299 (ec70422_1298_1_417 n) ec70422_1298_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_565 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_551 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_567 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_296 (ec70422_1298_1_440 n) ec70422_1298_1_50

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_627 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_567 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_629 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_565 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_679 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_299 ec70422_1298_1_52 (ec70422_1298_1_551 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_731 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_679 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_733 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_296 ec70422_1298_1_145 (ec70422_1298_1_551 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_767 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_114 (ec70422_1298_1_731 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_852 :
    Real → Nat :=
  fun (n : Real) ↦ ec70422_1298_1_119 (ec70422_1298_1_679 n) (ec70422_1298_1_509 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_857 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_21 (ec70422_1298_1_852 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1298_1_859 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1298_1_767 n (ec70422_1298_1_541 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1599))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_6 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 89599))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_10 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 104857599))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_15 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_16 :
    Real → Real :=
  @Inv.inv.{0} Real Real.instInv

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_17 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_21 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1073740287))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_31 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2097151))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_47 :
    Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_16 K

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_72 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_73 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_75 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_81 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_17 (ec70422_1646_1_15 I ec_h0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_84 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_89 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_122 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_202 :
    Real → Nat :=
  fun (n : Real) ↦ @Nat.floor.{0} Real Real.semiring Real.partialOrder (@FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing) n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_215 :
    Real → Nat :=
  fun (n : Real) ↦ OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.fractionDegreeBound (ec70422_1646_1_202 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_244 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_122 (ec70422_1646_1_47 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_267 :
    Real → Real :=
  ec70422_1646_1_122 ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_292 :
    Real → Nat → Real :=
  fun (n : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_308 :
    Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_324 :
    Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_308 K

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_334 :
    Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_267 (ec70422_1646_1_47 K)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_339 :
    Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_244 K ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_340 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_292 n ec70422_1646_1_73

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_342 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_292 n ec70422_1646_1_72

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_344 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_292 n ec70422_1646_1_75

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_348 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1646_1_344 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_354 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1646_1_340 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_385 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_16 (ec70422_1646_1_342 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_470 :
    Real → Real :=
  fun (K : Real) ↦ ec70422_1646_1_122 (ec70422_1646_1_334 K) ec70422_1646_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_502 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_308 (ec70422_1646_1_342 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_527 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1646_1_267 (ec70422_1646_1_385 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1646_1_1775 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1646_1_81 I ec_h0

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 4) → OfNat.{0} Real (nat_lit 4) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 4)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_2 :
    AddZeroClass.{0} Real :=
  @AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 7))

omit [Fintype I] in
theorem ec70422_1919_1_6 :
    ∀ (m n : Nat), @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (@HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid))) m n)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring)))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) m) n) :=
  @Nat.cast_pow.{0} Real Real.semiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_7 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5949))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_12 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec70422_1919_1_13 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec70422_1919_1_14 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] in
theorem ec70422_1919_1_15 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
theorem ec70422_1919_1_19 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_20 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_22 :
    OfNat.{0} Real (nat_lit 4) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 4)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_24 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_26 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_27 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_29 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 9) → OfNat.{0} Real (nat_lit 9) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 9)

omit [Fintype I] in
theorem ec70422_1919_1_30 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_32 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_33 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

omit [Fintype I] in
theorem ec70422_1919_1_36 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_39 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 767))

omit [Fintype I] in
theorem ec70422_1919_1_41 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_42 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_43 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 32767))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_48 :
    OfNat.{0} Real (nat_lit 9) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 9)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2293))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_50 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1791))

omit [Fintype I] in
theorem ec70422_1919_1_52 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

omit [Fintype I] in
theorem ec70422_1919_1_53 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_56 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_57 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

omit [Fintype I] in
theorem ec70422_1919_1_60 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_62 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] in
theorem ec70422_1919_1_69 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_70 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] in
theorem ec70422_1919_1_71 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_73 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70422_1919_1_20 m

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_75 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_77 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_83 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec70422_1919_1_12

omit [Fintype I] in
theorem ec70422_1919_1_84 :
    @PosMulStrictMono.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_86 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_89 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] in
theorem ec70422_1919_1_96 :
    ∀ {a b : Real} (inst : Preorder.{0} Real), @PosMulStrictMono.{0} Real (@MulZeroClass.toMul.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)) inst → @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) a → @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) b → @LT.lt.{0} Real (@Preorder.toLT.{0} Real inst) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@MulZeroClass.toMul.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring))) a b) :=
  @mul_pos.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_107 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_108 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec70422_1919_1_57

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_109 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_111 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 64) (instOfNatNat (nat_lit 64))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_114 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_116 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_20 (@Fintype.card.{0} I ec_h0)

omit [Fintype I] in
theorem ec70422_1919_1_117 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_120 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_124 :
    Nat → Bool :=
  Nat.ble ec70422_1919_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_125 :
    Real :=
  ec70422_1919_1_33 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_131 :
    Real :=
  ec70422_1919_1_7 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_132 :
    Real → Real → Real :=
  ec70422_1919_1_77 (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] in
theorem ec70422_1919_1_138 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec70422_1919_1_108) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec70422_1919_1_108))) :=
  @Nat.cast_one.{0} Real ec70422_1919_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_139 :
    Real → Real → Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] in
theorem ec70422_1919_1_142 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec70422_1919_1_108) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec70422_1919_1_108 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec70422_1919_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_145 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec70422_1919_1_56)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_148 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec70422_1919_1_108

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_163 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)

omit [Fintype I] in
theorem ec70422_1919_1_164 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70422_1919_1_120)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec70422_1919_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_178 :
    Real :=
  ec70422_1919_1_22 (ec70422_1919_1_1 Real.instNatCast (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_179 :
    Real → Real :=
  @Nat.iterate.{1} Real Real.exp ec70422_1919_1_89

omit [Fintype I] in
theorem ec70422_1919_1_195 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec70422_1919_1_120)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec70422_1919_1_120

omit [Fintype I] in
theorem ec70422_1919_1_196 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 (@Int.rawCast.{0} Real ec70422_1919_1_120 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec70422_1919_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_197 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_139 n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_199 :
    Int → Real :=
  @Int.rawCast.{0} Real ec70422_1919_1_120

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_221 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_197 n n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_225 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec70422_1919_1_145

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_236 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec70422_1919_1_12))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_249 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_179 n

omit [Fintype I] in
theorem ec70422_1919_1_272 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 (@Int.rawCast.{0} Real ec70422_1919_1_120 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec70422_1919_1_196 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_275 :
    Real :=
  ec70422_1919_1_199 (Int.negOfNat (nat_lit 9))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_276 :
    Real :=
  ec70422_1919_1_199 (Int.negOfNat (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_277 :
    Real :=
  ec70422_1919_1_199 (Int.negOfNat (nat_lit 10))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_282 :
    Real → Real → Real :=
  ec70422_1919_1_77 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_320 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec70422_1919_1_236

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_321 :
    Decidable (@LE.le.{0} Nat instLENat ec70422_1919_1_107 ec70422_1919_1_111) :=
  Nat.decLe ec70422_1919_1_107 ec70422_1919_1_111

omit [Fintype I] in
theorem ec70422_1919_1_325 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec70422_1919_1_236 (@Nat.rawCast.{0} Real ec70422_1919_1_236 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec70422_1919_1_236

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_345 :
    Nat → Real :=
  @Nat.cast.{0} Real ec70422_1919_1_225

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_367 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_368 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_369 :
    Real :=
  ec70422_1919_1_7 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70422_1919_1_43)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_370 :
    Real :=
  ec70422_1919_1_320 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_371 :
    Real :=
  ec70422_1919_1_320 (nat_lit 9)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_373 :
    Real :=
  ec70422_1919_1_7 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec70422_1919_1_12)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_374 :
    Real :=
  ec70422_1919_1_320 (nat_lit 10)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_376 :
    Real → Nat → Real :=
  ec70422_1919_1_75 (ec70422_1919_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_384 :
    Real → Real → Real :=
  ec70422_1919_1_77 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec70422_1919_1_83))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_387 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec70422_1919_1_376 n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_388 :
    Real → Real → Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70422_1919_1_83))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_431 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_197 n ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_432 :
    Real :=
  ec70422_1919_1_33 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real (@MulZeroOneClass.toMulOneClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real Real.instMonoidWithZero)))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_434 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_132 n ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_436 :
    Nat → Nat → Nat :=
  fun (m p : Nat) ↦ ec70422_1919_1_368 p m

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_437 :
    Real :=
  ec70422_1919_1_33 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec70422_1919_1_145))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_438 :
    Real → Nat → Real :=
  ec70422_1919_1_75 (ec70422_1919_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real Real.semiring))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_454 :
    Real → Real → Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@NonUnitalNonAssocSemiring.toDistrib.{0} Real (@NonAssocSemiring.toNonUnitalNonAssocSemiring.{0} Real ec70422_1919_1_56))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_460 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec70422_1919_1_57))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_466 :
    Real → Real :=
  fun (n : Real) ↦ OAI.NumberTheory.Vojta.Geometry.Jacobian.moveCost (ec70422_1919_1_434 n)

omit [Fintype I] in
theorem ec70422_1919_1_474 :
    @Eq.{1} Real (ec70422_1919_1_48 (ec70422_1919_1_29 ec70422_1919_1_148 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) (ec70422_1919_1_48 (ec70422_1919_1_29 ec70422_1919_1_148 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7)))) :=
  @Eq.refl.{1} Real (ec70422_1919_1_48 (ec70422_1919_1_29 ec70422_1919_1_148 (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 7))))

omit [Fintype I] in
theorem ec70422_1919_1_477 :
    @Eq.{1} (Real → Real → Real) ec70422_1919_1_384 ec70422_1919_1_384 :=
  ec70422_1919_1_71 ec70422_1919_1_384

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_484 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_387 n ec70422_1919_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_485 :
    Real → Real → Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70422_1919_1_120))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_486 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_387 n ec70422_1919_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_487 :
    Nat → Nat :=
  fun (m : Nat) ↦ ec70422_1919_1_368 m ec70422_1919_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_492 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70422_1919_1_114 ec70422_1919_1_117))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_494 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1919_1_484 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_504 :
    Real :=
  ec70422_1919_1_48 (ec70422_1919_1_29 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec70422_1919_1_109 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_507 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec70422_1919_1_120))))))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_523 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec70422_1919_1_376 (ec70422_1919_1_249 n)

omit [Fintype I] in
theorem ec70422_1919_1_525 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec70422_1919_1_384 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec70422_1919_1_120))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 (ec70422_1919_1_384 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec70422_1919_1_120 ec70422_1919_1_384

omit [Fintype I] in
theorem ec70422_1919_1_527 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec70422_1919_1_108 ec70422_1919_1_131 (nat_lit 0) :=
  @ec70422_1919_1_142 ec70422_1919_1_131 (nat_lit 0) (@Nat.cast_zero.{0} Real ec70422_1919_1_108)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_529 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_139 (ec70422_1919_1_434 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_537 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_529 n n

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_552 :
    Real → Real :=
  ec70422_1919_1_384 ec70422_1919_1_276

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_556 :
    Real → Real :=
  ec70422_1919_1_384 ec70422_1919_1_275

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_561 :
    Real → Real :=
  ec70422_1919_1_384 ec70422_1919_1_277

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_564 :
    Real → Real :=
  fun (n : Real) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) ec70422_1919_1_125 (ec70422_1919_1_249 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_569 :
    Real → Real :=
  ec70422_1919_1_384 ec70422_1919_1_370

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_574 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec70422_1919_1_345 (ec70422_1919_1_436 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_577 :
    Real → Real :=
  ec70422_1919_1_384 ec70422_1919_1_374

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_595 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_523 n ec70422_1919_1_107

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_596 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1919_1_595 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_604 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_529 n ec70422_1919_1_125

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_615 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec70422_1919_1_438 (ec70422_1919_1_345 p) m

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_617 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec70422_1919_1_437

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_623 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_75 (ec70422_1919_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@MonoidWithZero.toMonoid.{0} Real Real.instMonoidWithZero)))) (ec70422_1919_1_249 n) ec70422_1919_1_111

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_636 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70422_1919_1_345 (ec70422_1919_1_487 m)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_641 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_139 ec70422_1919_1_178 (ec70422_1919_1_434 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_643 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec70422_1919_1_623 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_651 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_387 n (ec70422_1919_1_163 ec70422_1919_1_109 ec70422_1919_1_109)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_656 :
    Nat → Real :=
  fun (m : Nat) ↦ ec70422_1919_1_438 (ec70422_1919_1_345 m) ec70422_1919_1_89

omit [Fintype I] in
theorem ec70422_1919_1_672 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec70422_1919_1_120 ec70422_1919_1_370 (Int.ofNat (nat_lit 1)) :=
  @ec70422_1919_1_164 ec70422_1919_1_370 (nat_lit 1) (ec70422_1919_1_325 (nat_lit 1))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_682 :
    Real :=
  ec70422_1919_1_552 ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_684 :
    Real :=
  ec70422_1919_1_556 ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_692 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_376 (ec70422_1919_1_486 n) ec70422_1919_1_109

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_694 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_197 n (ec70422_1919_1_604 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_698 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_529 n (ec70422_1919_1_434 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_711 :
    Real :=
  ec70422_1919_1_577 ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_718 :
    Real :=
  ec70422_1919_1_569 ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_722 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_460 (ec70422_1919_1_249 n) ec70422_1919_1_432

omit [Fintype I] in
theorem ec70422_1919_1_723 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec70422_1919_1_684 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec70422_1919_1_684 :=
  ec70422_1919_1_15 ec70422_1919_1_684

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_725 :
    Nat → Nat → Nat :=
  fun (m p : Nat) ↦ ec70422_1919_1_163 (ec70422_1919_1_487 m) (ec70422_1919_1_436 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_730 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec70422_1919_1_20 (ec70422_1919_1_725 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_731 :
    Real :=
  ec70422_1919_1_48 (ec70422_1919_1_29 ec70422_1919_1_225 (@Nat.instAtLeastTwoHAddOfNat (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (nat_lit 7) ec70422_1919_1_114) (@instNeZeroNatHAdd_1 (nat_lit 7) ec70422_1919_1_114 ec70422_1919_1_117)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_738 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec70422_1919_1_454 (ec70422_1919_1_636 m)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_746 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec70422_1919_1_454 (ec70422_1919_1_656 m)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_770 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_388 (ec70422_1919_1_75 (ec70422_1919_1_27 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec70422_1919_1_12)))) (ec70422_1919_1_249 n) ec70422_1919_1_367)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_899 :
    Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec70422_1919_1_43))) ec70422_1919_1_504 ec70422_1919_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_905 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_770 n ec70422_1919_1_276

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_910 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_770 n ec70422_1919_1_370

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_951 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_132 (ec70422_1919_1_698 n) (ec70422_1919_1_641 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_961 :
    Nat → Nat → Real :=
  fun (m p : Nat) ↦ ec70422_1919_1_746 m (ec70422_1919_1_615 m p)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_973 :
    Real :=
  ec70422_1919_1_70 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec70422_1919_1_26)) ec70422_1919_1_731 ec70422_1919_1_617

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_976 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_384 (ec70422_1919_1_905 n) ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_983 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_384 (ec70422_1919_1_910 n) ec70422_1919_1_373

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1010 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_552 (ec70422_1919_1_983 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1011 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_577 (ec70422_1919_1_976 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1012 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_561 (ec70422_1919_1_983 n)

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1019 :
    Real → Real :=
  fun (n : Real) ↦ ec70422_1919_1_282 ec70422_1919_1_973 (ec70422_1919_1_722 n)

omit [Fintype I] in
theorem ec70422_1919_1_1024 :
    @Eq.{1} Real (ec70422_1919_1_507 ec70422_1919_1_370) (@Int.rawCast.{0} Real ec70422_1919_1_120 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec70422_1919_1_507 ec70422_1919_1_370) (Int.negOfNat (nat_lit 1)) ec70422_1919_1_120 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec70422_1919_1_120 ec70422_1919_1_507 ec70422_1919_1_370 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec70422_1919_1_507) ec70422_1919_1_672 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

omit [Fintype I] in
theorem ec70422_1919_1_1055 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec70422_1919_1_370 ec70422_1919_1_373)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) ec70422_1919_1_276 ec70422_1919_1_373) :=
  @ec70422_1919_1_60 ec70422_1919_1_370 ec70422_1919_1_373 ec70422_1919_1_276 ec70422_1919_1_373 ec70422_1919_1_1024 ec70422_1919_1_53

omit [Fintype I] in
theorem ec70422_1919_1_1141 :
    ∀ (n : Real), @Eq.{1} Real (ec70422_1919_1_249 n) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec70422_1919_1_910 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring (ec70422_1919_1_910 n) (ec70422_1919_1_249 n) ec70422_1919_1_367 (@rfl.{1} Nat ec70422_1919_1_367) (@Eq.mpr.{0} (@Eq.{1} Real (ec70422_1919_1_910 n) (ec70422_1919_1_910 n)) (@Eq.{1} Real (ec70422_1919_1_910 n) (ec70422_1919_1_910 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec70422_1919_1_910 n) (ec70422_1919_1_910 n)) (@Eq.{1} Real (ec70422_1919_1_910 n) (ec70422_1919_1_910 n))) (@ec70422_1919_1_14 ec70422_1919_1_370 ec70422_1919_1_370 (fun (_a : Real) ↦ @Eq.{1} Real (ec70422_1919_1_910 n) (ec70422_1919_1_770 n _a)) (@Eq.symm.{1} Real ec70422_1919_1_370 ec70422_1919_1_370 (@rfl.{1} Real ec70422_1919_1_370)))) (@Eq.refl.{1} Real (ec70422_1919_1_910 n)))

omit [Fintype I] in
@[reducible] noncomputable def ec70422_1919_1_1247 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec70422_1919_1_116 I ec_h0

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

@[reducible] noncomputable def ec97860_945_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 327679))

@[reducible] noncomputable def ec97860_945_1_4 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 604462909807314587353087))

@[reducible] noncomputable def ec97860_945_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483647))

@[reducible] noncomputable def ec97860_945_1_6 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (Real.exp n)

@[reducible] noncomputable def ec97860_945_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 140737488355327))

@[reducible] noncomputable def ec97860_945_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9223372036854775807))

@[reducible] noncomputable def ec97860_945_1_11 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec97860_945_1_15 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec97860_945_1_6 n)

@[reducible] noncomputable def ec97860_945_1_17 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

@[reducible] noncomputable def ec97860_945_1_21 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec97860_945_1_15 n)

@[reducible] noncomputable def ec97860_945_1_26 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

@[reducible] noncomputable def ec97860_945_1_31 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec97860_945_1_21 n)

@[reducible] noncomputable def ec97860_945_1_32 :
    Real → Real :=
  fun (n : Real) ↦ Real.exp (ec97860_945_1_31 n)

@[reducible] noncomputable def ec97860_945_1_85 :
    Real → Real :=
  fun (n : Real) ↦ @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_945_1_17

@[reducible] noncomputable def ec97860_945_1_87 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

lemma tower_mono : Monotone fun m => exp^[m] :=
  Function.monotone_iterate_of_id_le fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma threshold_one (hn : 10 ≤ n) (hc : 1 ≤ c) : 1 ≤ (@Nat.iterate Real Real.exp (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) n c)) :=
  le_trans (show 1 ≤ n + c by linarith) (tower_mono (Nat.zero_le _) _)

@[reducible] noncomputable def ec97860_1489_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 511))

@[reducible] noncomputable def ec97860_1489_1_2 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 8191999))

@[reducible] noncomputable def ec97860_1489_1_3 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

theorem ec97860_1489_1_5 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a n → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.cast_pos.{0} Real Real.instCommSemiring

theorem ec97860_1489_1_6 :
    ∀ {a₁ a₂ b₁ b₂ c : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ b₁) (nat_lit 0) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₂ b₂) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ a₂) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b₁ b₂)) c :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_overlap_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec97860_1489_1_7 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

theorem ec97860_1489_1_8 :
    ∀ (a₁ : Real) (a₂ : Nat) {a₃ b : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₃) b → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) a₃)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) a₁ a₂) b) :=
  @Mathlib.Tactic.Ring.Common.neg_mul.{0} Real Real.commRing

@[reducible] noncomputable def ec97860_1489_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

theorem ec97860_1489_1_10 :
    ∀ {a b c d : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a c) d → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) d :=
  @Mathlib.Tactic.Ring.Common.sub_pf.{0} Real Real.commRing

@[reducible] noncomputable def ec97860_1489_1_11 :
    Int → Int :=
  @Neg.neg.{0} Int Int.instNegInt

theorem ec97860_1489_1_12 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a' b') c → @Eq.{1} Real (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real (@CommRing.toRing.{0} Real Real.commRing)))))) a b) c :=
  @Mathlib.Tactic.Ring.Common.sub_congr.{0} Real Real.commRing

@[reducible] noncomputable def ec97860_1489_1_13 :
    Semiring.{0} Real :=
  @CommSemiring.toSemiring.{0} Real Real.instCommSemiring

theorem ec97860_1489_1_14 :
    ∀ {a : Real}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (nat_lit 0) → @Eq.{1} Real a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) :=
  @Mathlib.Tactic.Ring.cast_zero.{0} Real Real.instCommSemiring

theorem ec97860_1489_1_16 :
    ∀ {a a' b b' c : Real}, @Eq.{1} Real a a' → @Eq.{1} Real b b' → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a' b') c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) c :=
  @Mathlib.Tactic.Ring.Common.add_congr.{0} Real Real.instCommSemiring

theorem ec97860_1489_1_17 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

theorem ec97860_1489_1_18 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) a :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec97860_1489_1_19 :
    Nat → Real → Real :=
  @Nat.iterate.{1} Real Real.exp

theorem ec97860_1489_1_22 :
    ∀ (b : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) b) b :=
  @Mathlib.Tactic.Ring.Common.add_pf_zero_add.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec97860_1489_1_23 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

@[reducible] noncomputable def ec97860_1489_1_24 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec97860_1489_1_25 :
    Semiring.{0} Real :=
  @Ring.toSemiring.{0} Real Real.instRing

@[reducible] noncomputable def ec97860_1489_1_29 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_32 :
    (inst : PartialOrder.{0} Real) → @FloorSemiring.{0} Real Real.semiring inst → Real → Nat :=
  @Nat.ceil.{0} Real Real.semiring

theorem ec97860_1489_1_33 :
    @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing)))))) :=
  @Mathlib.Tactic.Ring.Common.neg_zero.{0} Real Real.commRing

@[reducible] noncomputable def ec97860_1489_1_34 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 26843545599))

theorem ec97860_1489_1_37 :
    ∀ {a b : Real} (x : Real) (e : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a b) (nat_lit 0) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) a) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) x e) b)) (nat_lit 0) :=
  @Mathlib.Tactic.Ring.Common.add_overlap_pf_zero.{0} Real Real.instCommSemiring

@[reducible] noncomputable def ec97860_1489_1_38 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real Real.instPreorder

theorem ec97860_1489_1_40 :
    ∀ {b : Real} (a : Real) {e : Nat}, @Eq.{1} Nat (@Nat.rawCast.{0} Nat Nat.instAddMonoidWithOne (nat_lit 1)) e → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) a e) (@Nat.rawCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (nat_lit 1))) b → @Eq.{1} Real a (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) b (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  @Mathlib.Tactic.Ring.Common.atom_pf.{0} Real Real.instCommSemiring

theorem ec97860_1489_1_41 :
    ∀ {a₁ a₂ b₁ b₂ : Real}, @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₁) b₁ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) a₂) b₂ → @Eq.{1} Real (@Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real (@CommRing.toRing.{0} Real Real.commRing))))))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) a₁ a₂)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@CommRing.toCommSemiring.{0} Real Real.commRing))))) b₁ b₂) :=
  @Mathlib.Tactic.Ring.Common.neg_add.{0} Real Real.commRing

@[reducible] noncomputable def ec97860_1489_1_42 :
    Nat → Int :=
  @Nat.cast.{0} Int instNatCastInt

@[reducible] noncomputable def ec97860_1489_1_43 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real Real.semiring

@[reducible] noncomputable def ec97860_1489_1_44 :
    Pow.{0, 0} Real Nat → HPow.{0, 0, 0} Real Nat Real :=
  @instHPow.{0, 0} Real Nat

@[reducible] noncomputable def ec97860_1489_1_46 :
    AddGroupWithOne.{0} Real :=
  @Ring.toAddGroupWithOne.{0} Real Real.instRing

@[reducible] noncomputable def ec97860_1489_1_48 :
    NatCast.{0} Real → Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10)

@[reducible] noncomputable def ec97860_1489_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4294967295))

@[reducible] noncomputable def ec97860_1489_1_50 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

theorem ec97860_1489_1_53 :
    ∀ (a : Real → Real → Real), @Eq.{1} (Real → Real → Real) a a :=
  @Eq.refl.{1} (Real → Real → Real)

@[reducible] noncomputable def ec97860_1489_1_54 :
    Nat → Real → Real :=
  fun (t : Nat) ↦ ec97860_1489_1_19 t

@[reducible] noncomputable def ec97860_1489_1_56 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

@[reducible] noncomputable def ec97860_1489_1_57 :
    HPow.{0, 0, 0} Real Nat Real → Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real

theorem ec97860_1489_1_58 :
    @Eq.{1} Int (Int.ofNat (nat_lit 0)) (Int.ofNat (nat_lit 0)) :=
  @Eq.refl.{1} Int (Int.ofNat (nat_lit 0))

@[reducible] noncomputable def ec97860_1489_1_62 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))

@[reducible] noncomputable def ec97860_1489_1_68 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 60) (@instOfNat (nat_lit 60))

@[reducible] noncomputable def ec97860_1489_1_69 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))

@[reducible] noncomputable def ec97860_1489_1_71 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

@[reducible] noncomputable def ec97860_1489_1_72 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))

theorem ec97860_1489_1_73 :
    ∀ {a b : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing))))) a b) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing))))) :=
  @Mathlib.Tactic.Linarith.sub_nonpos_of_le.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing

@[reducible] noncomputable def ec97860_1489_1_74 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real ec97860_1489_1_46

@[reducible] noncomputable def ec97860_1489_1_77 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))

theorem ec97860_1489_1_78 :
    ∀ {a b c : Real}, @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))) → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) b c → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) a b) c :=
  @Mathlib.Tactic.Linarith.add_lt_of_neg_of_le.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

@[reducible] noncomputable def ec97860_1489_1_79 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

theorem ec97860_1489_1_81 :
    ∀ (n : Nat), @Monotone.{0, 0} Real Real Real.instPreorder Real.instPreorder (@Nat.iterate.{1} Real Real.exp n) :=
  @Monotone.iterate.{0} Real Real.instPreorder Real.exp Real.exp_monotone

@[reducible] noncomputable def ec97860_1489_1_82 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

@[reducible] noncomputable def ec97860_1489_1_84 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

@[reducible] noncomputable def ec97860_1489_1_85 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))

@[reducible] noncomputable def ec97860_1489_1_87 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

@[reducible] noncomputable def ec97860_1489_1_89 :
    Distrib.{0} Real :=
  @instDistribOfSemiring.{0} Real ec97860_1489_1_13

@[reducible] noncomputable def ec97860_1489_1_90 :
    Int :=
  @OfNat.ofNat.{0} Int (nat_lit 93) (@instOfNat (nat_lit 93))

@[reducible] noncomputable def ec97860_1489_1_91 :
    Real :=
  ec97860_1489_1_29 (@One.toOfNat1.{0} Real Real.instOne)

theorem ec97860_1489_1_92 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec97860_1489_1_72 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc ec97860_1489_1_72

@[reducible] noncomputable def ec97860_1489_1_95 :
    Real :=
  ec97860_1489_1_7 (@Zero.toOfNat0.{0} Real Real.instZero)

@[reducible] noncomputable def ec97860_1489_1_102 :
    Lean.Omega.Coeffs → Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk (@OfNat.ofNat.{0} Int (nat_lit 8) (@instOfNat (nat_lit 8)))

@[reducible] noncomputable def ec97860_1489_1_103 :
    Ring.{0} Real :=
  @inferInstance.{1} (Ring.{0} Real) (@CommRing.toRing.{0} Real Real.commRing)

theorem ec97860_1489_1_106 :
    ∀ {b c : Int} (inst : LE.{0} Int), @LE.le.{0} Int inst ec97860_1489_1_62 b → @Eq.{1} Int b c → @LE.le.{0} Int inst ec97860_1489_1_62 c :=
  @le_of_le_of_eq.{0} Int ec97860_1489_1_62

@[reducible] noncomputable def ec97860_1489_1_108 :
    Int → Int → Int :=
  @HAdd.hAdd.{0, 0, 0} Int Int Int (@instHAdd.{0} Int Int.instAdd)

theorem ec97860_1489_1_110 :
    @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_74) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec97860_1489_1_74)))))) :=
  @Nat.cast_zero.{0} Real ec97860_1489_1_74

@[reducible] noncomputable def ec97860_1489_1_113 :
    Real → Real → Real :=
  ec97860_1489_1_56 (@instHAdd.{0} Real Real.instAdd)

@[reducible] noncomputable def ec97860_1489_1_116 :
    Lean.Omega.LinearCombo → Lean.Omega.LinearCombo → Lean.Omega.LinearCombo :=
  @HSub.hSub.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHSub.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instSub)

@[reducible] noncomputable def ec97860_1489_1_121 :
    Option.{0} Int :=
  @Option.some.{0} Int ec97860_1489_1_68

theorem ec97860_1489_1_122 :
    ∀ {a : Real} {n : Nat}, @Eq.{1} Real (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_74) n) a → @Mathlib.Meta.NormNum.IsNat.{0} Real ec97860_1489_1_74 a n :=
  @Mathlib.Meta.NormNum.isNat_ofNat.{0} Real ec97860_1489_1_74

@[reducible] noncomputable def ec97860_1489_1_123 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))

@[reducible] noncomputable def ec97860_1489_1_124 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

@[reducible] noncomputable def ec97860_1489_1_128 :
    Int → Int → Int :=
  @HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub)

@[reducible] noncomputable def ec97860_1489_1_130 :
    Int → Real :=
  @Int.rawCast.{0} Real ec97860_1489_1_103

theorem ec97860_1489_1_132 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec97860_1489_1_103)) a n → @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 a (Int.ofNat n) :=
  @Mathlib.Meta.NormNum.IsNat.to_isInt.{0} Real ec97860_1489_1_103

@[reducible] noncomputable def ec97860_1489_1_133 :
    Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec97860_1489_1_68 (@List.nil.{0} Int)

@[reducible] noncomputable def ec97860_1489_1_136 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.some.{0} Int ec97860_1489_1_90)

@[reducible] noncomputable def ec97860_1489_1_147 :
    Int :=
  ec97860_1489_1_42 ec97860_1489_1_85

theorem ec97860_1489_1_148 :
    ∀ (n : Int), @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 (@Int.rawCast.{0} Real ec97860_1489_1_103 n) n :=
  @Mathlib.Meta.NormNum.IsInt.of_raw.{0} Real ec97860_1489_1_103

@[reducible] noncomputable def ec97860_1489_1_149 :
    Int :=
  ec97860_1489_1_42 ec97860_1489_1_69

@[reducible] noncomputable def ec97860_1489_1_150 :
    Lean.Omega.UpperBound → Lean.Omega.Constraint :=
  Lean.Omega.Constraint.mk (@Option.some.{0} Int ec97860_1489_1_62)

theorem ec97860_1489_1_151 :
    ∀ {a : Real} {n : Nat}, @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 a (Int.ofNat n) → @Mathlib.Meta.NormNum.IsNat.{0} Real (@AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real ec97860_1489_1_103)) a n :=
  @Mathlib.Meta.NormNum.IsInt.to_isNat.{0} Real ec97860_1489_1_103

@[reducible] noncomputable def ec97860_1489_1_152 :
    Real → Real :=
  ec97860_1489_1_19 ec97860_1489_1_79

@[reducible] noncomputable def ec97860_1489_1_156 :
    Int :=
  ec97860_1489_1_42 ec97860_1489_1_84

@[reducible] noncomputable def ec97860_1489_1_158 :
    Lean.Omega.LinearCombo :=
  ec97860_1489_1_102 (@List.nil.{0} Int)

@[reducible] noncomputable def ec97860_1489_1_159 :
    Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk (@OfNat.ofNat.{0} Int (nat_lit 101) (@instOfNat (nat_lit 101))) (@List.nil.{0} Int)

@[reducible] noncomputable def ec97860_1489_1_171 :
    PartialOrder.{0} Real :=
  @SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))

@[reducible] noncomputable def ec97860_1489_1_172 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_152 n

@[reducible] noncomputable def ec97860_1489_1_174 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_113 n c

@[reducible] noncomputable def ec97860_1489_1_175 :
    NatCast.{0} Real :=
  @AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_123

@[reducible] noncomputable def ec97860_1489_1_179 :
    List.{0} Int :=
  @List.cons.{0} Int ec97860_1489_1_77 (@List.nil.{0} Int)

@[reducible] noncomputable def ec97860_1489_1_180 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real ec97860_1489_1_13))

@[reducible] noncomputable def ec97860_1489_1_198 :
    Real :=
  ec97860_1489_1_130 (Int.negOfNat (nat_lit 10))

@[reducible] noncomputable def ec97860_1489_1_199 :
    Real :=
  ec97860_1489_1_130 (Int.negOfNat (nat_lit 1))

@[reducible] noncomputable def ec97860_1489_1_200 :
    Real :=
  ec97860_1489_1_7 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real Real.semiring)))

theorem ec97860_1489_1_203 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 (@Int.rawCast.{0} Real ec97860_1489_1_103 (Int.negOfNat (nat_lit 1))) (Int.negOfNat (nat_lit 1)) :=
  ec97860_1489_1_148 (Int.negOfNat (nat_lit 1))

theorem ec97860_1489_1_213 :
    ∀ (n : Nat), @Mathlib.Meta.NormNum.IsNat.{0} Real ec97860_1489_1_180 (@Nat.rawCast.{0} Real ec97860_1489_1_180 n) n :=
  @Mathlib.Meta.NormNum.IsNat.of_raw.{0} Real ec97860_1489_1_180

@[reducible] noncomputable def ec97860_1489_1_233 :
    Real → Real → Real :=
  ec97860_1489_1_56 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec97860_1489_1_43))

@[reducible] noncomputable def ec97860_1489_1_237 :
    Real → Real → Real :=
  ec97860_1489_1_56 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real Real.instAddMonoid)))

@[reducible] noncomputable def ec97860_1489_1_247 :
    Nat → Real :=
  @Nat.rawCast.{0} Real ec97860_1489_1_180

@[reducible] noncomputable def ec97860_1489_1_249 :
    Real :=
  ec97860_1489_1_247 (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_250 :
    Real :=
  ec97860_1489_1_7 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec97860_1489_1_13)))

@[reducible] noncomputable def ec97860_1489_1_251 :
    Nat :=
  @Nat.rawCast.{0} Nat (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Nat (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Nat (@Semiring.toNonAssocSemiring.{0} Nat (@CommSemiring.toSemiring.{0} Nat Nat.instCommSemiring)))) (nat_lit 1)

@[reducible] noncomputable def ec97860_1489_1_252 :
    Real :=
  ec97860_1489_1_7 (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real ec97860_1489_1_25)))

@[reducible] noncomputable def ec97860_1489_1_253 :
    Real :=
  ec97860_1489_1_247 (nat_lit 10)

@[reducible] noncomputable def ec97860_1489_1_256 :
    List.{0} Int :=
  @List.cons.{0} Int (ec97860_1489_1_11 ec97860_1489_1_77) (@List.nil.{0} Int)

@[reducible] noncomputable def ec97860_1489_1_267 :
    Real → Real → Real :=
  ec97860_1489_1_50 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec97860_1489_1_89))

@[reducible] noncomputable def ec97860_1489_1_269 :
    Nat → Nat :=
  fun (t : Nat) ↦ ec97860_1489_1_124 t ec97860_1489_1_85

@[reducible] noncomputable def ec97860_1489_1_287 :
    Real → Real → Real :=
  ec97860_1489_1_56 (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real ec97860_1489_1_89))

@[reducible] noncomputable def ec97860_1489_1_291 :
    Real :=
  ec97860_1489_1_29 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec97860_1489_1_123))

theorem ec97860_1489_1_292 :
    @Eq.{1} Nat ec97860_1489_1_251 ec97860_1489_1_251 :=
  @rfl.{1} Nat ec97860_1489_1_251

theorem ec97860_1489_1_293 :
    ∀ {b c : Real} (a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec97860_1489_1_250 b) c → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec97860_1489_1_250) b) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ c) :=
  @Mathlib.Tactic.Ring.Common.add_pf_add_lt.{0} Real Real.instCommSemiring ec97860_1489_1_250

@[reducible] noncomputable def ec97860_1489_1_299 :
    Real → Real → Real :=
  @HSub.hSub.{0, 0, 0} Real Real Real (@instHSub.{0} Real (@SubNegMonoid.toSub.{0} Real (@AddGroup.toSubNegMonoid.{0} Real (@AddGroupWithOne.toAddGroup.{0} Real ec97860_1489_1_46))))

@[reducible] noncomputable def ec97860_1489_1_305 :
    Lean.Omega.LinearCombo :=
  Lean.Omega.LinearCombo.mk ec97860_1489_1_62 ec97860_1489_1_179

@[reducible] noncomputable def ec97860_1489_1_311 :
    Lean.Omega.Constraint :=
  ec97860_1489_1_136 ec97860_1489_1_121

@[reducible] noncomputable def ec97860_1489_1_313 :
    Lean.Omega.LinearCombo :=
  ec97860_1489_1_102 ec97860_1489_1_179

@[reducible] noncomputable def ec97860_1489_1_316 :
    Real → Nat → Real :=
  ec97860_1489_1_57 (ec97860_1489_1_44 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real (@Semiring.toMonoid.{0} Real ec97860_1489_1_13))))

@[reducible] noncomputable def ec97860_1489_1_319 :
    Bool :=
  Lean.Omega.Constraint.isImpossible ec97860_1489_1_311

theorem ec97860_1489_1_327 :
    @LE.le.{0} (Real → Real) (@Preorder.toLE.{0} (Real → Real) (@Pi.preorder.{0, 0} Real (fun (a : Real) ↦ Real) fun (i : Real) ↦ Real.instPreorder)) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_72) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_79) :=
  @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.tower_mono ec97860_1489_1_72 ec97860_1489_1_79 (Nat.zero_le ec97860_1489_1_79)

@[reducible] noncomputable def ec97860_1489_1_328 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_152 (ec97860_1489_1_174 n c)

@[reducible] noncomputable def ec97860_1489_1_330 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_19 ec97860_1489_1_85 (ec97860_1489_1_174 n c)

theorem ec97860_1489_1_335 :
    @Eq.{1} Real (ec97860_1489_1_24 (ec97860_1489_1_48 (@AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_74) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) (ec97860_1489_1_24 (ec97860_1489_1_48 (@AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_74) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8)))) :=
  @Eq.refl.{1} Real (ec97860_1489_1_24 (ec97860_1489_1_48 (@AddMonoidWithOne.toNatCast.{0} Real ec97860_1489_1_74) (Mathlib.Meta.NormNum.instAtLeastTwo (nat_lit 8))))

theorem ec97860_1489_1_336 :
    @Eq.{1} (Real → Real → Real) ec97860_1489_1_287 ec97860_1489_1_287 :=
  ec97860_1489_1_53 ec97860_1489_1_287

@[reducible] noncomputable def ec97860_1489_1_338 :
    Real → Nat :=
  fun (n : Real) ↦ ec97860_1489_1_32 Real.partialOrder ec97860_1489_1_71 (ec97860_1489_1_172 n)

@[reducible] noncomputable def ec97860_1489_1_340 :
    Real → Real → Real :=
  fun (n c : Real) ↦ Real.exp (ec97860_1489_1_328 n c)

@[reducible] noncomputable def ec97860_1489_1_342 :
    Decidable (@Eq.{1} Bool ec97860_1489_1_319 Bool.true) :=
  instDecidableEqBool ec97860_1489_1_319 Bool.true

theorem ec97860_1489_1_343 :
    ∀ (n : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_72 n) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_79 n) :=
  fun (n : Real) ↦ ec97860_1489_1_327 n

@[reducible] noncomputable def ec97860_1489_1_344 :
    Real → Real → Real :=
  ec97860_1489_1_50 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec97860_1489_1_103))))

@[reducible] noncomputable def ec97860_1489_1_354 :
    Real :=
  ec97860_1489_1_24 (ec97860_1489_1_48 Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec97860_1489_1_85)))

@[reducible] noncomputable def ec97860_1489_1_357 :
    Real → Real → Real :=
  fun (n c : Real) ↦ Real.exp (ec97860_1489_1_340 n c)

@[reducible] noncomputable def ec97860_1489_1_363 :
    Real → Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real (@Ring.toAddCommGroup.{0} Real ec97860_1489_1_103))))))

@[reducible] noncomputable def ec97860_1489_1_366 :
    Int :=
  ec97860_1489_1_108 ec97860_1489_1_149 ec97860_1489_1_77

theorem ec97860_1489_1_368 :
    ∀ {a b : Real} {a' b' c : Int}, @Eq.{1} (Real → Real → Real) ec97860_1489_1_287 (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@Ring.toSemiring.{0} Real ec97860_1489_1_103))))) → @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 a a' → @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 b b' → @Eq.{1} Int (Int.add a' b') c → @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 (ec97860_1489_1_287 a b) c :=
  @Mathlib.Meta.NormNum.isInt_add.{0} Real ec97860_1489_1_103 ec97860_1489_1_287

@[reducible] noncomputable def ec97860_1489_1_373 :
    Real → Real → Nat → Real :=
  fun (n c : Real) (t : Nat) ↦ ec97860_1489_1_54 t (ec97860_1489_1_330 n c)

@[reducible] noncomputable def ec97860_1489_1_374 :
    Real → Real :=
  fun (n : Real) ↦ @Nat.cast.{0} Real Real.instNatCast (ec97860_1489_1_338 n)

theorem ec97860_1489_1_375 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec97860_1489_1_74 ec97860_1489_1_95 (nat_lit 0) :=
  @ec97860_1489_1_122 ec97860_1489_1_95 (nat_lit 0) ec97860_1489_1_110

@[reducible] noncomputable def ec97860_1489_1_378 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_113 (ec97860_1489_1_172 n) ec97860_1489_1_91

@[reducible] noncomputable def ec97860_1489_1_386 :
    Real → Real :=
  ec97860_1489_1_287 ec97860_1489_1_198

@[reducible] noncomputable def ec97860_1489_1_387 :
    Real → Real :=
  ec97860_1489_1_287 ec97860_1489_1_199

@[reducible] noncomputable def ec97860_1489_1_395 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_299 n (ec97860_1489_1_172 n)

@[reducible] noncomputable def ec97860_1489_1_401 :
    Real → Real → Nat → Real :=
  fun (n c : Real) (t : Nat) ↦ ec97860_1489_1_19 (ec97860_1489_1_269 t) (ec97860_1489_1_174 n c)

@[reducible] noncomputable def ec97860_1489_1_403 :
    Real → Real :=
  ec97860_1489_1_287 ec97860_1489_1_253

@[reducible] noncomputable def ec97860_1489_1_405 :
    Real → Real :=
  ec97860_1489_1_287 ec97860_1489_1_249

theorem ec97860_1489_1_410 :
    ∀ (n c : Real), @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_72 (ec97860_1489_1_174 n c)) (@Nat.iterate.{1} Real Real.exp ec97860_1489_1_79 (ec97860_1489_1_174 n c)) :=
  fun (n c : Real) ↦ ec97860_1489_1_327 (ec97860_1489_1_174 n c)

theorem ec97860_1489_1_413 :
    ∀ (f : Real → Prop), @Eq.{1} Real ec97860_1489_1_249 ec97860_1489_1_249 → @Eq.{1} Prop (f ec97860_1489_1_249) (f ec97860_1489_1_249) :=
  @ec97860_1489_1_17 ec97860_1489_1_249 ec97860_1489_1_249

@[reducible] noncomputable def ec97860_1489_1_418 :
    Real → Real → Nat → Real :=
  fun (n c : Real) (t : Nat) ↦ ec97860_1489_1_19 (ec97860_1489_1_269 t) (ec97860_1489_1_174 n c)

@[reducible] noncomputable def ec97860_1489_1_419 :
    Real :=
  @Neg.neg.{0} Real (@NegZeroClass.toNeg.{0} Real (@SubNegZeroMonoid.toNegZeroClass.{0} Real (@SubtractionMonoid.toSubNegZeroMonoid.{0} Real (@SubtractionCommMonoid.toSubtractionMonoid.{0} Real (@AddCommGroup.toDivisionAddCommMonoid.{0} Real Real.instAddCommGroup))))) ec97860_1489_1_291

theorem ec97860_1489_1_466 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 ec97860_1489_1_253 (Int.ofNat (nat_lit 10)) :=
  @ec97860_1489_1_132 ec97860_1489_1_253 (nat_lit 10) (ec97860_1489_1_213 (nat_lit 10))

theorem ec97860_1489_1_467 :
    @Mathlib.Meta.NormNum.IsInt.{0} Real ec97860_1489_1_103 ec97860_1489_1_249 (Int.ofNat (nat_lit 1)) :=
  @ec97860_1489_1_132 ec97860_1489_1_249 (nat_lit 1) (ec97860_1489_1_213 (nat_lit 1))

@[reducible] noncomputable def ec97860_1489_1_473 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_299 (ec97860_1489_1_172 n) ec97860_1489_1_200

@[reducible] noncomputable def ec97860_1489_1_482 :
    Real :=
  ec97860_1489_1_386 ec97860_1489_1_250

@[reducible] noncomputable def ec97860_1489_1_483 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_299 ec97860_1489_1_354 n

@[reducible] noncomputable def ec97860_1489_1_485 :
    Real :=
  ec97860_1489_1_387 ec97860_1489_1_250

@[reducible] noncomputable def ec97860_1489_1_494 :
    Real :=
  ec97860_1489_1_403 ec97860_1489_1_250

theorem ec97860_1489_1_501 :
    @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec97860_1489_1_482 (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) ec97860_1489_1_482 :=
  ec97860_1489_1_18 ec97860_1489_1_482

@[reducible] noncomputable def ec97860_1489_1_503 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_57 (ec97860_1489_1_44 (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_1489_1_374 n) ec97860_1489_1_82

theorem ec97860_1489_1_510 :
    @Eq.{1} Real ec97860_1489_1_249 ec97860_1489_1_249 :=
  @Eq.symm.{1} Real ec97860_1489_1_249 ec97860_1489_1_249 (@rfl.{1} Real ec97860_1489_1_249)

@[reducible] noncomputable def ec97860_1489_1_518 :
    Real :=
  ec97860_1489_1_24 (ec97860_1489_1_48 ec97860_1489_1_175 (@Nat.instAtLeastTwoHAddOfNat (ec97860_1489_1_124 (nat_lit 8) ec97860_1489_1_87) (@instNeZeroNatHAdd_1 (nat_lit 8) ec97860_1489_1_87 ec97860_1489_1_92)))

@[reducible] noncomputable def ec97860_1489_1_520 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_267 (ec97860_1489_1_316 n ec97860_1489_1_251)

theorem ec97860_1489_1_531 :
    @Mathlib.Meta.NormNum.IsNat.{0} Real ec97860_1489_1_74 ec97860_1489_1_354 (nat_lit 10) :=
  @ec97860_1489_1_122 ec97860_1489_1_354 (nat_lit 10) ec97860_1489_1_335

@[reducible] noncomputable def ec97860_1489_1_540 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_113 (ec97860_1489_1_503 n) c

@[reducible] noncomputable def ec97860_1489_1_560 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_267 (ec97860_1489_1_316 (ec97860_1489_1_172 n) ec97860_1489_1_251)

@[reducible] noncomputable def ec97860_1489_1_561 :
    Real → Real → Nat → Real :=
  fun (n c : Real) (t : Nat) ↦ ec97860_1489_1_54 t (ec97860_1489_1_540 n c)

@[reducible] noncomputable def ec97860_1489_1_566 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_520 n ec97860_1489_1_199

@[reducible] noncomputable def ec97860_1489_1_575 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_520 n ec97860_1489_1_249

@[reducible] noncomputable def ec97860_1489_1_628 :
    Real :=
  ec97860_1489_1_50 (@instHMul.{0} Real (@Distrib.toMul.{0} Real (@instDistribOfSemiring.{0} Real ec97860_1489_1_25))) ec97860_1489_1_354 ec97860_1489_1_419

@[reducible] noncomputable def ec97860_1489_1_630 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_560 n ec97860_1489_1_199

@[reducible] noncomputable def ec97860_1489_1_632 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_560 n ec97860_1489_1_249

@[reducible] noncomputable def ec97860_1489_1_657 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_287 (ec97860_1489_1_630 n)

@[reducible] noncomputable def ec97860_1489_1_660 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_287 (ec97860_1489_1_632 n)

@[reducible] noncomputable def ec97860_1489_1_663 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_287 (ec97860_1489_1_566 n) ec97860_1489_1_250

@[reducible] noncomputable def ec97860_1489_1_665 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_287 (ec97860_1489_1_575 n) ec97860_1489_1_250

theorem ec97860_1489_1_668 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring))))) (ec97860_1489_1_663 n)) (ec97860_1489_1_663 n) :=
  fun (n : Real) ↦ ec97860_1489_1_22 (ec97860_1489_1_663 n)

@[reducible] noncomputable def ec97860_1489_1_670 :
    Real :=
  ec97860_1489_1_50 (@instHMul.{0} Real (@Distrib.toMul.{0} Real ec97860_1489_1_43)) ec97860_1489_1_518 ec97860_1489_1_419

@[reducible] noncomputable def ec97860_1489_1_681 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_660 n ec97860_1489_1_250

@[reducible] noncomputable def ec97860_1489_1_711 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_403 (ec97860_1489_1_663 n)

@[reducible] noncomputable def ec97860_1489_1_715 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_233 ec97860_1489_1_628 (ec97860_1489_1_473 n)

@[reducible] noncomputable def ec97860_1489_1_719 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_386 (ec97860_1489_1_681 n)

@[reducible] noncomputable def ec97860_1489_1_738 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_237 ec97860_1489_1_670 (ec97860_1489_1_473 n)

theorem ec97860_1489_1_747 :
    @Eq.{1} Real (ec97860_1489_1_363 ec97860_1489_1_249) (@Int.rawCast.{0} Real ec97860_1489_1_103 (Int.negOfNat (nat_lit 1))) :=
  @Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec97860_1489_1_363 ec97860_1489_1_249) (Int.negOfNat (nat_lit 1)) ec97860_1489_1_103 (@Mathlib.Meta.NormNum.isInt_neg.{0} Real ec97860_1489_1_103 ec97860_1489_1_363 ec97860_1489_1_249 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (@Eq.refl.{1} (Real → Real) ec97860_1489_1_363) ec97860_1489_1_467 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 1))))

@[reducible] noncomputable def ec97860_1489_1_749 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_657 n (ec97860_1489_1_665 n)

@[reducible] noncomputable def ec97860_1489_1_751 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_660 n (ec97860_1489_1_663 n)

theorem ec97860_1489_1_758 :
    ∀ (n a₁ : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) ec97860_1489_1_250 (ec97860_1489_1_663 n)) (ec97860_1489_1_663 n) → @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ ec97860_1489_1_250) (ec97860_1489_1_663 n)) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) a₁ (ec97860_1489_1_663 n)) :=
  fun (n : Real) ↦ @ec97860_1489_1_293 (ec97860_1489_1_663 n) (ec97860_1489_1_663 n)

@[reducible] noncomputable def ec97860_1489_1_759 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_237 (ec97860_1489_1_738 n) (ec97860_1489_1_483 n)

@[reducible] noncomputable def ec97860_1489_1_769 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_1489_1_237 (ec97860_1489_1_759 n) (ec97860_1489_1_395 n)

theorem ec97860_1489_1_838 :
    ∀ (n : Real), @Eq.{1} Real n (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec97860_1489_1_575 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @ec97860_1489_1_40 (ec97860_1489_1_575 n) n ec97860_1489_1_251 ec97860_1489_1_292 (@Eq.mpr.{0} (@Eq.{1} Real (ec97860_1489_1_575 n) (ec97860_1489_1_575 n)) (@Eq.{1} Real (ec97860_1489_1_575 n) (ec97860_1489_1_575 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec97860_1489_1_575 n) (ec97860_1489_1_575 n)) (@Eq.{1} Real (ec97860_1489_1_575 n) (ec97860_1489_1_575 n))) (ec97860_1489_1_413 (fun (_a : Real) ↦ @Eq.{1} Real (ec97860_1489_1_575 n) (ec97860_1489_1_520 n _a)) ec97860_1489_1_510)) (@Eq.refl.{1} Real (ec97860_1489_1_575 n)))

theorem ec97860_1489_1_841 :
    ∀ (n : Real), @Eq.{1} Real (ec97860_1489_1_172 n) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec97860_1489_1_632 n) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))))) :=
  fun (n : Real) ↦ @ec97860_1489_1_40 (ec97860_1489_1_632 n) (ec97860_1489_1_172 n) ec97860_1489_1_251 ec97860_1489_1_292 (@Eq.mpr.{0} (@Eq.{1} Real (ec97860_1489_1_632 n) (ec97860_1489_1_632 n)) (@Eq.{1} Real (ec97860_1489_1_632 n) (ec97860_1489_1_632 n)) (@id.{0} (@Eq.{1} Prop (@Eq.{1} Real (ec97860_1489_1_632 n) (ec97860_1489_1_632 n)) (@Eq.{1} Real (ec97860_1489_1_632 n) (ec97860_1489_1_632 n))) (ec97860_1489_1_413 (fun (_a : Real) ↦ @Eq.{1} Real (ec97860_1489_1_632 n) (ec97860_1489_1_560 n _a)) ec97860_1489_1_510)) (@Eq.refl.{1} Real (ec97860_1489_1_632 n)))

theorem ec97860_1489_1_891 :
    ∀ (n : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real Real.instCommSemiring)))) (ec97860_1489_1_759 n) (ec97860_1489_1_395 n)) ec97860_1489_1_250 :=
  fun (n : Real) ↦ @ec97860_1489_1_16 (ec97860_1489_1_759 n) (ec97860_1489_1_751 n) (ec97860_1489_1_395 n) (ec97860_1489_1_749 n) ec97860_1489_1_250 (@ec97860_1489_1_16 (ec97860_1489_1_738 n) (ec97860_1489_1_719 n) (ec97860_1489_1_483 n) (ec97860_1489_1_711 n) (ec97860_1489_1_751 n) (@ec97860_1489_1_16 ec97860_1489_1_670 ec97860_1489_1_482 (ec97860_1489_1_473 n) (ec97860_1489_1_681 n) (ec97860_1489_1_719 n) (@Mathlib.Tactic.Ring.Common.mul_congr.{0} Real Real.instCommSemiring ec97860_1489_1_518 ec97860_1489_1_494 ec97860_1489_1_419 ec97860_1489_1_485 ec97860_1489_1_482 (@ec97860_1489_1_5 ec97860_1489_1_518 (nat_lit 10) (@ec97860_1489_1_122 ec97860_1489_1_518 (nat_lit 10) ec97860_1489_1_335)) (@Mathlib.Tactic.Ring.Common.neg_congr.{0} Real Real.commRing ec97860_1489_1_291 (ec97860_1489_1_405 ec97860_1489_1_250) ec97860_1489_1_485 (@ec97860_1489_1_5 ec97860_1489_1_291 (nat_lit 1) (@ec97860_1489_1_122 ec97860_1489_1_291 (nat_lit 1) (@Nat.cast_one.{0} Real ec97860_1489_1_74))) (@ec97860_1489_1_41 ec97860_1489_1_249 ec97860_1489_1_250 ec97860_1489_1_199 ec97860_1489_1_250 ec97860_1489_1_747 ec97860_1489_1_33)) (@Mathlib.Tactic.Ring.Common.add_mul.{0} Real Real.instCommSemiring ec97860_1489_1_253 ec97860_1489_1_250 ec97860_1489_1_485 ec97860_1489_1_482 ec97860_1489_1_250 ec97860_1489_1_482 (@Mathlib.Tactic.Ring.Common.mul_add.{0} Real Real.instCommSemiring ec97860_1489_1_253 ec97860_1489_1_199 ec97860_1489_1_250 ec97860_1489_1_198 ec97860_1489_1_250 ec97860_1489_1_482 (@Mathlib.Meta.NormNum.IsInt.to_raw_eq.{0} Real (ec97860_1489_1_267 ec97860_1489_1_253 ec97860_1489_1_199) (Int.negOfNat (nat_lit 10)) ec97860_1489_1_103 (@Mathlib.Meta.NormNum.isInt_mul.{0} Real ec97860_1489_1_103 ec97860_1489_1_344 ec97860_1489_1_253 ec97860_1489_1_199 (Int.ofNat (nat_lit 10)) (Int.negOfNat (nat_lit 1)) (Int.negOfNat (nat_lit 10)) (ec97860_1489_1_53 ec97860_1489_1_344) ec97860_1489_1_466 ec97860_1489_1_203 (@Eq.refl.{1} Int (Int.negOfNat (nat_lit 10))))) (@Mathlib.Tactic.Ring.Common.mul_zero.{0} Real Real.instCommSemiring ec97860_1489_1_253) ec97860_1489_1_501) (@Mathlib.Tactic.Ring.Common.zero_mul.{0} Real Real.instCommSemiring ec97860_1489_1_485) ec97860_1489_1_501)) (@ec97860_1489_1_12 (ec97860_1489_1_172 n) (ec97860_1489_1_681 n) ec97860_1489_1_200 ec97860_1489_1_250 (ec97860_1489_1_681 n) (ec97860_1489_1_841 n) (@ec97860_1489_1_14 ec97860_1489_1_200 (@ec97860_1489_1_122 ec97860_1489_1_200 (nat_lit 0) ec97860_1489_1_110)) (@ec97860_1489_1_10 (ec97860_1489_1_681 n) ec97860_1489_1_250 ec97860_1489_1_250 (ec97860_1489_1_681 n) ec97860_1489_1_33 (ec97860_1489_1_18 (ec97860_1489_1_681 n)))) (@ec97860_1489_1_293 (ec97860_1489_1_681 n) (ec97860_1489_1_681 n) ec97860_1489_1_198 (ec97860_1489_1_22 (ec97860_1489_1_681 n)))) (@ec97860_1489_1_12 ec97860_1489_1_354 ec97860_1489_1_494 n (ec97860_1489_1_665 n) (ec97860_1489_1_711 n) (@ec97860_1489_1_5 ec97860_1489_1_354 (nat_lit 10) ec97860_1489_1_531) (ec97860_1489_1_838 n) (@ec97860_1489_1_10 ec97860_1489_1_494 (ec97860_1489_1_665 n) (ec97860_1489_1_663 n) (ec97860_1489_1_711 n) (@ec97860_1489_1_41 (ec97860_1489_1_575 n) ec97860_1489_1_250 (ec97860_1489_1_566 n) ec97860_1489_1_250 (@ec97860_1489_1_8 n ec97860_1489_1_251 ec97860_1489_1_249 ec97860_1489_1_199 ec97860_1489_1_747) ec97860_1489_1_33) (ec97860_1489_1_758 n ec97860_1489_1_253 (ec97860_1489_1_668 n)))) (@ec97860_1489_1_6 ec97860_1489_1_198 (ec97860_1489_1_681 n) ec97860_1489_1_253 (ec97860_1489_1_663 n) (ec97860_1489_1_751 n) (@ec97860_1489_1_151 (ec97860_1489_1_386 ec97860_1489_1_253) (nat_lit 0) (@ec97860_1489_1_368 ec97860_1489_1_198 ec97860_1489_1_253 (Int.negOfNat (nat_lit 10)) (Int.ofNat (nat_lit 10)) (Int.ofNat (nat_lit 0)) ec97860_1489_1_336 (ec97860_1489_1_148 (Int.negOfNat (nat_lit 10))) ec97860_1489_1_466 ec97860_1489_1_58)) (ec97860_1489_1_758 n (ec97860_1489_1_632 n) (ec97860_1489_1_668 n)))) (@ec97860_1489_1_12 n (ec97860_1489_1_665 n) (ec97860_1489_1_172 n) (ec97860_1489_1_681 n) (ec97860_1489_1_749 n) (ec97860_1489_1_838 n) (ec97860_1489_1_841 n) (@ec97860_1489_1_10 (ec97860_1489_1_665 n) (ec97860_1489_1_681 n) (ec97860_1489_1_657 n ec97860_1489_1_250) (ec97860_1489_1_749 n) (@ec97860_1489_1_41 (ec97860_1489_1_632 n) ec97860_1489_1_250 (ec97860_1489_1_630 n) ec97860_1489_1_250 (@ec97860_1489_1_8 (ec97860_1489_1_172 n) ec97860_1489_1_251 ec97860_1489_1_249 ec97860_1489_1_199 ec97860_1489_1_747) ec97860_1489_1_33) (@Mathlib.Tactic.Ring.Common.add_pf_add_gt.{0} Real Real.instCommSemiring (ec97860_1489_1_665 n) ec97860_1489_1_250 (ec97860_1489_1_665 n) (ec97860_1489_1_630 n) (ec97860_1489_1_18 (ec97860_1489_1_665 n))))) (@ec97860_1489_1_6 (ec97860_1489_1_632 n) (ec97860_1489_1_663 n) (ec97860_1489_1_630 n) (ec97860_1489_1_665 n) ec97860_1489_1_250 (@ec97860_1489_1_37 ec97860_1489_1_249 ec97860_1489_1_199 (ec97860_1489_1_172 n) ec97860_1489_1_251 (@ec97860_1489_1_151 (ec97860_1489_1_405 ec97860_1489_1_199) (nat_lit 0) (@ec97860_1489_1_368 ec97860_1489_1_249 ec97860_1489_1_199 (Int.ofNat (nat_lit 1)) (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec97860_1489_1_336 ec97860_1489_1_467 ec97860_1489_1_203 ec97860_1489_1_58))) (@ec97860_1489_1_6 (ec97860_1489_1_566 n) ec97860_1489_1_250 (ec97860_1489_1_575 n) ec97860_1489_1_250 ec97860_1489_1_250 (@ec97860_1489_1_37 ec97860_1489_1_199 ec97860_1489_1_249 n ec97860_1489_1_251 (@ec97860_1489_1_151 (ec97860_1489_1_387 ec97860_1489_1_249) (nat_lit 0) (@ec97860_1489_1_368 ec97860_1489_1_199 ec97860_1489_1_249 (Int.negOfNat (nat_lit 1)) (Int.ofNat (nat_lit 1)) (Int.ofNat (nat_lit 0)) ec97860_1489_1_336 ec97860_1489_1_203 ec97860_1489_1_467 ec97860_1489_1_58))) (ec97860_1489_1_22 ec97860_1489_1_250)))

theorem ec97860_1489_1_893 :
    ∀ (n : Real), @Eq.{1} Real ec97860_1489_1_95 ec97860_1489_1_250 → @Eq.{1} Real (ec97860_1489_1_769 n) ec97860_1489_1_95 :=
  fun (n : Real) ↦ @Mathlib.Tactic.Ring.of_eq.{1} Real (ec97860_1489_1_769 n) ec97860_1489_1_95 ec97860_1489_1_250 (ec97860_1489_1_891 n)

theorem ec97860_1489_1_895 :
    ∀ (n : Real), @Eq.{1} Real (ec97860_1489_1_769 n) ec97860_1489_1_95 :=
  fun (n : Real) ↦ ec97860_1489_1_893 n (@ec97860_1489_1_14 ec97860_1489_1_95 ec97860_1489_1_375)

theorem ec97860_1489_1_898 :
    ∀ (n : Real), @Eq.{1} Prop (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec97860_1489_1_769 n) ec97860_1489_1_252) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec97860_1489_1_95 ec97860_1489_1_252) :=
  fun (n : Real) ↦ @ec97860_1489_1_17 (ec97860_1489_1_769 n) ec97860_1489_1_95 (fun (_a : Real) ↦ @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) _a ec97860_1489_1_252) (ec97860_1489_1_895 n)

theorem ec97860_1489_1_908 :
    ∀ (n : Real), @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec97860_1489_1_769 n) ec97860_1489_1_252 → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec97860_1489_1_95 ec97860_1489_1_252 :=
  fun (n : Real) ↦ @Eq.mp.{0} (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) (ec97860_1489_1_769 n) ec97860_1489_1_252) (@LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real Real.partialOrder)) ec97860_1489_1_95 ec97860_1489_1_252) (ec97860_1489_1_898 n)

theorem ec97860_1489_1_913 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec97860_1489_1_172 n) ec97860_1489_1_200 → False :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) (a : @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) (ec97860_1489_1_172 n) ec97860_1489_1_200) ↦ @Mathlib.Tactic.Linarith.lt_irrefl.{0} Real Real.instPreorder ec97860_1489_1_95 (ec97860_1489_1_908 n (@ec97860_1489_1_78 (ec97860_1489_1_233 (ec97860_1489_1_715 n) (ec97860_1489_1_483 n)) (ec97860_1489_1_395 n) ec97860_1489_1_252 (@ec97860_1489_1_78 (ec97860_1489_1_715 n) (ec97860_1489_1_483 n) ec97860_1489_1_252 (@Mathlib.Tactic.Linarith.add_neg.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing ec97860_1489_1_628 (ec97860_1489_1_473 n) (@Mathlib.Tactic.Linarith.mul_neg.{0} Real Real.instRing Real.partialOrder Real.instIsStrictOrderedRing ec97860_1489_1_419 ec97860_1489_1_354 (@neg_neg_of_pos.{0} Real Real.instAddCommGroup Real.partialOrder Real.instIsOrderedAddMonoid ec97860_1489_1_291 (@Mathlib.Tactic.Linarith.zero_lt_one.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing)) (@Mathlib.Meta.NormNum.isNat_lt_true.{0} Real Real.semiring Real.partialOrder Real.instIsOrderedRing (@FloorSemiring.instCharZero.{0} Real ec97860_1489_1_25 Real.partialOrder ec97860_1489_1_71) ec97860_1489_1_95 ec97860_1489_1_354 (nat_lit 0) (nat_lit 10) ec97860_1489_1_375 ec97860_1489_1_531 (@Eq.refl.{1} Bool Bool.false))) (@Mathlib.Tactic.Linarith.sub_neg_of_lt.{0} Real Real.instRing Real.partialOrder Real.instIsOrderedRing (ec97860_1489_1_172 n) ec97860_1489_1_200 a)) (@ec97860_1489_1_73 ec97860_1489_1_354 n hn)) (@ec97860_1489_1_73 n (ec97860_1489_1_172 n) (ec97860_1489_1_343 n))))

theorem ec97860_1489_1_914 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real (@LinearOrder.toPartialOrder.{0} Real Real.linearOrder))) ec97860_1489_1_200 (ec97860_1489_1_172 n) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @le_of_not_gt.{0} Real Real.linearOrder ec97860_1489_1_200 (ec97860_1489_1_172 n) (ec97860_1489_1_913 n hn)

theorem ec97860_1489_1_916 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LT.lt.{0} Real (@Preorder.toLT.{0} Real (@PartialOrder.toPreorder.{0} Real (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))))) (@Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring)))) (@Nat.ceil.{0} Real Real.semiring (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) ec97860_1489_1_71 (ec97860_1489_1_172 n))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@Distrib.toAdd.{0} Real (@instDistribOfSemiring.{0} Real Real.semiring))) (ec97860_1489_1_172 n) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real (@AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real (@NonAssocSemiring.toAddCommMonoidWithOne.{0} Real (@Semiring.toNonAssocSemiring.{0} Real Real.semiring))))))) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @Nat.ceil_lt_add_one.{0} Real Real.semiring Real.linearOrder ec97860_1489_1_71 (ec97860_1489_1_172 n) Real.instIsStrictOrderedRing (ec97860_1489_1_914 n hn)

theorem ec97860_1489_1_917 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n → @LE.le.{0} Real (@Preorder.toLE.{0} Real (@PartialOrder.toPreorder.{0} Real ec97860_1489_1_171)) (@Nat.cast.{0} Real ec97860_1489_1_175 (ec97860_1489_1_32 ec97860_1489_1_171 ec97860_1489_1_71 (ec97860_1489_1_172 n))) (ec97860_1489_1_233 (ec97860_1489_1_172 n) ec97860_1489_1_291) :=
  fun (n : Real) (hn : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) n) ↦ @LT.lt.le.{0} Real (@PartialOrder.toPreorder.{0} Real ec97860_1489_1_171) (@Nat.cast.{0} Real ec97860_1489_1_175 (ec97860_1489_1_32 ec97860_1489_1_171 ec97860_1489_1_71 (ec97860_1489_1_172 n))) (ec97860_1489_1_233 (ec97860_1489_1_172 n) ec97860_1489_1_291) (ec97860_1489_1_916 n hn)

@[reducible] noncomputable def ec97860_1489_1_1010 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_357 n c

@[reducible] noncomputable def ec97860_1489_1_1012 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_1489_1_540 n c

@[reducible] noncomputable def ec97860_1489_1_1022 :
    Nat → Nat :=
  fun (t : Nat) ↦ ec97860_1489_1_124 t ec97860_1489_1_85

@[reducible] noncomputable def ec97860_1489_1_1023 :
    Nat → Int :=
  fun (t : Nat) ↦ ec97860_1489_1_128 ec97860_1489_1_156 (ec97860_1489_1_42 t)

@[reducible] noncomputable def ec97860_1489_1_1024 :
    Nat → Int :=
  fun (t : Nat) ↦ ec97860_1489_1_108 (ec97860_1489_1_42 t) ec97860_1489_1_147

@[reducible] noncomputable def ec97860_1489_1_1025 :
    Nat → Int :=
  fun (t : Nat) ↦ ec97860_1489_1_42 (ec97860_1489_1_1022 t)

@[reducible] noncomputable def ec97860_1489_1_1026 :
    Nat → Int :=
  fun (t : Nat) ↦ ec97860_1489_1_128 (ec97860_1489_1_1025 t) ec97860_1489_1_366

@[reducible] noncomputable def ec97860_1489_1_1027 :
    Nat → Lean.Omega.Coeffs :=
  fun (t : Nat) ↦ Lean.Omega.Coeffs.ofList (@List.cons.{0} Int (ec97860_1489_1_42 t) (@List.nil.{0} Int))

@[reducible] noncomputable def ec97860_1489_1_1028 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval ec97860_1489_1_158 (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1029 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval ec97860_1489_1_159 (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1030 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval ec97860_1489_1_133 (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1031 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval ec97860_1489_1_305 (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1032 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval (Lean.Omega.LinearCombo.coordinate ec97860_1489_1_72) (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1033 :
    Nat → Int → Int :=
  fun (t : Nat) ↦ ec97860_1489_1_128 (ec97860_1489_1_1030 t)

@[reducible] noncomputable def ec97860_1489_1_1034 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval (ec97860_1489_1_116 ec97860_1489_1_313 ec97860_1489_1_159) (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1035 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval (ec97860_1489_1_116 ec97860_1489_1_133 ec97860_1489_1_305) (ec97860_1489_1_1027 t)

@[reducible] noncomputable def ec97860_1489_1_1036 :
    Nat → Int :=
  fun (t : Nat) ↦ Lean.Omega.LinearCombo.eval (@HAdd.hAdd.{0, 0, 0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo Lean.Omega.LinearCombo (@instHAdd.{0} Lean.Omega.LinearCombo Lean.Omega.LinearCombo.instAdd) ec97860_1489_1_305 ec97860_1489_1_158) (ec97860_1489_1_1027 t)

theorem ec97860_1489_1_1037 :
    ∀ (t : Nat), @Eq.{1} Int (ec97860_1489_1_42 t) (ec97860_1489_1_1032 t) :=
  fun (t : Nat) ↦ @Eq.symm.{1} Int (ec97860_1489_1_1032 t) (ec97860_1489_1_42 t) (@Lean.Omega.LinearCombo.coordinate_eval_0 (ec97860_1489_1_42 t) (@List.nil.{0} Int))

variable {I A : Type}
  [Fintype I]
  [DecidableEq I]
  [Fintype A]

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_3 :
    MulZeroClass.{0} Real :=
  @instMulZeroClassOfSemiring.{0} Real Real.semiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 50943))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_9 :
    OfNat.{0} Real (nat_lit 0) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_15 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_16 :
    Nat → Real → Real :=
  @Nat.iterate.{1} Real Real.exp

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 80621))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_19 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_20 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq.{1} Real a₁ a₂ → @Eq.{1} Real (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_22 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 25343))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_25 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 169149))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_26 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 168637))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_27 :
    Filter.{0} Nat :=
  @Filter.atTop.{0} Nat Nat.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_30 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_31 :
    (I : Type) → Fintype.{0} I → Nat :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ @Fintype.card.{0} I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_34 :
    LE.{0} Real :=
  @Preorder.toLE.{0} Real Real.instPreorder

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_35 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_40 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 83893))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_42 :
    OfNat.{0} Int (nat_lit 0) → Int :=
  @OfNat.ofNat.{0} Int (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_43 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2431))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_44 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_45 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 5119))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_47 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_49 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_52 :
    Semifield.{0} Real :=
  @Field.toSemifield.{0} Real Real.instField

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_53 :
    OfNat.{0} Real (nat_lit 10) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_57 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 24319))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_58 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_59 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 2559))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_60 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int Int.instSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_62 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_64 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 3))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_66 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_71 :
    ∀ {a₁ a₂ : Int} (f : Int → Prop), @Eq.{1} Int a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Int Prop

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_73 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_74 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 198))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_75 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int Int.instCommRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_77 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 15))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_78 :
    (A : Type) → Fintype.{0} A → Nat :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ @Fintype.card.{0} A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_80 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 593))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_81 :
    HDiv.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HDiv.hDiv.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_82 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_88 :
    (I : Type) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring → Nat :=
  fun (I : Type) ↦ @MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_89 :
    (I : Type) → AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@AddZero.toZero.{0} Nat (@AddZeroClass.toAddZero.{0} Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid)))) :=
  fun (I : Type) ↦ @Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_92 :
    Nat.AtLeastTwo (nat_lit 10) → OfNat.{0} Real (nat_lit 10) :=
  @instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_99 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_106 :
    Int :=
  ec97860_2686_1_42 (@instOfNat (nat_lit 0))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_107 :
    NonAssocSemiring.{0} Int :=
  @Semiring.toNonAssocSemiring.{0} Int ec97860_2686_1_62

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_116 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 4) (instOfNatNat (nat_lit 4))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_122 :
    @FloorSemiring.{0} Real (@Ring.toSemiring.{0} Real Real.instRing) (@SemilatticeInf.toPartialOrder.{0} Real (@Lattice.toSemilatticeInf.{0} Real (@DistribLattice.toLattice.{0} Real (@instDistribLatticeOfLinearOrder.{0} Real Real.linearOrder)))) :=
  @FloorRing.toFloorSemiring.{0} Real Real.instRing Real.linearOrder Real.instFloorRing

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_124 :
    ∀ (a : Real), @Eq.{1} Real (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)))) a (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real (@AddZero.toZero.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)))))) a :=
  @add_zero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real Real.instAddMonoid)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_126 :
    Zero.{0} Int :=
  @MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int Int.instSemiring)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_135 :
    (I : Type) → Zero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) → OfNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) :=
  fun (I : Type) ↦ @Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_137 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 6) (instOfNatNat (nat_lit 6))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_139 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_145 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 20) (instOfNatNat (nat_lit 20))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_150 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_152 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 60) (instOfNatNat (nat_lit 60))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_157 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_30 (ec97860_2686_1_78 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_160 :
    Real :=
  ec97860_2686_1_58 (@One.toOfNat1.{0} Real Real.instOne)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_164 :
    @NeZero.{0} Nat (@Zero.ofOfNat0.{0} Nat (instOfNatNat (nat_lit 0))) (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_165 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_30 (ec97860_2686_1_31 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_167 :
    (I : Type) → OfNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I : Type) ↦ @OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_174 :
    Real :=
  ec97860_2686_1_9 (@Zero.toOfNat0.{0} Real Real.instZero)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_179 :
    Nat → Nat → Nat :=
  @HMul.hMul.{0, 0, 0} Nat Nat Nat (@instHMul.{0} Nat instMulNat)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_180 :
    Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_185 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_187 :
    Int → Int → Int :=
  @HMul.hMul.{0, 0, 0} Int Int Int (@instHMul.{0} Int Int.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_188 :
    Real → Real → Real :=
  ec97860_2686_1_82 (@instHMul.{0} Real Real.instMul)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_222 :
    MulOne.{0} Real :=
  @MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real (@DivInvMonoid.toMonoid.{0} Real Real.instDivInvMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_229 :
    GroupWithZero.{0} Real :=
  @DivisionSemiring.toGroupWithZero.{0} Real (@Semifield.toDivisionSemiring.{0} Real ec97860_2686_1_52)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_233 :
    Real → Real :=
  ec97860_2686_1_16 ec97860_2686_1_99

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_234 :
    Real :=
  ec97860_2686_1_30 ec97860_2686_1_150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_258 :
    Real :=
  ec97860_2686_1_53 (ec97860_2686_1_92 (show Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) from inferInstance))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_260 :
    Real → Real :=
  ec97860_2686_1_16 ec97860_2686_1_152

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_268 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_180 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_279 :
    Real → Real :=
  ec97860_2686_1_16 (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_283 :
    Real :=
  ec97860_2686_1_30 ec97860_2686_1_116

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_304 :
    (I : Type) → (inst : Semiring.{0} Int) → AddMonoid.{0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) → Semiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) inst) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_314 :
    CommMagma.{0} Real :=
  @NonUnitalNonAssocCommSemiring.toCommMagma.{0} Real (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.{0} Real (@NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real (@CommRing.toNonUnitalCommRing.{0} Real Real.commRing)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_357 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_16 ec97860_2686_1_137 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_363 :
    Real → Real → Real :=
  ec97860_2686_1_81 (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_369 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_279 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_415 :
    Int :=
  ec97860_2686_1_42 (@Zero.toOfNat0.{0} Int ec97860_2686_1_126)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_418 :
    Real → Real → Real :=
  fun (H : Real) ↦ ec97860_2686_1_363 H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_451 :
    Real → Real → Real :=
  fun (n H : Real) ↦ ec97860_2686_1_418 H n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_494 :
    Decidable (@LE.le.{0} Nat instLENat ec97860_2686_1_99 ec97860_2686_1_152) :=
  Nat.decLe ec97860_2686_1_99 ec97860_2686_1_152

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_496 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real (@instMulZeroClassOfSemiring.{0} Real (@CommSemiring.toSemiring.{0} Real (@Semifield.toCommSemiring.{0} Real ec97860_2686_1_52)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_553 :
    @Eq.{1} Int ec97860_2686_1_415 ec97860_2686_1_415 :=
  @Eq.refl.{1} Int ec97860_2686_1_415

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_558 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_560 :
    Nat → Nat → Nat :=
  @HPow.hPow.{0, 0, 0} Nat Nat Nat (@instHPow.{0, 0} Nat Nat (@NPow.toPow.{0} Nat (@Monoid.toNPow.{0} Nat Nat.instMonoid)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_603 :
    Real → Nat → Real :=
  fun (n : Real) ↦ ec97860_2686_1_558 n

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_613 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_179 (ec97860_2686_1_78 A ec_h2) (ec97860_2686_1_31 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_651 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_268 n ec97860_2686_1_174

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_661 :
    Real → Real :=
  ec97860_2686_1_363 ec97860_2686_1_160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_702 :
    Zero.{0} Real :=
  @MulZeroClass.toZero.{0} Real (@MulZeroOneClass.toMulZeroClass.{0} Real (@MonoidWithZero.toMulZeroOneClass.{0} Real (@GroupWithZero.toMonoidWithZero.{0} Real ec97860_2686_1_229)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_709 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_30 (ec97860_2686_1_613 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_719 :
    Real → Real → Real :=
  ec97860_2686_1_82 (@instHMul.{0} Real (@CommMagma.toMul.{0} Real ec97860_2686_1_314))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_726 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_2686_1_279 (ec97860_2686_1_268 n c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_731 :
    (I : Type) → NonAssocSemiring.{0} (@AddMonoidAlgebra.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec97860_2686_1_62) :=
  fun (I : Type) ↦ @AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ec97860_2686_1_62 (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_743 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_603 n ec97860_2686_1_139

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_744 :
    Real → Nat :=
  fun (n : Real) ↦ @Nat.ceil.{0} Real Real.semiring Real.partialOrder ec97860_2686_1_122 (ec97860_2686_1_357 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_745 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_603 n ec97860_2686_1_137

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_751 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_188 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_165 I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_757 :
    Real :=
  ec97860_2686_1_53 (ec97860_2686_1_92 (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_769 :
    Real :=
  ec97860_2686_1_58 (@One.toOfNat1.{0} Real (@InvOneClass.toOne.{0} Real (@DivInvOneMonoid.toInvOneClass.{0} Real (@DivisionMonoid.toDivInvOneMonoid.{0} Real (@GroupWithZero.toDivisionMonoid.{0} Real ec97860_2686_1_229)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_770 :
    Real :=
  ec97860_2686_1_9 (@Zero.toOfNat0.{0} Real ec97860_2686_1_702)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_792 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_30 (ec97860_2686_1_744 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_800 :
    Real → Real :=
  fun (n : Real) ↦ @Inv.inv.{0} Real Real.instInv (ec97860_2686_1_745 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_806 :
    Nat :=
  ec97860_2686_1_560 ec97860_2686_1_139 ec97860_2686_1_137

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_808 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_279 (ec97860_2686_1_651 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_825 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_185 (ec97860_2686_1_31 I ec_h0) (ec97860_2686_1_613 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_852 :
    @PosMulReflectLT.{0} Real (@MulZeroClass.toMul.{0} Real ec97860_2686_1_3) (@MulZeroClass.toZero.{0} Real ec97860_2686_1_3) (@PartialOrder.toPreorder.{0} Real Real.partialOrder) :=
  @PosMulReflectLE.toPosMulReflectLT.{0} Real ec97860_2686_1_3 Real.partialOrder (@PosMulStrictMono.toPosMulReflectLE.{0} Real (@MulZeroClass.toMul.{0} Real ec97860_2686_1_3) (@MulZeroClass.toZero.{0} Real ec97860_2686_1_3) Real.linearOrder (@IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_857 :
    (I : Type) → Zero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) :=
  fun (I : Type) ↦ @MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec97860_2686_1_304 I ec97860_2686_1_62 (ec97860_2686_1_89 I)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_876 :
    Real :=
  ec97860_2686_1_558 ec97860_2686_1_258 ec97860_2686_1_139

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_888 :
    Real :=
  ec97860_2686_1_30 ec97860_2686_1_806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_895 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_30 (ec97860_2686_1_825 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_914 :
    Real → Real → Real → Real :=
  fun (n c H : Real) ↦ ec97860_2686_1_418 H (ec97860_2686_1_726 n c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_938 :
    (I : Type) → FunLike.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int :=
  fun (I : Type) ↦ @RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1025 :
    (I : Type) → Zero.{0} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) :=
  fun (I : Type) ↦ @MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) (ec97860_2686_1_304 I (@CommSemiring.toSemiring.{0} Int ec97860_2686_1_75) (ec97860_2686_1_89 I)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1042 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_2686_1_661 (ec97860_2686_1_726 n c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1050 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_185 (ec97860_2686_1_825 I A ec_h0 ec_h2) (ec97860_2686_1_78 A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1051 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_661 (ec97860_2686_1_745 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1076 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_188 ec97860_2686_1_160 (ec97860_2686_1_800 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1078 :
    ∀ (I : Type) (inst : Zero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring)) (inst_1 : Zero.{0} Int) (inst_2 : FunLike.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int), @ZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int inst inst_1 inst_2 → ∀ (f : @RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107), @Eq.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) inst_2 f (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) inst))) (@OfNat.ofNat.{0} Int (nat_lit 0) (@Zero.toOfNat0.{0} Int inst_1)) :=
  fun (I : Type) ↦ @map_zero.{0, 0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1118 :
    (I : Type) → @MvPolynomial.{0, 0} I Int Int.instCommSemiring :=
  fun (I : Type) ↦ ec97860_2686_1_167 I (ec97860_2686_1_135 I (ec97860_2686_1_857 I))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1123 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_30 (ec97860_2686_1_1050 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1149 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_558 (ec97860_2686_1_792 n) ec97860_2686_1_145

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1240 :
    Real → Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_180 (ec97860_2686_1_1149 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1249 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Nat :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_185 (ec97860_2686_1_1050 I A ec_h0 ec_h2) ec97860_2686_1_116

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1261 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_2686_1_363 ec97860_2686_1_769 (ec97860_2686_1_726 n c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1262 :
    (I : Type) → @MvPolynomial.{0, 0} I Int ec97860_2686_1_75 :=
  fun (I : Type) ↦ @OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int ec97860_2686_1_75) (ec97860_2686_1_1025 I))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1263 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_233 (ec97860_2686_1_1149 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1283 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_30 (ec97860_2686_1_1249 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1302 :
    Real → Real → Real → Real :=
  fun (n c H : Real) ↦ ec97860_2686_1_719 H (ec97860_2686_1_1042 n c)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1306 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_1240 n ec97860_2686_1_174

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1417 :
    Real → Real → Real → Real :=
  fun (n c H : Real) ↦ ec97860_2686_1_82 (@instHMul.{0} Real (@MulOne.toMul.{0} Real ec97860_2686_1_222)) H (ec97860_2686_1_363 (ec97860_2686_1_58 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real ec97860_2686_1_222))) (ec97860_2686_1_726 n c))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1485 :
    Real → Real :=
  fun (n : Real) ↦ ec97860_2686_1_233 (ec97860_2686_1_1306 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1897 :
    ∀ (I : Type), @ZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroOneClass.toMulZeroClass.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@NonAssocSemiring.toMulZeroOneClass.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec97860_2686_1_731 I)))) (@MulZeroClass.toZero.{0} Int (@MulZeroOneClass.toMulZeroClass.{0} Int (@NonAssocSemiring.toMulZeroOneClass.{0} Int ec97860_2686_1_60))) (ec97860_2686_1_938 I) :=
  fun (I : Type) ↦ @MonoidWithZeroHomClass.toZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@NonAssocSemiring.toMulZeroOneClass.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (ec97860_2686_1_731 I)) (@NonAssocSemiring.toMulZeroOneClass.{0} Int ec97860_2686_1_60) (ec97860_2686_1_938 I) (@RingHomClass.toMonoidWithZeroHomClass.{0, 0, 0} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_60 (ec97860_2686_1_938 I) (@RingHom.instRingHomClass.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (ec97860_2686_1_731 I) ec97860_2686_1_107))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2504 :
    (I : Type) → Fintype.{0} I → Real :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_165 I ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2538 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_751 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2550 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_157 A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2560 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1283 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2562 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_751 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2572 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1123 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2610 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_709 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2653 :
    (A : Type) → Fintype.{0} A → Real :=
  fun (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2550 A ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2657 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2562 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2658 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2560 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2659 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → Real :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_2610 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2703 :
    Real → Real → Real :=
  fun (n H : Real) ↦ ec97860_2686_1_451 n H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2704 :
    Real → Real → Real :=
  fun (n c : Real) ↦ ec97860_2686_1_726 n c

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2705 :
    Real → Real → Real → Real :=
  fun (n c H : Real) ↦ ec97860_2686_1_914 n c H

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2720 :
    (α : Type) → LinearOrder.{0} α → Preorder.{0} α :=
  fun (α : Type) (inst : LinearOrder.{0} α) ↦ @PartialOrder.toPreorder.{0} α (@LinearOrder.toPartialOrder.{0} α inst)

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial identity in the derivative ideal

`identity` gives the elimination step in the gluing argument. Compared with
the manuscript's elimination lemma, it allows smaller derivative weight and
looser degree bounds, with an explicit lower bound on the characteristic.

We apply the high-index projection method from `OAI.NumberTheory.ABC.Zero`
at full Witt length. `DerivativeIdealFiltration` tracks membership of
Frobenius powers of derivatives in a fixed ideal, including degree bounds
for the multipliers. In the product rule one factor in each summand supplies
membership. The other can be absorbed into the multipliers.

`DerivativeIdealDescent` uses Wronskians to annihilate the tangent derivatives
at level `k > 0`. Raising to a bounded power, differentiating and taking
a Frobenius root lowers the level from `k` to `k - 1` and the index bound
from `p ^ k` to `p ^ (k - 1)`. At level zero the degree bound forces the
resulting polynomial to depend only on base slots. Its certified ideal
membership yields the required polynomial identity.

We start with a fourth power and bound the degree cost of descent by a
triple exponential in the initial parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open MvPolynomial
open Real (exp)

/-! ## Degree bounds for the descent

We control (quantity + 1) by *double* exponentials, absorbing squarings
by increments in the argument.
-/

theorem exp_lower {x : ℝ} (hx : 10 ≤ x) :
    x + x * (x + 1) ≤ exp x := by
  have hx₀ : 0 ≤ x := by linarith
  calc
    _ = x * (x + 2) := by ring
    _ ≤ x * (x ^ 2 / 6) := by gcongr; nlinarith
    _ = x ^ 3 / Nat.factorial 3 := by norm_num [Nat.factorial] <;> ring
    _ ≤ exp x := Real.pow_div_factorial_le_exp x hx₀ 3

theorem exp_step (x : ℝ) :
    exp (exp x) * exp (exp x) ≤ exp (exp (x + 1)) := by
  rw [← Real.exp_add, Real.exp_add x, ← mul_two]
  gcongr
  simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1

/-! ## The identity -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open MvPolynomial
open Real (exp log)

/-- Weight ignoring the digit base (`none`). -/
@[expose] def away {ι : Type} (i : Option ι) : ℝ := i.elim 0 (fun _ => 1)

namespace Augmented

variable {B K H : ℝ}

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
theorem ec48127_4474_1_3 :
    ∀ {a b c : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a b → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) b c → @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a c :=
  @LE.le.trans.{0} Real Real.instPreorder

omit g in
@[reducible] noncomputable def ec48127_4474_1_7 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 127))

omit g in
theorem ec48127_4474_1_11 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit g in
theorem ec48127_4474_1_12 :
    ∀ {a : Real}, @LE.le.{0} Real (@Preorder.toLE.{0} Real Real.instPreorder) a a :=
  @le_rfl.{0} Real Real.instPreorder

omit g in
@[reducible] noncomputable def ec48127_4474_1_13 :
    Zero.{0} Nat :=
  @MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass

omit g in
@[reducible] noncomputable def ec48127_4474_1_14 :
    Preorder.{0} Real :=
  @PartialOrder.toPreorder.{0} Real Real.partialOrder

omit g in
@[reducible] noncomputable def ec48127_4474_1_16 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit g in
@[reducible] noncomputable def ec48127_4474_1_17 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 4185))

omit g in
@[reducible] noncomputable def ec48127_4474_1_18 :
    AddZeroClass.{0} Nat :=
  @AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid

omit g in
@[reducible] noncomputable def ec48127_4474_1_20 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 63))

omit g in
@[reducible] noncomputable def ec48127_4474_1_21 :
    Semiring.{0} Int :=
  @CommSemiring.toSemiring.{0} Int Int.instCommSemiring

omit g in
@[reducible] noncomputable def ec48127_4474_1_28 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit g in
@[reducible] noncomputable def ec48127_4474_1_32 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))

omit g in
@[reducible] noncomputable def ec48127_4474_1_35 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit g in
theorem ec48127_4474_1_38 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit g in
theorem ec48127_4474_1_40 :
    @AddRightMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddRightMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit g in
@[reducible] noncomputable def ec48127_4474_1_42 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit g in
theorem ec48127_4474_1_49 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g in
theorem ec48127_4474_1_50 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.oneK B K H g

omit g in
@[reducible] noncomputable def ec48127_4474_1_59 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit g in
@[reducible] noncomputable def ec48127_4474_1_72 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit g in
@[reducible] noncomputable def ec48127_4474_1_79 :
    Real → Real → Real :=
  ec48127_4474_1_28 (@instHAdd.{0} Real Real.instAdd)

omit g in
@[reducible] noncomputable def ec48127_4474_1_83 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit g in
@[reducible] noncomputable def ec48127_4474_1_88 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec48127_4474_1_72 K

omit g in
@[reducible] noncomputable def ec48127_4474_1_137 :
    Real → Real → Real :=
  ec48127_4474_1_28 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real Real.instAddSemigroup))

omit g in
@[reducible] noncomputable def ec48127_4474_1_138 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec48127_4474_1_42)

omit g in
@[reducible] noncomputable def ec48127_4474_1_188 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit g in
@[reducible] noncomputable def ec48127_4474_1_240 :
    Real → Real :=
  fun (B : Real) ↦ ec48127_4474_1_188 B ec48127_4474_1_32

omit g in
@[reducible] noncomputable def ec48127_4474_1_246 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g in
@[reducible] noncomputable def ec48127_4474_1_278 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4474_1_72 (ec48127_4474_1_240 B) K

omit g in
@[reducible] noncomputable def ec48127_4474_1_330 :
    Real :=
  ec48127_4474_1_188 ec48127_4474_1_246 ec48127_4474_1_35

omit g in
@[reducible] noncomputable def ec48127_4474_1_671 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4474_1_278 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_1 :
    SeminormedCommRing.{0} Int :=
  @NormedCommRing.toSeminormedCommRing.{0} Int Int.instNormedCommRing

omit g in
@[reducible] noncomputable def ec48127_4810_1_3 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_9 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_23 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (ec48127_4810_1_9 K)

omit g in
@[reducible] noncomputable def ec48127_4810_1_26 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit g in
@[reducible] noncomputable def ec48127_4810_1_38 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit g in
@[reducible] noncomputable def ec48127_4810_1_53 :
    Real :=
  ec48127_4810_1_3 (@One.toOfNat1.{0} Real Real.instOne)

omit g in
@[reducible] noncomputable def ec48127_4810_1_66 :
    Real → Real → Real :=
  ec48127_4810_1_26 (@instHMul.{0} Real Real.instMul)

omit g in
@[reducible] noncomputable def ec48127_4810_1_109 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4810_1_66 K B

omit g in
@[reducible] noncomputable def ec48127_4810_1_159 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit g in
@[reducible] noncomputable def ec48127_4810_1_192 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g in
@[reducible] noncomputable def ec48127_4810_1_203 :
    Real → Real → Real :=
  fun (B K : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_4810_1_109 B K) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_259 :
    Real :=
  ec48127_4810_1_159 ec48127_4810_1_192 ec48127_4810_1_38

omit g in
@[reducible] noncomputable def ec48127_5092_1_0 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 9))

omit g in
@[reducible] noncomputable def ec48127_5092_1_1 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399))

omit g in
@[reducible] noncomputable def ec48127_5092_1_5 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 65535))

omit g in
@[reducible] noncomputable def ec48127_5092_1_9 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 99))

omit g in
@[reducible] noncomputable def ec48127_5092_1_12 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 12799))

omit g in
theorem ec48127_5092_1_15 :
    ∀ {a₁ a₂ : Real} (f : Real → Prop), @Eq.{1} Real a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Real Prop

omit g in
@[reducible] noncomputable def ec48127_5092_1_20 :
    OfNat.{0} Real (nat_lit 1) → Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1)

omit g in
theorem ec48127_5092_1_21 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Prop), @Eq.{1} Nat a₁ a₂ → @Eq.{1} Prop (f a₁) (f a₂) :=
  @congrArg.{1, 1} Nat Prop

omit g in
@[reducible] noncomputable def ec48127_5092_1_23 :
    Nat → Real :=
  @Nat.cast.{0} Real Real.instNatCast

omit g in
@[reducible] noncomputable def ec48127_5092_1_26 :
    NonAssocSemiring.{0} Real :=
  @Semiring.toNonAssocSemiring.{0} Real Real.semiring

omit g in
@[reducible] noncomputable def ec48127_5092_1_28 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 255))

omit g in
@[reducible] noncomputable def ec48127_5092_1_29 :
    Nat → Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399))

omit g in
@[reducible] noncomputable def ec48127_5092_1_30 :
    Real → Real :=
  fun (K : Real) ↦ Real.exp (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_5092_1_31 :
    SMul.{0, 0} Nat Real → HSMul.{0, 0, 0} Nat Real Real :=
  @instHSMul.{0, 0} Nat Real

omit g in
@[reducible] noncomputable def ec48127_5092_1_37 :
    HSMul.{0, 0, 0} Nat Real Real → Nat → Real → Real :=
  @HSMul.hSMul.{0, 0, 0} Nat Real Real

omit g in
@[reducible] noncomputable def ec48127_5092_1_39 :
    HAdd.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HAdd.hAdd.{0, 0, 0} Real Real Real

omit g in
@[reducible] noncomputable def ec48127_5092_1_40 :
    HMul.{0, 0, 0} Real Real Real → Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real

omit g in
theorem ec48127_5092_1_51 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE B K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.BK B K H g

omit g in
@[reducible] noncomputable def ec48127_5092_1_52 :
    AddCommMonoidWithOne.{0} Real :=
  @NonAssocSemiring.toAddCommMonoidWithOne.{0} Real ec48127_5092_1_26

omit g in
theorem ec48127_5092_1_58 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g in
@[reducible] noncomputable def ec48127_5092_1_61 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit g in
theorem ec48127_5092_1_66 :
    @AddLeftMono.{0} Real (@AddZero.toAdd.{0} Real (@AddZeroClass.toAddZero.{0} Real (@AddMonoid.toAddZeroClass.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid)))) (@Preorder.toLE.{0} Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

omit g in
@[reducible] noncomputable def ec48127_5092_1_71 :
    AddMonoidWithOne.{0} Real :=
  @AddGroupWithOne.toAddMonoidWithOne.{0} Real (@Ring.toAddGroupWithOne.{0} Real Real.instRing)

omit g in
@[reducible] noncomputable def ec48127_5092_1_78 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit g in
@[reducible] noncomputable def ec48127_5092_1_84 :
    Real :=
  ec48127_5092_1_20 (@One.toOfNat1.{0} Real Real.instOne)

omit g in
@[reducible] noncomputable def ec48127_5092_1_101 :
    AddMonoidWithOne.{0} Real :=
  @AddCommMonoidWithOne.toAddMonoidWithOne.{0} Real ec48127_5092_1_52

omit g in
@[reducible] noncomputable def ec48127_5092_1_107 :
    AddCommMonoid.{0} Real :=
  @AddCommMonoidWithOne.toAddCommMonoid.{0} Real ec48127_5092_1_52

omit g in
@[reducible] noncomputable def ec48127_5092_1_112 :
    Real → Real → Real :=
  ec48127_5092_1_39 (@instHAdd.{0} Real Real.instAdd)

omit g in
@[reducible] noncomputable def ec48127_5092_1_123 :
    Nat → Nat → Nat :=
  @HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat)

omit g in
@[reducible] noncomputable def ec48127_5092_1_167 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec48127_5092_1_71)

omit g in
@[reducible] noncomputable def ec48127_5092_1_175 :
    Real → Real :=
  fun (K : Real) ↦ @Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) K

omit g in
@[reducible] noncomputable def ec48127_5092_1_198 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_5092_1_40 (@instHMul.{0} Real Real.instMul) K B

omit g in
@[reducible] noncomputable def ec48127_5092_1_222 :
    Nat → Real :=
  @Nat.cast.{0} Real (@AddMonoidWithOne.toNatCast.{0} Real ec48127_5092_1_101)

omit g in
@[reducible] noncomputable def ec48127_5092_1_284 :
    Real :=
  ec48127_5092_1_20 (@One.toOfNat1.{0} Real (@AddMonoidWithOne.toOne.{0} Real ec48127_5092_1_71))

omit g in
@[reducible] noncomputable def ec48127_5092_1_330 :
    Nat → Real → Real :=
  ec48127_5092_1_37 (ec48127_5092_1_31 (@NSMul.toSMul.{0} Real (@AddMonoid.toNSMul.{0} Real (@AddCommMonoid.toAddMonoid.{0} Real Real.instAddCommMonoid))))

omit g in
@[reducible] noncomputable def ec48127_5092_1_364 :
    Real → Real → Real :=
  ec48127_5092_1_39 (@instHAdd.{0} Real (@AddSemigroup.toAdd.{0} Real (@AddMonoid.toAddSemigroup.{0} Real (@AddMonoidWithOne.toAddMonoid.{0} Real ec48127_5092_1_71))))

omit g in
@[reducible] noncomputable def ec48127_5092_1_374 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g in
@[reducible] noncomputable def ec48127_5092_1_387 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_5092_1_112 (ec48127_5092_1_198 B K) ec48127_5092_1_84

omit g in
@[reducible] noncomputable def ec48127_5092_1_477 :
    Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) ec48127_5092_1_374 ec48127_5092_1_61

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_7 :
    OfNat.{0} Nat (nat_lit 2) → Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 2)

omit g in
@[reducible] noncomputable def ec48127_8529_1_58 :
    Nat :=
  ec48127_8529_1_7 (instOfNatNat (nat_lit 2))

omit g in
@[reducible] noncomputable def ec48127_8529_1_63 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10))

omit g in
@[reducible] noncomputable def ec48127_8529_1_73 :
    Nat :=
  @OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))

omit g in
@[reducible] noncomputable def ec48127_8529_1_91 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)

omit g in
@[reducible] noncomputable def ec48127_8529_1_113 :
    Real → Real → Real :=
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)

omit g in
@[reducible] noncomputable def ec48127_8529_1_200 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_8529_1_113 K B

omit g in
@[reducible] noncomputable def ec48127_8529_1_207 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_8529_1_113 (Real.exp K) J

omit g in
@[reducible] noncomputable def ec48127_8529_1_229 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_8529_1_207 K J)

omit g in
theorem ec48127_8529_1_281 :
    Nat.AtLeastTwo (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) ec48127_8529_1_73 (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) :=
  @Nat.instAtLeastTwoHAddOfNat ec48127_8529_1_73 (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))

omit g in
@[reducible] noncomputable def ec48127_8529_1_282 :
    Real → Nat → Real :=
  @HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid)))

omit g in
@[reducible] noncomputable def ec48127_8529_1_372 :
    Real → Real :=
  fun (K : Real) ↦ ec48127_8529_1_282 K ec48127_8529_1_58

omit g in
@[reducible] noncomputable def ec48127_8529_1_377 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g in
@[reducible] noncomputable def ec48127_8529_1_398 :
    Real → Real → Real :=
  fun (B K : Real) ↦ @HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (ec48127_8529_1_200 B K) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_426 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_8529_1_113 (ec48127_8529_1_372 K) J

omit g in
@[reducible] noncomputable def ec48127_8529_1_430 :
    Real → Real → Real :=
  fun (K J : Real) ↦ Real.exp (ec48127_8529_1_426 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_497 :
    Real :=
  ec48127_8529_1_282 ec48127_8529_1_377 ec48127_8529_1_63

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end


