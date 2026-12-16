-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T12:49:42.059251+00:00
-- url     : https://prove2.me/submissions/3353afbe-7b4c-4f35-881b-c6d5694e7cd5

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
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
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_80.hex_66.Def_OAIQ841OZ007
import Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_8b.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_5b.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_s841
import Theorems.hex_7a.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_add : ((m + n : ℕ):ℝ) = m +ₗ n := Nat.cast_add ..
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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y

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
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large_s841, e.valid.k_ge⟩

private theorem ec99905_771_1_6 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.kScale e ec_h0

private theorem ec99905_771_1_55 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_771_1_41 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_41 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_771_1_41 e)

private theorem ec99905_771_1_60 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_41 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_41 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_771_1_41 e)

private theorem ec99905_771_1_62 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_771_1_42 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_771_1_42 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_771_1_42

private theorem ec99905_771_1_64 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_41 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_41 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_771_1_41 e)

private theorem ec99905_771_1_125 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_25 e) ec99905_771_1_13) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_s841 (ec99905_771_1_25 e) ec99905_771_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_s841 (nat_lit 500))).1

private theorem ec99905_771_1_140 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_771_1_137)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_771_1_137)) ec99905_771_1_137) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_771_1_137

private theorem ec99905_771_1_144 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_141 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_141 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_771_1_141 e)

private theorem ec99905_771_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_771_1_143 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_771_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_771_1_143 e)

private theorem ec99905_771_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec99905_771_1_147 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec99905_771_1_147 e))) (ec99905_771_1_147 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec99905_771_1_147 e)

private theorem ec99905_771_1_155 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_771_1_148 e) (ec99905_771_1_148 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_771_1_148 e)

private theorem ec99905_771_1_157 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_771_1_23 e) → @LE.le Real Real.instLE (ec99905_771_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec99905_771_1_133 e)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_771_1_23 e) (ec99905_771_1_133 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec99905_771_1_23 e) (ec99905_771_1_133 e)

private theorem ec99905_771_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false (ec99905_771_1_152 e) (ec99905_771_1_23 e) (ec99905_771_1_6 e ec_h0).2 (ec99905_771_1_154 e).1

private theorem ec99905_771_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_32 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) ec99905_771_1_32 (ec99905_771_1_198 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7077892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7077892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7077892) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e)

private theorem ec99905_771_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_205 e)

private theorem ec99905_771_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_205 e)

private theorem ec99905_771_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) ec99905_771_1_31 (ec99905_771_1_200 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_31 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_31 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e)

private theorem ec99905_771_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_212 e)

private theorem ec99905_771_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) ec99905_771_1_27 (ec99905_771_1_201 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17177120410173440) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17177120410173440) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17177120410173440) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)

private theorem ec99905_771_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_215 e)

private theorem ec99905_771_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_215 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_215 e)

private theorem ec99905_771_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_215 e)

private theorem ec99905_771_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_215 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_215 e)

private theorem ec99905_771_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec99905_771_1_147 e) (ec99905_771_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 (ec99905_771_1_167 e) (ec99905_771_1_147 e) (ec99905_771_1_154 e).2

private theorem ec99905_771_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) ec99905_771_1_28 (ec99905_771_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)

private theorem ec99905_771_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_231 e)

private theorem ec99905_771_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) ec99905_771_1_24 ec99905_771_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec99905_771_1_24) (Nat.mul n ec99905_771_1_68) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_231 e) ec99905_771_1_24 ec99905_771_1_68

private theorem ec99905_771_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_33 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) ec99905_771_1_30 (ec99905_771_1_235 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4718596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4718596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4718596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)

private theorem ec99905_771_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) ec99905_771_1_33 (ec99905_771_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e)

private theorem ec99905_771_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_239 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_239 e)

private theorem ec99905_771_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_239 e)

private theorem ec99905_771_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_247 e)

private theorem ec99905_771_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_239 e)

private theorem ec99905_771_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_247 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_247 e)

private theorem ec99905_771_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_771_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) ec99905_771_1_63 (ec99905_771_1_253 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_63 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4980740) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4980740) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4980740) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e)

private theorem ec99905_771_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_258 e)

private theorem ec99905_771_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_258 e)

private theorem ec99905_771_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_771_1_258 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_258 e)

private theorem ec99905_771_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_771_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_771_1_258 e)

private theorem ec99905_771_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) ec99905_771_1_18 (ec99905_771_1_153 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_207 e ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e) (ec99905_771_1_206 e)

private theorem ec99905_771_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) ec99905_771_1_20 (ec99905_771_1_189 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_213 e ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e) (ec99905_771_1_210 e)

private theorem ec99905_771_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) ec99905_771_1_16 (ec99905_771_1_156 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_216 e ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e) (ec99905_771_1_219 e)

private theorem ec99905_771_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) ec99905_771_1_21 (ec99905_771_1_190 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_229 e ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e) (ec99905_771_1_230 e)

private theorem ec99905_771_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) ec99905_771_1_7 ec99905_771_1_87 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_207 e ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87 (ec99905_771_1_263 e)

private theorem ec99905_771_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) ec99905_771_1_3 ec99905_771_1_78 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_216 e ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78 (ec99905_771_1_265 e)

private theorem ec99905_771_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) ec99905_771_1_9 ec99905_771_1_77 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_213 e ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77 (ec99905_771_1_264 e)

private theorem ec99905_771_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) ec99905_771_1_17 (ec99905_771_1_197 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_244 e ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e) (ec99905_771_1_246 e)

private theorem ec99905_771_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) ec99905_771_1_15 (ec99905_771_1_196 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_240 e ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e) (ec99905_771_1_242 e)

private theorem ec99905_771_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) ec99905_771_1_10 ec99905_771_1_104 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_229 e ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104 (ec99905_771_1_266 e)

private theorem ec99905_771_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e)) ec99905_771_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_27 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_218 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440)) (ec99905_771_1_268 e)

private theorem ec99905_771_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) ec99905_771_1_26 (ec99905_771_1_225 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_257 e ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e) (ec99905_771_1_255 e)

private theorem ec99905_771_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e)) ec99905_771_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_28 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_228 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_771_1_272 e)

private theorem ec99905_771_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) ec99905_771_1_11 ec99905_771_1_95 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_240 e ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95 (ec99905_771_1_271 e)

private theorem ec99905_771_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) ec99905_771_1_8 ec99905_771_1_103 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_244 e ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103 (ec99905_771_1_270 e)

private theorem ec99905_771_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) ec99905_771_1_14 (ec99905_771_1_188 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_257 e ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e) (ec99905_771_1_274 e)

private theorem ec99905_771_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e)) ec99905_771_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_771_1_30 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_243 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec99905_771_1_276 e)

private theorem ec99905_771_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) ec99905_771_1_4 ec99905_771_1_96 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_771_1_257 e ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96 (ec99905_771_1_278 e)

private theorem ec99905_771_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_152 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_771_1_23 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_771_1_202 e ec_h0

private theorem ec99905_771_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE ec99905_771_1_24 (ec99905_771_1_1 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE ec99905_771_1_24 (ec99905_771_1_1 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 17177120410173440) ec99905_771_1_27 (ec99905_771_1_201 e) (Nat.add ec99905_771_1_199 ec99905_771_1_191) (ec99905_771_1_224 e ec99905_771_1_199 ec99905_771_1_191 Bool.true Bool.true (ec99905_771_1_224 e ec99905_771_1_163 ec99905_771_1_174 Bool.true Bool.true (ec99905_771_1_222 e (ec99905_771_1_74 e) ec99905_771_1_52 ec99905_771_1_123 ec99905_771_1_94 (ec99905_771_1_221 e (ec99905_771_1_41 e) ec99905_771_1_85 (nat_lit 655360) (ec99905_771_1_220 e ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78 (ec99905_771_1_265 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_215 e) ec99905_771_1_24 ec99905_771_1_59 (nat_lit 1048577) (ec99905_771_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 7077892) ec99905_771_1_32 (ec99905_771_1_198 e) (Nat.add ec99905_771_1_169 ec99905_771_1_178) (ec99905_771_1_74 e) ec99905_771_1_52 (Nat.mul (nat_lit 655360) ec99905_771_1_83) (Nat.mul (nat_lit 1048577) ec99905_771_1_66) (ec99905_771_1_209 e (ec99905_771_1_41 e) ec99905_771_1_83 (nat_lit 655360) (ec99905_771_1_203 e ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87 (ec99905_771_1_263 e))) (ec99905_771_1_208 e ec99905_771_1_24 ec99905_771_1_66 (nat_lit 1048577) (ec99905_771_1_204 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892)) (ec99905_771_1_267 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_205 e) ec99905_771_1_169 ec99905_771_1_178 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_205 e) (ec99905_771_1_164 e) ec99905_771_1_52 ec99905_771_1_127 ec99905_771_1_98 (ec99905_771_1_208 e (ec99905_771_1_148 e) ec99905_771_1_108 (nat_lit 65536) (ec99905_771_1_204 e ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e) (ec99905_771_1_206 e))) (ec99905_771_1_209 e ec99905_771_1_24 ec99905_771_1_65 (nat_lit 1048577) (ec99905_771_1_203 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7077892)) (ec99905_771_1_267 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4980740) ec99905_771_1_63 (ec99905_771_1_253 e) (Nat.add ec99905_771_1_136 ec99905_771_1_234) (ec99905_771_1_164 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_132) (Nat.mul (nat_lit 1048577) ec99905_771_1_93) (ec99905_771_1_259 e (ec99905_771_1_148 e) ec99905_771_1_132 (nat_lit 65536) (ec99905_771_1_256 e ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e) (ec99905_771_1_274 e))) (ec99905_771_1_262 e ec99905_771_1_24 ec99905_771_1_93 (nat_lit 1048577) (ec99905_771_1_254 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740)) (ec99905_771_1_280 e))) (nat_lit 0) ((by decide +kernel)) (ec99905_771_1_261 e ec99905_771_1_136 ec99905_771_1_234 Bool.false Bool.true (ec99905_771_1_260 e ec99905_771_1_130 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_771_1_258 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_150 e) (nat_lit 0) ec99905_771_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_771_1_258 e)) (ec99905_771_1_256 e ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96 (ec99905_771_1_278 e)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_771_1_41 e) (ec99905_771_1_44 e)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_167 e) (ec99905_771_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_771_1_147 e) (ec99905_771_1_167 e) (ec99905_771_1_125 e) (ec99905_771_1_227 e)) (ec99905_771_1_281 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_771_1_19 e)).1))) (ec99905_771_1_261 e ec99905_771_1_180 ec99905_771_1_195 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_258 e) (ec99905_771_1_184 e) ec99905_771_1_52 ec99905_771_1_138 ec99905_771_1_114 (ec99905_771_1_262 e (ec99905_771_1_181 e) ec99905_771_1_134 (nat_lit 65536) (ec99905_771_1_254 e ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e) (ec99905_771_1_255 e))) (ec99905_771_1_259 e ec99905_771_1_24 ec99905_771_1_86 (nat_lit 1048577) (ec99905_771_1_256 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4980740)) (ec99905_771_1_280 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4718596) ec99905_771_1_33 (ec99905_771_1_236 e) (Nat.add ec99905_771_1_165 ec99905_771_1_173) (ec99905_771_1_184 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_109) (Nat.mul (nat_lit 1048577) ec99905_771_1_69) (ec99905_771_1_252 e (ec99905_771_1_181 e) ec99905_771_1_109 (nat_lit 65536) (ec99905_771_1_238 e ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e) (ec99905_771_1_246 e))) (ec99905_771_1_250 e ec99905_771_1_24 ec99905_771_1_69 (nat_lit 1048577) (ec99905_771_1_241 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596)) (ec99905_771_1_277 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_247 e) ec99905_771_1_165 ec99905_771_1_173 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_247 e) (ec99905_771_1_186 e) ec99905_771_1_52 ec99905_771_1_106 ec99905_771_1_99 (ec99905_771_1_250 e (ec99905_771_1_183 e) ec99905_771_1_76 (nat_lit 65536) (ec99905_771_1_241 e ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103 (ec99905_771_1_270 e))) (ec99905_771_1_252 e ec99905_771_1_24 ec99905_771_1_71 (nat_lit 1048577) (ec99905_771_1_238 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4718596)) (ec99905_771_1_277 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 4456456) ec99905_771_1_30 (ec99905_771_1_235 e) (Nat.add ec99905_771_1_142 ec99905_771_1_185) (ec99905_771_1_186 e) ec99905_771_1_52 (Nat.mul (nat_lit 65536) ec99905_771_1_113) (Nat.mul (nat_lit 1048577) ec99905_771_1_67) (ec99905_771_1_249 e (ec99905_771_1_183 e) ec99905_771_1_113 (nat_lit 65536) (ec99905_771_1_243 e ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e) (ec99905_771_1_242 e))) (ec99905_771_1_251 e ec99905_771_1_24 ec99905_771_1_67 (nat_lit 1048577) (ec99905_771_1_245 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456456)) (ec99905_771_1_276 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_239 e) ec99905_771_1_142 ec99905_771_1_185 Bool.true Bool.true (ec99905_771_1_248 e (ec99905_771_1_182 e) ec99905_771_1_24 ec99905_771_1_80 ec99905_771_1_56 (ec99905_771_1_245 e ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95 (ec99905_771_1_271 e)) (ec99905_771_1_279 e) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec99905_771_1_182 e) (ec99905_771_1_1 e) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Mobile.Config.Valid.ell_ge (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e) (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e) (OAI.NumberTheory.Transcendence.Mobile.Layout.valid e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 ec99905_771_1_24 (ec99905_771_1_1 e) h))) (ec99905_771_1_248 e (ec99905_771_1_186 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_182 e) ec99905_771_1_54) ec99905_771_1_128 ec99905_771_1_149 (ec99905_771_1_251 e (ec99905_771_1_183 e) ec99905_771_1_116 (nat_lit 65536) (ec99905_771_1_245 e ec99905_771_1_15 (ec99905_771_1_183 e) (ec99905_771_1_196 e) (ec99905_771_1_242 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_771_1_239 e) (ec99905_771_1_182 e) ec99905_771_1_54 ec99905_771_1_79 ec99905_771_1_88 (ec99905_771_1_243 e ec99905_771_1_11 (ec99905_771_1_182 e) ec99905_771_1_95 (ec99905_771_1_271 e)) (ec99905_771_1_249 e ec99905_771_1_24 ec99905_771_1_56 (nat_lit 1048576) (ec99905_771_1_279 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_771_1_182 e)).2.1 ((ec99905_771_1_157 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_771_1_12 e)).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_247 e) ec99905_771_1_158 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_771_1_247 e) (ec99905_771_1_181 e) (ec99905_771_1_183 e) ec99905_771_1_117 ec99905_771_1_82 (ec99905_771_1_241 e ec99905_771_1_17 (ec99905_771_1_181 e) (ec99905_771_1_197 e) (ec99905_771_1_246 e)) (ec99905_771_1_238 e ec99905_771_1_8 (ec99905_771_1_183 e) ec99905_771_1_103 (ec99905_771_1_270 e)) (ec99905_771_1_157 e).2.2.1))))) (ec99905_771_1_260 e ec99905_771_1_193 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_771_1_258 e) (ec99905_771_1_192 e) (ec99905_771_1_181 e) ec99905_771_1_177 ec99905_771_1_135 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_771_1_258 e) (ec99905_771_1_150 e) (ec99905_771_1_148 e) ec99905_771_1_107 ec99905_771_1_131 (ec99905_771_1_254 e ec99905_771_1_4 (ec99905_771_1_150 e) ec99905_771_1_96 (ec99905_771_1_278 e)) (ec99905_771_1_254 e ec99905_771_1_14 (ec99905_771_1_148 e) (ec99905_771_1_188 e) (ec99905_771_1_274 e))) (ec99905_771_1_256 e ec99905_771_1_26 (ec99905_771_1_181 e) (ec99905_771_1_225 e) (ec99905_771_1_255 e)) (ec99905_771_1_60 e (ec99905_771_1_141 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_44 e) ec99905_771_1_50) (ec99905_771_1_181 e) (ec99905_771_1_192 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_771_1_129 e (ec99905_771_1_141 e)) (ec99905_771_1_181 e) (ec99905_771_1_194 e) (ec99905_771_1_55 e (ec99905_771_1_141 e) (ec99905_771_1_143 e) (ec99905_771_1_179 e) (ec99905_771_1_194 e) (ec99905_771_1_64 e) (ec99905_771_1_144 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec99905_771_1_141 e) (ec99905_771_1_143 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_146 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_771_1_141 e) (ec99905_771_1_41 e) (ec99905_771_1_179 e) (ec99905_771_1_143 e) (ec99905_771_1_194 e) (ec99905_771_1_144 e) (ec99905_771_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec99905_771_1_141 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec99905_771_1_143 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec99905_771_1_41 e) (ec99905_771_1_44 e) ec99905_771_1_50 (ec99905_771_1_150 e) (ec99905_771_1_148 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_771_1_150 e)) (ec99905_771_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec99905_771_1_19 e) ec99905_771_1_22)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_205 e) ec99905_771_1_170 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_771_1_205 e) (ec99905_771_1_75 e) (ec99905_771_1_148 e) ec99905_771_1_121 ec99905_771_1_115 (ec99905_771_1_208 e (ec99905_771_1_41 e) ec99905_771_1_90 (nat_lit 10) (ec99905_771_1_204 e ec99905_771_1_7 (ec99905_771_1_41 e) ec99905_771_1_87 (ec99905_771_1_263 e))) (ec99905_771_1_203 e ec99905_771_1_18 (ec99905_771_1_148 e) (ec99905_771_1_153 e) (ec99905_771_1_206 e)) (ec99905_771_1_60 e ec99905_771_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec99905_771_1_24) (ec99905_771_1_148 e) (ec99905_771_1_75 e) (ec99905_771_1_155 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_771_1_41 e) (nat_lit 10) ec99905_771_1_24 (ec99905_771_1_41 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_771_1_143 e) (ec99905_771_1_41 e) (ec99905_771_1_143 e) (ec99905_771_1_55 e ec99905_771_1_24 (ec99905_771_1_143 e) ec99905_771_1_24 (ec99905_771_1_143 e) (ec99905_771_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_771_1_24) (ec99905_771_1_146 e)) (ec99905_771_1_64 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_771_1_50 ec99905_771_1_24 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_771_1_22)))))))) (ec99905_771_1_223 e ec99905_771_1_160 Bool.true (nat_lit 655359) (ec99905_771_1_222 e ec99905_771_1_47 (ec99905_771_1_167 e) ec99905_771_1_91 ec99905_771_1_111 (ec99905_771_1_221 e ec99905_771_1_24 ec99905_771_1_70 (nat_lit 6552551424) (ec99905_771_1_220 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17177120410173440)) (ec99905_771_1_268 e))) (ec99905_771_1_218 e ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e) (ec99905_771_1_219 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 ec99905_771_1_47 (ec99905_771_1_147 e) (ec99905_771_1_167 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 26214662148) ec99905_771_1_28 (ec99905_771_1_226 e) (Nat.add ec99905_771_1_168 ec99905_771_1_187) ec99905_771_1_47 (ec99905_771_1_147 e) (Nat.mul (nat_lit 6552551424) ec99905_771_1_68) (ec99905_771_1_53 ec99905_771_1_21) (ec99905_771_1_237 e (nat_lit 6552551424) (ec99905_771_1_275 e)) (ec99905_771_1_232 e ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e) (ec99905_771_1_230 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_231 e) ec99905_771_1_168 ec99905_771_1_187 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_231 e) ec99905_771_1_151 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_771_1_231 e) ec99905_771_1_48 (ec99905_771_1_162 e) ec99905_771_1_97 ec99905_771_1_92 (ec99905_771_1_233 e ec99905_771_1_24 ec99905_771_1_58 (nat_lit 100000) (ec99905_771_1_232 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec99905_771_1_272 e))) (ec99905_771_1_228 e ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104 (ec99905_771_1_266 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 404004) ec99905_771_1_31 (ec99905_771_1_200 e) (Nat.add ec99905_771_1_175 ec99905_771_1_172) ec99905_771_1_48 (ec99905_771_1_162 e) (Nat.mul (nat_lit 100000) ec99905_771_1_57) (ec99905_771_1_39 ec99905_771_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_771_1_212 e) ec99905_771_1_24 ec99905_771_1_57 (nat_lit 100000) (ec99905_771_1_211 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_771_1_269 e))) (ec99905_771_1_214 e ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77 (ec99905_771_1_264 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_771_1_212 e) ec99905_771_1_175 ec99905_771_1_172 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_771_1_212 e) ec99905_771_1_166 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_771_1_212 e) ec99905_771_1_42 (ec99905_771_1_45 e) ec99905_771_1_81 ec99905_771_1_112 (ec99905_771_1_217 e ec99905_771_1_24 ec99905_771_1_61 (nat_lit 100) (ec99905_771_1_214 e (nat_lit 1) ec99905_771_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec99905_771_1_269 e))) (ec99905_771_1_211 e ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e) (ec99905_771_1_210 e)) (ec99905_771_1_62 ec99905_771_1_145 (ec99905_771_1_45 e) (ec99905_771_1_62 ec99905_771_1_137 ec99905_771_1_145 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_771_1_137 ec99905_771_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_771_1_137 ec99905_771_1_24 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_771_1_145 ec99905_771_1_137 ec99905_771_1_140.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_771_1_139 (ec99905_771_1_25 e) (ec99905_771_1_6 e ec_h0).1 ec99905_771_1_140.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_771_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec99905_771_1_45 e)) (ec99905_771_1_162 e) ec99905_771_1_126 ec99905_771_1_100 (ec99905_771_1_217 e (ec99905_771_1_45 e) ec99905_771_1_110 (nat_lit 1000) (ec99905_771_1_214 e ec99905_771_1_20 (ec99905_771_1_45 e) (ec99905_771_1_189 e) (ec99905_771_1_210 e))) (ec99905_771_1_211 e ec99905_771_1_9 (ec99905_771_1_162 e) ec99905_771_1_77 (ec99905_771_1_264 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_771_1_25 e) ec99905_771_1_13 ((by decide +kernel))).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_771_1_231 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec99905_771_1_162 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec99905_771_1_147 e) ec99905_771_1_54) ec99905_771_1_122 ec99905_771_1_159 (ec99905_771_1_233 e (ec99905_771_1_162 e) ec99905_771_1_101 (nat_lit 65536) (ec99905_771_1_232 e ec99905_771_1_10 (ec99905_771_1_162 e) ec99905_771_1_104 (ec99905_771_1_266 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_771_1_231 e) (ec99905_771_1_147 e) ec99905_771_1_54 ec99905_771_1_120 ec99905_771_1_89 (ec99905_771_1_228 e ec99905_771_1_21 (ec99905_771_1_147 e) (ec99905_771_1_190 e) (ec99905_771_1_230 e)) (ec99905_771_1_237 e (nat_lit 1048576) (ec99905_771_1_275 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_s841 Bool.false (ec99905_771_1_147 e)).2.1 (ec99905_771_1_125 e))))) (ec99905_771_1_227 e))))) (ec99905_771_1_224 e ec99905_771_1_124 ec99905_771_1_176 Bool.true Bool.false (ec99905_771_1_223 e ec99905_771_1_102 Bool.true (nat_lit 4294280100184062) (ec99905_771_1_222 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_771_1_24 (nat_lit 0) ec99905_771_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_771_1_215 e)) (ec99905_771_1_273 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec99905_771_1_223 e ec99905_771_1_161 Bool.false (nat_lit 655359) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_771_1_215 e) (ec99905_771_1_167 e) (ec99905_771_1_41 e) ec99905_771_1_118 ec99905_771_1_84 (ec99905_771_1_220 e ec99905_771_1_16 (ec99905_771_1_167 e) (ec99905_771_1_156 e) (ec99905_771_1_219 e)) (ec99905_771_1_218 e ec99905_771_1_3 (ec99905_771_1_41 e) ec99905_771_1_78 (ec99905_771_1_265 e)) (ec99905_771_1_281 e ec_h0))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ellScale_s841_oai : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ :=
  ⟨e.large_s841, e.valid.k_ge, by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE ec99905_771_1_24 (ec99905_771_1_1 e)) (ec99905_771_1_282 e ec_h0)))⟩

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841_oai
