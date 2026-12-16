-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2214_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:08:55.560607+00:00
-- url     : https://prove2.me/submissions/25c9e002-4eb1-4265-9d6f-4f8591dc8ab4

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
import Definitions.hex_65.hex_3c.Def_OAIQ841OZ019
import Definitions.hex_e2.hex_c5.Def_OAIQ841OZ022
import Theorems.hex_1e.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_0a.hex_32.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s841
import Theorems.hex_49.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_s841
import Theorems.hex_36.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_50.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s841
import Theorems.hex_12.hex_96.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_s841
import Theorems.hex_d2.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s841
import Theorems.hex_fb.hex_53.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_s841
import Theorems.hex_c1.hex_c2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_s841
import Theorems.hex_f0.hex_7e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s841
import Theorems.hex_1b.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s841
import Theorems.hex_23.hex_d8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_s841
import Theorems.hex_c9.hex_8c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s841
import Theorems.hex_7f.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_s841
import Theorems.hex_78.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_s841
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_41.hex_e8.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale_s841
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

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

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

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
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

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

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
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large_s841, e.valid.k_ge, e.ellScale_s841.2.2, e.valid.b_pos, e.valid.b_le⟩

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

private theorem ec99905_10398_1_35 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.bScale e ec_h0

private theorem ec99905_10398_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).1

private theorem ec99905_10398_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_35 e ec_h0).2

private theorem ec99905_10398_1_48 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec99905_10398_1_49 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e))) (@LE.le Nat instLENat (@Fintype.card (OAI.NumberTheory.Transcendence.Mobile.Layout.B e) (OAI.NumberTheory.Transcendence.Mobile.Layout.finB e)) (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_44 e ec_h0).2.2

private theorem ec99905_10398_1_60 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec99905_10398_1_48 (nat_lit 0)

private theorem ec99905_10398_1_103 :
    @Eq Real ec99905_10398_1_86 ec99905_10398_1_86 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec99905_10398_1_86

private theorem ec99905_10398_1_133 :
    ∀ (y : Real), @LE.le Real Real.instLE ec99905_10398_1_86 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec99905_10398_1_86 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_86

private theorem ec99905_10398_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec99905_10398_1_88 e)

private theorem ec99905_10398_1_175 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_187 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_143 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_143 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_209 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec99905_10398_1_146 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec99905_10398_1_146 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec99905_10398_1_146

private theorem ec99905_10398_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_143 e)

private theorem ec99905_10398_1_295 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)

private theorem ec99905_10398_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec99905_10398_1_71) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (ec99905_10398_1_61 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec99905_10398_1_71 (ec99905_10398_1_61 e) (ec99905_10398_1_49 e ec_h0).1

private theorem ec99905_10398_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_88 e) → @LE.le Real Real.instLE (ec99905_10398_1_88 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_145 e ec99905_10398_1_81 ((by decide +kernel))).2

private theorem ec99905_10398_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec99905_10398_1_81 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec99905_10398_1_369 e).2.1

private theorem ec99905_10398_1_414 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec99905_10398_1_392

private theorem ec99905_10398_1_417 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec99905_10398_1_392)) ec99905_10398_1_392 :=
  ec99905_10398_1_414.2

private theorem ec99905_10398_1_418 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec99905_10398_1_392) :=
  ec99905_10398_1_414.1

private theorem ec99905_10398_1_436 :
    @Eq Real ec99905_10398_1_172 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec99905_10398_1_172 ec99905_10398_1_86 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 ec99905_10398_1_71)

private theorem ec99905_10398_1_507 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) b → @Eq Real x y → @Eq Real a b :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_509 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_481 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec99905_10398_1_481 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_481 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec99905_10398_1_481 e)

private theorem ec99905_10398_1_565 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_392) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_392 ec99905_10398_1_86 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec99905_10398_1_566 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec99905_10398_1_396) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 5) ec99905_10398_1_86)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec99905_10398_1_396 ec99905_10398_1_86 Bool.false (nat_lit 5) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 5))

private theorem ec99905_10398_1_594 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_143 e) → @LE.le Real Real.instLE (ec99905_10398_1_143 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec99905_10398_1_440 e) → @LE.le Real Real.instLE (ec99905_10398_1_440 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_s841 Bool.false (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)

private theorem ec99905_10398_1_596 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_172 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_436

private theorem ec99905_10398_1_621 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_604 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_604 e)

private theorem ec99905_10398_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_645 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec99905_10398_1_645 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_645 e)

private theorem ec99905_10398_1_694 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_696 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_74 ec99905_10398_1_642 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642

private theorem ec99905_10398_1_700 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec99905_10398_1_695

private theorem ec99905_10398_1_704 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec99905_10398_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec99905_10398_1_695

private theorem ec99905_10398_1_771 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_88 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_410 (ec99905_10398_1_88 e) ec99905_10398_1_418 (ec99905_10398_1_43 e ec_h0)

private theorem ec99905_10398_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_88 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec99905_10398_1_410 (ec99905_10398_1_88 e) (ec99905_10398_1_43 e ec_h0) ec99905_10398_1_418

private theorem ec99905_10398_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_756 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_756 e)

private theorem ec99905_10398_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_131 (ec99905_10398_1_807 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_131 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_868 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_868 e)

private theorem ec99905_10398_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_131 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e)

private theorem ec99905_10398_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_890 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_890 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_890 e)

private theorem ec99905_10398_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_143 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_172 (ec99905_10398_1_143 e) ec99905_10398_1_596 (ec99905_10398_1_367 e ec_h0).1

private theorem ec99905_10398_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec99905_10398_1_88 e) ec99905_10398_1_81) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_369 e).1 (ec99905_10398_1_771 e ec_h0)

private theorem ec99905_10398_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_983 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_983 e)

private theorem ec99905_10398_1_1026 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_133 (ec99905_10398_1_143 e) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec99905_10398_1_61 e)).2 (ec99905_10398_1_908 e ec_h0)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841

private theorem ec99905_10398_1_1078 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_215 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1079 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_215 (ec99905_10398_1_1057 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1080 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_215 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1081 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)

private theorem ec99905_10398_1_1084 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1085 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1087 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1091 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1094 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1082 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1082 e)

private theorem ec99905_10398_1_1106 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_205 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1109 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80012) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80012) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80012) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_205 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_205 (ec99905_10398_1_1066 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e)

private theorem ec99905_10398_1_1111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1104 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1104 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_1104 e)

private theorem ec99905_10398_1_1112 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1104 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1104 e)

private theorem ec99905_10398_1_1120 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_39 ec99905_10398_1_245 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697

private theorem ec99905_10398_1_1122 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec99905_10398_1_748 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 7) (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec99905_10398_1_748 e) (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec99905_10398_1_393 (ec99905_10398_1_440 e) Bool.false (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 7)))

private theorem ec99905_10398_1_1248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).1 (ec99905_10398_1_908 e ec_h0) (ec99905_10398_1_915 e ec_h0)

private theorem ec99905_10398_1_1264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_51 (ec99905_10398_1_663 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_875 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e)

private theorem ec99905_10398_1_1314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec99905_10398_1_143 e) (ec99905_10398_1_440 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_143 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec99905_10398_1_440 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec99905_10398_1_594 e).2.2.2.2.2.2.2.2.2.2.1 (ec99905_10398_1_1248 e ec_h0)

private theorem ec99905_10398_1_1343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec99905_10398_1_146 (ec99905_10398_1_137 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_209 ec99905_10398_1_433 (ec99905_10398_1_137 e) (ec99905_10398_1_209 ec99905_10398_1_392 ec99905_10398_1_433 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_392 ec99905_10398_1_146 ec99905_10398_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec99905_10398_1_433 ec99905_10398_1_392 ec99905_10398_1_417)) (ec99905_10398_1_773 e ec_h0)

private theorem ec99905_10398_1_1368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) ec99905_10398_1_14 ec99905_10398_1_289 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_875 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)

private theorem ec99905_10398_1_1393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_124 ec99905_10398_1_774 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)

private theorem ec99905_10398_1_1407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_97 (ec99905_10398_1_820 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)

private theorem ec99905_10398_1_1450 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_66 ec99905_10398_1_467 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e)

private theorem ec99905_10398_1_1456 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_80 (ec99905_10398_1_505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e)

private theorem ec99905_10398_1_1470 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) ec99905_10398_1_8 ec99905_10398_1_293 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1081 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)

private theorem ec99905_10398_1_1473 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) ec99905_10398_1_21 ec99905_10398_1_276 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1107 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)

private theorem ec99905_10398_1_1484 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e)) ec99905_10398_1_86 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_215 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1080 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec99905_10398_1_1470 e)

private theorem ec99905_10398_1_1565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1566 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_654 (ec99905_10398_1_1563 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 94447329657392904297472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 94447329657392904297472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 94447329657392904297472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)

private theorem ec99905_10398_1_1570 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1575 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1567 e)

private theorem ec99905_10398_1_1581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_643 e) ec99905_10398_1_959 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec99905_10398_1_643 e)) (Nat.mul n ec99905_10398_1_959) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_643 e) ec99905_10398_1_959

private theorem ec99905_10398_1_1614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_643 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_641) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_641 (ec99905_10398_1_1562 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_641 (ec99905_10398_1_643 e) (ec99905_10398_1_1562 e) (ec99905_10398_1_1568 e)

private theorem ec99905_10398_1_1619 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_611 (ec99905_10398_1_1558 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e)

private theorem ec99905_10398_1_1628 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec99905_10398_1_799 e)) (Nat.mul (nat_lit 7) ec99905_10398_1_953) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_799 e) ec99905_10398_1_953 (nat_lit 7) (ec99905_10398_1_1565 e ec99905_10398_1_611 (ec99905_10398_1_799 e) (ec99905_10398_1_1558 e) (ec99905_10398_1_1615 e))

private theorem ec99905_10398_1_1636 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_328 ec99905_10398_1_380) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1084 e ec99905_10398_1_166 (ec99905_10398_1_655 e) ec99905_10398_1_328 ec99905_10398_1_380 (ec99905_10398_1_1091 e ec99905_10398_1_86 ec99905_10398_1_280 (nat_lit 20000) (ec99905_10398_1_1078 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec99905_10398_1_1470 e))) (ec99905_10398_1_1080 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 80012) ec99905_10398_1_205 (ec99905_10398_1_1066 e) (Nat.add ec99905_10398_1_344 ec99905_10398_1_960) ec99905_10398_1_166 (ec99905_10398_1_655 e) (Nat.mul (nat_lit 20000) ec99905_10398_1_283) (ec99905_10398_1_231 ec99905_10398_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_1104 e) ec99905_10398_1_86 ec99905_10398_1_283 (nat_lit 20000) (ec99905_10398_1_1109 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012)) (ec99905_10398_1_1473 e))) (ec99905_10398_1_1106 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec99905_10398_1_1112 e ec99905_10398_1_344 ec99905_10398_1_960 Bool.false Bool.false (ec99905_10398_1_1111 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec99905_10398_1_233 e) (nat_lit 0) ec99905_10398_1_329 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1104 e)) (ec99905_10398_1_1109 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_156 (ec99905_10398_1_233 e) ec99905_10398_1_295 (ec99905_10398_1_1026 e ec_h0))) (ec99905_10398_1_1112 e ec99905_10398_1_550 ec99905_10398_1_726 Bool.false Bool.false (ec99905_10398_1_1111 e ec99905_10398_1_166 (ec99905_10398_1_502 e) ec99905_10398_1_327 ec99905_10398_1_350 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec99905_10398_1_1104 e) ec99905_10398_1_86 ec99905_10398_1_275 (nat_lit 20000) (ec99905_10398_1_1106 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80012)) (ec99905_10398_1_1473 e))) (ec99905_10398_1_1109 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 80804) ec99905_10398_1_131 (ec99905_10398_1_807 e) (Nat.add ec99905_10398_1_538 ec99905_10398_1_527) ec99905_10398_1_166 (ec99905_10398_1_502 e) (Nat.mul (nat_lit 20000) ec99905_10398_1_195) (ec99905_10398_1_148 ec99905_10398_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec99905_10398_1_890 e) ec99905_10398_1_86 ec99905_10398_1_195 (nat_lit 20000) (ec99905_10398_1_885 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec99905_10398_1_1368 e))) (ec99905_10398_1_876 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec99905_10398_1_890 e) ec99905_10398_1_538 ec99905_10398_1_527 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec99905_10398_1_890 e) ec99905_10398_1_485 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec99905_10398_1_890 e) ec99905_10398_1_146 (ec99905_10398_1_137 e) ec99905_10398_1_259 ec99905_10398_1_326 (ec99905_10398_1_895 e ec99905_10398_1_86 ec99905_10398_1_207 (nat_lit 100) (ec99905_10398_1_876 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec99905_10398_1_1368 e))) (ec99905_10398_1_885 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e)) (ec99905_10398_1_1343 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_890 e) (ec99905_10398_1_232 e) (ec99905_10398_1_502 e) ec99905_10398_1_360 ec99905_10398_1_292 (ec99905_10398_1_895 e (ec99905_10398_1_137 e) ec99905_10398_1_307 (nat_lit 200) (ec99905_10398_1_876 e ec99905_10398_1_51 (ec99905_10398_1_137 e) (ec99905_10398_1_663 e) (ec99905_10398_1_874 e))) (ec99905_10398_1_885 e ec99905_10398_1_14 (ec99905_10398_1_502 e) ec99905_10398_1_289 (ec99905_10398_1_1264 e)) (ec99905_10398_1_385 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec99905_10398_1_1104 e) (ec99905_10398_1_628 e) (ec99905_10398_1_655 e) ec99905_10398_1_558 ec99905_10398_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_s841 (ec99905_10398_1_1104 e) (ec99905_10398_1_233 e) (ec99905_10398_1_502 e) ec99905_10398_1_318 ec99905_10398_1_354 (ec99905_10398_1_1106 e ec99905_10398_1_21 (ec99905_10398_1_233 e) ec99905_10398_1_276 (ec99905_10398_1_1456 e)) (ec99905_10398_1_1106 e ec99905_10398_1_80 (ec99905_10398_1_502 e) (ec99905_10398_1_505 e) (ec99905_10398_1_1407 e))) (ec99905_10398_1_1109 e ec99905_10398_1_97 (ec99905_10398_1_655 e) (ec99905_10398_1_820 e) (ec99905_10398_1_1110 e)) (ec99905_10398_1_1314 e ec_h0)))))

private theorem ec99905_10398_1_1639 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.mul (Nat.succ (nat_lit 9)) ec99905_10398_1_577) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1085 e ec99905_10398_1_577 Bool.false (nat_lit 9) (ec99905_10398_1_1636 e ec_h0)

private theorem ec99905_10398_1_1641 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) ec99905_10398_1_366 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_606 ec99905_10398_1_366) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1093 e ec99905_10398_1_606 ec99905_10398_1_366 Bool.false Bool.true (ec99905_10398_1_1639 e ec_h0)

private theorem ec99905_10398_1_1652 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_598 (ec99905_10398_1_1554 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_598 (ec99905_10398_1_819 e) (ec99905_10398_1_1554 e) (ec99905_10398_1_1619 e)

private theorem ec99905_10398_1_1656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_606 ec99905_10398_1_366) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1641 e ec_h0 (ec99905_10398_1_1085 e ec99905_10398_1_306 Bool.true (nat_lit 199551) (ec99905_10398_1_1087 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_86 (nat_lit 0) ec99905_10398_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec99905_10398_1_1082 e)) (ec99905_10398_1_1484 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))

private theorem ec99905_10398_1_1677 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_574 (ec99905_10398_1_1537 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_604 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_574) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_574 (ec99905_10398_1_604 e) (ec99905_10398_1_1537 e) (ec99905_10398_1_1652 e)

private theorem ec99905_10398_1_1693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1082 e) (Nat.add ec99905_10398_1_786 ec99905_10398_1_760) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1093 e ec99905_10398_1_786 ec99905_10398_1_760 Bool.true Bool.true (ec99905_10398_1_1093 e ec99905_10398_1_389 ec99905_10398_1_607 Bool.false Bool.true (ec99905_10398_1_1085 e ec99905_10398_1_358 Bool.false (nat_lit 9) (ec99905_10398_1_1084 e ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec99905_10398_1_335 (nat_lit 0) (ec99905_10398_1_1078 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec99905_10398_1_1082 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec99905_10398_1_156 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec99905_10398_1_1085 e ec99905_10398_1_570 Bool.true (nat_lit 63) (ec99905_10398_1_1087 e ec99905_10398_1_461 ec99905_10398_1_153 ec99905_10398_1_379 ec99905_10398_1_317 (ec99905_10398_1_1091 e ec99905_10398_1_429 ec99905_10398_1_357 (nat_lit 10) (ec99905_10398_1_1078 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e))) (ec99905_10398_1_1094 e ec99905_10398_1_86 ec99905_10398_1_281 (nat_lit 7) (ec99905_10398_1_1484 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec99905_10398_1_74 ec99905_10398_1_642 (Nat.add ec99905_10398_1_250 ec99905_10398_1_214) ec99905_10398_1_461 ec99905_10398_1_153 (Nat.mul (nat_lit 10) ec99905_10398_1_176) (Nat.mul (nat_lit 7) ec99905_10398_1_123) (ec99905_10398_1_700 ec99905_10398_1_429 ec99905_10398_1_176 (nat_lit 10) (ec99905_10398_1_696 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697)) (ec99905_10398_1_704 ec99905_10398_1_86 ec99905_10398_1_123 (nat_lit 7) (ec99905_10398_1_694 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10398_1_1120)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec99905_10398_1_695 ec99905_10398_1_439 ec99905_10398_1_152 ec99905_10398_1_250 ec99905_10398_1_214 (ec99905_10398_1_704 ec99905_10398_1_429 ec99905_10398_1_180 (nat_lit 100) (ec99905_10398_1_694 ec99905_10398_1_39 ec99905_10398_1_429 ec99905_10398_1_245 ec99905_10398_1_697)) (ec99905_10398_1_700 ec99905_10398_1_86 ec99905_10398_1_126 (nat_lit 70) (ec99905_10398_1_696 (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec99905_10398_1_1120)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec99905_10398_1_1656 e ec_h0)

private theorem ec99905_10398_1_1694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_228 e) ec99905_10398_1_803 → @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) ec99905_10398_1_928 ec99905_10398_1_803 (ec99905_10398_1_1678 e)

private theorem ec99905_10398_1_1705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_547 (ec99905_10398_1_1513 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_868 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_547) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_547 (ec99905_10398_1_868 e) (ec99905_10398_1_1513 e) (ec99905_10398_1_1677 e)

private theorem ec99905_10398_1_1712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10398_1_587 (ec99905_10398_1_655 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 802640) ec99905_10398_1_215 (ec99905_10398_1_1057 e) (Nat.add ec99905_10398_1_786 ec99905_10398_1_760) ec99905_10398_1_587 (ec99905_10398_1_655 e) (Nat.add ec99905_10398_1_325 ec99905_10398_1_376) (ec99905_10398_1_226 ec99905_10398_1_124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec99905_10398_1_1082 e) ec99905_10398_1_156 ec99905_10398_1_455 ec99905_10398_1_325 ec99905_10398_1_376 (ec99905_10398_1_1080 e ec99905_10398_1_8 ec99905_10398_1_156 ec99905_10398_1_293 (ec99905_10398_1_1450 e)) (ec99905_10398_1_1094 e ec99905_10398_1_429 ec99905_10398_1_352 (nat_lit 64) (ec99905_10398_1_1080 e ec99905_10398_1_66 ec99905_10398_1_429 ec99905_10398_1_467 (ec99905_10398_1_1393 e)))) (ec99905_10398_1_1078 e ec99905_10398_1_124 (ec99905_10398_1_655 e) ec99905_10398_1_774 (ec99905_10398_1_1079 e)) (nat_lit 9) ((by decide +kernel)) (ec99905_10398_1_1693 e ec_h0)

private theorem ec99905_10398_1_1713 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_643 e) ec99905_10398_1_160 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec99905_10398_1_643 e) ec99905_10398_1_160) (ec99905_10398_1_655 e) ec99905_10398_1_587 (ec99905_10398_1_60 (nat_lit 64) (ec99905_10398_1_643 e) ec99905_10398_1_86 (ec99905_10398_1_1248 e ec_h0)) (ec99905_10398_1_1712 e ec_h0)

private theorem ec99905_10398_1_1717 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec99905_10398_1_643 e) ec99905_10398_1_160 (ec99905_10398_1_1713 e ec_h0)

private theorem ec99905_10398_1_1725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_661 e) ec99905_10398_1_978 → @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) ec99905_10398_1_918 ec99905_10398_1_978 (ec99905_10398_1_1706 e)

private theorem ec99905_10398_1_1736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_536 (ec99905_10398_1_1505 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_536 (ec99905_10398_1_1118 e) (ec99905_10398_1_1505 e) (ec99905_10398_1_1705 e)

private theorem ec99905_10398_1_1761 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_504 (ec99905_10398_1_1503 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_756 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_504) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_504 (ec99905_10398_1_756 e) (ec99905_10398_1_1503 e) (ec99905_10398_1_1736 e)

private theorem ec99905_10398_1_1786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_525 e) ec99905_10398_1_759 → @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) ec99905_10398_1_891 ec99905_10398_1_759 (ec99905_10398_1_1762 e)

private theorem ec99905_10398_1_1795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec99905_10398_1_983 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 ec99905_10398_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_453 (ec99905_10398_1_1498 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_453 (ec99905_10398_1_983 e) (ec99905_10398_1_1498 e) (ec99905_10398_1_1761 e)

private theorem ec99905_10398_1_1798 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1725 e (ec99905_10398_1_1581 e (nat_lit 7) (ec99905_10398_1_1614 e))

private theorem ec99905_10398_1_1807 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_918 ec99905_10398_1_978) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1798 e (ec99905_10398_1_221 e (ec99905_10398_1_748 e) (ec99905_10398_1_489 e) (ec99905_10398_1_868 e) (ec99905_10398_1_661 e) (ec99905_10398_1_884 e) (ec99905_10398_1_175 e (nat_lit 7) (ec99905_10398_1_440 e) (ec99905_10398_1_643 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_643 e))) (ec99905_10398_1_1122 e))

private theorem ec99905_10398_1_1814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_815 e) ec99905_10398_1_958 → @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1574 e (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) ec99905_10398_1_862 ec99905_10398_1_958 (ec99905_10398_1_1795 e)

private theorem ec99905_10398_1_1821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_431 (ec99905_10398_1_1492 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_431 (ec99905_10398_1_1025 e) (ec99905_10398_1_1492 e) (ec99905_10398_1_1796 e)

private theorem ec99905_10398_1_1825 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1189) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1189 Bool.false (nat_lit 63) (ec99905_10398_1_1807 e)

private theorem ec99905_10398_1_1840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1339 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1204 ec99905_10398_1_1339) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1204 ec99905_10398_1_1339 Bool.false Bool.true (ec99905_10398_1_1825 e)

private theorem ec99905_10398_1_1845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_394 (ec99905_10398_1_1478 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_394 (ec99905_10398_1_1067 e) (ec99905_10398_1_1478 e) (ec99905_10398_1_1821 e)

private theorem ec99905_10398_1_1868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_371 (ec99905_10398_1_1448 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_371 (ec99905_10398_1_1268 e) (ec99905_10398_1_1448 e) (ec99905_10398_1_1845 e)

private theorem ec99905_10398_1_1888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_353 (ec99905_10398_1_1347 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_353 (ec99905_10398_1_1293 e) (ec99905_10398_1_1347 e) (ec99905_10398_1_1868 e)

private theorem ec99905_10398_1_1909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_334) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_334 (ec99905_10398_1_1324 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_334 (ec99905_10398_1_143 e) (ec99905_10398_1_1324 e) (ec99905_10398_1_1888 e)

private theorem ec99905_10398_1_1916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1814 e (ec99905_10398_1_1628 e)

private theorem ec99905_10398_1_1924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_862 ec99905_10398_1_958) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1916 e (ec99905_10398_1_507 e (ec99905_10398_1_748 e) (ec99905_10398_1_489 e) (ec99905_10398_1_983 e) (ec99905_10398_1_815 e) (ec99905_10398_1_986 e) (ec99905_10398_1_510 e (nat_lit 7) (ec99905_10398_1_440 e) (ec99905_10398_1_799 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec99905_10398_1_799 e))) (ec99905_10398_1_1122 e))

private theorem ec99905_10398_1_1932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_143 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_787) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_143 e) ec99905_10398_1_787 (nat_lit 5) (ec99905_10398_1_1909 e)

private theorem ec99905_10398_1_1937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_238 (ec99905_10398_1_1125 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_238 (ec99905_10398_1_1068 e) (ec99905_10398_1_1125 e) (ec99905_10398_1_1910 e)

private theorem ec99905_10398_1_1950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1169) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1169 Bool.false (nat_lit 63) (ec99905_10398_1_1924 e)

private theorem ec99905_10398_1_1953 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_188 (ec99905_10398_1_1020 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1955 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (ec99905_10398_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec99905_10398_1_654 ec99905_10398_1_188) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1565 e ec99905_10398_1_188 (ec99905_10398_1_481 e) (ec99905_10398_1_1020 e) (ec99905_10398_1_1937 e)

private theorem ec99905_10398_1_1962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1175 ec99905_10398_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1175 ec99905_10398_1_1115 Bool.false Bool.false (ec99905_10398_1_1950 e)

private theorem ec99905_10398_1_1968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec99905_10398_1_481 e)) (Nat.mul (nat_lit 5) ec99905_10398_1_752) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1575 e (ec99905_10398_1_481 e) ec99905_10398_1_752 (nat_lit 5) (ec99905_10398_1_1955 e)

private theorem ec99905_10398_1_1971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_113 (ec99905_10398_1_943 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_113 (ec99905_10398_1_88 e) (ec99905_10398_1_943 e) (ec99905_10398_1_1953 e)

private theorem ec99905_10398_1_1978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_68 (ec99905_10398_1_740 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_68 ec99905_10398_1_396 (ec99905_10398_1_740 e) (ec99905_10398_1_1971 e)

private theorem ec99905_10398_1_1991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e) ec99905_10398_1_41 ec99905_10398_1_265 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1569 e ec99905_10398_1_41 (ec99905_10398_1_592 e) ec99905_10398_1_265 (ec99905_10398_1_1978 e)

private theorem ec99905_10398_1_2001 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 94447329657392904297472) ec99905_10398_1_654 (ec99905_10398_1_1563 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec99905_10398_1_86) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec99905_10398_1_654 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1566 e (nat_lit 1) ec99905_10398_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 94447329657392904297472)) (ec99905_10398_1_1991 e)

private theorem ec99905_10398_1_2007 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec99905_10398_1_86)) (Nat.mul (nat_lit 18446744073709551616) ec99905_10398_1_670) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1573 e ec99905_10398_1_86 ec99905_10398_1_670 (nat_lit 18446744073709551616) (ec99905_10398_1_2001 e)

private theorem ec99905_10398_1_2018 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec99905_10398_1_1567 e) (ec99905_10398_1_643 e) ec99905_10398_1_959 → @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1572 e ec99905_10398_1_160 (ec99905_10398_1_643 e) ec99905_10398_1_683 ec99905_10398_1_959 (ec99905_10398_1_2007 e)

private theorem ec99905_10398_1_2028 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1694 e (ec99905_10398_1_1932 e)

private theorem ec99905_10398_1_2029 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_928 ec99905_10398_1_803) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2028 e (ec99905_10398_1_221 e ec99905_10398_1_396 ec99905_10398_1_147 (ec99905_10398_1_604 e) (ec99905_10398_1_228 e) (ec99905_10398_1_621 e) (ec99905_10398_1_175 e (nat_lit 5) ec99905_10398_1_86 (ec99905_10398_1_143 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_422 e) (ec99905_10398_1_143 e) (ec99905_10398_1_422 e) (ec99905_10398_1_199 e ec99905_10398_1_86 (ec99905_10398_1_422 e) ec99905_10398_1_86 (ec99905_10398_1_422 e) (ec99905_10398_1_187 e) ec99905_10398_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec99905_10398_1_422 e))) (ec99905_10398_1_187 e))) ec99905_10398_1_566)

private theorem ec99905_10398_1_2030 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec99905_10398_1_160 (ec99905_10398_1_643 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2018 e (ec99905_10398_1_1614 e)

private theorem ec99905_10398_1_2031 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1127) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1127 Bool.false (nat_lit 63) (ec99905_10398_1_2029 e)

private theorem ec99905_10398_1_2032 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1121 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1139 ec99905_10398_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1139 ec99905_10398_1_1121 Bool.false Bool.true (ec99905_10398_1_2031 e)

private theorem ec99905_10398_1_2066 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1786 e (ec99905_10398_1_1968 e)

private theorem ec99905_10398_1_2067 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_891 ec99905_10398_1_759) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_2066 e (ec99905_10398_1_507 e ec99905_10398_1_396 ec99905_10398_1_147 (ec99905_10398_1_756 e) (ec99905_10398_1_525 e) (ec99905_10398_1_777 e) (ec99905_10398_1_510 e (nat_lit 5) ec99905_10398_1_86 (ec99905_10398_1_481 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec99905_10398_1_645 e) (ec99905_10398_1_481 e) (ec99905_10398_1_645 e) (ec99905_10398_1_511 e ec99905_10398_1_86 (ec99905_10398_1_645 e) ec99905_10398_1_86 (ec99905_10398_1_645 e) (ec99905_10398_1_509 e) ec99905_10398_1_103 (ec99905_10398_1_648 e)) (ec99905_10398_1_509 e))) ec99905_10398_1_566)

private theorem ec99905_10398_1_2073 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 63)) ec99905_10398_1_1102) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1102 Bool.false (nat_lit 63) (ec99905_10398_1_2067 e)

private theorem ec99905_10398_1_2093 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_683 ec99905_10398_1_959) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2030 e (ec99905_10398_1_1717 e ec_h0)

private theorem ec99905_10398_1_2099 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.mul (Nat.succ (nat_lit 1279)) ec99905_10398_1_1116) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1570 e ec99905_10398_1_1116 Bool.true (nat_lit 1279) (ec99905_10398_1_2093 e ec_h0)

private theorem ec99905_10398_1_2169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1175 ec99905_10398_1_1115) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1962 e (ec99905_10398_1_2073 e)

private theorem ec99905_10398_1_2171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1440 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1345 ec99905_10398_1_1440) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1345 ec99905_10398_1_1440 Bool.false Bool.true (ec99905_10398_1_2169 e)

private theorem ec99905_10398_1_2186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1139 ec99905_10398_1_1121) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2032 e (ec99905_10398_1_2099 e ec_h0)

private theorem ec99905_10398_1_2199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1204 ec99905_10398_1_1339) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1840 e (ec99905_10398_1_2186 e ec_h0)

private theorem ec99905_10398_1_2213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1345 ec99905_10398_1_1440) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_2171 e (ec99905_10398_1_2199 e ec_h0)

private theorem ec99905_10398_1_2214_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) ec99905_10398_1_1472 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec99905_10398_1_1567 e) (Nat.add ec99905_10398_1_1475 ec99905_10398_1_1472) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec99905_10398_1_1571 e ec99905_10398_1_1475 ec99905_10398_1_1472 Bool.true Bool.true (ec99905_10398_1_2213 e ec_h0)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2214_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_10398_1_2214_s841_oai
