-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_5880_1_297_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:09:38.798779+00:00
-- url     : https://prove2.me/submissions/96098053-b627-462e-979a-4c384bdedbef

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
import Definitions.hex_27.hex_05.Def_OAIQ841OZ020
import Theorems.hex_da.hex_5d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_s841
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_42.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_s841
import Theorems.hex_b4.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_s841
import Theorems.hex_7c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_s841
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
import Theorems.hex_70.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_s841
import Theorems.hex_e4.hex_05.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s841
import Theorems.hex_b6.hex_d5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_s841
import Theorems.hex_49.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_s841
import Theorems.hex_f6.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s841
import Theorems.hex_f1.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_s841
import Theorems.hex_5c.hex_2b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_s841
import Theorems.hex_ec.hex_ef.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl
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

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem neg_rule (x : ℝ) : -x = -ₗ x := rfl

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem negate (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (-x) 1 (!s) n d := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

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

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Steps
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three local collapse steps

We start with a machine for a unit specialization of the source. The
de Rham vectors are also assumed reasonably small. There is a trail
(with controlled rank and precision costs) to a down gate:

* Bridge: exact gauge change, then perturb.
* Terminal: remark exactly, localize, invoke the terminal criterion.
* Archimedean: remark exactly, localize, nudge via clock gauge, undo
  the localization, and perturb samples.

No boundedness of any intermediate machine is needed.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

variable {σ : GQ} {g : GL e.B e.Z}

private theorem ec48820_5880_1_5 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841 e ec_h0

private theorem ec48820_5880_1_16 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec48820_5880_1_33 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5880_1_18 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LE.le Real Real.instLE (ec48820_5880_1_18 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_s841 Bool.false (ec48820_5880_1_18 e)

private theorem ec48820_5880_1_44 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec48820_5880_1_31 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec48820_5880_1_31 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_s841 ec48820_5880_1_31

private theorem ec48820_5880_1_81 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_14)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_14)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5880_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5880_1_18 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LE.le Real Real.instLE (ec48820_5880_1_18 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_14) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5880_1_33 e ec48820_5880_1_14 ((by decide +kernel))).2

private theorem ec48820_5880_1_82 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_13)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5880_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5880_1_18 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec48820_5880_1_18 e) → @LE.le Real Real.instLE (ec48820_5880_1_18 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_13) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5880_1_33 e ec48820_5880_1_13 ((by decide +kernel))).2

private theorem ec48820_5880_1_89 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec48820_5880_1_18 e) ec48820_5880_1_13)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48820_5880_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5880_1_18 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec48820_5880_1_82 e).2.1

private theorem ec48820_5880_1_105 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5880_1_99)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5880_1_99)) ec48820_5880_1_99) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 ec48820_5880_1_99

private theorem ec48820_5880_1_106 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec48820_5880_1_99) :=
  ec48820_5880_1_105.1

private theorem ec48820_5880_1_107 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec48820_5880_1_99)) ec48820_5880_1_99 :=
  ec48820_5880_1_105.2

private theorem ec48820_5880_1_154 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec48820_5880_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec48820_5880_1_21)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 ec48820_5880_1_99 ec48820_5880_1_21 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))

private theorem ec48820_5880_1_165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 ec48820_5880_1_17 ec48820_5880_1_159 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159

private theorem ec48820_5880_1_166 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159

private theorem ec48820_5880_1_167 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5880_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159

private theorem ec48820_5880_1_169 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5880_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5880_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 ec48820_5880_1_164

private theorem ec48820_5880_1_170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5880_1_164 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec48820_5880_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 ec48820_5880_1_164

private theorem ec48820_5880_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec48820_5880_1_18 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_s841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5880_1_104 (ec48820_5880_1_18 e) ec48820_5880_1_106 (ec48820_5880_1_5 e ec_h0)

private theorem ec48820_5880_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48820_5880_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48820_5880_1_18 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s841 Bool.false ec48820_5880_1_104 (ec48820_5880_1_18 e) (ec48820_5880_1_5 e ec_h0) ec48820_5880_1_106

private theorem ec48820_5880_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec48820_5880_1_184 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec48820_5880_1_184 e))) (ec48820_5880_1_184 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec48820_5880_1_184 e)

private theorem ec48820_5880_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)

private theorem ec48820_5880_1_201 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) ec48820_5880_1_27 (ec48820_5880_1_193 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)

private theorem ec48820_5880_1_202 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)

private theorem ec48820_5880_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5880_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e)

private theorem ec48820_5880_1_204 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_200 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5880_1_200 e)

private theorem ec48820_5880_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) ec48820_5880_1_43 (ec48820_5880_1_210 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)

private theorem ec48820_5880_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)

private theorem ec48820_5880_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5880_1_43 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)

private theorem ec48820_5880_1_215 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 802640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 802640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 802640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)

private theorem ec48820_5880_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_212 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_212 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5880_1_212 e)

private theorem ec48820_5880_1_230 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 ec48820_5880_1_0 ec48820_5880_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 ec48820_5880_1_0 ec48820_5880_1_112 ec48820_5880_1_55 ec48820_5880_1_165

private theorem ec48820_5880_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) ec48820_5880_1_12 (ec48820_5880_1_161 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_202 e ec48820_5880_1_12 (ec48820_5880_1_36 e) (ec48820_5880_1_161 e) (ec48820_5880_1_201 e)

private theorem ec48820_5880_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2143600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2143600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2143600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)

private theorem ec48820_5880_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_74 (ec48820_5880_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)

private theorem ec48820_5880_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2143600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2143600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2143600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5880_1_74 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)

private theorem ec48820_5880_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2143600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2143600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2143600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_74 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)

private theorem ec48820_5880_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_243 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5880_1_243 e)

private theorem ec48820_5880_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) ec48820_5880_1_22 (ec48820_5880_1_194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_215 e ec48820_5880_1_22 ec48820_5880_1_112 (ec48820_5880_1_194 e) (ec48820_5880_1_211 e)

private theorem ec48820_5880_1_255 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) ec48820_5880_1_4 ec48820_5880_1_61 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_202 e ec48820_5880_1_4 (ec48820_5880_1_130 e) ec48820_5880_1_61 (ec48820_5880_1_234 e)

private theorem ec48820_5880_1_256 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469781524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469781524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469781524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)

private theorem ec48820_5880_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469781524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469781524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469781524) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec48820_5880_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)

private theorem ec48820_5880_1_258 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469781524) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469781524) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469781524) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)

private theorem ec48820_5880_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_71 (ec48820_5880_1_254 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)

private theorem ec48820_5880_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48820_5880_1_260 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec48820_5880_1_260 e)

private theorem ec48820_5880_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) ec48820_5880_1_10 ec48820_5880_1_127 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_215 e ec48820_5880_1_10 (ec48820_5880_1_130 e) ec48820_5880_1_127 (ec48820_5880_1_253 e)

private theorem ec48820_5880_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) ec48820_5880_1_1 ec48820_5880_1_52 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_215 e ec48820_5880_1_1 ec48820_5880_1_35 ec48820_5880_1_52 (ec48820_5880_1_267 e)

private theorem ec48820_5880_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_66 (ec48820_5880_1_232 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_66 ec48820_5880_1_99 (ec48820_5880_1_232 e) (ec48820_5880_1_240 e)

private theorem ec48820_5880_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e)) ec48820_5880_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_43 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_213 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5880_1_268 e)

private theorem ec48820_5880_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_67 (ec48820_5880_1_252 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_67 (ec48820_5880_1_119 e) (ec48820_5880_1_252 e) (ec48820_5880_1_259 e)

private theorem ec48820_5880_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_51 (ec48820_5880_1_229 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_51 ec48820_5880_1_115 (ec48820_5880_1_229 e) (ec48820_5880_1_269 e)

private theorem ec48820_5880_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_41 (ec48820_5880_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_41 (ec48820_5880_1_36 e) (ec48820_5880_1_223 e) (ec48820_5880_1_272 e)

private theorem ec48820_5880_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)) (ec48820_5880_1_36 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_74 ec48820_5880_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_242 e ec48820_5880_1_41 (ec48820_5880_1_36 e) (ec48820_5880_1_223 e) (ec48820_5880_1_272 e)

private theorem ec48820_5880_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_56 (ec48820_5880_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_56 (ec48820_5880_1_117 e) (ec48820_5880_1_237 e) (ec48820_5880_1_271 e)

private theorem ec48820_5880_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e)) (ec48820_5880_1_117 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_71 ec48820_5880_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_256 e ec48820_5880_1_56 (ec48820_5880_1_117 e) (ec48820_5880_1_237 e) (ec48820_5880_1_271 e)

private theorem ec48820_5880_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_26 (ec48820_5880_1_208 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_26 ec48820_5880_1_112 (ec48820_5880_1_208 e) (ec48820_5880_1_273 e)

private theorem ec48820_5880_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_15 (ec48820_5880_1_160 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_15 (ec48820_5880_1_130 e) (ec48820_5880_1_160 e) (ec48820_5880_1_277 e)

private theorem ec48820_5880_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_45 (ec48820_5880_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_45 (ec48820_5880_1_138 e) (ec48820_5880_1_233 e) (ec48820_5880_1_275 e)

private theorem ec48820_5880_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) ec48820_5880_1_3 ec48820_5880_1_54 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_238 e ec48820_5880_1_3 (ec48820_5880_1_131 e) ec48820_5880_1_54 (ec48820_5880_1_278 e)

private theorem ec48820_5880_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e)) ec48820_5880_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48820_5880_1_74 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_242 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2143600)) (ec48820_5880_1_280 e)

private theorem ec48820_5880_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_25 (ec48820_5880_1_231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_25 (ec48820_5880_1_148 e) (ec48820_5880_1_231 e) (ec48820_5880_1_279 e)

private theorem ec48820_5880_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_11 (ec48820_5880_1_207 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_11 (ec48820_5880_1_184 e) (ec48820_5880_1_207 e) (ec48820_5880_1_282 e)

private theorem ec48820_5880_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) ec48820_5880_1_2 ec48820_5880_1_53 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_258 e ec48820_5880_1_2 (ec48820_5880_1_190 e) ec48820_5880_1_53 (ec48820_5880_1_283 e)

private theorem ec48820_5880_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_176 ec48820_5880_1_181) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_265 e ec48820_5880_1_176 ec48820_5880_1_181 Bool.false Bool.false (ec48820_5880_1_261 e (ec48820_5880_1_148 e) (ec48820_5880_1_138 e) ec48820_5880_1_122 ec48820_5880_1_129 (ec48820_5880_1_257 e ec48820_5880_1_25 (ec48820_5880_1_148 e) (ec48820_5880_1_231 e) (ec48820_5880_1_279 e)) (ec48820_5880_1_256 e ec48820_5880_1_45 (ec48820_5880_1_138 e) (ec48820_5880_1_233 e) (ec48820_5880_1_275 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_s841 (ec48820_5880_1_138 e)).2) (ec48820_5880_1_263 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_5880_1_128 e)) (ec48820_5880_1_184 e) ec48820_5880_1_151 ec48820_5880_1_110 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec48820_5880_1_260 e) (ec48820_5880_1_128 e) ec48820_5880_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5880_1_260 e) (ec48820_5880_1_117 e) ec48820_5880_1_141 (nat_lit 100) (ec48820_5880_1_276 e))) (ec48820_5880_1_256 e ec48820_5880_1_11 (ec48820_5880_1_184 e) (ec48820_5880_1_207 e) (ec48820_5880_1_282 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s841 (ec48820_5880_1_184 e) (ec48820_5880_1_117 e) Bool.true (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec48820_5880_1_114 (ec48820_5880_1_117 e) Bool.true (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.negate ec48820_5880_1_99 Bool.false (nat_lit 100) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s841 (nat_lit 100))))))

private theorem ec48820_5880_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) ec48820_5880_1_225 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_222 ec48820_5880_1_225) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_265 e ec48820_5880_1_222 ec48820_5880_1_225 Bool.false Bool.true (ec48820_5880_1_285 e)

private theorem ec48820_5880_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5880_1_156 (ec48820_5880_1_130 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 802640) ec48820_5880_1_43 (ec48820_5880_1_210 e) (Nat.add ec48820_5880_1_191 ec48820_5880_1_175) ec48820_5880_1_156 (ec48820_5880_1_130 e) (Nat.add ec48820_5880_1_69 ec48820_5880_1_103) (ec48820_5880_1_48 ec48820_5880_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5880_1_212 e) ec48820_5880_1_35 ec48820_5880_1_125 ec48820_5880_1_69 ec48820_5880_1_103 (ec48820_5880_1_213 e ec48820_5880_1_1 ec48820_5880_1_35 ec48820_5880_1_52 (ec48820_5880_1_267 e)) (ec48820_5880_1_218 e ec48820_5880_1_112 ec48820_5880_1_85 (nat_lit 64) (ec48820_5880_1_213 e ec48820_5880_1_22 ec48820_5880_1_112 (ec48820_5880_1_194 e) (ec48820_5880_1_211 e)))) (ec48820_5880_1_214 e ec48820_5880_1_10 (ec48820_5880_1_130 e) ec48820_5880_1_127 (ec48820_5880_1_253 e)) (nat_lit 9) ((by decide +kernel)) (ec48820_5880_1_221 e ec48820_5880_1_191 ec48820_5880_1_175 Bool.true Bool.true (ec48820_5880_1_221 e ec48820_5880_1_90 ec48820_5880_1_158 Bool.false Bool.true (ec48820_5880_1_219 e ec48820_5880_1_73 Bool.false (nat_lit 9) (ec48820_5880_1_217 e ec48820_5880_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5880_1_70 (nat_lit 0) (ec48820_5880_1_214 e ec48820_5880_1_1 ec48820_5880_1_35 ec48820_5880_1_52 (ec48820_5880_1_267 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_s841 (ec48820_5880_1_212 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_s841 ec48820_5880_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s841 Bool.false)))) (ec48820_5880_1_219 e ec48820_5880_1_157 Bool.true (nat_lit 63) (ec48820_5880_1_220 e ec48820_5880_1_118 ec48820_5880_1_30 ec48820_5880_1_94 ec48820_5880_1_65 (ec48820_5880_1_216 e ec48820_5880_1_112 ec48820_5880_1_86 (nat_lit 10) (ec48820_5880_1_214 e ec48820_5880_1_22 ec48820_5880_1_112 (ec48820_5880_1_194 e) (ec48820_5880_1_211 e))) (ec48820_5880_1_218 e ec48820_5880_1_21 ec48820_5880_1_50 (nat_lit 7) (ec48820_5880_1_270 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_s841 (nat_lit 680) ec48820_5880_1_17 ec48820_5880_1_159 (Nat.add ec48820_5880_1_60 ec48820_5880_1_42) ec48820_5880_1_118 ec48820_5880_1_30 (Nat.mul (nat_lit 10) ec48820_5880_1_38) (Nat.mul (nat_lit 7) ec48820_5880_1_23) (ec48820_5880_1_170 ec48820_5880_1_112 ec48820_5880_1_38 (nat_lit 10) (ec48820_5880_1_166 ec48820_5880_1_0 ec48820_5880_1_112 ec48820_5880_1_55 ec48820_5880_1_165)) (ec48820_5880_1_169 ec48820_5880_1_21 ec48820_5880_1_23 (nat_lit 7) (ec48820_5880_1_167 (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5880_1_230)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 ec48820_5880_1_164 ec48820_5880_1_121 ec48820_5880_1_29 ec48820_5880_1_60 ec48820_5880_1_42 (ec48820_5880_1_169 ec48820_5880_1_112 ec48820_5880_1_46 (nat_lit 100) (ec48820_5880_1_167 ec48820_5880_1_0 ec48820_5880_1_112 ec48820_5880_1_55 ec48820_5880_1_165)) (ec48820_5880_1_170 ec48820_5880_1_21 ec48820_5880_1_24 (nat_lit 70) (ec48820_5880_1_166 (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec48820_5880_1_230)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2))))) (ec48820_5880_1_221 e ec48820_5880_1_155 ec48820_5880_1_79 Bool.false Bool.true (ec48820_5880_1_219 e ec48820_5880_1_149 Bool.false (nat_lit 9) (ec48820_5880_1_217 e ec48820_5880_1_32 (ec48820_5880_1_130 e) ec48820_5880_1_62 ec48820_5880_1_75 (ec48820_5880_1_216 e ec48820_5880_1_21 ec48820_5880_1_57 (nat_lit 20000) (ec48820_5880_1_214 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 802640)) (ec48820_5880_1_268 e))) (ec48820_5880_1_213 e ec48820_5880_1_10 (ec48820_5880_1_130 e) ec48820_5880_1_127 (ec48820_5880_1_253 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 80804) ec48820_5880_1_27 (ec48820_5880_1_193 e) (Nat.add ec48820_5880_1_147 ec48820_5880_1_144) ec48820_5880_1_32 (ec48820_5880_1_130 e) (Nat.mul (nat_lit 20000) ec48820_5880_1_40) (ec48820_5880_1_28 ec48820_5880_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec48820_5880_1_200 e) ec48820_5880_1_21 ec48820_5880_1_40 (nat_lit 20000) (ec48820_5880_1_199 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5880_1_255 e))) (ec48820_5880_1_203 e ec48820_5880_1_4 (ec48820_5880_1_130 e) ec48820_5880_1_61 (ec48820_5880_1_234 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec48820_5880_1_200 e) ec48820_5880_1_147 ec48820_5880_1_144 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec48820_5880_1_200 e) ec48820_5880_1_132 Bool.false (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s841 (ec48820_5880_1_200 e) ec48820_5880_1_31 (ec48820_5880_1_36 e) ec48820_5880_1_58 ec48820_5880_1_68 (ec48820_5880_1_204 e ec48820_5880_1_21 ec48820_5880_1_39 (nat_lit 100) (ec48820_5880_1_203 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80804)) (ec48820_5880_1_255 e))) (ec48820_5880_1_199 e ec48820_5880_1_12 (ec48820_5880_1_36 e) (ec48820_5880_1_161 e) (ec48820_5880_1_201 e)) (ec48820_5880_1_44 ec48820_5880_1_115 (ec48820_5880_1_36 e) (ec48820_5880_1_44 ec48820_5880_1_99 ec48820_5880_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec48820_5880_1_99 ec48820_5880_1_31 ec48820_5880_1_154) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s841 ec48820_5880_1_115 ec48820_5880_1_99 ec48820_5880_1_107)) (ec48820_5880_1_183 e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s841 (ec48820_5880_1_200 e) (ec48820_5880_1_47 e) (ec48820_5880_1_130 e) ec48820_5880_1_72 ec48820_5880_1_59 (ec48820_5880_1_204 e (ec48820_5880_1_36 e) ec48820_5880_1_63 (nat_lit 200) (ec48820_5880_1_203 e ec48820_5880_1_12 (ec48820_5880_1_36 e) (ec48820_5880_1_161 e) (ec48820_5880_1_201 e))) (ec48820_5880_1_199 e ec48820_5880_1_4 (ec48820_5880_1_130 e) ec48820_5880_1_61 (ec48820_5880_1_234 e)) (ec48820_5880_1_89 e)))))) (ec48820_5880_1_219 e ec48820_5880_1_64 Bool.true (nat_lit 199551) (ec48820_5880_1_220 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5880_1_21 (nat_lit 0) ec48820_5880_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5880_1_212 e)) (ec48820_5880_1_270 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))))

private theorem ec48820_5880_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_113 ec48820_5880_1_162) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec48820_5880_1_265 e ec48820_5880_1_113 ec48820_5880_1_162 Bool.true Bool.false (ec48820_5880_1_264 e ec48820_5880_1_101 Bool.true (nat_lit 516508834063867445247) (ec48820_5880_1_262 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5880_1_21 (nat_lit 0) ec48820_5880_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5880_1_260 e)) (ec48820_5880_1_256 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2066035336255469781524)) (ec48820_5880_1_284 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841)) (ec48820_5880_1_263 e (ec48820_5880_1_184 e) (ec48820_5880_1_190 e) ec48820_5880_1_108 ec48820_5880_1_92 (ec48820_5880_1_257 e ec48820_5880_1_11 (ec48820_5880_1_184 e) (ec48820_5880_1_207 e) (ec48820_5880_1_282 e)) (ec48820_5880_1_256 e ec48820_5880_1_2 (ec48820_5880_1_190 e) ec48820_5880_1_53 (ec48820_5880_1_283 e)) (ec48820_5880_1_189 e).2)

private theorem ec48820_5880_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5880_1_117 e) ec48820_5880_1_34 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_s841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec48820_5880_1_117 e) ec48820_5880_1_34) (ec48820_5880_1_130 e) ec48820_5880_1_156 (ec48820_5880_1_16 (nat_lit 64) (ec48820_5880_1_117 e) ec48820_5880_1_21 ((ec48820_5880_1_82 e).1 (ec48820_5880_1_182 e ec_h0))) (ec48820_5880_1_287 e ec_h0)

private theorem ec48820_5880_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec48820_5880_1_34 (ec48820_5880_1_117 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_s841 (ec48820_5880_1_117 e) ec48820_5880_1_34 (ec48820_5880_1_289 e ec_h0)

private theorem ec48820_5880_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add ec48820_5880_1_209 ec48820_5880_1_227) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_250 e ec48820_5880_1_209 ec48820_5880_1_227 Bool.true Bool.true (ec48820_5880_1_250 e ec48820_5880_1_195 ec48820_5880_1_116 Bool.false Bool.true (ec48820_5880_1_249 e ec48820_5880_1_188 Bool.false (nat_lit 4999) (ec48820_5880_1_248 e ec48820_5880_1_115 (ec48820_5880_1_36 e) ec48820_5880_1_139 ec48820_5880_1_136 (ec48820_5880_1_241 e ec48820_5880_1_51 ec48820_5880_1_115 (ec48820_5880_1_229 e) (ec48820_5880_1_269 e)) (ec48820_5880_1_274 e) (ec48820_5880_1_183 e ec_h0))) (ec48820_5880_1_249 e ec48820_5880_1_96 Bool.true (nat_lit 499509) (ec48820_5880_1_247 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48820_5880_1_21 (nat_lit 0) ec48820_5880_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s841 (ec48820_5880_1_243 e)) (ec48820_5880_1_281 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s841))) (ec48820_5880_1_250 e ec48820_5880_1_174 ec48820_5880_1_197 Bool.true Bool.false (ec48820_5880_1_249 e ec48820_5880_1_168 Bool.true (nat_lit 6) (ec48820_5880_1_247 e ec48820_5880_1_121 ec48820_5880_1_29 ec48820_5880_1_134 ec48820_5880_1_97 (ec48820_5880_1_245 e ec48820_5880_1_112 ec48820_5880_1_126 (nat_lit 100) (ec48820_5880_1_241 e ec48820_5880_1_26 ec48820_5880_1_112 (ec48820_5880_1_208 e) (ec48820_5880_1_273 e))) (ec48820_5880_1_246 e ec48820_5880_1_21 ec48820_5880_1_83 (nat_lit 70) (ec48820_5880_1_281 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_s841.2)) (ec48820_5880_1_249 e ec48820_5880_1_196 Bool.false (nat_lit 4999) (ec48820_5880_1_244 e ec48820_5880_1_99 ec48820_5880_1_115 ec48820_5880_1_153 ec48820_5880_1_140 (ec48820_5880_1_241 e ec48820_5880_1_66 ec48820_5880_1_99 (ec48820_5880_1_232 e) (ec48820_5880_1_240 e)) (ec48820_5880_1_242 e ec48820_5880_1_51 ec48820_5880_1_115 (ec48820_5880_1_229 e) (ec48820_5880_1_269 e)) ec48820_5880_1_107)))

private theorem ec48820_5880_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) ec48820_5880_1_251 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_243 e) (Nat.add ec48820_5880_1_235 ec48820_5880_1_251) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_250 e ec48820_5880_1_235 ec48820_5880_1_251 Bool.true Bool.false (ec48820_5880_1_291 e ec_h0)

private theorem ec48820_5880_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_93 ec48820_5880_1_141) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_262 e ec48820_5880_1_34 (ec48820_5880_1_117 e) ec48820_5880_1_93 ec48820_5880_1_141 (ec48820_5880_1_266 e ec48820_5880_1_21 ec48820_5880_1_84 (nat_lit 18446744073709551616) (ec48820_5880_1_257 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2066035336255469781524)) (ec48820_5880_1_284 e))) (ec48820_5880_1_276 e) (ec48820_5880_1_290 e ec_h0)

private theorem ec48820_5880_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.mul (Nat.succ (nat_lit 27)) ec48820_5880_1_172) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_264 e ec48820_5880_1_172 Bool.true (nat_lit 27) (ec48820_5880_1_293 e ec_h0)

private theorem ec48820_5880_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_192 ec48820_5880_1_180) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_265 e ec48820_5880_1_192 ec48820_5880_1_180 Bool.false Bool.true (ec48820_5880_1_261 e (ec48820_5880_1_138 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec48820_5880_1_119 e)) ec48820_5880_1_135 ec48820_5880_1_150 (ec48820_5880_1_257 e ec48820_5880_1_45 (ec48820_5880_1_138 e) (ec48820_5880_1_233 e) (ec48820_5880_1_275 e)) (ec48820_5880_1_257 e ec48820_5880_1_67 (ec48820_5880_1_119 e) (ec48820_5880_1_252 e) (ec48820_5880_1_259 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec48820_5880_1_119 e))) (ec48820_5880_1_294 e ec_h0)

private theorem ec48820_5880_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48820_5880_1_260 e) (Nat.add ec48820_5880_1_222 ec48820_5880_1_225) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec48820_5880_1_286 e (ec48820_5880_1_295 e ec_h0)

private theorem ec48820_5880_1_297_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48820_5880_1_146 e) (ec48820_5880_1_187 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec48820_5880_1_146 e) (ec48820_5880_1_187 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_s841 (nat_lit 2143600) ec48820_5880_1_74 (ec48820_5880_1_236 e) (Nat.add ec48820_5880_1_235 ec48820_5880_1_251) (ec48820_5880_1_292 e ec_h0 (ec48820_5880_1_250 e ec48820_5880_1_224 ec48820_5880_1_228 Bool.false Bool.false (ec48820_5880_1_250 e ec48820_5880_1_185 ec48820_5880_1_186 Bool.false Bool.false (ec48820_5880_1_249 e ec48820_5880_1_178 Bool.false (nat_lit 4999) (ec48820_5880_1_244 e ec48820_5880_1_31 ec48820_5880_1_99 ec48820_5880_1_102 ec48820_5880_1_152 (ec48820_5880_1_245 e ec48820_5880_1_21 ec48820_5880_1_87 (nat_lit 100) (ec48820_5880_1_241 e (nat_lit 1) ec48820_5880_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2143600)) (ec48820_5880_1_280 e))) (ec48820_5880_1_242 e ec48820_5880_1_66 ec48820_5880_1_99 (ec48820_5880_1_232 e) (ec48820_5880_1_240 e)) ec48820_5880_1_154)) (ec48820_5880_1_249 e ec48820_5880_1_177 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_s841 (ec48820_5880_1_243 e) (ec48820_5880_1_130 e) (ec48820_5880_1_47 e) ec48820_5880_1_111 ec48820_5880_1_142 (ec48820_5880_1_241 e ec48820_5880_1_15 (ec48820_5880_1_130 e) (ec48820_5880_1_160 e) (ec48820_5880_1_277 e)) (ec48820_5880_1_246 e (ec48820_5880_1_36 e) ec48820_5880_1_136 (nat_lit 200) (ec48820_5880_1_274 e)) (ec48820_5880_1_89 e)))) (ec48820_5880_1_250 e ec48820_5880_1_179 ec48820_5880_1_206 Bool.false Bool.false (ec48820_5880_1_249 e ec48820_5880_1_173 Bool.false (nat_lit 99) (ec48820_5880_1_244 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 250) (ec48820_5880_1_36 e)) (ec48820_5880_1_131 e) ec48820_5880_1_143 ec48820_5880_1_98 (ec48820_5880_1_245 e (ec48820_5880_1_36 e) ec48820_5880_1_133 (nat_lit 250) (ec48820_5880_1_241 e ec48820_5880_1_41 (ec48820_5880_1_36 e) (ec48820_5880_1_223 e) (ec48820_5880_1_272 e))) (ec48820_5880_1_242 e ec48820_5880_1_3 (ec48820_5880_1_131 e) ec48820_5880_1_54 (ec48820_5880_1_278 e)) (ec48820_5880_1_81 e).2.1)) (ec48820_5880_1_249 e ec48820_5880_1_205 Bool.false (nat_lit 99) (ec48820_5880_1_248 e (ec48820_5880_1_131 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48820_5880_1_130 e) ec48820_5880_1_124) ec48820_5880_1_100 ec48820_5880_1_171 (ec48820_5880_1_241 e ec48820_5880_1_3 (ec48820_5880_1_131 e) ec48820_5880_1_54 (ec48820_5880_1_278 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec48820_5880_1_243 e) (ec48820_5880_1_130 e) ec48820_5880_1_124 ec48820_5880_1_109 ec48820_5880_1_137 (ec48820_5880_1_242 e ec48820_5880_1_15 (ec48820_5880_1_130 e) (ec48820_5880_1_160 e) (ec48820_5880_1_277 e)) (ec48820_5880_1_246 e ec48820_5880_1_112 ec48820_5880_1_120 (nat_lit 7) (ec48820_5880_1_242 e ec48820_5880_1_26 ec48820_5880_1_112 (ec48820_5880_1_208 e) (ec48820_5880_1_273 e)))) (ec48820_5880_1_16 (nat_lit 7) (ec48820_5880_1_119 e) (ec48820_5880_1_117 e) ((ec48820_5880_1_81 e).1 (ec48820_5880_1_182 e ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_s841 (nat_lit 2066035336255469781524) ec48820_5880_1_71 (ec48820_5880_1_254 e) (Nat.add ec48820_5880_1_226 ec48820_5880_1_239) (ec48820_5880_1_119 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec48820_5880_1_117 e)) (ec48820_5880_1_77 ec48820_5880_1_67) (Nat.mul (nat_lit 128) ec48820_5880_1_145) (ec48820_5880_1_256 e ec48820_5880_1_67 (ec48820_5880_1_119 e) (ec48820_5880_1_252 e) (ec48820_5880_1_259 e)) (ec48820_5880_1_266 e (ec48820_5880_1_117 e) ec48820_5880_1_145 (nat_lit 128) (ec48820_5880_1_257 e ec48820_5880_1_56 (ec48820_5880_1_117 e) (ec48820_5880_1_237 e) (ec48820_5880_1_271 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec48820_5880_1_265 e ec48820_5880_1_226 ec48820_5880_1_239 Bool.true Bool.true (ec48820_5880_1_265 e ec48820_5880_1_163 ec48820_5880_1_198 Bool.true Bool.true (ec48820_5880_1_262 e (ec48820_5880_1_190 e) (ec48820_5880_1_148 e) ec48820_5880_1_95 ec48820_5880_1_123 (ec48820_5880_1_257 e ec48820_5880_1_2 (ec48820_5880_1_190 e) ec48820_5880_1_53 (ec48820_5880_1_283 e)) (ec48820_5880_1_256 e ec48820_5880_1_25 (ec48820_5880_1_148 e) (ec48820_5880_1_231 e) (ec48820_5880_1_279 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_s841 Bool.false (ec48820_5880_1_187 e) (ec48820_5880_1_146 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_s841 (ec48820_5880_1_146 e) (ec48820_5880_1_187 e) h) (ec48820_5880_1_189 e).1)) (ec48820_5880_1_288 e)) (ec48820_5880_1_296 e ec_h0))))))))) ((by decide +kernel))

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_5880_1_297_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec48820_5880_1_297_s841_oai
